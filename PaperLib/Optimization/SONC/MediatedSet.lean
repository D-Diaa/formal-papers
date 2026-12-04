module

public import PaperLib.Optimization.SONC.MediatedSegment
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplex-to-Point Rational Mediated Sets and Odd-Denominator Parity Theorems

Recursive constructions of rational mediated sets for rational convex combinations inside a
simplex, with quadratic-logarithmic cardinality bounds, polynomial denominator bounds, and
odd-denominator / even-numerator parity preservation for SOBS decompositions of SONC polynomials:

* `Optimization.SONC.medSetTriples`, `Optimization.SONC.medSet`: recursive simplex-to-point
  rational mediated set construction along `AffineIndependent ℚ α`.
* `Optimization.SONC.exists_medSet_of_posWeights`: proves `IsRatMediatedSet T (medSet α q)`,
  `β ∈ medSet α q`, cardinality `< ((m - 1) / 2) * (logb 2 p + 3 / 2) ^ 2`, coordinate
  denominators `≤ p ^ 2` for integer vertices, and nonnegativity preservation.
* `Optimization.SONC.exists_oddMedSet_of_posWeights` and
  `Optimization.SONC.exists_oddMedSet_evenExp_of_coprime`: constructs a parity-preserving
  `T`-rational mediated set `M` and witness triple list `L` together with a positive odd common
  denominator `r` clearing every coordinate of `M \ {β}` (and every pair of endpoints in `L`) to
  an even nonnegative integer.
-/

@[expose] public section

namespace Optimization.SONC

/-! ### 4. Simplex-to-point rational mediated sets (`medSet` and `oddMedSet`) -/

section Simplex

variable {σ : Type*}

private lemma affineCombination_ne_of_weights_ne {m : ℕ} {α : Fin m → (σ →₀ ℚ)}
    (haff : AffineIndependent ℚ α) {w₁ w₂ : Fin m → ℚ}
    (hw₁ : ∑ i, w₁ i = 1) (hw₂ : ∑ i, w₂ i = 1) {i₀ : Fin m} (hne : w₁ i₀ ≠ w₂ i₀) :
    ∑ i, w₁ i • α i ≠ ∑ i, w₂ i • α i := by
  intro h
  have hcomb : Finset.univ.affineCombination ℚ α w₁ = Finset.univ.affineCombination ℚ α w₂ := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁,
      Finset.affineCombination_eq_linear_combination _ _ _ hw₂]
    exact h
  exact hne (congrFun ((affineIndependent_iff_eq_of_fintype_affineCombination_eq ℚ α).mp
    haff w₁ w₂ hw₁ hw₂ hcomb) i₀)

private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → (σ →₀ ℚ)) (c : σ) :
    (∑ i ∈ s, f i) c = ∑ i ∈ s, f i c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha => simp [Finset.sum_insert ha]

private lemma sum_weights_eq_one {m : ℕ} {q : Fin m → ℕ} (hp : 0 < ∑ i, q i) :
    ∑ i, ((q i : ℚ) / (∑ j, q j : ℕ)) = 1 := by
  have hp0 : ((∑ j, q j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  apply mul_right_cancel₀ hp0
  rw [Finset.sum_mul, one_mul]
  calc
    ∑ i, (q i : ℚ) / (∑ j, q j : ℕ) * (∑ j, q j : ℕ) = ∑ i, (q i : ℚ) :=
      Finset.sum_congr rfl fun i _ => div_mul_cancel₀ _ hp0
    _ = ((∑ j, q j : ℕ) : ℚ) := by push_cast; rfl

private lemma affPt_split_head {m : ℕ} (α : Fin (m + 2) → (σ →₀ ℚ)) (q : Fin (m + 2) → ℕ)
    (hq : ∀ i, 0 < q i) (g : ℕ) (hg : g = Nat.gcd (∑ i, q i) (∑ i : Fin (m + 1), q i.succ)) :
    let p := ∑ i, q i
    let p' := ∑ i : Fin (m + 1), q i.succ
    let β' := ∑ i : Fin (m + 1), ((q i.succ : ℚ) / p') • α i.succ
    let β := ∑ i, ((q i : ℚ) / p) • α i
    0 < g ∧ 0 < p' / g ∧ p' / g < p / g ∧
      affPt (α 0) β' (p / g) (Int.ofNat (p' / g)) = β := by
  have hp_split : ∑ i : Fin (m + 2), q i = q 0 + ∑ i : Fin (m + 1), q i.succ := Fin.sum_univ_succ q
  have hp'_pos : 0 < ∑ i : Fin (m + 1), q i.succ := by
    have hq1 := hq (0 : Fin (m + 1)).succ
    have hle : q (0 : Fin (m + 1)).succ ≤ ∑ i : Fin (m + 1), q i.succ :=
      Finset.single_le_sum (f := fun i : Fin (m + 1) => q i.succ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    omega
  have hq0 : 0 < q 0 := hq 0
  have hp'_lt : (∑ i : Fin (m + 1), q i.succ) < ∑ i, q i := by omega
  set p := ∑ i, q i
  set p' := ∑ i : Fin (m + 1), q i.succ
  have hg_pos : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_right p hp'_pos
  have hg_p : g ∣ p := by rw [hg]; exact Nat.gcd_dvd_left p p'
  have hg_p' : g ∣ p' := by rw [hg]; exact Nat.gcd_dvd_right p p'
  have hq'_pos : 0 < p' / g := Nat.div_pos (Nat.le_of_dvd hp'_pos hg_p') hg_pos
  have hqp' : p' / g < p / g := Nat.div_lt_div_of_lt_of_dvd hg_p hp'_lt
  refine ⟨hg_pos, hq'_pos, hqp', ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp'0 : (p' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp'_pos.ne'
  have hpg : (p : ℚ) = (g : ℚ) * ((p / g : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hg_p).symm
  have hp'g : (p' : ℚ) = (g : ℚ) * ((p' / g : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hg_p').symm
  have hratio : ((Int.ofNat (p' / g) : ℤ) : ℚ) / ((p / g : ℕ) : ℚ) = (p' : ℚ) / p := by
    have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hdiv0 : ((p / g : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change ((p' / g : ℕ) : ℚ) / ((p / g : ℕ) : ℚ) = (p' : ℚ) / p
    rw [hpg, hp'g]; field_simp [hg0, hdiv0]
  have hq0_ratio : 1 - (p' : ℚ) / p = (q 0 : ℚ) / p := by
    have hpsum : (p : ℚ) = q 0 + p' := by exact_mod_cast hp_split
    field_simp [hp0]; linarith
  have htail_eq : ((p' : ℚ) / p) • ∑ i : Fin (m + 1), ((q i.succ : ℚ) / p') • α i.succ =
      ∑ i : Fin (m + 1), ((q i.succ : ℚ) / p) • α i.succ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    field_simp [hp'0, hp0]
  rw [affPt_def, hratio, hq0_ratio, htail_eq,
    Fin.sum_univ_succ (f := fun i => ((q i : ℚ) / p) • α i)]

/-- Recursive triple-list construction for a rational convex combination in a simplex. -/
noncomputable def medSetTriples : ∀ {m : ℕ} (_α : Fin m → (σ →₀ ℚ)) (_q : Fin m → ℕ),
    List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ))
  | 0, _, _ => []
  | 1, _, _ => []
  | 2, α, q =>
    let p := q 0 + q 1
    let g := Nat.gcd p (q 1)
    lMedTriples (α 0) (α 1) (p / g) (q 1 / g)
  | m + 3, α, q =>
    let p := ∑ i, q i
    let α' : Fin (m + 2) → (σ →₀ ℚ) := fun i => α i.succ
    let q' : Fin (m + 2) → ℕ := fun i => q i.succ
    let p' := ∑ i, q' i
    let β' := ∑ i, ((q' i : ℚ) / p') • α' i
    let g := Nat.gcd p p'
    lMedTriples (α 0) β' (p / g) (p' / g) ++ medSetTriples α' q'

/-- Recursive rational mediated set containing `β = ∑ (q i / p) • α i`. -/
noncomputable def medSet [DecidableEq σ] {m : ℕ} (α : Fin m → (σ →₀ ℚ)) (q : Fin m → ℕ) :
    Finset (σ →₀ ℚ) :=
  Finset.univ.image α ∪ ((medSetTriples α q).map Prod.fst).toFinset

private lemma logb_sq_le_of_le {u v : ℕ} (hu : 2 ≤ u) (huv : u ≤ v) :
    (Real.logb 2 u + 3 / 2) ^ 2 ≤ (Real.logb 2 v + 3 / 2) ^ 2 := by
  have h1 : 1 ≤ Real.logb 2 (u : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hu)
  have hle : Real.logb 2 (u : ℝ) ≤ Real.logb 2 (v : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast huv)
  nlinarith

private lemma convexComb_den_dvd {m : ℕ} {α : Fin m → (σ →₀ ℚ)} {q : Fin m → ℕ}
    (hp : 0 < ∑ i, q i) (hden : ∀ i c, ((α i) c).den = 1) (c : σ) :
    ((∑ i, ((q i : ℚ) / (∑ j, q j : ℕ)) • α i) c).den ∣ ∑ j, q j := by
  set p := ∑ j, q j
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  apply rat_den_dvd_of_mul_int hp (z := ∑ i, (q i : ℤ) * ((α i) c).num)
  rw [finsupp_sum_apply, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : (α i) c = (((α i) c).num : ℚ) := by
    have := Rat.num_div_den ((α i) c)
    rw [hden i c, Nat.cast_one, div_one] at this
    exact this.symm
  change (p : ℚ) * ((((q i : ℚ) / (p : ℚ)) • α i) c) = (q i : ℚ) * (((α i) c).num : ℚ)
  rw [Finsupp.smul_apply, smul_eq_mul]
  conv_lhs => rw [hx]
  field_simp [hp0]

private lemma medSetTriples_spec [DecidableEq σ] :
    ∀ (n : ℕ) (α : Fin (n + 2) → (σ →₀ ℚ)) (q : Fin (n + 2) → ℕ),
      AffineIndependent ℚ α →
      (∀ i, 0 < q i) →
      let p := ∑ i, q i
      let β := ∑ i, ((q i : ℚ) / p) • α i
      IsRatMedTripleList (Finset.univ.image α) (medSetTriples α q) ∧
        (∃ t ∈ medSetTriples α q, t.1 = β) ∧
        ((medSetTriples α q).length : ℝ) + 2 * (n + 1 : ℕ) <
          ((n + 1 : ℕ) : ℝ) / 2 * (Real.logb 2 p + 3 / 2) ^ 2 ∧
        ((∀ i c, ((α i) c).den = 1) →
          ∀ t ∈ medSetTriples α q, ∀ c, (t.1 c).den ≤ p ^ 2) ∧
        ((∀ i c, 0 ≤ α i c) →
          ∀ t ∈ medSetTriples α q, ∀ c, 0 ≤ t.1 c ∧ 0 ≤ t.2.1 c ∧ 0 ≤ t.2.2 c) := by
  intro n
  induction n with
  | zero =>
    intro α q haff hq
    dsimp only [medSetTriples]
    have hq0 : 0 < q 0 := hq 0
    have hq1 : 0 < q 1 := hq 1
    have hp_eq : ∑ i : Fin 2, q i = q 0 + q 1 := Fin.sum_univ_two q
    let p := q 0 + q 1
    let g := Nat.gcd p (q 1)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p hq1
    have hg_p : g ∣ p := Nat.gcd_dvd_left p (q 1)
    have hg_q1 : g ∣ q 1 := Nat.gcd_dvd_right p (q 1)
    have hg_q0 : g ∣ q 0 := by
      have : q 0 = p - q 1 := by omega
      exact this ▸ Nat.dvd_sub hg_p hg_q1
    have hq1'_pos : 0 < q 1 / g := Nat.div_pos (Nat.le_of_dvd hq1 hg_q1) hg_pos
    have hqp' : q 1 / g < p / g := Nat.div_lt_div_of_lt_of_dvd hg_p (by omega)
    have hcop' : Nat.Coprime (p / g) (q 1 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hne : α 0 ≠ α 1 := fun h => by
      have : (0 : Fin 2) = 1 := haff.injective h
      exact absurd this (by decide)
    obtain ⟨hL, ⟨t₀, ht₀, ht₀eq⟩, hlen, hbounds⟩ := lMedTriples_spec hne hq1'_pos hqp'
    have hpg : p = g * (p / g) := (Nat.mul_div_cancel' hg_p).symm
    have hqg : q 1 = g * (q 1 / g) := (Nat.mul_div_cancel' hg_q1).symm
    have hq0g : q 0 = g * (q 0 / g) := (Nat.mul_div_cancel' hg_q0).symm
    have hβ_eq : affPt (α 0) (α 1) (p / g) (Int.ofNat (q 1 / g)) =
        ∑ i : Fin 2, ((q i : ℚ) / (∑ j : Fin 2, q j : ℕ)) • α i := by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hdiv0 : ((p / g : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpg_q : (p : ℚ) = (g : ℚ) * ((p / g : ℕ) : ℚ) := by exact_mod_cast hpg
      have hqg_q : (q 1 : ℚ) = (g : ℚ) * ((q 1 / g : ℕ) : ℚ) := by exact_mod_cast hqg
      have hrat : ((Int.ofNat (q 1 / g) : ℤ) : ℚ) / ((p / g : ℕ) : ℚ) = (q 1 : ℚ) / p := by
        change ((q 1 / g : ℕ) : ℚ) / ((p / g : ℕ) : ℚ) = (q 1 : ℚ) / p
        rw [hpg_q, hqg_q]; field_simp [hg0, hdiv0]
      have h1sub : 1 - (q 1 : ℚ) / p = (q 0 : ℚ) / p := by
        have hsum : (p : ℚ) = q 0 + q 1 := by exact_mod_cast (rfl : p = q 0 + q 1)
        field_simp [hp0]; linarith
      rw [affPt_def, hrat, h1sub, Fin.sum_univ_two, hp_eq]
    have hL' : IsRatMedTripleList (Finset.univ.image α)
        (lMedTriples (α 0) (α 1) (p / g) (q 1 / g)) :=
      hL.mono (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hsq : (Real.logb 2 ((p / g : ℕ) : ℝ) + 3 / 2) ^ 2 ≤
        (Real.logb 2 ((∑ i : Fin 2, q i : ℕ) : ℝ) + 3 / 2) ^ 2 :=
      logb_sq_le_of_le (by omega) (by rw [hp_eq]; exact Nat.div_le_self p g)
    refine ⟨hL', ⟨t₀, ht₀, ht₀eq.trans hβ_eq⟩, ?_, ?_, ?_⟩
    · have : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
      linarith
    · intro hden t ht c
      have hd₁ : ∀ c, (α 0 c).den ∣ p / g := fun c => by rw [hden 0 c]; exact one_dvd _
      have hd₂ : ∀ c, (α 1 c).den ∣ p / g := fun c => by rw [hden 1 c]; exact one_dvd _
      have hdβ : ∀ c, (affPt (α 0) (α 1) (p / g) (Int.ofNat (q 1 / g)) c).den ∣ p / g := by
        intro c
        have hpg0 : 0 < p / g := by omega
        apply rat_den_dvd_of_mul_int hpg0
          (z := (q 0 / g : ℕ) * (α 0 c).num + (q 1 / g : ℕ) * (α 1 c).num)
        have h0_int : α 0 c = ((α 0 c).num : ℚ) := by
          have := Rat.num_div_den (α 0 c); rw [hden 0 c, Nat.cast_one, div_one] at this
          exact this.symm
        have h1_int : α 1 c = ((α 1 c).num : ℚ) := by
          have := Rat.num_div_den (α 1 c); rw [hden 1 c, Nat.cast_one, div_one] at this
          exact this.symm
        have hp_div_eq : p / g = q 0 / g + q 1 / g := by
          have : g * (p / g) = g * (q 0 / g + q 1 / g) := by
            rw [← hpg, mul_add, ← hq0g, ← hqg]
          exact Nat.mul_left_cancel hg_pos this
        have hdiv0 : ((p / g : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpg0.ne'
        have hsum_q : ((p / g : ℕ) : ℚ) - (q 1 / g : ℕ) = (q 0 / g : ℕ) := by
          have : ((p / g : ℕ) : ℚ) = (q 0 / g : ℕ) + (q 1 / g : ℕ) := by
            exact_mod_cast hp_div_eq
          linarith
        change ((p / g : ℕ) : ℚ) * ((affPt (α 0) (α 1) (p / g) (Int.ofNat (q 1 / g))) c) =
          (((q 0 / g : ℕ) * (α 0 c).num + (q 1 / g : ℕ) * (α 1 c).num : ℤ) : ℚ)
        rw [affPt_apply, h0_int, h1_int]
        have hcast_q1 : ((Int.ofNat (q 1 / g) : ℤ) : ℚ) = ((q 1 / g : ℕ) : ℚ) := rfl
        rw [hcast_q1]
        push_cast
        calc
          ((p / g : ℕ) : ℚ) * ((1 - ((q 1 / g : ℕ) : ℚ) / (p / g : ℕ)) * ((α 0 c).num : ℚ) +
              ((q 1 / g : ℕ) : ℚ) / (p / g : ℕ) * ((α 1 c).num : ℚ))
              = (((p / g : ℕ) : ℚ) - (q 1 / g : ℕ)) * ((α 0 c).num : ℚ) +
                  (q 1 / g : ℕ) * ((α 1 c).num : ℚ) := by
                field_simp [hdiv0]
          _ = (q 0 / g : ℕ) * ((α 0 c).num : ℚ) + (q 1 / g : ℕ) * ((α 1 c).num : ℚ) := by
                rw [hsum_q]
      have hd := (lMedTriples_denom_dvd hq1'_pos hqp' hcop' (by omega) hd₁ hd₂ hdβ ht c).1
      have hle_pg : (t.1 c).den ≤ p / g := Nat.le_of_dvd (by omega) hd
      have hpg_le_p : p / g ≤ p := Nat.div_le_self p g
      have hp_le_sq : p ≤ (∑ i : Fin 2, q i) ^ 2 := by
        rw [hp_eq]; exact Nat.le_self_pow (by decide) (q 0 + q 1)
      exact hle_pg.trans (hpg_le_p.trans hp_le_sq)
    · intro hnn t ht c
      obtain ⟨s₁, s₂, s₃, hs₁0, hs₁p, hs₂0, hs₂p, hs₃0, hs₃p, rfl⟩ := hbounds t ht
      exact ⟨affPt_nonneg (hnn 0) (hnn 1) (by omega) hs₁0 hs₁p c,
        affPt_nonneg (hnn 0) (hnn 1) (by omega) hs₂0 hs₂p c,
        affPt_nonneg (hnn 0) (hnn 1) (by omega) hs₃0 hs₃p c⟩
  | succ n ih =>
    intro α q haff hq
    dsimp only [medSetTriples]
    let α' : Fin (n + 2) → (σ →₀ ℚ) := fun i => α i.succ
    let q' : Fin (n + 2) → ℕ := fun i => q i.succ
    let p := ∑ i, q i
    let p' := ∑ i, q' i
    let β' := ∑ i, ((q' i : ℚ) / p') • α' i
    let β := ∑ i, ((q i : ℚ) / p) • α i
    let g := Nat.gcd p p'
    have hp_split : p = q 0 + p' := Fin.sum_univ_succ q
    have hq'0 : 0 < q' 0 := hq (0 : Fin (n + 2)).succ
    have hq'1 : 0 < q' 1 := hq (1 : Fin (n + 2)).succ
    have hp'_pos : 0 < p' := by
      have hle : q' 0 ≤ p' := Finset.single_le_sum (f := q')
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
      omega
    have hq0 : 0 < q 0 := hq 0
    have hp_pos : 0 < p := by omega
    have hp'2 : 2 ≤ p' := by
      have hp'_split : p' = q' 0 + ∑ i : Fin (n + 1), q' i.succ := Fin.sum_univ_succ q'
      have h1 : q' (0 : Fin (n + 1)).succ ≤ ∑ i : Fin (n + 1), q' i.succ :=
        Finset.single_le_sum (f := fun i : Fin (n + 1) => q' i.succ)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
      have h1eq : q' (0 : Fin (n + 1)).succ = q' 1 := rfl
      omega
    have haff' : AffineIndependent ℚ α' :=
      haff.comp_embedding ⟨Fin.succ, Fin.succ_injective _⟩
    obtain ⟨hL₂, ⟨t₂, ht₂, ht₂eq⟩, hlen₂, hden₂, hnn₂⟩ := ih α' q' haff' (fun i => hq i.succ)
    obtain ⟨hg_pos, hq'_pos, hqp', hβ_eq⟩ := affPt_split_head α q hq g rfl
    have hne_head : α 0 ≠ β' := by
      let w₁ : Fin (n + 3) → ℚ := fun i => if i = 0 then 1 else 0
      let w₂ : Fin (n + 3) → ℚ := Fin.cons 0 (fun i => (q' i : ℚ) / p')
      have hw₁ : ∑ i, w₁ i = 1 := by simp [w₁]
      have hw₂ : ∑ i, w₂ i = 1 := by
        rw [Fin.sum_univ_succ]
        simp only [w₂, Fin.cons_zero, Fin.cons_succ, zero_add]
        exact sum_weights_eq_one hp'_pos
      have hs1 : ∑ i, w₁ i • α i = α 0 := by simp [w₁]
      have hs2 : ∑ i, w₂ i • α i = β' := by
        rw [Fin.sum_univ_succ]
        simp [w₂, β', α']
      rw [← hs1, ← hs2]
      exact affineCombination_ne_of_weights_ne haff hw₁ hw₂ (i₀ := 0) (by simp [w₁, w₂])
    obtain ⟨hL₁, ⟨t₁, ht₁, ht₁eq⟩, hlen₁, hbounds₁⟩ := lMedTriples_spec hne_head hq'_pos hqp'
    have hL_all : IsRatMedTripleList (Finset.univ.image α)
        (lMedTriples (α 0) β' (p / g) (p' / g) ++ medSetTriples α' q') := by
      refine hL₁.append_resolve hL₂ ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
        · exact Or.inr (Or.inr ⟨t₂, ht₂, ht₂eq⟩)
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i.succ))
    refine ⟨hL_all, ⟨t₁, List.mem_append_left _ ht₁, ht₁eq.trans hβ_eq⟩, ?_, ?_, ?_⟩
    · rw [List.length_append, Nat.cast_add]
      have hpg2 : 2 ≤ p / g := by
        have h1 : 1 ≤ p' / g := hq'_pos
        have h2 : p' / g < p / g := hqp'
        omega
      have hsq₁ : (Real.logb 2 ((p / g : ℕ) : ℝ) + 3 / 2) ^ 2 ≤
          (Real.logb 2 (p : ℝ) + 3 / 2) ^ 2 :=
        logb_sq_le_of_le hpg2 (Nat.div_le_self p g)
      have hsq₂ : (Real.logb 2 (p' : ℝ) + 3 / 2) ^ 2 ≤
          (Real.logb 2 (p : ℝ) + 3 / 2) ^ 2 :=
        logb_sq_le_of_le hp'2 (by omega)
      have hmul₁ : (1 / 2 : ℝ) * (Real.logb 2 ((p / g : ℕ) : ℝ) + 3 / 2) ^ 2 ≤
          (1 / 2 : ℝ) * (Real.logb 2 (p : ℝ) + 3 / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq₁ (by norm_num)
      have hmul₂ : ((n + 1 : ℕ) : ℝ) / 2 * (Real.logb 2 (p' : ℝ) + 3 / 2) ^ 2 ≤
          ((n + 1 : ℕ) : ℝ) / 2 * (Real.logb 2 (p : ℝ) + 3 / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq₂ (by positivity)
      have hlen₁' : ((lMedTriples (α 0) β' (p / g) (p' / g)).length : ℝ) + 2 <
          1 / 2 * (Real.logb 2 ((p / g : ℕ) : ℝ) + 3 / 2) ^ 2 := hlen₁
      have hlen₂' : ((medSetTriples α' q').length : ℝ) + 2 * (n + 1 : ℕ) <
          ((n + 1 : ℕ) : ℝ) / 2 * (Real.logb 2 (p' : ℝ) + 3 / 2) ^ 2 := hlen₂
      have hsum_cast : ((n + 1 + 1 : ℕ) : ℝ) / 2 =
          1 / 2 + ((n + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
      have h2_cast : 2 * ((n + 1 + 1 : ℕ) : ℝ) = 2 + 2 * ((n + 1 : ℕ) : ℝ) := by
        push_cast; ring
      change ((lMedTriples (α 0) β' (p / g) (p' / g)).length : ℝ) +
          (medSetTriples α' q').length + 2 * ((n + 1 + 1 : ℕ) : ℝ) <
        ((n + 1 + 1 : ℕ) : ℝ) / 2 * (Real.logb 2 (p : ℝ) + 3 / 2) ^ 2
      rw [hsum_cast, h2_cast]
      linarith
    · intro hden t ht c
      rcases List.mem_append.mp ht with ht₁' | ht₂'
      · let r := p * p'
        have hr_pos : 0 < r := Nat.mul_pos hp_pos hp'_pos
        have hr1 : ∀ c, (α 0 c).den ∣ r := fun c => by rw [hden 0 c]; exact one_dvd _
        have hrβ' : ∀ c, (β' c).den ∣ r := fun c =>
          (convexComb_den_dvd hp'_pos (fun i => hden i.succ) c).trans (Nat.dvd_mul_left p' p)
        have hrβ : ∀ c, (affPt (α 0) β' (p / g) (Int.ofNat (p' / g)) c).den ∣ r := fun c => by
          rw [hβ_eq]
          exact (convexComb_den_dvd hp_pos hden c).trans (Nat.dvd_mul_right p p')
        have hcop_g : Nat.Coprime (p / g) (p' / g) := Nat.coprime_div_gcd_div_gcd hg_pos
        have hd := (lMedTriples_denom_dvd hq'_pos hqp' hcop_g hr_pos hr1 hrβ' hrβ ht₁' c).1
        have hle_r : (t.1 c).den ≤ r := Nat.le_of_dvd hr_pos hd
        have hr_le : r ≤ p ^ 2 := by
          dsimp only [r]; rw [sq]; exact Nat.mul_le_mul_left p (by omega)
        exact hle_r.trans hr_le
      · have h2 := hden₂ (fun i => hden i.succ) t ht₂' c
        have hp'sq : p' ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
        exact h2.trans hp'sq
    · intro hnn t ht c
      rcases List.mem_append.mp ht with ht₁' | ht₂'
      · obtain ⟨s₁, s₂, s₃, hs₁0, hs₁p, hs₂0, hs₂p, hs₃0, hs₃p, rfl⟩ := hbounds₁ t ht₁'
        have hnnβ' : ∀ j, 0 ≤ β' j := fun j => by
          rw [finsupp_sum_apply]
          refine Finset.sum_nonneg fun i _ => ?_
          rw [Finsupp.smul_apply, smul_eq_mul]
          exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hnn i.succ j)
        exact ⟨affPt_nonneg (hnn 0) hnnβ' (by omega) hs₁0 hs₁p c,
          affPt_nonneg (hnn 0) hnnβ' (by omega) hs₂0 hs₂p c,
          affPt_nonneg (hnn 0) hnnβ' (by omega) hs₃0 hs₃p c⟩
      · exact hnn₂ (fun i => hnn i.succ) t ht₂' c

/-- For any simplex `α : Fin m → (σ →₀ ℚ)` (`2 ≤ m`, affinely independent) and positive integer
weights `q : Fin m → ℕ` with `p = ∑ i, q i`, `medSet α q` is a `(Finset.univ.image α)`-rational
mediated set containing `β = ∑ i, (q i / p : ℚ) • α i` of cardinality strictly less than
`((m - 1 : ℝ) / 2) * (Real.logb 2 p + 3 / 2) ^ 2`. When all vertices are integer vectors, every
coordinate denominator in `medSet α q` is at most `p ^ 2`. -/
theorem exists_medSet_of_posWeights [DecidableEq σ] {m : ℕ} (hm : 2 ≤ m)
    (α : Fin m → (σ →₀ ℚ)) (q : Fin m → ℕ)
    (haff : AffineIndependent ℚ α) (hq : ∀ i, 0 < q i) :
    let T := Finset.univ.image α
    let p := ∑ i, q i
    let β := ∑ i, ((q i : ℚ) / p) • α i
    IsRatMediatedSet T (medSet α q) ∧ β ∈ medSet α q ∧
      ((medSet α q).card : ℝ) < ((m - 1 : ℕ) : ℝ) / 2 * (Real.logb 2 p + 3 / 2) ^ 2 ∧
      ((∀ i c, ((α i) c).den = 1) → ∀ u ∈ medSet α q, ∀ c, (u c).den ≤ p ^ 2) ∧
      ((∀ i c, 0 ≤ α i c) → ∀ u ∈ medSet α q, ∀ c, 0 ≤ u c) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  obtain ⟨hL, ⟨t₀, ht₀, ht₀eq⟩, hlen, hden, hnn⟩ := medSetTriples_spec n α q haff hq
  have hM := isRatMediatedSet_union_toFinset_of_isRatMedTripleList hL
  change IsRatMediatedSet (Finset.univ.image α) (medSet α q) at hM
  refine ⟨hM, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t₀, ht₀, ht₀eq⟩))
  · have hcard := card_union_toFinset_le (Finset.univ.image α) (medSetTriples α q)
    change (medSet α q).card ≤ (Finset.univ.image α).card + (medSetTriples α q).length at hcard
    have himg : (Finset.univ.image α).card ≤ n + 2 :=
      Finset.card_image_le.trans (by simp)
    have h2 : n + 2 ≤ 2 * (n + 1) := by omega
    have hle : ((medSet α q).card : ℝ) ≤ (medSetTriples α q).length + 2 * (n + 1 : ℕ) := by
      exact_mod_cast hcard.trans (by omega)
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub]
    exact lt_of_le_of_lt hle hlen
  · intro hdenα u hu c
    rcases Finset.mem_union.mp hu with huT | huL
    · rcases Finset.mem_image.mp huT with ⟨i, _, rfl⟩
      rw [hdenα i c]
      have h0 : 0 < ∑ j, q j := by
        have := hq 0
        have := Finset.single_le_sum (f := q) (fun i _ => Nat.zero_le _) (Finset.mem_univ 0)
        omega
      exact Nat.one_le_pow 2 _ h0
    · rcases List.mem_map.mp (List.mem_toFinset.mp huL) with ⟨t, ht, rfl⟩
      exact hden hdenα t ht c
  · intro hnnα u hu c
    rcases Finset.mem_union.mp hu with huT | huL
    · rcases Finset.mem_image.mp huT with ⟨i, _, rfl⟩
      exact hnnα i c
    · rcases List.mem_map.mp (List.mem_toFinset.mp huL) with ⟨t, ht, rfl⟩
      exact (hnn hnnα t ht c).1

private lemma convexComb_nonneg {m : ℕ} {α : Fin m → (σ →₀ ℚ)} {q : Fin m → ℕ}
    (hnn : ∀ i c, 0 ≤ α i c) (_hp : 0 < ∑ j, q j) (c : σ) :
    0 ≤ (∑ i, ((q i : ℚ) / (∑ j, q j : ℕ)) • α i) c := by
  rw [finsupp_sum_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hnn i c)

private lemma convexComb_odd_par {m : ℕ}
    {α : Fin m → (σ →₀ ℚ)} {q : Fin m → ℕ} (hp : Odd (∑ j, q j))
    (hpar : ∀ i, HasOddDenom (α i) ∧ HasEvenNum (α i)) :
    HasOddDenom (∑ i, ((q i : ℚ) / (∑ j, q j : ℕ)) • α i) ∧
      HasEvenNum (∑ i, ((q i : ℚ) / (∑ j, q j : ℕ)) • α i) := by
  classical
  obtain ⟨r₀, _, hr₀odd, hdvd⟩ := exists_odd_common_denom (Finset.univ.image α)
    (fun u hu => let ⟨i, _, hi⟩ := Finset.mem_image.mp hu; hi ▸ (hpar i).1)
  set p := ∑ j, q j
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (by rintro h; simp [h] at hp)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  apply hasOddDenom_hasEvenNum_of_mul_even (r := r₀ * p) (hr₀odd.mul hp)
  intro c
  have hex : ∀ i, ∃ z : ℤ, (r₀ : ℚ) * (α i) c = 2 * z := fun i =>
    rat_mul_eq_two_mul_of_den_dvd_even (hdvd _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) c)
      ((hpar i).2 c)
  choose z hz using hex
  refine ⟨∑ i, (q i : ℤ) * z i, ?_⟩
  rw [finsupp_sum_apply, Finset.mul_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((r₀ : ℚ) * p) * (((q i : ℚ) / p) * (α i) c) = 2 * ((q i : ℚ) * (z i : ℚ))
  have hlhs : ((r₀ : ℚ) * p) * (((q i : ℚ) / p) * (α i) c) =
      (q i : ℚ) * ((r₀ : ℚ) * (α i) c) := by
    field_simp [hp0]
  rw [hlhs, hz i]
  ring

private lemma oddMedSet_step_pair {T : Finset (σ →₀ ℚ)} {u v : σ →₀ ℚ}
    (hne : u ≠ v) {p q : ℕ} (hq : 0 < q) (hqp : q < p) (hcop : Nat.Coprime p q)
    (hoddu : HasOddDenom u) (hoddv : HasOddDenom v) (hoddβ : HasOddDenom (affPt u v p q))
    (hevenu : HasEvenNum u) (hevenv : HasEvenNum v)
    (hnnu : ∀ c, 0 ≤ u c) (hnnv : ∀ c, 0 ≤ v c)
    {L_rest : List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ))}
    (hL_rest : IsRatMedTripleList T L_rest)
    (hu_res : u ∈ T ∨ ∃ t ∈ L_rest, t.1 = u)
    (hv_res : v ∈ T ∨ ∃ t ∈ L_rest, t.1 = v)
    (hpar_rest : ∀ t ∈ L_rest, HasOddDenom t.1 ∧ HasOddDenom t.2.1 ∧ HasOddDenom t.2.2 ∧
      HasEvenNum t.1 ∧ HasEvenNum t.2.1 ∧ HasEvenNum t.2.2)
    (hnn_rest : ∀ t ∈ L_rest, ∀ c, 0 ≤ t.1 c ∧ 0 ≤ t.2.1 c ∧ 0 ≤ t.2.2 c) :
    let L := oddLMedTriples u v p q ++ L_rest
    IsRatMedTripleList T L ∧
      (∃ t ∈ L, t.1 = affPt u v p q) ∧
      (∀ t ∈ L, HasOddDenom t.1 ∧ HasOddDenom t.2.1 ∧ HasOddDenom t.2.2 ∧
        HasEvenNum t.2.1 ∧ HasEvenNum t.2.2 ∧ (t.1 ≠ affPt u v p q → HasEvenNum t.1)) ∧
      (∀ t ∈ L, ∀ c, 0 ≤ t.1 c ∧ 0 ≤ t.2.1 c ∧ 0 ≤ t.2.2 c) := by
  classical
  obtain ⟨hL₀, ⟨t₀, ht₀, ht₀eq⟩, hpar₀, hnn₀⟩ :=
    oddLMedTriples_spec hne hq hqp hcop hoddu hoddv hoddβ hevenu hevenv
  have hres_left : ∀ x ∈ ({u, v} : Finset (σ →₀ ℚ)),
      x ∈ T ∨ (∃ t ∈ oddLMedTriples u v p q, t.1 = x) ∨ (∃ t ∈ L_rest, t.1 = x) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rcases hu_res with hT | hL'
      · exact Or.inl hT
      · exact Or.inr (Or.inr hL')
    · rcases hv_res with hT | hL'
      · exact Or.inl hT
      · exact Or.inr (Or.inr hL')
  have hres_right : ∀ x ∈ T,
      x ∈ T ∨ (∃ t ∈ oddLMedTriples u v p q, t.1 = x) ∨ (∃ t ∈ L_rest, t.1 = x) :=
    fun x hx => Or.inl hx
  refine ⟨hL₀.append_resolve hL_rest hres_left hres_right,
    ⟨t₀, List.mem_append_left _ ht₀, ht₀eq⟩, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with ht₀' | htr
    · exact hpar₀ t ht₀'
    · obtain ⟨o1, o2, o3, e1, e2, e3⟩ := hpar_rest t htr
      exact ⟨o1, o2, o3, e2, e3, fun _ => e1⟩
  · intro t ht c
    rcases List.mem_append.mp ht with ht₀' | htr
    · exact hnn₀ hnnu hnnv t ht₀' c
    · exact hnn_rest t htr c

private lemma oddMedSet_two [DecidableEq σ] (α : Fin 2 → (σ →₀ ℚ)) (q : Fin 2 → ℕ)
    (hne : α 0 ≠ α 1) (hq₀ : 0 < q 0) (hq₁ : 0 < q 1)
    (hodd₀ : HasOddDenom (α 0)) (hodd₁ : HasOddDenom (α 1))
    (heven₀ : HasEvenNum (α 0)) (heven₁ : HasEvenNum (α 1))
    (hoddβ : HasOddDenom (∑ i : Fin 2, ((q i : ℚ) / (∑ j : Fin 2, q j : ℕ)) • α i))
    (hnn₀ : ∀ c, 0 ≤ α 0 c) (hnn₁ : ∀ c, 0 ≤ α 1 c) :
    let p := ∑ i : Fin 2, q i
    let g := Nat.gcd p (q 1)
    let L := oddLMedTriples (α 0) (α 1) (p / g) (q 1 / g)
    let β := ∑ i : Fin 2, ((q i : ℚ) / p) • α i
    IsRatMedTripleList (Finset.univ.image α) L ∧
      (∃ t ∈ L, t.1 = β) ∧
      (∀ t ∈ L, HasOddDenom t.1 ∧ HasOddDenom t.2.1 ∧ HasOddDenom t.2.2 ∧
        HasEvenNum t.2.1 ∧ HasEvenNum t.2.2 ∧ (t.1 ≠ β → HasEvenNum t.1)) ∧
      (∀ t ∈ L, ∀ c, 0 ≤ t.1 c ∧ 0 ≤ t.2.1 c ∧ 0 ≤ t.2.2 c) := by
  have hp_eq : ∑ i : Fin 2, q i = q 0 + q 1 := Fin.sum_univ_two q
  set p := ∑ i : Fin 2, q i
  set g := Nat.gcd p (q 1)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p hq₁
  have hg_p : g ∣ p := Nat.gcd_dvd_left p (q 1)
  have hg_q1 : g ∣ q 1 := Nat.gcd_dvd_right p (q 1)
  have hq1'_pos : 0 < q 1 / g := Nat.div_pos (Nat.le_of_dvd hq₁ hg_q1) hg_pos
  have hqp' : q 1 / g < p / g := Nat.div_lt_div_of_lt_of_dvd hg_p (by omega)
  have hcop' : Nat.Coprime (p / g) (q 1 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hβ_eq : affPt (α 0) (α 1) (p / g) (Int.ofNat (q 1 / g)) =
      ∑ i : Fin 2, ((q i : ℚ) / p) • α i := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hdiv0 : ((p / g : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpg : (p : ℚ) = (g : ℚ) * ((p / g : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_p).symm
    have hqg : (q 1 : ℚ) = (g : ℚ) * ((q 1 / g : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_q1).symm
    have hrat : ((Int.ofNat (q 1 / g) : ℤ) : ℚ) / ((p / g : ℕ) : ℚ) = (q 1 : ℚ) / p := by
      change ((q 1 / g : ℕ) : ℚ) / ((p / g : ℕ) : ℚ) = (q 1 : ℚ) / p
      rw [hpg, hqg]; field_simp [hg0, hdiv0]
    have h1sub : 1 - (q 1 : ℚ) / p = (q 0 : ℚ) / p := by
      have hsum : (p : ℚ) = q 0 + q 1 := by exact_mod_cast hp_eq
      field_simp [hp0]; linarith
    rw [affPt_def, hrat, h1sub, Fin.sum_univ_two]
  have hβ_eq' : affPt (α 0) (α 1) (p / g) ↑(q 1 / g) =
      ∑ i : Fin 2, ((q i : ℚ) / p) • α i := hβ_eq
  have hodd_aff : HasOddDenom (affPt (α 0) (α 1) (p / g) (Int.ofNat (q 1 / g))) := by
    rw [hβ_eq]
    exact hoddβ
  obtain ⟨hL, ⟨t₀, ht₀, ht₀eq⟩, hpar, hnn⟩ :=
    oddLMedTriples_spec hne hq1'_pos hqp' hcop' hodd₀ hodd₁ hodd_aff heven₀ heven₁
  have hL' : IsRatMedTripleList (Finset.univ.image α)
      (oddLMedTriples (α 0) (α 1) (p / g) (q 1 / g)) :=
    hL.mono (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨hL', ⟨t₀, ht₀, ht₀eq.trans hβ_eq⟩, ?_, fun t ht c => hnn hnn₀ hnn₁ t ht c⟩
  intro t ht
  obtain ⟨o1, o2, o3, e1, e2, e3⟩ := hpar t ht
  exact ⟨o1, o2, o3, e1, e2, fun hne' => e3 (by rwa [hβ_eq'])⟩

private lemma oddMedSet_drop_one_split {k : ℕ} (hk : 2 ≤ k) (α : Fin (k + 1) → (σ →₀ ℚ))
    (q : Fin (k + 1) → ℕ) (hq : ∀ i, 0 < q i) (j : Fin (k + 1)) :
    let p := ∑ i, q i
    let α' : Fin k → (σ →₀ ℚ) := fun x => α (j.succAbove x)
    let q' : Fin k → ℕ := fun x => q (j.succAbove x)
    let p' := ∑ x, q' x
    let γ₁ := ∑ x, ((q' x : ℚ) / p') • α' x
    let g := Nat.gcd p p'
    p = q j + p' ∧ 0 < p' ∧ 0 < g ∧ 0 < p' / g ∧ p' / g < p / g ∧
      affPt (α j) γ₁ (p / g) (Int.ofNat (p' / g)) = ∑ i, ((q i : ℚ) / p) • α i := by
  have hp_split : ∑ i, q i = q j + ∑ x : Fin k, q (j.succAbove x) := Fin.sum_univ_succAbove q j
  set p := ∑ i, q i
  set p' := ∑ x : Fin k, q (j.succAbove x)
  have hp'_pos : 0 < p' := by
    have hx : 0 < q (j.succAbove (⟨0, by omega⟩ : Fin k)) := hq _
    have hle : q (j.succAbove (⟨0, by omega⟩ : Fin k)) ≤ p' :=
      Finset.single_le_sum (f := fun x : Fin k => q (j.succAbove x))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
    omega
  have hqj : 0 < q j := hq j
  set g := Nat.gcd p p'
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p hp'_pos
  have hg_p : g ∣ p := Nat.gcd_dvd_left p p'
  have hg_p' : g ∣ p' := Nat.gcd_dvd_right p p'
  have hq'_pos : 0 < p' / g := Nat.div_pos (Nat.le_of_dvd hp'_pos hg_p') hg_pos
  have hqp' : p' / g < p / g := Nat.div_lt_div_of_lt_of_dvd hg_p (by omega)
  refine ⟨hp_split, hp'_pos, hg_pos, hq'_pos, hqp', ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp'0 : (p' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp'_pos.ne'
  have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hdiv0 : ((p / g : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpg : (p : ℚ) = (g : ℚ) * ((p / g : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hg_p).symm
  have hp'g : (p' : ℚ) = (g : ℚ) * ((p' / g : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hg_p').symm
  have hratio : ((Int.ofNat (p' / g) : ℤ) : ℚ) / ((p / g : ℕ) : ℚ) = (p' : ℚ) / p := by
    change ((p' / g : ℕ) : ℚ) / ((p / g : ℕ) : ℚ) = (p' : ℚ) / p
    rw [hpg, hp'g]; field_simp [hg0, hdiv0]
  have h1sub : 1 - (p' : ℚ) / p = (q j : ℚ) / p := by
    have hsum : (p : ℚ) = q j + p' := by exact_mod_cast hp_split
    field_simp [hp0]; linarith
  have htail : ((p' : ℚ) / p) • ∑ x : Fin k, ((q (j.succAbove x) : ℚ) / p') • α (j.succAbove x) =
      ∑ x : Fin k, ((q (j.succAbove x) : ℚ) / p) • α (j.succAbove x) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_smul]; congr 1; field_simp [hp'0, hp0]
  rw [affPt_def, hratio, h1sub, htail,
    Fin.sum_univ_succAbove (fun i => ((q i : ℚ) / p) • α i) j]

private lemma oddMedSet_drop_one_ne {k : ℕ} (hk : 2 ≤ k) (α : Fin (k + 1) → (σ →₀ ℚ))
    (haff : AffineIndependent ℚ α) (q : Fin (k + 1) → ℕ) (hq : ∀ i, 0 < q i)
    (j : Fin (k + 1)) :
    let p' := ∑ x : Fin k, q (j.succAbove x)
    α j ≠ ∑ x : Fin k, ((q (j.succAbove x) : ℚ) / p') • α (j.succAbove x) := by
  classical
  set p' := ∑ x : Fin k, q (j.succAbove x)
  have hp'_pos : 0 < p' := by
    have hx : 0 < q (j.succAbove (⟨0, by omega⟩ : Fin k)) := hq _
    have hle : q (j.succAbove (⟨0, by omega⟩ : Fin k)) ≤ p' :=
      Finset.single_le_sum (f := fun x : Fin k => q (j.succAbove x))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
    omega
  let w₁ : Fin (k + 1) → ℚ := fun i => if i = j then 1 else 0
  let w₂ : Fin (k + 1) → ℚ := fun i => if i = j then 0 else (q i : ℚ) / p'
  have hw₁ : ∑ i, w₁ i = 1 := by simp [w₁]
  have hw₂ : ∑ i, w₂ i = 1 := by
    rw [Fin.sum_univ_succAbove w₂ j]
    have h0 : w₂ j = 0 := by simp [w₂]
    have htail : ∑ x : Fin k, w₂ (j.succAbove x) =
        ∑ x : Fin k, (q (j.succAbove x) : ℚ) / p' := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [w₂, Fin.succAbove_ne j x]
    rw [h0, zero_add, htail]
    have hp'0 : (p' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp'_pos.ne'
    apply mul_right_cancel₀ hp'0
    rw [Finset.sum_mul, one_mul]
    calc
      ∑ x : Fin k, ((q (j.succAbove x) : ℚ) / p') * p' = ∑ x : Fin k, (q (j.succAbove x) : ℚ) :=
        Finset.sum_congr rfl fun x _ => div_mul_cancel₀ _ hp'0
      _ = (p' : ℚ) := (Nat.cast_sum _ _).symm
  have hs1 : ∑ i, w₁ i • α i = α j := by simp [w₁]
  have hs2 : ∑ i, w₂ i • α i =
      ∑ x : Fin k, ((q (j.succAbove x) : ℚ) / p') • α (j.succAbove x) := by
    rw [Fin.sum_univ_succAbove (fun i => w₂ i • α i) j]
    have h0 : w₂ j • α j = 0 := by simp [w₂]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [w₂, Fin.succAbove_ne j x]
  dsimp only
  rw [← hs1, ← hs2]
  exact affineCombination_ne_of_weights_ne haff hw₁ hw₂ (i₀ := j) (by simp [w₁, w₂])

private lemma oddMedSet_merge_weights {k : ℕ} (_hk : 2 ≤ k) (α : Fin (k + 1) → (σ →₀ ℚ))
    (q : Fin (k + 1) → ℕ) (hq : ∀ i, 0 < q i) (i₀ i₁ : Fin (k + 1)) (hne_idx : i₀ ≠ i₁) :
    let q₁ : Fin k → ℕ := fun x =>
      if i₁.succAbove x = i₀ then q i₀ + q i₁ else q (i₁.succAbove x)
    let p := ∑ i, q i
    let w : Fin (k + 1) → ℚ := fun i =>
      if i = i₀ then ((q i₀ + q i₁ : ℕ) : ℚ) / p else if i = i₁ then 0 else (q i : ℚ) / p
    ∑ x : Fin k, q₁ x = p ∧
      ∑ x : Fin k, ((q₁ x : ℚ) / p) • α (i₁.succAbove x) = ∑ i, w i • α i ∧
      ∑ i, w i = 1 := by
  classical
  dsimp only
  obtain ⟨x₀, hx₀⟩ := Fin.exists_succAbove_eq hne_idx
  have hsum_q : ∑ x : Fin k,
      (if i₁.succAbove x = i₀ then q i₀ + q i₁ else q (i₁.succAbove x)) = ∑ i, q i := by
    rw [Fin.sum_univ_succAbove q i₁]
    have hsplit : ∑ x : Fin k,
        (if i₁.succAbove x = i₀ then q i₀ + q i₁ else q (i₁.succAbove x)) =
        (∑ x ∈ Finset.univ.erase x₀, q (i₁.succAbove x)) + (q i₀ + q i₁) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
      have hx₀_if : (if i₁.succAbove x₀ = i₀ then q i₀ + q i₁ else q (i₁.succAbove x₀)) =
          q i₀ + q i₁ := by simp only [hx₀, ↓reduceIte]
      rw [hx₀_if, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
      have hne_i0 : i₁.succAbove x ≠ i₀ := fun h =>
        hxne (Fin.succAbove_right_injective (h.trans hx₀.symm))
      simp only [hne_i0, ↓reduceIte]
    have hsplit2 : ∑ x : Fin k, q (i₁.succAbove x) =
        (∑ x ∈ Finset.univ.erase x₀, q (i₁.succAbove x)) + q i₀ := by
      rw [← Finset.add_sum_erase Finset.univ (fun x => q (i₁.succAbove x)) (Finset.mem_univ x₀),
        hx₀, add_comm]
    omega
  have hsum_vec : ∑ x : Fin k,
      (((if i₁.succAbove x = i₀ then q i₀ + q i₁ else q (i₁.succAbove x) : ℕ) : ℚ) /
        (∑ i, q i : ℕ)) • α (i₁.succAbove x) =
      ∑ i, (if i = i₀ then ((q i₀ + q i₁ : ℕ) : ℚ) / (∑ j, q j : ℕ)
        else if i = i₁ then 0 else (q i : ℚ) / (∑ j, q j : ℕ)) • α i := by
    rw [Fin.sum_univ_succAbove (fun i =>
      (if i = i₀ then ((q i₀ + q i₁ : ℕ) : ℚ) / (∑ j, q j : ℕ)
        else if i = i₁ then 0 else (q i : ℚ) / (∑ j, q j : ℕ)) • α i) i₁]
    have hi₁_0 : (if i₁ = i₀ then ((q i₀ + q i₁ : ℕ) : ℚ) / (∑ j, q j : ℕ)
        else if i₁ = i₁ then 0 else (q i₁ : ℚ) / (∑ j, q j : ℕ)) • α i₁ = 0 := by
      simp [hne_idx.symm]
    rw [hi₁_0, zero_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hne1 : i₁.succAbove x ≠ i₁ := Fin.succAbove_ne i₁ x
    by_cases hx : i₁.succAbove x = i₀
    · simp [hx]
    · simp [hx, hne1]
  have hp_pos : 0 < ∑ j, q j := by
    have hi := hq i₀
    have hle := Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    omega
  have hsum_w : ∑ i, (if i = i₀ then ((q i₀ + q i₁ : ℕ) : ℚ) / (∑ j, q j : ℕ)
      else if i = i₁ then 0 else (q i : ℚ) / (∑ j, q j : ℕ)) = 1 := by
    rw [Fin.sum_univ_succAbove (fun i =>
      if i = i₀ then ((q i₀ + q i₁ : ℕ) : ℚ) / (∑ j, q j : ℕ)
      else if i = i₁ then 0 else (q i : ℚ) / (∑ j, q j : ℕ)) i₁]
    have hi₁_0 : (if i₁ = i₀ then ((q i₀ + q i₁ : ℕ) : ℚ) / (∑ j, q j : ℕ)
        else if i₁ = i₁ then 0 else (q i₁ : ℚ) / (∑ j, q j : ℕ)) = 0 := by
      simp [hne_idx.symm]
    rw [hi₁_0, zero_add]
    have hq1_eq : ∑ x : Fin k, (if i₁.succAbove x = i₀ then ((q i₀ + q i₁ : ℕ) : ℚ) / (∑ j, q j : ℕ)
        else if i₁.succAbove x = i₁ then 0 else (q (i₁.succAbove x) : ℚ) / (∑ j, q j : ℕ)) =
        ∑ x : Fin k,
          (((if i₁.succAbove x = i₀ then q i₀ + q i₁ else q (i₁.succAbove x) : ℕ) : ℚ) /
            (∑ j, q j : ℕ)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hne1 : i₁.succAbove x ≠ i₁ := Fin.succAbove_ne i₁ x
      by_cases hx : i₁.succAbove x = i₀
      · simp [hx]
      · simp [hx, hne1]
    rw [hq1_eq]
    have hp0 : ((∑ j, q j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
    apply mul_right_cancel₀ hp0
    rw [Finset.sum_mul, one_mul]
    calc
      ∑ x : Fin k,
          (((if i₁.succAbove x = i₀ then q i₀ + q i₁ else q (i₁.succAbove x) : ℕ) : ℚ) /
            (∑ j, q j : ℕ)) * (∑ j, q j : ℕ)
          = ∑ x : Fin k,
              ((if i₁.succAbove x = i₀ then q i₀ + q i₁ else q (i₁.succAbove x) : ℕ) : ℚ) :=
        Finset.sum_congr rfl fun x _ => div_mul_cancel₀ _ hp0
      _ = ((∑ x : Fin k,
            if i₁.succAbove x = i₀ then q i₀ + q i₁ else q (i₁.succAbove x) : ℕ) : ℚ) := by
        push_cast; rfl
      _ = ((∑ j, q j : ℕ) : ℚ) := by rw [hsum_q]
  exact ⟨hsum_q, hsum_vec, hsum_w⟩

private lemma exists_oddMedSet_aux [DecidableEq σ] :
    ∀ (m : ℕ), 2 ≤ m →
      ∀ (α : Fin m → (σ →₀ ℚ)) (q : Fin m → ℕ),
        AffineIndependent ℚ α →
        (∀ i, 0 < q i) →
        Odd (∑ i, q i) →
        (∀ i, HasOddDenom (α i) ∧ HasEvenNum (α i)) →
        (∀ i c, 0 ≤ α i c) →
        ∃ L : List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ)),
          IsRatMedTripleList (Finset.univ.image α) L ∧
          (∃ t ∈ L, t.1 = ∑ i, ((q i : ℚ) / (∑ j, q j : ℕ)) • α i) ∧
          (∀ t ∈ L, HasOddDenom t.1 ∧ HasOddDenom t.2.1 ∧ HasOddDenom t.2.2 ∧
            HasEvenNum t.1 ∧ HasEvenNum t.2.1 ∧ HasEvenNum t.2.2) ∧
          (∀ t ∈ L, ∀ c, 0 ≤ t.1 c ∧ 0 ≤ t.2.1 c ∧ 0 ≤ t.2.2 c) := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl | hm3
    · intro α q haff hq hp_odd hpar hnn
      have hne : α 0 ≠ α 1 := fun h => by
        have : (0 : Fin 2) = 1 := haff.injective h
        exact absurd this (by decide)
      obtain ⟨hoddβ, hevenβ⟩ := convexComb_odd_par hp_odd hpar
      obtain ⟨hL, hmem, hpart, hnnL⟩ := oddMedSet_two α q hne (hq 0) (hq 1)
        (hpar 0).1 (hpar 1).1 (hpar 0).2 (hpar 1).2 hoddβ (hnn 0) (hnn 1)
      refine ⟨_, hL, hmem, fun t ht => ?_, hnnL⟩
      obtain ⟨o1, o2, o3, e2, e3, e1⟩ := hpart t ht
      refine ⟨o1, o2, o3, ?_, e2, e3⟩
      by_cases heq : t.1 = ∑ i : Fin 2, ((q i : ℚ) / (∑ j : Fin 2, q j : ℕ)) • α i
      · exact heq ▸ hevenβ
      · exact e1 heq
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hk : 2 ≤ k := by omega
      intro α q haff hq hp_odd hpar hnn
      set p := ∑ i : Fin (k + 1), q i
      set β := ∑ i : Fin (k + 1), ((q i : ℚ) / p) • α i
      obtain ⟨hoddβ, hevenβ⟩ := convexComb_odd_par hp_odd hpar
      by_cases heven_q : ∃ j : Fin (k + 1), Even (q j)
      · obtain ⟨j, hj_even⟩ := heven_q
        let α' : Fin k → (σ →₀ ℚ) := fun x => α (j.succAbove x)
        let q' : Fin k → ℕ := fun x => q (j.succAbove x)
        set p' := ∑ x : Fin k, q' x
        set γ₁ := ∑ x : Fin k, ((q' x : ℚ) / p') • α' x
        let g := Nat.gcd p p'
        obtain ⟨hp_split, hp'_pos, hg_pos, hq'_pos, hqp', hβ_eq⟩ :=
          oddMedSet_drop_one_split hk α q hq j
        have hp'_odd : Odd p' := by
          have hp_eq' : p = q j + p' := hp_split
          obtain ⟨m₀, hm₀⟩ := even_iff_two_dvd.mp hj_even
          obtain ⟨m₁, hm₁⟩ := hp_odd
          refine ⟨m₁ - m₀, ?_⟩
          omega
        have haff' : AffineIndependent ℚ α' :=
          haff.comp_embedding ⟨j.succAbove, Fin.succAbove_right_injective⟩
        obtain ⟨L₁, hL₁, ⟨t₁, ht₁, ht₁eq⟩, hpar₁, hnn₁⟩ := ih k (by omega) hk α' q' haff'
          (fun x => hq _) hp'_odd (fun x => hpar _) (fun x => hnn _)
        have hL₁' : IsRatMedTripleList (Finset.univ.image α) L₁ :=
          hL₁.mono (by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨x', _, rfl⟩
            exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hne_pair : α j ≠ γ₁ := oddMedSet_drop_one_ne hk α haff q hq j
        have hcop_g : Nat.Coprime (p / g) (p' / g) := Nat.coprime_div_gcd_div_gcd hg_pos
        obtain ⟨hoddγ₁, hevenγ₁⟩ := convexComb_odd_par hp'_odd (fun x => hpar (j.succAbove x))
        have hβ_eq' : affPt (α j) γ₁ (p / g) ↑(p' / g) = β := hβ_eq
        have hodd_aff : HasOddDenom (affPt (α j) γ₁ (p / g) (Int.ofNat (p' / g))) := by
          rw [hβ_eq]
          exact hoddβ
        have hstep := oddMedSet_step_pair hne_pair hq'_pos hqp' hcop_g
          (hpar j).1 hoddγ₁ hodd_aff (hpar j).2 hevenγ₁ (hnn j)
          (convexComb_nonneg (fun x => hnn (j.succAbove x)) hp'_pos) hL₁'
          (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
          (Or.inr ⟨t₁, ht₁, ht₁eq⟩) hpar₁ hnn₁
        rcases hstep with ⟨hL_all, ⟨t₀, ht₀, ht₀eq⟩, hpar_all, hnn_all⟩
        refine ⟨_, hL_all, ⟨t₀, ht₀, ht₀eq.trans hβ_eq⟩, fun t ht => ?_, hnn_all⟩
        obtain ⟨o1, o2, o3, e2, e3, e1⟩ := hpar_all t ht
        refine ⟨o1, o2, o3, ?_, e2, e3⟩
        by_cases heq : t.1 = β
        · exact heq ▸ hevenβ
        · exact e1 (by rwa [hβ_eq'])
      · have hq_odd : ∀ j : Fin (k + 1), Odd (q j) := by
          intro j
          rw [← Nat.not_even_iff_odd]
          exact fun hj => heven_q ⟨j, hj⟩
        let i₀ : Fin (k + 1) := ⟨0, by omega⟩
        let i₁ : Fin (k + 1) := ⟨1, by omega⟩
        have hne_idx : i₀ ≠ i₁ := by
          intro h
          have : (0 : ℕ) = 1 := congrArg Fin.val h
          exact absurd this (by decide)
        let α₁ : Fin k → (σ →₀ ℚ) := fun x => α (i₁.succAbove x)
        let α₂ : Fin k → (σ →₀ ℚ) := fun x => α (i₀.succAbove x)
        let q₁ : Fin k → ℕ := fun x =>
          if i₁.succAbove x = i₀ then q i₀ + q i₁ else q (i₁.succAbove x)
        let q₂ : Fin k → ℕ := fun x =>
          if i₀.succAbove x = i₁ then q i₁ + q i₀ else q (i₀.succAbove x)
        obtain ⟨hsum1, hvec1, hw1⟩ := oddMedSet_merge_weights hk α q hq i₀ i₁ hne_idx
        obtain ⟨hsum2, hvec2, hw2⟩ := oddMedSet_merge_weights hk α q hq i₁ i₀ hne_idx.symm
        have hq₁_pos : ∀ x, 0 < q₁ x := fun x => by
          dsimp only [q₁]; split_ifs <;> [exact Nat.add_pos_left (hq i₀) _; exact hq _]
        have hq₂_pos : ∀ x, 0 < q₂ x := fun x => by
          dsimp only [q₂]; split_ifs <;> [exact Nat.add_pos_left (hq i₁) _; exact hq _]
        have haff₁ : AffineIndependent ℚ α₁ :=
          haff.comp_embedding ⟨i₁.succAbove, Fin.succAbove_right_injective⟩
        have haff₂ : AffineIndependent ℚ α₂ :=
          haff.comp_embedding ⟨i₀.succAbove, Fin.succAbove_right_injective⟩
        have hp1_odd : Odd (∑ x, q₁ x) := by rw [hsum1]; exact hp_odd
        have hp2_odd : Odd (∑ x, q₂ x) := by rw [hsum2]; exact hp_odd
        obtain ⟨L₁, hL₁, ⟨t₁, ht₁, ht₁eq⟩, hpar₁, hnn₁⟩ := ih k (by omega) hk α₁ q₁ haff₁
          hq₁_pos hp1_odd (fun x => hpar _) (fun x => hnn _)
        obtain ⟨L₂, hL₂, ⟨t₂, ht₂, ht₂eq⟩, hpar₂, hnn₂⟩ := ih k (by omega) hk α₂ q₂ haff₂
          hq₂_pos hp2_odd (fun x => hpar _) (fun x => hnn _)
        have hL₁' : IsRatMedTripleList (Finset.univ.image α) L₁ :=
          hL₁.mono (by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨x', _, rfl⟩
            exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hL₂' : IsRatMedTripleList (Finset.univ.image α) L₂ :=
          hL₂.mono (by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨x', _, rfl⟩
            exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hL₁₂ : IsRatMedTripleList (Finset.univ.image α) (L₁ ++ L₂) :=
          hL₁'.append_resolve hL₂' (fun _ hx => Or.inl hx) (fun _ hx => Or.inl hx)
        set γ₁ := ∑ x : Fin k, ((q₁ x : ℚ) / p) • α₁ x
        set γ₂ := ∑ x : Fin k, ((q₂ x : ℚ) / p) • α₂ x
        have hγ₁_eq : ∑ x : Fin k, ((q₁ x : ℚ) / (∑ y, q₁ y : ℕ)) • α₁ x = γ₁ := by
          rw [hsum1]
        have hγ₂_eq : ∑ x : Fin k, ((q₂ x : ℚ) / (∑ y, q₂ y : ℕ)) • α₂ x = γ₂ := by
          rw [hsum2]
        rw [hγ₁_eq] at ht₁eq
        rw [hγ₂_eq] at ht₂eq
        have hp_pos : 0 < p := Nat.pos_of_ne_zero (by rintro h; simp [h] at hp_odd)
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
        have hne_γ : γ₁ ≠ γ₂ := by
          rw [hvec1, hvec2]
          refine affineCombination_ne_of_weights_ne haff hw1 hw2 (i₀ := i₀) ?_
          simp only [hne_idx, ↓reduceIte, ne_eq]
          have hpos_num : (0 : ℚ) < ((q i₀ + q i₁ : ℕ) : ℚ) := by
            exact_mod_cast Nat.add_pos_left (hq i₀) (q i₁)
          exact div_ne_zero hpos_num.ne' hp0
        let s := q i₀ + q i₁
        let g := Nat.gcd s (q i₁)
        have hs_pos : 0 < s := Nat.add_pos_left (hq i₀) (q i₁)
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right s (hq i₁)
        have hg_s : g ∣ s := Nat.gcd_dvd_left s (q i₁)
        have hg_q1 : g ∣ q i₁ := Nat.gcd_dvd_right s (q i₁)
        have hq1'_pos : 0 < q i₁ / g := Nat.div_pos (Nat.le_of_dvd (hq i₁) hg_q1) hg_pos
        have hqs' : q i₁ / g < s / g := Nat.div_lt_div_of_lt_of_dvd hg_s (by
          have := hq i₀; dsimp only [s]; omega)
        have hcop_g : Nat.Coprime (s / g) (q i₁ / g) := Nat.coprime_div_gcd_div_gcd hg_pos
        have hβ_aff : affPt γ₁ γ₂ (s / g) (Int.ofNat (q i₁ / g)) = β := by
          have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
          have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
          have hdiv0 : ((s / g : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsg : (s : ℚ) = (g : ℚ) * ((s / g : ℕ) : ℚ) := by
            exact_mod_cast (Nat.mul_div_cancel' hg_s).symm
          have hqg : (q i₁ : ℚ) = (g : ℚ) * ((q i₁ / g : ℕ) : ℚ) := by
            exact_mod_cast (Nat.mul_div_cancel' hg_q1).symm
          have hratio : ((Int.ofNat (q i₁ / g) : ℤ) : ℚ) / ((s / g : ℕ) : ℚ) = (q i₁ : ℚ) / s := by
            change ((q i₁ / g : ℕ) : ℚ) / ((s / g : ℕ) : ℚ) = (q i₁ : ℚ) / s
            rw [hsg, hqg]; field_simp [hg0, hdiv0]
          have h1sub : 1 - (q i₁ : ℚ) / s = (q i₀ : ℚ) / s := by
            have hsum : (s : ℚ) = q i₀ + q i₁ := by exact_mod_cast (rfl : s = q i₀ + q i₁)
            field_simp [hs0]; linarith
          change (1 - ((Int.ofNat (q i₁ / g) : ℤ) : ℚ) / ((s / g : ℕ) : ℚ)) • γ₁ +
              (((Int.ofNat (q i₁ / g) : ℤ) : ℚ) / ((s / g : ℕ) : ℚ)) • γ₂ = β
          rw [hratio, h1sub]
          have hγ₁' : γ₁ = ∑ i, (if i = i₀ then ((q i₀ + q i₁ : ℕ) : ℚ) / p
              else if i = i₁ then 0 else (q i : ℚ) / p) • α i := hvec1
          have hγ₂' : γ₂ = ∑ i, (if i = i₁ then ((q i₁ + q i₀ : ℕ) : ℚ) / p
              else if i = i₀ then 0 else (q i : ℚ) / p) • α i := hvec2
          rw [hγ₁', hγ₂', Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, smul_smul, ← add_smul]
          congr 1
          have hsum_s : (s : ℚ) = q i₀ + q i₁ := by exact_mod_cast (rfl : s = q i₀ + q i₁)
          by_cases h0 : i = i₀
          · subst h0
            simp only [↓reduceIte, hne_idx, mul_zero, add_zero]
            field_simp [hs0, hp0]
            rw [hsum_s]
          · by_cases h1 : i = i₁
            · subst h1
              simp only [h0, ↓reduceIte, mul_zero, zero_add]
              field_simp [hs0, hp0]
              push_cast
              rw [hsum_s]
              ring
            · simp only [h0, h1, ↓reduceIte]
              field_simp [hs0, hp0]
              rw [hsum_s]
              ring
        have hpar_γ₁ : HasOddDenom γ₁ ∧ HasEvenNum γ₁ := by
          rw [← hγ₁_eq]; exact convexComb_odd_par hp1_odd (fun x => hpar _)
        have hpar_γ₂ : HasOddDenom γ₂ ∧ HasEvenNum γ₂ := by
          rw [← hγ₂_eq]; exact convexComb_odd_par hp2_odd (fun x => hpar _)
        have hp1_pos : 0 < ∑ x, q₁ x := by rw [hsum1]; exact hp_pos
        have hp2_pos : 0 < ∑ x, q₂ x := by rw [hsum2]; exact hp_pos
        have hnn_γ₁ : ∀ c, 0 ≤ γ₁ c := fun c => by
          rw [← hγ₁_eq]; exact convexComb_nonneg (fun x => hnn _) hp1_pos c
        have hnn_γ₂ : ∀ c, 0 ≤ γ₂ c := fun c => by
          rw [← hγ₂_eq]; exact convexComb_nonneg (fun x => hnn _) hp2_pos c
        have hβ_aff' : affPt γ₁ γ₂ (s / g) ↑(q i₁ / g) = β := hβ_aff
        have hodd_aff : HasOddDenom (affPt γ₁ γ₂ (s / g) (Int.ofNat (q i₁ / g))) := by
          rw [hβ_aff]
          exact hoddβ
        have hpar₁₂ : ∀ t ∈ L₁ ++ L₂, HasOddDenom t.1 ∧ HasOddDenom t.2.1 ∧ HasOddDenom t.2.2 ∧
            HasEvenNum t.1 ∧ HasEvenNum t.2.1 ∧ HasEvenNum t.2.2 := by
          intro t ht
          rcases List.mem_append.mp ht with ht' | ht'
          · exact hpar₁ t ht'
          · exact hpar₂ t ht'
        have hnn₁₂ : ∀ t ∈ L₁ ++ L₂, ∀ c, 0 ≤ t.1 c ∧ 0 ≤ t.2.1 c ∧ 0 ≤ t.2.2 c := by
          intro t ht c
          rcases List.mem_append.mp ht with ht' | ht'
          · exact hnn₁ t ht' c
          · exact hnn₂ t ht' c
        have hstep := oddMedSet_step_pair hne_γ hq1'_pos hqs' hcop_g
          hpar_γ₁.1 hpar_γ₂.1 hodd_aff hpar_γ₁.2 hpar_γ₂.2 hnn_γ₁ hnn_γ₂ hL₁₂
          (Or.inr ⟨t₁, List.mem_append_left _ ht₁, ht₁eq⟩)
          (Or.inr ⟨t₂, List.mem_append_right _ ht₂, ht₂eq⟩) hpar₁₂ hnn₁₂
        rcases hstep with ⟨hL_all, ⟨t₀, ht₀, ht₀eq⟩, hpar_all, hnn_all⟩
        refine ⟨_, hL_all, ⟨t₀, ht₀, ht₀eq.trans hβ_aff⟩, fun t ht => ?_, hnn_all⟩
        obtain ⟨o1, o2, o3, e2, e3, e1⟩ := hpar_all t ht
        refine ⟨o1, o2, o3, ?_, e2, e3⟩
        by_cases heq : t.1 = β
        · exact heq ▸ hevenβ
        · exact e1 (by rwa [hβ_aff'])

private lemma mul_even_nat_of_nonneg {r : ℕ} {x : ℚ} (hx : 0 ≤ x) {z : ℤ}
    (h : (r : ℚ) * x = 2 * z) : ∃ k : ℕ, (r : ℚ) * x = 2 * k := by
  have hz : 0 ≤ z := by
    have : (0 : ℚ) ≤ 2 * (z : ℚ) := by rw [← h]; positivity
    exact_mod_cast (by linarith : (0 : ℚ) ≤ z)
  refine ⟨z.toNat, ?_⟩
  have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
  rw [h]; exact_mod_cast congrArg (2 * ·) hcast.symm

/-- Parity-preserving rational mediated set theorem for any simplex `α : Fin m → (σ →₀ ℚ)`
(`2 ≤ m`, affinely independent) and positive integer weights `q : Fin m → ℕ` such that either
`p = ∑ i, q i` is odd or at least one `q j` is odd. Produces a `T`-rational mediated set `M`,
witness triple list `L`, and positive odd common denominator `r` clearing every coordinate of
`M \ {β}` (and every left/right triple entry in `L`) to an even nonnegative integer. -/
theorem exists_oddMedSet_of_posWeights [DecidableEq σ] {m : ℕ} (hm : 2 ≤ m)
    (α : Fin m → (σ →₀ ℚ)) (q : Fin m → ℕ)
    (haff : AffineIndependent ℚ α) (hq : ∀ i, 0 < q i)
    (hodd_or : Odd (∑ i, q i) ∨ ∃ j, Odd (q j))
    (hpar : ∀ i, HasOddDenom (α i) ∧ HasEvenNum (α i))
    (hoddβ : HasOddDenom (∑ i, ((q i : ℚ) / (∑ j, q j : ℕ)) • α i))
    (hnn : ∀ i c, 0 ≤ α i c) :
    let T := Finset.univ.image α
    let p := ∑ i, q i
    let β := ∑ i, ((q i : ℚ) / p) • α i
    ∃ (M : Finset (σ →₀ ℚ)) (L : List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ))),
      IsRatMedTripleList T L ∧ M = T ∪ (L.map Prod.fst).toFinset ∧
      IsRatMediatedSet T M ∧ β ∈ M ∧ (∃ t ∈ L, t.1 = β) ∧
      (∀ u ∈ M, ∀ c, 0 ≤ u c) ∧
      ∃ r : ℕ, 0 < r ∧ Odd r ∧
        (∀ u ∈ M, u ≠ β → ∀ c, ∃ k : ℕ, (r : ℚ) * u c = 2 * k) ∧
        (∀ t ∈ L, ∀ c, (∃ k₁ : ℕ, (r : ℚ) * t.2.1 c = 2 * k₁) ∧
          (∃ k₂ : ℕ, (r : ℚ) * t.2.2 c = 2 * k₂)) := by
  set T := Finset.univ.image α
  set p := ∑ i, q i
  set β := ∑ i, ((q i : ℚ) / p) • α i
  have hbuild : ∃ L : List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ)),
      IsRatMedTripleList T L ∧ (∃ t ∈ L, t.1 = β) ∧
      (∀ t ∈ L, HasOddDenom t.1 ∧ HasOddDenom t.2.1 ∧ HasOddDenom t.2.2 ∧
        HasEvenNum t.2.1 ∧ HasEvenNum t.2.2 ∧ (t.1 ≠ β → HasEvenNum t.1)) ∧
      (∀ t ∈ L, ∀ c, 0 ≤ t.1 c ∧ 0 ≤ t.2.1 c ∧ 0 ≤ t.2.2 c) := by
    rcases hodd_or with hp_odd | ⟨j, hj_odd⟩
    · obtain ⟨L, hL, hmem, hparL, hnnL⟩ := exists_oddMedSet_aux m hm α q haff hq hp_odd hpar hnn
      refine ⟨L, hL, hmem, fun t ht => ?_, hnnL⟩
      obtain ⟨o1, o2, o3, e1, e2, e3⟩ := hparL t ht
      exact ⟨o1, o2, o3, e2, e3, fun _ => e1⟩
    · rcases Nat.eq_or_lt_of_le hm with rfl | hm3
      · have hne : α 0 ≠ α 1 := fun h => by
          have : (0 : Fin 2) = 1 := haff.injective h
          exact absurd this (by decide)
        exact ⟨_, oddMedSet_two α q hne (hq 0) (hq 1)
          (hpar 0).1 (hpar 1).1 (hpar 0).2 (hpar 1).2 hoddβ (hnn 0) (hnn 1)⟩
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have hk : 2 ≤ k := by omega
        by_cases hp_odd : Odd p
        · obtain ⟨L, hL, hmem, hparL, hnnL⟩ :=
            exists_oddMedSet_aux (k + 1) hm α q haff hq hp_odd hpar hnn
          refine ⟨L, hL, hmem, fun t ht => ?_, hnnL⟩
          obtain ⟨o1, o2, o3, e1, e2, e3⟩ := hparL t ht
          exact ⟨o1, o2, o3, e2, e3, fun _ => e1⟩
        · have hp_even : Even p := Nat.not_odd_iff_even.mp hp_odd
          let α' : Fin k → (σ →₀ ℚ) := fun x => α (j.succAbove x)
          let q' : Fin k → ℕ := fun x => q (j.succAbove x)
          set p' := ∑ x : Fin k, q' x
          set γ₁ := ∑ x : Fin k, ((q' x : ℚ) / p') • α' x
          let g := Nat.gcd p p'
          obtain ⟨hp_split, hp'_pos, hg_pos, hq'_pos, hqp', hβ_eq⟩ :=
            oddMedSet_drop_one_split hk α q hq j
          have hp'_odd : Odd p' := by
            have hp_eq' : p = q j + p' := hp_split
            obtain ⟨m₀, hm₀⟩ := even_iff_two_dvd.mp hp_even
            obtain ⟨m₁, hm₁⟩ := hj_odd
            refine ⟨m₀ - m₁ - 1, ?_⟩
            omega
          have haff' : AffineIndependent ℚ α' :=
            haff.comp_embedding ⟨j.succAbove, Fin.succAbove_right_injective⟩
          obtain ⟨L₁, hL₁, ⟨t₁, ht₁, ht₁eq⟩, hpar₁, hnn₁⟩ :=
            exists_oddMedSet_aux k hk α' q' haff' (fun x => hq _) hp'_odd
              (fun x => hpar _) (fun x => hnn _)
          have hL₁' : IsRatMedTripleList T L₁ :=
            hL₁.mono (by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨x', _, rfl⟩
              exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hne_pair : α j ≠ γ₁ := oddMedSet_drop_one_ne hk α haff q hq j
          have hcop_g : Nat.Coprime (p / g) (p' / g) := Nat.coprime_div_gcd_div_gcd hg_pos
          obtain ⟨hoddγ₁, hevenγ₁⟩ := convexComb_odd_par hp'_odd (fun x => hpar (j.succAbove x))
          have hβ_eq' : affPt (α j) γ₁ (p / g) ↑(p' / g) = β := hβ_eq
          have hodd_aff : HasOddDenom (affPt (α j) γ₁ (p / g) (Int.ofNat (p' / g))) := by
            rw [hβ_eq]
            exact hoddβ
          have hstep := oddMedSet_step_pair hne_pair hq'_pos hqp' hcop_g
            (hpar j).1 hoddγ₁ hodd_aff (hpar j).2 hevenγ₁ (hnn j)
            (convexComb_nonneg (fun x => hnn (j.succAbove x)) hp'_pos) hL₁'
            (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
            (Or.inr ⟨t₁, ht₁, ht₁eq⟩) hpar₁ hnn₁
          rcases hstep with ⟨hL_all, ⟨t₀, ht₀, ht₀eq⟩, hpar_all, hnn_all⟩
          refine ⟨_, hL_all, ⟨t₀, ht₀, ht₀eq.trans hβ_eq⟩, fun t ht => ?_, hnn_all⟩
          obtain ⟨o1, o2, o3, e2, e3, e1⟩ := hpar_all t ht
          exact ⟨o1, o2, o3, e2, e3, fun hne' => e1 (by rwa [hβ_eq'])⟩
  obtain ⟨L, hL, ⟨t₀, ht₀, ht₀eq⟩, hparL, hnnL⟩ := hbuild
  let M : Finset (σ →₀ ℚ) := T ∪ (L.map Prod.fst).toFinset
  have hM : IsRatMediatedSet T M := isRatMediatedSet_union_toFinset_of_isRatMedTripleList hL
  have hβM : β ∈ M := Finset.mem_union_right _ (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨t₀, ht₀, ht₀eq⟩))
  have hM_nn : ∀ u ∈ M, ∀ c, 0 ≤ u c := by
    intro u hu c
    rcases Finset.mem_union.mp hu with huT | huL
    · rcases Finset.mem_image.mp huT with ⟨i, _, rfl⟩; exact hnn i c
    · rcases List.mem_map.mp (List.mem_toFinset.mp huL) with ⟨t, ht, rfl⟩; exact (hnnL t ht c).1
  have hM_odd : ∀ u ∈ M, HasOddDenom u := by
    intro u hu
    rcases Finset.mem_union.mp hu with huT | huL
    · rcases Finset.mem_image.mp huT with ⟨i, _, rfl⟩; exact (hpar i).1
    · rcases List.mem_map.mp (List.mem_toFinset.mp huL) with ⟨t, ht, rfl⟩; exact (hparL t ht).1
  have hM_even : ∀ u ∈ M, u ≠ β → HasEvenNum u := by
    intro u hu hneβ
    rcases Finset.mem_union.mp hu with huT | huL
    · rcases Finset.mem_image.mp huT with ⟨i, _, rfl⟩; exact (hpar i).2
    · rcases List.mem_map.mp (List.mem_toFinset.mp huL) with ⟨t, ht, rfl⟩
      exact (hparL t ht).2.2.2.2.2 hneβ
  obtain ⟨r, hr_pos, hr_odd, hdvd⟩ := exists_odd_common_denom M hM_odd
  refine ⟨M, L, hL, rfl, hM, hβM, ⟨t₀, ht₀, ht₀eq⟩, hM_nn, r, hr_pos, hr_odd, ?_, ?_⟩
  · intro u hu hneβ c
    obtain ⟨z, hz⟩ := rat_mul_eq_two_mul_of_den_dvd_even (hdvd u hu c) (hM_even u hu hneβ c)
    exact mul_even_nat_of_nonneg (hM_nn u hu c) hz
  · intro t ht c
    have hmem_res : ∀ x : σ →₀ ℚ, (x ∈ T ∨ ∃ t' ∈ L, t'.1 = x) → x ∈ M := by
      rintro x (hxT | ⟨t', ht', rfl⟩)
      · exact Finset.mem_union_left _ hxT
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem ht'))
    have hvM : t.2.1 ∈ M := hmem_res _ (hL.left_resolved ht)
    have hwM : t.2.2 ∈ M := hmem_res _ (hL.right_resolved ht)
    obtain ⟨z₁, hz₁⟩ := rat_mul_eq_two_mul_of_den_dvd_even (hdvd _ hvM c) ((hparL t ht).2.2.2.1 c)
    obtain ⟨z₂, hz₂⟩ := rat_mul_eq_two_mul_of_den_dvd_even (hdvd _ hwM c) ((hparL t ht).2.2.2.2.1 c)
    exact ⟨mul_even_nat_of_nonneg (hnnL t ht c).2.1 hz₁,
      mul_even_nat_of_nonneg (hnnL t ht c).2.2 hz₂⟩

/-- Convenience specialization of `exists_oddMedSet_of_posWeights` to even integer simplex
vertices `α i = natVecToRat (2 • γ i)` and integer target `β₀ : σ →₀ ℕ` with
`Nat.Coprime (∑ i, q i) (Finset.univ.gcd q)`. -/
theorem exists_oddMedSet_evenExp_of_coprime [DecidableEq σ] {m : ℕ} (hm : 2 ≤ m)
    (γ : Fin m → (σ →₀ ℕ)) (β₀ : σ →₀ ℕ) (q : Fin m → ℕ)
    (haff : AffineIndependent ℚ (fun i => natVecToRat (2 • γ i)))
    (hq : ∀ i, 0 < q i) (hcop : Nat.Coprime (∑ i, q i) (Finset.univ.gcd q))
    (hβ : natVecToRat β₀ = ∑ i, ((q i : ℚ) / (∑ j, q j : ℕ)) • natVecToRat (2 • γ i)) :
    let α : Fin m → (σ →₀ ℚ) := fun i => natVecToRat (2 • γ i)
    let T := Finset.univ.image α
    let β := natVecToRat β₀
    ∃ (M : Finset (σ →₀ ℚ)) (L : List ((σ →₀ ℚ) × (σ →₀ ℚ) × (σ →₀ ℚ))),
      IsRatMedTripleList T L ∧ M = T ∪ (L.map Prod.fst).toFinset ∧
      IsRatMediatedSet T M ∧ β ∈ M ∧ (∃ t ∈ L, t.1 = β) ∧
      (∀ u ∈ M, ∀ c, 0 ≤ u c) ∧
      ∃ r : ℕ, 0 < r ∧ Odd r ∧
        (∀ u ∈ M, u ≠ β → ∀ c, ∃ k : ℕ, (r : ℚ) * u c = 2 * k) ∧
        (∀ t ∈ L, ∀ c, (∃ k₁ : ℕ, (r : ℚ) * t.2.1 c = 2 * k₁) ∧
          (∃ k₂ : ℕ, (r : ℚ) * t.2.2 c = 2 * k₂)) := by
  have hodd_or : Odd (∑ i, q i) ∨ ∃ j, Odd (q j) := by
    by_cases hp : Odd (∑ i, q i)
    · exact Or.inl hp
    · right
      by_contra hnone
      have h2p : 2 ∣ ∑ i, q i := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hp)
      have h2g : 2 ∣ Finset.univ.gcd q := Finset.dvd_gcd fun i _ =>
        even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (fun hi => hnone ⟨i, hi⟩))
      have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd h2p h2g
      omega
  have hres := exists_oddMedSet_of_posWeights hm (fun i => natVecToRat (2 • γ i)) q
    haff hq hodd_or
    (fun i => ⟨natVecToRat_hasOddDenom _, natVecToRat_two_smul_hasEvenNum _⟩)
    (by rw [← hβ]; exact natVecToRat_hasOddDenom _)
    (fun i c => natVecToRat_nonneg _ _)
  dsimp only at hres ⊢
  rw [← hβ] at hres
  exact hres

end Simplex

/-! ### 5. Benchmark instantiations (Motzkin simplex and even-total-weight boundary) -/

section Benchmarks

private lemma affineIndependent_fin3_fin2 (α : Fin 3 → (Fin 2 →₀ ℚ))
    (hdet : (α 1 0 - α 0 0) * (α 2 1 - α 0 1) - (α 2 0 - α 0 0) * (α 1 1 - α 0 1) ≠ 0) :
    AffineIndependent ℚ α := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro w₁ w₂ hw₁ hw₂ hcomb
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁,
    Finset.affineCombination_eq_linear_combination _ _ _ hw₂] at hcomb
  let d : Fin 3 → ℚ := fun i => w₁ i - w₂ i
  have hd_sum : d 0 + d 1 + d 2 = 0 := by
    calc
      d 0 + d 1 + d 2 = (∑ i : Fin 3, w₁ i) - (∑ i : Fin 3, w₂ i) := by
        simp [d, Fin.sum_univ_three]; ring
      _ = 0 := by rw [hw₁, hw₂, sub_self]
  have hd0 : d 0 = -(d 1 + d 2) := by linarith
  have hc : ∀ c : Fin 2, d 0 * α 0 c + d 1 * α 1 c + d 2 * α 2 c = 0 := fun c => by
    have hsub := DFunLike.congr_fun hcomb c
    rw [finsupp_sum_apply, finsupp_sum_apply, Fin.sum_univ_three, Fin.sum_univ_three] at hsub
    simp only [Finsupp.smul_apply, smul_eq_mul] at hsub
    dsimp only [d]
    linarith
  have heq0 : d 1 * (α 1 0 - α 0 0) + d 2 * (α 2 0 - α 0 0) = 0 := by
    have := hc 0; rw [hd0] at this; linarith
  have heq1 : d 1 * (α 1 1 - α 0 1) + d 2 * (α 2 1 - α 0 1) = 0 := by
    have := hc 1; rw [hd0] at this; linarith
  have hd1_mul : d 1 * ((α 1 0 - α 0 0) * (α 2 1 - α 0 1) -
      (α 2 0 - α 0 0) * (α 1 1 - α 0 1)) = 0 := by
    linear_combination (α 2 1 - α 0 1) * heq0 - (α 2 0 - α 0 0) * heq1
  have hd2_mul : d 2 * ((α 1 0 - α 0 0) * (α 2 1 - α 0 1) -
      (α 2 0 - α 0 0) * (α 1 1 - α 0 1)) = 0 := by
    linear_combination (α 1 0 - α 0 0) * heq1 - (α 1 1 - α 0 1) * heq0
  have hd1 : d 1 = 0 := (mul_eq_zero.mp hd1_mul).resolve_right hdet
  have hd2 : d 2 = 0 := (mul_eq_zero.mp hd2_mul).resolve_right hdet
  have hd0' : d 0 = 0 := by linarith
  ext i
  fin_cases i
  · exact sub_eq_zero.mp hd0'
  · exact sub_eq_zero.mp hd1
  · exact sub_eq_zero.mp hd2

/-- Motzkin polynomial trellis benchmark: `γ = [(0,0), (2,1), (1,2)]` (`2 • γ = [(0,0), (4,2),
(2,4)]`), weights `q = (1, 1, 1)` (`p = 3`), center `β₀ = (2, 2)`. Instantiates both
`exists_medSet_of_posWeights` (with denominator bound `≤ 9`) and
`exists_oddMedSet_evenExp_of_coprime`. -/
theorem motzkin_medSet_and_oddMedSet :
    let γ : Fin 3 → (Fin 2 →₀ ℕ) := ![0, Finsupp.single 0 2 + Finsupp.single 1 1,
      Finsupp.single 0 1 + Finsupp.single 1 2]
    let α : Fin 3 → (Fin 2 →₀ ℚ) := fun i => natVecToRat (2 • γ i)
    let β₀ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2
    let q : Fin 3 → ℕ := ![1, 1, 1]
    IsRatMediatedSet (Finset.univ.image α) (medSet α q) ∧
      natVecToRat β₀ ∈ medSet α q ∧
      (∀ u ∈ medSet α q, ∀ c, (u c).den ≤ 9) ∧
      ∃ (M : Finset (Fin 2 →₀ ℚ)) (L : List ((Fin 2 →₀ ℚ) × (Fin 2 →₀ ℚ) × (Fin 2 →₀ ℚ))),
        IsRatMedTripleList (Finset.univ.image α) L ∧
        IsRatMediatedSet (Finset.univ.image α) M ∧ natVecToRat β₀ ∈ M ∧
        ∃ r : ℕ, 0 < r ∧ Odd r ∧
          (∀ u ∈ M, u ≠ natVecToRat β₀ → ∀ c, ∃ k : ℕ, (r : ℚ) * u c = 2 * k) ∧
          (∀ t ∈ L, ∀ c, (∃ k₁ : ℕ, (r : ℚ) * t.2.1 c = 2 * k₁) ∧
            (∃ k₂ : ℕ, (r : ℚ) * t.2.2 c = 2 * k₂)) := by
  let γ : Fin 3 → (Fin 2 →₀ ℕ) := ![0, Finsupp.single 0 2 + Finsupp.single 1 1,
    Finsupp.single 0 1 + Finsupp.single 1 2]
  let α : Fin 3 → (Fin 2 →₀ ℚ) := fun i => natVecToRat (2 • γ i)
  let β₀ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2
  let q : Fin 3 → ℕ := ![1, 1, 1]
  have haff : AffineIndependent ℚ α := by
    apply affineIndependent_fin3_fin2
    simp [α, γ]
    norm_num
  have hq : ∀ i, 0 < q i := fun i => by fin_cases i <;> decide
  have hp_eq : ∑ i, q i = 3 := by decide
  have hcop : Nat.Coprime (∑ i, q i) (Finset.univ.gcd q) := by
    rw [hp_eq]
    have hg : Finset.univ.gcd q ∣ q 0 := Finset.gcd_dvd (Finset.mem_univ 0)
    have hq0 : q 0 = 1 := rfl
    rw [hq0, Nat.dvd_one] at hg
    rw [hg]
    exact Nat.coprime_one_right 3
  have hβ : natVecToRat β₀ = ∑ i, ((q i : ℚ) / (∑ j, q j : ℕ)) • α i := by
    ext c
    rw [hp_eq, finsupp_sum_apply, Fin.sum_univ_three]
    fin_cases c <;> simp [α, γ, β₀, q] <;> norm_num
  obtain ⟨hmed, hβmed, _, hden, _⟩ :=
    exists_medSet_of_posWeights (m := 3) (by decide) α q haff hq
  rw [← hβ] at hβmed
  rw [hp_eq] at hden
  obtain ⟨M, L, hL, _, hM, hβM, _, _, r, hrpos, hrodd, hMeven, hLeven⟩ :=
    exists_oddMedSet_evenExp_of_coprime (m := 3) (by decide) γ β₀ q haff hq hcop hβ
  refine ⟨hmed, hβmed, ?_, M, L, hL, hM, hβM, r, hrpos, hrodd, hMeven, hLeven⟩
  intro u hu c
  exact (hden (fun i c => Rat.den_natCast _) u hu c).trans (by norm_num)

/-- Even-total-weight boundary benchmark (`p = 4` even, `q = (1, 1, 2)` with `q 0 = 1` odd):
`2 • γ = [(0,0), (4,0), (0,4)]`, target `β₀ = (1, 2)` (which has odd first coordinate `1`).
Exercises the even-total-weight branch of `exists_oddMedSet_evenExp_of_coprime`. -/
theorem evenTotalWeight_oddMedSet_benchmark :
    let γ : Fin 3 → (Fin 2 →₀ ℕ) := ![0, Finsupp.single 0 2, Finsupp.single 1 2]
    let α : Fin 3 → (Fin 2 →₀ ℚ) := fun i => natVecToRat (2 • γ i)
    let β₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
    ∃ (M : Finset (Fin 2 →₀ ℚ)),
      IsRatMediatedSet (Finset.univ.image α) M ∧ natVecToRat β₀ ∈ M ∧
      ∃ r : ℕ, 0 < r ∧ Odd r ∧
        (∀ u ∈ M, u ≠ natVecToRat β₀ → ∀ c, ∃ k : ℕ, (r : ℚ) * u c = 2 * k) ∧
        (¬∃ k : ℕ, (r : ℚ) * natVecToRat β₀ 0 = 2 * k) := by
  let γ : Fin 3 → (Fin 2 →₀ ℕ) := ![0, Finsupp.single 0 2, Finsupp.single 1 2]
  let α : Fin 3 → (Fin 2 →₀ ℚ) := fun i => natVecToRat (2 • γ i)
  let β₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
  let q : Fin 3 → ℕ := ![1, 1, 2]
  have haff : AffineIndependent ℚ α := by
    apply affineIndependent_fin3_fin2
    simp [α, γ]
  have hq : ∀ i, 0 < q i := fun i => by fin_cases i <;> decide
  have hp_eq : ∑ i, q i = 4 := by decide
  have hcop : Nat.Coprime (∑ i, q i) (Finset.univ.gcd q) := by
    rw [hp_eq]
    have hg : Finset.univ.gcd q ∣ q 0 := Finset.gcd_dvd (Finset.mem_univ 0)
    have hq0 : q 0 = 1 := rfl
    rw [hq0, Nat.dvd_one] at hg
    rw [hg]
    exact Nat.coprime_one_right 4
  have hβ : natVecToRat β₀ = ∑ i, ((q i : ℚ) / (∑ j, q j : ℕ)) • α i := by
    ext c
    rw [hp_eq, finsupp_sum_apply, Fin.sum_univ_three]
    fin_cases c <;> simp [α, γ, β₀, q] <;> norm_num
  obtain ⟨M, _, _, _, hM, hβM, _, _, r, hrpos, hrodd, hMeven, _⟩ :=
    exists_oddMedSet_evenExp_of_coprime (m := 3) (by decide) γ β₀ q haff hq hcop hβ
  refine ⟨M, hM, hβM, r, hrpos, hrodd, hMeven, ?_⟩
  rintro ⟨k, hk⟩
  have h1 : (r : ℚ) * (1 : ℚ) = 2 * (k : ℚ) := by
    simpa [β₀] using hk
  have hr_even : 2 ∣ r := ⟨k, by exact_mod_cast (by linarith : (r : ℚ) = 2 * k)⟩
  have := Nat.not_even_iff_odd.mpr hrodd
  exact this (even_iff_two_dvd.mpr hr_even)

end Benchmarks

end Optimization.SONC
