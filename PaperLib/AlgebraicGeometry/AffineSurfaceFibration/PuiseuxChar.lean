module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LaurentParam

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Characteristic Sequence and Positivity of the Last Value

Given a Laurent series `Y₀ ∈ HahnSeries ℤ k` whose `m` Galois conjugates `σ_r(Y₀)` (`r : Fin m`)
are pairwise distinct, this module constructs the characteristic sequence `(d_i, M_i)`:

* `m = d_0 > d_1 > ⋯ > d_h = 1` with `d_{i+1} ∣ d_i`,
* `M_0 < M_1 < ⋯ < M_{h-1}` where `M_i` is the minimal exponent in `Y₀.support` not divisible by
  `d_i`, and `d_{i+1} = gcd(d_i, |M_i|)`.

It proves:
1. `order_sub_sigmaAut_eq_charExp`: `(Y₀ - σ_r(Y₀)).order = M_i` whenever
   `(m / d_i) ∣ r` and `¬ ((m / d_{i+1}) ∣ r)`.
2. `sum_order_sub_sigmaAut_eq_charSeq`:
   `∑_{r ≠ 0} (Y₀ - σ_r(Y₀)).order = ∑_{i < h} (d_i - d_{i+1}) M_i`.
3. `exists_charSeq_pos_v`: when `1 < m < n`, `¬ (m ∣ n)`, `Y₀.order = -n`, and
   `-(m - 1) ≤ ∑_{r ≠ 0} (Y₀ - σ_r(Y₀)).order`, we have `2 ≤ h`, `2 ≤ d_{h-1}`,
   `M_{h-1} > m - 1`, and a strictly positive integer `v > 0` satisfying
   `d_{h-1} * v = (∑_{i < h - 1} (d_i - d_{i+1}) M_i) + d_{h-1} M_{h-1}`.
-/

@[expose] public section

namespace AbhyankarMohSuzuki

/-- Recursive construction of the characteristic sequence `(d_i, M_i)` starting from any positive
divisor `d₀ ∣ m`. -/
private theorem exists_charSeq_aux {k : Type*} [Field k] {m : ℕ} {ω : k} (hm : 0 < m)
    (hω : IsPrimitiveRoot ω m) (Y₀ : HahnSeries ℤ k)
    (hinj : Function.Injective (fun r : Fin m ↦ sigmaAut ω (hω.ne_zero hm.ne') r Y₀)) :
    ∀ d₀ : ℕ, d₀ ∣ m → 0 < d₀ →
      ∃ (h : ℕ) (d : Fin (h + 1) → ℕ) (M : Fin h → ℤ),
        d 0 = d₀ ∧ d ⟨h, Nat.lt_succ_self h⟩ = 1 ∧
        (∀ i : Fin h, d i.succ ∣ d i.castSucc ∧ d i.succ < d i.castSucc) ∧
        (∀ i : Fin h, M i ∈ Y₀.support ∧ ¬ ((d i.castSucc : ℤ) ∣ M i) ∧
          (∀ j ∈ Y₀.support, j < M i → (d i.castSucc : ℤ) ∣ j) ∧
          d i.succ = Nat.gcd (d i.castSucc) (M i).natAbs) := by
  intro d₀
  induction d₀ using Nat.strong_induction_on with
  | ind d₀ ih =>
    intro hd₀_dvd hd₀_pos
    by_cases hd₀1 : d₀ = 1
    · refine ⟨0, fun _ ↦ 1, Fin.elim0, hd₀1.symm, rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · have hd₀_gt : 1 < d₀ := by omega
      let S : Set ℤ := {j | j ∈ Y₀.support ∧ ¬ ((d₀ : ℤ) ∣ j)}
      have hS_ne : S.Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        have hall : ∀ j ∈ Y₀.support, (d₀ : ℤ) ∣ j := by
          intro j hj
          by_contra hndvd
          have : j ∈ S := ⟨hj, hndvd⟩
          rw [hne] at this
          exact this
        set q₀ := m / d₀
        have hq₀_mul : q₀ * d₀ = m := Nat.div_mul_cancel hd₀_dvd
        have hq₀_pos : 0 < q₀ := by
          by_contra h0
          have hq0 : q₀ = 0 := Nat.eq_zero_of_not_pos h0
          rw [hq0, zero_mul] at hq₀_mul
          omega
        have hq₀_lt : q₀ < m := by nlinarith
        have hfix : sigmaAut ω (hω.ne_zero hm.ne') q₀ Y₀ = Y₀ := by
          rw [sigmaAut_eq_self_iff]
          intro j hj
          rcases hall j hj with ⟨c, rfl⟩
          have hqmZ : (q₀ : ℤ) * (d₀ : ℤ) = (m : ℤ) := by exact_mod_cast hq₀_mul
          have heq : (q₀ : ℤ) * ((d₀ : ℤ) * c) = (m : ℤ) * c := by
            rw [← mul_assoc, hqmZ]
          rw [heq, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
        have h0eq : sigmaAut ω (hω.ne_zero hm.ne') (⟨q₀, hq₀_lt⟩ : Fin m) Y₀ =
            sigmaAut ω (hω.ne_zero hm.ne') (⟨0, hm⟩ : Fin m) Y₀ := by
          simpa using hfix
        have := hinj h0eq
        have hval := congrArg Fin.val this
        dsimp only at hval
        omega
      have hS_wf : S.IsWF := Y₀.isWF_support.mono fun _ h ↦ h.1
      let M₀ : ℤ := hS_wf.min hS_ne
      have hM₀_mem : M₀ ∈ S := hS_wf.min_mem hS_ne
      have hM₀_min : ∀ j ∈ Y₀.support, j < M₀ → (d₀ : ℤ) ∣ j := by
        intro j hj hlt
        by_contra hndvd
        have hle : M₀ ≤ j := hS_wf.min_le hS_ne ⟨hj, hndvd⟩
        omega
      let d₁ : ℕ := Nat.gcd d₀ M₀.natAbs
      have hd₁_dvd_d₀ : d₁ ∣ d₀ := Nat.gcd_dvd_left d₀ M₀.natAbs
      have hd₁_dvd_m : d₁ ∣ m := dvd_trans hd₁_dvd_d₀ hd₀_dvd
      have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_left _ hd₀_pos
      have hd₁_lt : d₁ < d₀ := by
        have hle : d₁ ≤ d₀ := Nat.le_of_dvd hd₀_pos hd₁_dvd_d₀
        by_contra hge
        have heq : d₁ = d₀ := by omega
        have hdvd_abs : d₀ ∣ M₀.natAbs := heq ▸ Nat.gcd_dvd_right d₀ M₀.natAbs
        have hdvd_int : (d₀ : ℤ) ∣ M₀ := Int.natCast_dvd.mpr hdvd_abs
        exact hM₀_mem.2 hdvd_int
      obtain ⟨h', d', M', hd'0, hd'last, hd'step, hM'prop⟩ := ih d₁ hd₁_lt hd₁_dvd_m hd₁_pos
      let dNew : Fin (h' + 2) → ℕ := Fin.cons d₀ d'
      let MNew : Fin (h' + 1) → ℤ := Fin.cons M₀ M'
      refine ⟨h' + 1, dNew, MNew, rfl, ?_, ?_, ?_⟩
      · exact hd'last
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · change d' 0 ∣ d₀ ∧ d' 0 < d₀
          rw [hd'0]
          exact ⟨hd₁_dvd_d₀, hd₁_lt⟩
        · show dNew j.succ.succ ∣ dNew j.succ.castSucc ∧
            dNew j.succ.succ < dNew j.succ.castSucc
          have hcast : j.succ.castSucc = j.castSucc.succ := Fin.castSucc_succ j
          rw [hcast]
          exact hd'step j
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · change M₀ ∈ Y₀.support ∧ ¬ ((d₀ : ℤ) ∣ M₀) ∧
            (∀ x ∈ Y₀.support, x < M₀ → (d₀ : ℤ) ∣ x) ∧
            d' 0 = Nat.gcd d₀ M₀.natAbs
          rw [hd'0]
          exact ⟨hM₀_mem.1, hM₀_mem.2, hM₀_min, rfl⟩
        · show MNew j.succ ∈ Y₀.support ∧
            ¬ ((dNew j.succ.castSucc : ℤ) ∣ MNew j.succ) ∧
            (∀ x ∈ Y₀.support, x < MNew j.succ → (dNew j.succ.castSucc : ℤ) ∣ x) ∧
            dNew j.succ.succ = Nat.gcd (dNew j.succ.castSucc) (MNew j.succ).natAbs
          have hcast : j.succ.castSucc = j.castSucc.succ := Fin.castSucc_succ j
          rw [hcast]
          exact hM'prop j

/-- Helper: in a divisibility chain `d_{i+1} ∣ d_i`, every `d_j` (`j ≥ i`) divides `d_i`. -/
lemma dvd_of_le_chain {h : ℕ} {d : Fin (h + 1) → ℕ}
    (hstep : ∀ i : Fin h, d i.succ ∣ d i.castSucc) :
    ∀ {i j : Fin (h + 1)}, i ≤ j → d j ∣ d i := by
  intro i j hij
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  have hmain : ∀ b (hb : b < h + 1), a ≤ b → d ⟨b, hb⟩ ∣ d ⟨a, ha⟩ := by
    intro b
    induction b with
    | zero =>
      intro hb hab
      have : a = 0 := by omega
      subst this
      exact dvd_refl _
    | succ b ih =>
      intro hb hab
      by_cases hlt : a ≤ b
      · have hs : d (⟨b, by omega⟩ : Fin h).succ ∣ d (⟨b, by omega⟩ : Fin h).castSucc :=
          hstep ⟨b, by omega⟩
        exact dvd_trans hs (ih (by omega) hlt)
      · have : a = b + 1 := by omega
        subst this
        exact dvd_refl _
  exact hmain b hb hij

/-- Strict monotonicity of the characteristic exponents `M_0 < M_1 < ⋯ < M_{h-1}`. -/
lemma strictMono_charExp {k : Type*} [Field k] {h : ℕ} {d : Fin (h + 1) → ℕ} {M : Fin h → ℤ}
    {Y₀ : HahnSeries ℤ k}
    (hstep : ∀ i : Fin h, d i.succ ∣ d i.castSucc ∧ d i.succ < d i.castSucc)
    (hM : ∀ i : Fin h, M i ∈ Y₀.support ∧ ¬ ((d i.castSucc : ℤ) ∣ M i) ∧
      (∀ j ∈ Y₀.support, j < M i → (d i.castSucc : ℤ) ∣ j) ∧
      d i.succ = Nat.gcd (d i.castSucc) (M i).natAbs) :
    StrictMono M := by
  cases h with
  | zero => exact fun i _ _ ↦ Fin.elim0 i
  | succ h' =>
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    let i0 : Fin (h' + 1) := i.castSucc
    let i1 : Fin (h' + 1) := i.succ
    have h1 := hM i0
    have h2 := hM i1
    have hcast : i0.succ = i1.castSucc := Fin.ext rfl
    have hdvd_Mi0 : (d i1.castSucc : ℤ) ∣ M i0 := by
      rw [← hcast, h1.2.2.2]
      exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hnot_lt : ¬ (M i1 < M i0) := by
      intro hlt
      have hdvd_di0 : (d i0.castSucc : ℤ) ∣ M i1 := h1.2.2.1 (M i1) h2.1 hlt
      have hdvd_di1 : (d i1.castSucc : ℤ) ∣ M i1 := by
        rw [← hcast]
        exact dvd_trans (Int.ofNat_dvd.mpr (hstep i0).1) hdvd_di0
      exact h2.2.1 hdvd_di1
    have hne : M i1 ≠ M i0 := by
      intro heq
      rw [heq] at h2
      exact h2.2.1 hdvd_Mi0
    change M i0 < M i1
    omega

/-- Exact order of `Y₀ - σ_r(Y₀)` in terms of the characteristic sequence `(d, M)`. -/
lemma order_sub_sigmaAut_eq_charExp {k : Type*} [Field k] {m h : ℕ} {ω : k}
    (hm : 0 < m) (hω : IsPrimitiveRoot ω m) {Y₀ : HahnSeries ℤ k}
    {d : Fin (h + 1) → ℕ} {M : Fin h → ℤ}
    (hd0 : d 0 = m)
    (hstep : ∀ i : Fin h, d i.succ ∣ d i.castSucc ∧ d i.succ < d i.castSucc)
    (hM : ∀ i : Fin h, M i ∈ Y₀.support ∧ ¬ ((d i.castSucc : ℤ) ∣ M i) ∧
      (∀ j ∈ Y₀.support, j < M i → (d i.castSucc : ℤ) ∣ j) ∧
      d i.succ = Nat.gcd (d i.castSucc) (M i).natAbs)
    {r : ℤ} {i : Fin h}
    (hdvd : ((m / d i.castSucc : ℕ) : ℤ) ∣ r)
    (hndvd : ¬ (((m / d i.succ : ℕ) : ℤ) ∣ r)) :
    Y₀ - sigmaAut ω (hω.ne_zero hm.ne') r Y₀ ≠ 0 ∧
      (Y₀ - sigmaAut ω (hω.ne_zero hm.ne') r Y₀).order = M i := by
  have hω0 : ω ≠ 0 := hω.ne_zero hm.ne'
  have hdi_dvd_m : d i.castSucc ∣ m := hd0 ▸ dvd_of_le_chain (fun j ↦ (hstep j).1) (Fin.zero_le _)
  have hdi1_dvd_m : d i.succ ∣ m := hd0 ▸ dvd_of_le_chain (fun j ↦ (hstep j).1) (Fin.zero_le _)
  have hdi_pos : 0 < d i.castSucc := Nat.pos_of_dvd_of_pos hdi_dvd_m hm
  have hdi1_pos : 0 < d i.succ := Nat.pos_of_dvd_of_pos hdi1_dvd_m hm
  set q_i := m / d i.castSucc
  have hqm : q_i * d i.castSucc = m := Nat.div_mul_cancel hdi_dvd_m
  have hq_pos : 0 < q_i := by
    by_contra h0
    have hq0 : q_i = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, zero_mul] at hqm
    omega
  have hlt_zero : ∀ j < M i, (Y₀ - sigmaAut ω hω0 r Y₀).coeff j = 0 := by
    intro j hj
    rw [HahnSeries.coeff_sub, sigmaAut_coeff]
    by_cases hjs : j ∈ Y₀.support
    · have hdj : (d i.castSucc : ℤ) ∣ j := (hM i).2.2.1 j hjs hj
      rcases hdvd with ⟨s, hs⟩
      rcases hdj with ⟨t, ht⟩
      have hqmZ : (q_i : ℤ) * (d i.castSucc : ℤ) = (m : ℤ) := by exact_mod_cast hqm
      have hmul : r * j = (m : ℤ) * (s * t) := by
        rw [hs, ht]
        calc (q_i : ℤ) * s * ((d i.castSucc : ℤ) * t)
            = ((q_i : ℤ) * (d i.castSucc : ℤ)) * (s * t) := by ring
          _ = (m : ℤ) * (s * t) := by rw [hqmZ]
      rw [hmul, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow, one_mul, sub_self]
    · have h0 : Y₀.coeff j = 0 := by simpa [HahnSeries.mem_support] using hjs
      simp [h0]
  have hne_Mi : (Y₀ - sigmaAut ω hω0 r Y₀).coeff (M i) ≠ 0 := by
    rw [HahnSeries.coeff_sub, sigmaAut_coeff]
    have hcoeff_ne : Y₀.coeff (M i) ≠ 0 := (HahnSeries.mem_support Y₀ (M i)).mp (hM i).1
    have hpow_ne : ω ^ (r * M i) ≠ 1 := by
      intro hpow1
      have hmdvd : (m : ℤ) ∣ r * M i := (hω.zpow_eq_one_iff_dvd _).mp hpow1
      rcases hdvd with ⟨s, hs⟩
      have hqmZ : (q_i : ℤ) * (d i.castSucc : ℤ) = (m : ℤ) := by exact_mod_cast hqm
      have hdi_dvd_sM : (d i.castSucc : ℤ) ∣ s * M i := by
        rcases hmdvd with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        have hqZ_ne : (q_i : ℤ) ≠ 0 := by exact_mod_cast hq_pos.ne'
        apply mul_left_cancel₀ hqZ_ne
        calc (q_i : ℤ) * (s * M i) = r * M i := by rw [hs]; ring
          _ = (m : ℤ) * u := hu
          _ = (q_i : ℤ) * ((d i.castSucc : ℤ) * u) := by rw [← hqmZ]; ring
      have hdi_nat : d i.castSucc ∣ s.natAbs * (M i).natAbs := by
        have := Int.natCast_dvd.mp hdi_dvd_sM
        simpa [Int.natAbs_mul] using this
      set g := d i.succ
      have hg_eq : g = Nat.gcd (d i.castSucc) (M i).natAbs := (hM i).2.2.2
      have hcop : Nat.Coprime (d i.castSucc / g) ((M i).natAbs / g) := by
        rw [hg_eq]
        exact Nat.coprime_div_gcd_div_gcd (by rw [← hg_eq]; exact hdi1_pos)
      have ha_mul : g * (d i.castSucc / g) = d i.castSucc :=
        Nat.mul_div_cancel' (hstep i).1
      have hb_mul : g * ((M i).natAbs / g) = (M i).natAbs :=
        Nat.mul_div_cancel' (hg_eq ▸ Nat.gcd_dvd_right _ _)
      have ha_dvd_sb : d i.castSucc / g ∣ s.natAbs * ((M i).natAbs / g) := by
        rcases hdi_nat with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        apply mul_left_cancel₀ hdi1_pos.ne'
        calc g * (s.natAbs * ((M i).natAbs / g))
            = s.natAbs * (g * ((M i).natAbs / g)) := by ring
          _ = s.natAbs * (M i).natAbs := by rw [hb_mul]
          _ = d i.castSucc * u := hu
          _ = (g * (d i.castSucc / g)) * u := by rw [ha_mul]
          _ = g * (d i.castSucc / g * u) := by ring
      have ha_dvd_s : d i.castSucc / g ∣ s.natAbs := hcop.dvd_of_dvd_mul_right ha_dvd_sb
      have hq1_eq : m / g = q_i * (d i.castSucc / g) := by
        apply mul_right_cancel₀ hdi1_pos.ne'
        calc (m / g) * g = m := Nat.div_mul_cancel hdi1_dvd_m
          _ = q_i * d i.castSucc := hqm.symm
          _ = q_i * (g * (d i.castSucc / g)) := by rw [ha_mul]
          _ = q_i * (d i.castSucc / g) * g := by ring
      have hdvd_r : ((m / g : ℕ) : ℤ) ∣ r := by
        rw [hq1_eq, hs, Nat.cast_mul]
        exact mul_dvd_mul_left (q_i : ℤ) (Int.natCast_dvd.mpr ha_dvd_s)
      exact hndvd hdvd_r
    intro h0
    have hfac : (1 - ω ^ (r * M i)) * Y₀.coeff (M i) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hpow_ne (sub_eq_zero.mp h1).symm
    · exact hcoeff_ne h2
  have hne : Y₀ - sigmaAut ω hω0 r Y₀ ≠ 0 := fun h0 ↦ hne_Mi (by simp [h0])
  refine ⟨hne, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hne_Mi) ?_⟩
  by_contra hlt
  push Not at hlt
  have hord_ne : (Y₀ - sigmaAut ω hω0 r Y₀).coeff (Y₀ - sigmaAut ω hω0 r Y₀).order ≠ 0 :=
    HahnSeries.coeff_order_eq_zero.not.mpr hne
  exact hord_ne (hlt_zero _ hlt)

/-- Sum of `(Y₀ - σ_r(Y₀)).order` over `r ∈ Fin m \ {0}` equals `∑_{i < h} (d_i - d_{i+1}) M_i`. -/
lemma sum_order_sub_sigmaAut_eq_charSeq {k : Type*} [Field k] {m h : ℕ} {ω : k}
    (hm : 0 < m) (hω : IsPrimitiveRoot ω m) {Y₀ : HahnSeries ℤ k}
    {d : Fin (h + 1) → ℕ} {M : Fin h → ℤ}
    (hd0 : d 0 = m) (hdlast : d ⟨h, Nat.lt_succ_self h⟩ = 1)
    (hstep : ∀ i : Fin h, d i.succ ∣ d i.castSucc ∧ d i.succ < d i.castSucc)
    (hM : ∀ i : Fin h, M i ∈ Y₀.support ∧ ¬ ((d i.castSucc : ℤ) ∣ M i) ∧
      (∀ j ∈ Y₀.support, j < M i → (d i.castSucc : ℤ) ∣ j) ∧
      d i.succ = Nat.gcd (d i.castSucc) (M i).natAbs) :
    ∑ r ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm⟩,
      (Y₀ - sigmaAut ω (hω.ne_zero hm.ne') r Y₀).order =
    ∑ i : Fin h, ((d i.castSucc - d i.succ : ℕ) : ℤ) * M i := by
  classical
  let B : Fin (h + 1) → Finset (Fin m) :=
    fun j ↦ Finset.univ.filter fun r : Fin m ↦ (m / d j) ∣ r.1
  let A : Fin h → Finset (Fin m) :=
    fun i ↦ B i.castSucc \ B i.succ
  have hB_dvd : ∀ i : Fin h, m / d i.castSucc ∣ m / d i.succ := by
    intro i
    have hdi_m : d i.castSucc ∣ m := hd0 ▸ dvd_of_le_chain (fun j ↦ (hstep j).1) (Fin.zero_le _)
    have hdi1_m : d i.succ ∣ m := hd0 ▸ dvd_of_le_chain (fun j ↦ (hstep j).1) (Fin.zero_le _)
    have hdi1_pos : 0 < d i.succ := Nat.pos_of_dvd_of_pos hdi1_m hm
    rcases (hstep i).1 with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply mul_right_cancel₀ hdi1_pos.ne'
    calc (m / d i.succ) * d i.succ = m := Nat.div_mul_cancel hdi1_m
      _ = (m / d i.castSucc) * d i.castSucc := (Nat.div_mul_cancel hdi_m).symm
      _ = (m / d i.castSucc) * a * d i.succ := by rw [ha]; ring
  have hB_sub : ∀ i : Fin h, B i.succ ⊆ B i.castSucc := by
    intro i r hr
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact dvd_trans (hB_dvd i) hr
  have hB_card : ∀ j : Fin (h + 1), (B j).card = d j := by
    intro j
    have hdj_m : d j ∣ m := hd0 ▸ dvd_of_le_chain (fun i ↦ (hstep i).1) (Fin.zero_le _)
    have hq_mul : (m / d j) * d j = m := Nat.div_mul_cancel hdj_m
    have hq_pos : 0 < m / d j := by
      by_contra h0
      have hq0 : m / d j = 0 := Nat.eq_zero_of_not_pos h0
      rw [hq0, zero_mul] at hq_mul
      omega
    let f : Fin (d j) → Fin m := fun t ↦
      ⟨t.1 * (m / d j), by
        have ht : t.1 < d j := t.2
        calc t.1 * (m / d j) < d j * (m / d j) := Nat.mul_lt_mul_of_pos_right ht hq_pos
          _ = m := by rw [mul_comm, hq_mul]⟩
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ ht
      have hv := congrArg Fin.val ht
      dsimp only [f] at hv
      exact Fin.ext (mul_right_cancel₀ hq_pos.ne' hv)
    have hf_img : Finset.univ.image f = B j := by
      ext r
      simp only [Finset.mem_image, Finset.mem_univ, true_and, B, Finset.mem_filter]
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t.1, mul_comm _ _⟩
      · rintro ⟨t, ht⟩
        have ht_lt : t < d j := by
          have : (m / d j) * t < (m / d j) * d j := by rw [← ht, hq_mul]; exact r.2
          exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
        exact ⟨⟨t, ht_lt⟩, Fin.ext (by dsimp only [f]; rw [mul_comm, ← ht])⟩
    rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hA_card : ∀ i : Fin h, (A i).card = d i.castSucc - d i.succ := by
    intro i
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hB_sub i), hB_card, hB_card]
  have hA_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin h))) A := by
    intro i _ j _ hij
    change Disjoint (A i) (A j)
    rw [Finset.disjoint_left]
    intro r hri hrj
    simp only [A, Finset.mem_sdiff] at hri hrj
    have hsub_chain : ∀ {a b : Fin (h + 1)}, a ≤ b → B b ⊆ B a := by
      intro a b hab r hr
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hdab : d b ∣ d a := dvd_of_le_chain (fun l ↦ (hstep l).1) hab
      have hda_m : d a ∣ m := hd0 ▸ dvd_of_le_chain (fun l ↦ (hstep l).1) (Fin.zero_le _)
      have hdb_m : d b ∣ m := hd0 ▸ dvd_of_le_chain (fun l ↦ (hstep l).1) (Fin.zero_le _)
      have hdb_pos : 0 < d b := Nat.pos_of_dvd_of_pos hdb_m hm
      rcases hdab with ⟨c, hc⟩
      have hq_dvd : m / d a ∣ m / d b := by
        refine ⟨c, ?_⟩
        apply mul_right_cancel₀ hdb_pos.ne'
        calc (m / d b) * d b = m := Nat.div_mul_cancel hdb_m
          _ = (m / d a) * d a := (Nat.div_mul_cancel hda_m).symm
          _ = (m / d a) * c * d b := by rw [hc]; ring
      exact dvd_trans hq_dvd hr
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hri.2 (hsub_chain (Nat.succ_le_of_lt hlt) hrj.1)
    · exact hrj.2 (hsub_chain (Nat.succ_le_of_lt hgt) hri.1)
  have hA_union : Finset.univ.biUnion A = (Finset.univ : Finset (Fin m)).erase ⟨0, hm⟩ := by
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨i, hr⟩
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      intro h0
      subst h0
      exact hr.2 (dvd_zero _)
    · intro hr0
      have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero fun h0 ↦ hr0 (Fin.ext h0)
      have hmem0 : r ∈ B 0 := by
        simp [B, hd0, Nat.div_self hm]
      have hnotlast : r ∉ B ⟨h, Nat.lt_succ_self h⟩ := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hdlast, Nat.div_one]
        exact Nat.not_dvd_of_pos_of_lt hr_pos r.2
      have hex : ∃ i : Fin h, r ∈ B i.castSucc ∧ r ∉ B i.succ := by
        by_contra hall
        push Not at hall
        have hind : ∀ t : ℕ, (ht : t ≤ h) → r ∈ B ⟨t, Nat.lt_succ_of_le ht⟩ := by
          intro t
          induction t with
          | zero => intro _; exact hmem0
          | succ t ih =>
            intro ht
            exact hall ⟨t, by omega⟩ (ih (by omega))
        exact hnotlast (hind h (le_refl h))
      rcases hex with ⟨i, hi1, hi2⟩
      exact ⟨i, Finset.mem_sdiff.mpr ⟨hi1, hi2⟩⟩
  rw [← hA_union, Finset.sum_biUnion hA_disj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∀ r ∈ A i, (Y₀ - sigmaAut ω (hω.ne_zero hm.ne') r Y₀).order = M i := by
    intro r hr
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact (order_sub_sigmaAut_eq_charExp hm hω hd0 hstep hM
      (Int.ofNat_dvd.mpr hr.1) (fun h ↦ hr.2 (Int.ofNat_dvd.mp h))).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hA_card i, nsmul_eq_mul]

/-- Main characteristic-sequence existence and positivity theorem: under `1 < m < n`, `¬ (m ∣ n)`,
`Y₀.order = -n`, and `-(m - 1) ≤ (F_L'(Y₀)).order`, there exists a characteristic sequence
`(h, d, M)` with `2 ≤ h`, `2 ≤ d_{h-1}`, `M_{h-1} > m - 1`, and a positive integer `v > 0`
satisfying `d_{h-1} * v = (∑_{i < h - 1} (d_i - d_{i+1}) * M_i) + d_{h-1} * M_{h-1}`. -/
theorem exists_charSeq_pos_v {k : Type*} [Field k] {m n : ℕ} {ω : k}
    (hm : 1 < m) (hmn : m < n) (hndvd : ¬ (m ∣ n))
    (hω : IsPrimitiveRoot ω m) (Y₀ : HahnSeries ℤ k)
    (hinj : Function.Injective (fun r : Fin m ↦ sigmaAut ω (hω.ne_zero (by omega)) r Y₀))
    (hY₀_ne : Y₀ ≠ 0) (hY₀_ord : Y₀.order = -(n : ℤ))
    (hderiv_ge : -((m - 1 : ℕ) : ℤ) ≤
      ∑ r ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, by omega⟩,
        (Y₀ - sigmaAut ω (hω.ne_zero (by omega)) r Y₀).order) :
    ∃ (h : ℕ) (d : Fin (h + 1) → ℕ) (M : Fin h → ℤ) (v : ℤ),
      2 ≤ h ∧ d 0 = m ∧ d ⟨h, Nat.lt_succ_self h⟩ = 1 ∧
      (∀ i : Fin h, d i.succ ∣ d i.castSucc ∧ d i.succ < d i.castSucc) ∧
      (∀ i : Fin h, M i ∈ Y₀.support ∧ ¬ ((d i.castSucc : ℤ) ∣ M i) ∧
        (∀ j ∈ Y₀.support, j < M i → (d i.castSucc : ℤ) ∣ j) ∧
        d i.succ = Nat.gcd (d i.castSucc) (M i).natAbs) ∧
      StrictMono M ∧ 0 < v ∧
      ∀ hh : 2 ≤ h,
        2 ≤ d ⟨h - 1, by omega⟩ ∧
        ((m - 1 : ℕ) : ℤ) < M ⟨h - 1, by omega⟩ ∧
        (d ⟨h - 1, by omega⟩ : ℤ) * v =
          (∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ i.1 < h - 1),
            ((d i.castSucc - d i.succ : ℕ) : ℤ) * M i) +
          (d ⟨h - 1, by omega⟩ : ℤ) * M ⟨h - 1, by omega⟩ := by
  have hm0 : 0 < m := by omega
  obtain ⟨h, d, M, hd0, hdlast, hstep, hM⟩ :=
    exists_charSeq_aux hm0 hω Y₀ hinj m (dvd_refl m) hm0
  have hmono : StrictMono M := strictMono_charExp hstep hM
  have hsum := sum_order_sub_sigmaAut_eq_charSeq hm0 hω hd0 hdlast hstep hM
  rw [hsum] at hderiv_ge
  have hh_pos : 0 < h := by
    by_contra h0
    have heq : h = 0 := by omega
    subst heq
    have : d 0 = d ⟨0, Nat.lt_succ_self 0⟩ := rfl
    rw [hd0, hdlast] at this
    omega
  have hM0 : M ⟨0, hh_pos⟩ = -(n : ℤ) := by
    have h0 := hM ⟨0, hh_pos⟩
    have hge : Y₀.order ≤ M ⟨0, hh_pos⟩ :=
      HahnSeries.order_le_of_coeff_ne_zero ((HahnSeries.mem_support Y₀ _).mp h0.1)
    have hle : M ⟨0, hh_pos⟩ ≤ Y₀.order := by
      by_contra hlt
      push Not at hlt
      have hsupp_ord : Y₀.order ∈ Y₀.support :=
        (HahnSeries.mem_support Y₀ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hY₀_ne)
      have hdvd0 : (d ⟨0, Nat.lt_succ_of_lt hh_pos⟩ : ℤ) ∣ Y₀.order :=
        h0.2.2.1 Y₀.order hsupp_ord hlt
      change (d 0 : ℤ) ∣ Y₀.order at hdvd0
      rw [hd0, hY₀_ord, dvd_neg] at hdvd0
      exact hndvd (Int.ofNat_dvd.mp hdvd0)
    omega
  have hh2 : 2 ≤ h := by
    by_contra hlt
    have hh1 : h = 1 := by omega
    subst hh1
    have h1 : ∑ i : Fin 1, ((d i.castSucc - d i.succ : ℕ) : ℤ) * M i =
        ((m - 1 : ℕ) : ℤ) * -(n : ℤ) := by
      simp only [Fin.sum_univ_one]
      have hc0 : (0 : Fin 1).castSucc = 0 := rfl
      have hs0 : (0 : Fin 1).succ = ⟨1, Nat.lt_succ_self 1⟩ := rfl
      rw [hc0, hs0, hd0, hdlast]
      congr 1
    rw [h1] at hderiv_ge
    have hm1 : (1 : ℤ) ≤ ((m - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    nlinarith
  let h1 : Fin h := ⟨h - 1, by omega⟩
  have hlast_succ : h1.succ = ⟨h, Nat.lt_succ_self h⟩ := Fin.ext (by dsimp [h1]; omega)
  have hd_last2 : 2 ≤ d h1.castSucc := by
    have hlt := (hstep h1).2
    rw [hlast_succ, hdlast] at hlt
    omega
  have hd1_eq : d ⟨1, by omega⟩ = Nat.gcd m n := by
    have h0 := (hM ⟨0, hh_pos⟩).2.2.2
    have hs0 : (⟨0, hh_pos⟩ : Fin h).succ = ⟨1, by omega⟩ := rfl
    have hc0 : (⟨0, hh_pos⟩ : Fin h).castSucc = 0 := rfl
    rw [hs0, hc0, hd0, hM0, Int.natAbs_neg, Int.natAbs_natCast] at h0
    exact h0
  have hd1_dvd : d ⟨1, by omega⟩ ∣ m := hd1_eq ▸ Nat.gcd_dvd_left m n
  have hd1_lt : d ⟨1, by omega⟩ < m := by
    have hle : d ⟨1, by omega⟩ ≤ m := Nat.le_of_dvd hm0 hd1_dvd
    by_contra hge
    have heq : d ⟨1, by omega⟩ = m := by omega
    exact hndvd (heq ▸ hd1_eq ▸ Nat.gcd_dvd_right m n)
  have hd1_ge2 : 2 ≤ d ⟨1, by omega⟩ := by
    have hdvd_last : d h1.castSucc ∣ d ⟨1, by omega⟩ :=
      dvd_of_le_chain (fun j ↦ (hstep j).1) (show (⟨1, by omega⟩ : Fin (h + 1)) ≤ h1.castSucc by
        change 1 ≤ h - 1; omega)
    have hd1_pos : 0 < d ⟨1, by omega⟩ := Nat.pos_of_dvd_of_pos hd1_dvd hm0
    have hle := Nat.le_of_dvd hd1_pos hdvd_last
    omega
  have h2d1_le : 2 * d ⟨1, by omega⟩ ≤ m := by
    rcases hd1_dvd with ⟨c, hc⟩
    have hc2 : 2 ≤ c := by
      by_contra hlt; interval_cases c <;> omega
    nlinarith
  have htele : ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ 0 < i.1),
      ((d i.castSucc - d i.succ : ℕ) : ℤ) = ((d ⟨1, by omega⟩ - 1 : ℕ) : ℤ) := by
    have hpart : ∀ k : ℕ, (hk : k ≤ h) → 1 ≤ k →
        ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ 0 < i.1 ∧ i.1 < k),
          ((d i.castSucc - d i.succ : ℕ) : ℤ) =
          (d ⟨1, by omega⟩ : ℤ) - (d ⟨k, Nat.lt_succ_of_le hk⟩ : ℤ) := by
      intro k
      induction k with
      | zero => intro _ h1; omega
      | succ k ih =>
        intro hk h1k
        by_cases hk1 : k = 0
        · subst hk1
          have hemp : Finset.univ.filter (fun i : Fin h ↦ 0 < i.1 ∧ i.1 < 1) = ∅ := by
            ext i; simp; omega
          rw [hemp, Finset.sum_empty, sub_self]
        · let fk : Fin h := ⟨k, by omega⟩
          have hfilt : Finset.univ.filter (fun i : Fin h ↦ 0 < i.1 ∧ i.1 < k + 1) =
              insert fk (Finset.univ.filter (fun i : Fin h ↦ 0 < i.1 ∧ i.1 < k)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, fk]
            omega
          have hnotmem : fk ∉ Finset.univ.filter (fun i : Fin h ↦ 0 < i.1 ∧ i.1 < k) := by
            simp [fk]
          rw [hfilt, Finset.sum_insert hnotmem, ih (by omega) (by omega)]
          have hle : d fk.succ ≤ d fk.castSucc := le_of_lt (hstep fk).2
          rw [Nat.cast_sub hle]
          have hcast1 : fk.castSucc = ⟨k, by omega⟩ := rfl
          have hcast2 : fk.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
          rw [hcast1, hcast2]
          ring
    have hfilt_all : Finset.univ.filter (fun i : Fin h ↦ 0 < i.1) =
        Finset.univ.filter (fun i : Fin h ↦ 0 < i.1 ∧ i.1 < h) := by
      ext i; simp
    rw [hfilt_all, hpart h (le_refl h) (by omega), hdlast]
    have h1le : 1 ≤ d ⟨1, by omega⟩ := by omega
    rw [Nat.cast_sub h1le, Nat.cast_one]
  have hsplit0 : ∑ i : Fin h, ((d i.castSucc - d i.succ : ℕ) : ℤ) * M i =
      ((m - d ⟨1, by omega⟩ : ℕ) : ℤ) * (-(n : ℤ)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ 0 < i.1),
        ((d i.castSucc - d i.succ : ℕ) : ℤ) * M i := by
    have huniv : (Finset.univ : Finset (Fin h)) =
        insert ⟨0, hh_pos⟩ (Finset.univ.filter (fun i : Fin h ↦ 0 < i.1)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        Fin.ext_iff]
      omega
    have hnotmem : (⟨0, hh_pos⟩ : Fin h) ∉ Finset.univ.filter (fun i : Fin h ↦ 0 < i.1) := by
      simp
    conv_lhs => rw [huniv, Finset.sum_insert hnotmem]
    congr 1
    have hc0 : (⟨0, hh_pos⟩ : Fin h).castSucc = 0 := rfl
    have hs0 : (⟨0, hh_pos⟩ : Fin h).succ = ⟨1, by omega⟩ := rfl
    rw [hc0, hs0, hd0, hM0]
  have hupper : ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ 0 < i.1),
      ((d i.castSucc - d i.succ : ℕ) : ℤ) * M i ≤
      ((d ⟨1, by omega⟩ - 1 : ℕ) : ℤ) * M h1 := by
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ 0 < i.1),
          ((d i.castSucc - d i.succ : ℕ) : ℤ) * M i
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ 0 < i.1),
          ((d i.castSucc - d i.succ : ℕ) : ℤ) * M h1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hle_i : i ≤ h1 := show i.1 ≤ h - 1 by omega
          exact mul_le_mul_of_nonneg_left (hmono.monotone hle_i) (Nat.cast_nonneg _)
      _ = (∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ 0 < i.1),
            ((d i.castSucc - d i.succ : ℕ) : ℤ)) * M h1 := (Finset.sum_mul _ _ _).symm
      _ = ((d ⟨1, by omega⟩ - 1 : ℕ) : ℤ) * M h1 := by rw [htele]
  have hMh1_gt : ((m - 1 : ℕ) : ℤ) < M h1 := by
    have hineq : -((m - 1 : ℕ) : ℤ) ≤
        ((m - d ⟨1, by omega⟩ : ℕ) : ℤ) * (-(n : ℤ)) +
        ((d ⟨1, by omega⟩ - 1 : ℕ) : ℤ) * M h1 := by
      linarith [hderiv_ge, hsplit0, hupper]
    have hmd1_cast : ((m - d ⟨1, by omega⟩ : ℕ) : ℤ) = (m : ℤ) - (d ⟨1, by omega⟩ : ℤ) :=
      Nat.cast_sub (le_of_lt hd1_lt)
    have hd1m1_cast : ((d ⟨1, by omega⟩ - 1 : ℕ) : ℤ) = (d ⟨1, by omega⟩ : ℤ) - 1 :=
      Nat.cast_sub (by omega)
    have hm1_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [hmd1_cast, hd1m1_cast, hm1_cast] at hineq
    rw [hm1_cast]
    have hd1_Z : (2 : ℤ) ≤ (d ⟨1, by omega⟩ : ℤ) := by exact_mod_cast hd1_ge2
    have h2d1_Z : 2 * (d ⟨1, by omega⟩ : ℤ) ≤ (m : ℤ) := by exact_mod_cast h2d1_le
    have hmn_Z : (m : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hmn
    nlinarith
  have hsplit_last : ∑ i : Fin h, ((d i.castSucc - d i.succ : ℕ) : ℤ) * M i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ i.1 < h - 1),
        ((d i.castSucc - d i.succ : ℕ) : ℤ) * M i) +
      ((d h1.castSucc - 1 : ℕ) : ℤ) * M h1 := by
    have huniv : (Finset.univ : Finset (Fin h)) =
        insert h1 (Finset.univ.filter (fun i : Fin h ↦ i.1 < h - 1)) := by
      ext i
      have hi : i.1 < h := i.2
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        Fin.ext_iff, h1]
      omega
    have hnotmem : h1 ∉ Finset.univ.filter (fun i : Fin h ↦ i.1 < h - 1) := by
      simp [h1]
    conv_lhs => rw [huniv, Finset.sum_insert hnotmem, add_comm]
    congr 1
    rw [hlast_succ, hdlast]
  set r_last : ℤ :=
    (∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ i.1 < h - 1),
      ((d i.castSucc - d i.succ : ℕ) : ℤ) * M i) +
    (d h1.castSucc : ℤ) * M h1
  have hr_last_eq : r_last = (∑ i : Fin h, ((d i.castSucc - d i.succ : ℕ) : ℤ) * M i) + M h1 := by
    rw [hsplit_last]
    have hle1 : 1 ≤ d h1.castSucc := by omega
    have hsub1 : ((d h1.castSucc - 1 : ℕ) : ℤ) = (d h1.castSucc : ℤ) - 1 := Nat.cast_sub hle1
    dsimp only [r_last]
    rw [hsub1]
    ring
  have hr_last_pos : 0 < r_last := by linarith [hr_last_eq, hderiv_ge, hMh1_gt]
  have hd_dvd_rlast : (d h1.castSucc : ℤ) ∣ r_last := by
    apply dvd_add
    · refine Finset.dvd_sum fun i hi ↦ ?_
      have hilt : i.1 < h - 1 := (Finset.mem_filter.mp hi).2
      have hd1 : d h1.castSucc ∣ d i.castSucc :=
        dvd_of_le_chain (fun j ↦ (hstep j).1) (show i.castSucc ≤ h1.castSucc by
          change i.1 ≤ h - 1; omega)
      have hd2 : d h1.castSucc ∣ d i.succ :=
        dvd_of_le_chain (fun j ↦ (hstep j).1) (show i.succ ≤ h1.castSucc by
          change i.1 + 1 ≤ h - 1; omega)
      have hsub_dvd : d h1.castSucc ∣ d i.castSucc - d i.succ := Nat.dvd_sub hd1 hd2
      exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hsub_dvd) _
    · exact dvd_mul_right _ _
  rcases hd_dvd_rlast with ⟨v, hv⟩
  have hv_pos : 0 < v := by
    have hd_posZ : (0 : ℤ) < (d h1.castSucc : ℤ) := by exact_mod_cast (by omega : 0 < d h1.castSucc)
    nlinarith
  refine ⟨h, d, M, v, hh2, hd0, hdlast, hstep, hM, hmono, hv_pos, fun _ ↦ ?_⟩
  exact ⟨hd_last2, hMh1_gt, hv.symm⟩

end AbhyankarMohSuzuki
