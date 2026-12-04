module

public import PaperLib.Analysis.HarmonicIdempotentConcentration.RelativeChang

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Green–Konyagin Bohr-Set Descent on Prime `ZMod q`

This module combines Bourgain regularity (`BohrRegularity`) and relative Chang decomposition
(`RelativeChang`) to prove the Green–Konyagin cyclic Littlewood polylogarithmic lower bound on
prime cyclic groups `ZMod q`:
1. Prime-modulus discrete intermediate value theorem `ZMod.exists_abs_le_of_sum_eq_zero_of_step`
   and positive level-set extraction `ZMod.exists_pos_subset_of_regular_bohrSet`.
2. Dyadic scale pigeonholing `ZMod.exists_dyadic_scale`.
3. Iterative regular Bohr-set descent proving `ZMod.log_le_mul_l1_cube_log_pow` and the complete
   proof under standard Lean axioms `ZMod.greenKonyagin_polylog_bound_proof` for every `α < 1 /
   3`.

## Main declarations

- `ZMod.exists_abs_le_of_sum_eq_zero_of_step`, `ZMod.exists_pos_subset_of_regular_bohrSet`
- `ZMod.exists_dyadic_scale`
- `ZMod.log_le_mul_l1_cube_log_pow`, `ZMod.greenKonyagin_polylog_bound_proof`
-/

@[expose] public section

namespace ZMod

section LevelSetExtraction

/-- **Prime-modulus discrete intermediate value theorem**: on `ZMod q` with `q` prime, if `F` has
zero sum and varies by at most `ε` under translation by a nonzero step `b`, then there exists
`x₀ : ZMod q` with `|F x₀| ≤ ε`. -/
theorem exists_abs_le_of_sum_eq_zero_of_step {q : ℕ} [Fact q.Prime] {F : ZMod q → ℝ}
    {b : ZMod q} (hb : b ≠ 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hsum : (∑ x : ZMod q, F x) = 0)
    (hstep : ∀ x : ZMod q, |F (x + b) - F x| ≤ ε) :
    ∃ x₀ : ZMod q, |F x₀| ≤ ε := by
  classical
  have huniv_ne : (Finset.univ : Finset (ZMod q)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hu : ∃ u : ZMod q, 0 ≤ F u := by
    by_contra h
    push Not at h
    have hlt : (∑ x : ZMod q, F x) < ∑ _x : ZMod q, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun x _ ↦ h x
    simp [hsum] at hlt
  have hv : ∃ v : ZMod q, F v ≤ 0 := by
    by_contra h
    push Not at h
    have hlt : (∑ _x : ZMod q, (0 : ℝ)) < ∑ x : ZMod q, F x :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun x _ ↦ h x
    simp [hsum] at hlt
  obtain ⟨u, hu0⟩ := hu
  obtain ⟨v, hv0⟩ := hv
  let m : ℕ := ((v - u) * b⁻¹).val
  have hm_eq : u + (m : ZMod q) * b = v := by
    have hval : (m : ZMod q) = (v - u) * b⁻¹ := ZMod.natCast_zmod_val _
    rw [hval, mul_assoc, inv_mul_cancel₀ hb, mul_one, add_sub_cancel]
  have hex : ∃ j : ℕ, F (u + (j : ZMod q) * b) ≤ 0 := ⟨m, by rwa [hm_eq]⟩
  set j₀ : ℕ := Nat.find hex
  have hj₀ : F (u + (j₀ : ZMod q) * b) ≤ 0 := Nat.find_spec hex
  cases hj : j₀ with
  | zero =>
    rw [hj, Nat.cast_zero, zero_mul, add_zero] at hj₀
    have hFu0 : F u = 0 := le_antisymm hj₀ hu0
    exact ⟨u, by simpa [hFu0] using hε⟩
  | succ k =>
    have hk_gt : 0 < F (u + (k : ZMod q) * b) := by
      have hnot := Nat.find_min hex (show k < j₀ by omega)
      exact lt_of_not_ge hnot
    let x₀ : ZMod q := u + (k : ZMod q) * b
    have hx₀_step : x₀ + b = u + ((k + 1 : ℕ) : ZMod q) * b := by
      dsimp only [x₀]
      push_cast
      ring
    rw [hj, ← hx₀_step] at hj₀
    have hdiff := hstep x₀
    have hle_neg : -(F (x₀ + b) - F x₀) ≤ ε := (neg_le_abs _).trans hdiff
    have hFx₀_le : F x₀ ≤ ε := by linarith
    exact ⟨x₀, abs_le.mpr ⟨by linarith, hFx₀_le⟩⟩

/-- **Positive level-set extraction on a regular Bohr set**: if `B = bohrSet q Γ ρ` is regular and
`bohrSet q Γ (κ_sm * ρ)` has cardinality `> 1`, then there is a dense subset `X ⊆ B` whose
character averages differ substantially in `ℓ¹(invDFTReal ψ)` from those of `B`. -/
theorem exists_pos_subset_of_regular_bohrSet {q : ℕ} [Fact q.Prime]
    (Γ : Finset (ZMod q)) {ρ : ℝ} (hρ : 0 < ρ)
    (hreg : ∀ κ : ℝ, 0 < κ → κ ≤ (1000 * ((Γ.card : ℝ) + 1))⁻¹ →
      ((bohrSet q Γ (ρ * (1 + κ)) \ bohrSet q Γ (ρ * (1 - κ))).card : ℝ) ≤
        600 * (Γ.card : ℝ) * κ * ((bohrSet q Γ ρ).card : ℝ))
    {ψ : ZMod q → ℝ} (hmean : (∑ ξ : ZMod q, ψ ξ) = 0)
    (hge1 : ∀ ξ : ZMod q, 1 ≤ |ψ ξ|)
    (hbig : 1 < (bohrSet q Γ
      ((4800 * ((Γ.card : ℝ) + 1) * (∑ r : ZMod q, ‖invDFTReal ψ r‖))⁻¹ * ρ)).card) :
    let B := bohrSet q Γ ρ
    let M := ∑ r : ZMod q, ‖invDFTReal ψ r‖
    ∃ X : Finset (ZMod q), X ⊆ B ∧ X.Nonempty ∧
      (B.card : ℝ) / (4 * M) ≤ (X.card : ℝ) ∧
      (3 / 4 : ℝ) ≤ ∑ r : ZMod q, ‖invDFTReal ψ r‖ * ‖charAvg X r - charAvg B r‖ := by
  classical
  intro B M
  have hM1 : 1 ≤ M := (hge1 0).trans (abs_le_sum_norm_invDFTReal ψ 0)
  have hMpos : 0 < M := by linarith
  have hψM : ∀ x : ZMod q, |ψ x| ≤ M := abs_le_sum_norm_invDFTReal ψ
  let κ_sm : ℝ := (4800 * ((Γ.card : ℝ) + 1) * M)⁻¹
  have hκ_pos : 0 < κ_sm := by positivity
  have hκ_le : κ_sm ≤ (1000 * ((Γ.card : ℝ) + 1))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    have h1 : (0 : ℝ) < (Γ.card : ℝ) + 1 := by positivity
    nlinarith
  obtain ⟨b, hb_mem, hb_ne⟩ : ∃ b ∈ bohrSet q Γ (κ_sm * ρ), b ≠ 0 := by
    obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp hbig
    by_cases ha0 : a = 0
    · subst ha0
      exact ⟨c, hc, hac.symm⟩
    · exact ⟨a, ha, ha0⟩
  have hstep : ∀ ξ : ZMod q, |bohrAvg B ψ (ξ + b) - bohrAvg B ψ ξ| ≤ 1 / 4 := fun ξ ↦ by
    have h1 := abs_bohrAvg_add_sub_le Γ hρ hκ_pos hMpos.le (hreg κ_sm hκ_pos hκ_le) hψM ξ hb_mem
    have hden_pos : (0 : ℝ) < 4800 * ((Γ.card : ℝ) + 1) * M := by positivity
    have h2 : 1200 * (Γ.card : ℝ) * κ_sm * M ≤ 1 / 4 := by
      dsimp only [κ_sm]
      rw [show 1200 * (Γ.card : ℝ) * (4800 * ((Γ.card : ℝ) + 1) * M)⁻¹ * M =
          (1200 * (Γ.card : ℝ) * M) / (4800 * ((Γ.card : ℝ) + 1) * M) by ring]
      rw [div_le_iff₀ hden_pos]
      nlinarith
    exact h1.trans h2
  obtain ⟨x₀, hx₀⟩ := exists_abs_le_of_sum_eq_zero_of_step hb_ne (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (sum_bohrAvg_eq_zero B hmean) hstep
  let X : Finset (ZMod q) := B.filter fun y ↦ 1 ≤ ψ (x₀ + y)
  have hXB : X ⊆ B := Finset.filter_subset _ _
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (bohrSet_nonempty Γ hρ.le).card_pos
  have hXcard : (B.card : ℝ) / (4 * M) ≤ (X.card : ℝ) := by
    have hsplit : (∑ y ∈ B, ψ (x₀ + y)) = (∑ y ∈ X, ψ (x₀ + y)) + ∑ y ∈ B \ X, ψ (x₀ + y) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hXB]
    have hsumX : (∑ y ∈ X, ψ (x₀ + y)) ≤ (X.card : ℝ) * M := by
      calc (∑ y ∈ X, ψ (x₀ + y))
        _ ≤ ∑ _y ∈ X, M := Finset.sum_le_sum fun y _ ↦ (le_abs_self _).trans (hψM _)
        _ = (X.card : ℝ) * M := by simp
    have hsumS : (∑ y ∈ B \ X, ψ (x₀ + y)) ≤ -((B \ X).card : ℝ) := by
      calc (∑ y ∈ B \ X, ψ (x₀ + y))
        _ ≤ ∑ _y ∈ B \ X, (-1 : ℝ) := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            rw [Finset.mem_sdiff] at hy
            have hnot : ¬ (1 ≤ ψ (x₀ + y)) := fun h1 ↦ hy.2 (Finset.mem_filter.mpr ⟨hy.1, h1⟩)
            rcases le_abs.mp (hge1 (x₀ + y)) with hpos | hneg
            · exact absurd hpos hnot
            · linarith
        _ = -((B \ X).card : ℝ) := by simp
    have hsdiff : ((B \ X).card : ℝ) = (B.card : ℝ) - (X.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hXB, Nat.cast_sub (Finset.card_le_card hXB)]
    have havg_lo : -(1 / 4 : ℝ) ≤ bohrAvg B ψ x₀ := (abs_le.mp hx₀).1
    rw [bohrAvg_apply] at havg_lo
    have hsum_lo : -(1 / 4 : ℝ) * (B.card : ℝ) ≤ ∑ y ∈ B, ψ (x₀ + y) := by
      have := mul_le_mul_of_nonneg_left havg_lo hBpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hBpos.ne', one_mul, mul_comm] at this
    have h34 : (3 / 4 : ℝ) * (B.card : ℝ) ≤ (X.card : ℝ) * (M + 1) := by linarith
    have hM2 : (X.card : ℝ) * (M + 1) ≤ (X.card : ℝ) * (2 * M) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * M)]
    nlinarith
  have hXne : X.Nonempty := by
    rw [← Finset.card_pos]
    have hpos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (by positivity) hXcard
    exact Nat.cast_pos.mp hpos
  have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
  have havgX : 1 ≤ bohrAvg X ψ x₀ := by
    rw [bohrAvg_apply]
    have hsum1 : (X.card : ℝ) ≤ ∑ y ∈ X, ψ (x₀ + y) := by
      calc (X.card : ℝ) = ∑ _y ∈ X, (1 : ℝ) := by simp
        _ ≤ ∑ y ∈ X, ψ (x₀ + y) := Finset.sum_le_sum fun y hy ↦ (Finset.mem_filter.mp hy).2
    calc (1 : ℝ) = (X.card : ℝ)⁻¹ * (X.card : ℝ) := (inv_mul_cancel₀ hXpos.ne').symm
      _ ≤ (X.card : ℝ)⁻¹ * ∑ y ∈ X, ψ (x₀ + y) :=
          mul_le_mul_of_nonneg_left hsum1 (inv_pos.mpr hXpos).le
  have havgB : bohrAvg B ψ x₀ ≤ 1 / 4 := (abs_le.mp hx₀).2
  have hl1 : (3 / 4 : ℝ) ≤ ∑ r : ZMod q, ‖invDFTReal ψ r‖ * ‖charAvg X r - charAvg B r‖ := by
    have hdiff_c : ((bohrAvg X ψ x₀ - bohrAvg B ψ x₀ : ℝ) : ℂ) =
        ∑ r : ZMod q,
          invDFTReal ψ r * ZMod.stdAddChar (-(r * x₀)) * (charAvg X r - charAvg B r) := by
      rw [Complex.ofReal_sub, ofReal_bohrAvg_eq_sum, ofReal_bohrAvg_eq_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    calc (3 / 4 : ℝ)
      _ ≤ bohrAvg X ψ x₀ - bohrAvg B ψ x₀ := by linarith
      _ ≤ |bohrAvg X ψ x₀ - bohrAvg B ψ x₀| := le_abs_self _
      _ = ‖((bohrAvg X ψ x₀ - bohrAvg B ψ x₀ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∑ r : ZMod q,
            invDFTReal ψ r * ZMod.stdAddChar (-(r * x₀)) * (charAvg X r - charAvg B r)‖ := by
          rw [hdiff_c]
      _ ≤ ∑ r : ZMod q,
            ‖invDFTReal ψ r * ZMod.stdAddChar (-(r * x₀)) * (charAvg X r - charAvg B r)‖ :=
          norm_sum_le _ _
      _ = ∑ r : ZMod q, ‖invDFTReal ψ r‖ * ‖charAvg X r - charAvg B r‖ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [norm_mul, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
  exact ⟨X, hXB, hXne, hXcard, hl1⟩

end LevelSetExtraction

section DyadicPigeonhole

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : (∑ x ∈ t a ∪ s.biUnion t, f x) ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have hadd := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ ↦ hf x)
      linarith
    linarith

/-- **Dyadic scale pigeonholing**: given nonnegative weights `w` with sum `M ≥ 1` and values
`d r ∈ [0, 2]` satisfying `3/4 ≤ ∑ w r * d r`, there exists a scale `η ∈ [(4 * M)⁻¹, 2]` such
that the superlevel set `Δ = {r | η ≤ d r}` carries weight at least `(4 * J * η)⁻¹`, where
`J = ⌊log (8 * M) / log 2⌋₊ + 1`. -/
theorem exists_dyadic_scale {q : ℕ} [NeZero q] {w d : ZMod q → ℝ}
    (hw : ∀ r, 0 ≤ w r) (hd0 : ∀ r, 0 ≤ d r) (hd2 : ∀ r, d r ≤ 2)
    (hM : 1 ≤ ∑ r : ZMod q, w r)
    (hsum : (3 / 4 : ℝ) ≤ ∑ r : ZMod q, w r * d r) :
    let M := ∑ r : ZMod q, w r
    let L := Real.log (8 * M)
    let J := ⌊L / Real.log 2⌋₊ + 1
    ∃ η : ℝ, (4 * M)⁻¹ ≤ η ∧ η ≤ 2 ∧
      1 / (4 * (J : ℝ) * η) ≤ ∑ r ∈ Finset.univ.filter (fun r ↦ η ≤ d r), w r := by
  classical
  intro M L J
  have hMpos : 0 < M := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2J_gt : 8 * M < (2 : ℝ) ^ J := by
    have hlt : L / Real.log 2 < (J : ℝ) := by
      dsimp only [J]
      push_cast
      exact Nat.lt_floor_add_one _
    have hL_lt : L < Real.log ((2 : ℝ) ^ J) := by
      rw [Real.log_pow]
      exact (div_lt_iff₀ hlog2_pos).mp hlt
    calc 8 * M = Real.exp L := (Real.exp_log (by positivity)).symm
      _ < Real.exp (Real.log ((2 : ℝ) ^ J)) := Real.exp_lt_exp.mpr hL_lt
      _ = (2 : ℝ) ^ J := Real.exp_log (by positivity)
  have h2Jm1_le : (2 : ℝ) ^ (J - 1) ≤ 8 * M := by
    have hnn : 0 ≤ L / Real.log 2 := by
      have := two_lt_log_eight_mul hM
      positivity
    have hle : ((J - 1 : ℕ) : ℝ) ≤ L / Real.log 2 := by
      simpa [J] using Nat.floor_le hnn
    have hlog_le : Real.log ((2 : ℝ) ^ (J - 1)) ≤ L := by
      rw [Real.log_pow]
      exact (le_div_iff₀ hlog2_pos).mp hle
    calc (2 : ℝ) ^ (J - 1) = Real.exp (Real.log ((2 : ℝ) ^ (J - 1))) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp L := Real.exp_le_exp.mpr hlog_le
      _ = 8 * M := Real.exp_log (by positivity)
  let η : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j / (4 * M)
  let Slo : Finset (ZMod q) := Finset.univ.filter fun r ↦ d r < (4 * M)⁻¹
  let Shi : Finset (ZMod q) := Finset.univ.filter fun r ↦ (4 * M)⁻¹ ≤ d r
  have hsplit : (∑ r : ZMod q, w r * d r) =
      (∑ r ∈ Slo, w r * d r) + ∑ r ∈ Shi, w r * d r := by
    have hdisj : Disjoint Slo Shi := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      linarith
    have hunion : Slo ∪ Shi = Finset.univ := by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Slo, Shi]
      exact lt_or_ge _ _
    rw [← Finset.sum_union hdisj, hunion]
  have hlo_le : (∑ r ∈ Slo, w r * d r) ≤ 1 / 4 := by
    calc (∑ r ∈ Slo, w r * d r)
      _ ≤ ∑ r ∈ Slo, w r * (4 * M)⁻¹ :=
          Finset.sum_le_sum fun r hr ↦
            mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hr).2.le (hw r)
      _ = (∑ r ∈ Slo, w r) * (4 * M)⁻¹ := (Finset.sum_mul _ _ _).symm
      _ ≤ M * (4 * M)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ ↦ hw r)
            (by positivity)
      _ = 1 / 4 := by field_simp [hMpos.ne']
  have hhi_ge : (1 / 2 : ℝ) ≤ ∑ r ∈ Shi, w r * d r := by linarith
  let A : ℕ → Finset (ZMod q) := fun j ↦ Finset.univ.filter fun r ↦ η j ≤ d r ∧ d r < 2 * η j
  let Δ : ℕ → Finset (ZMod q) := fun j ↦ Finset.univ.filter fun r ↦ η j ≤ d r
  have hcover : Shi ⊆ (Finset.range J).biUnion A := by
    intro r hr
    have hr_lo : (4 * M)⁻¹ ≤ d r := (Finset.mem_filter.mp hr).2
    have hr_hi : d r < η J := by
      have h1 : (2 : ℝ) < (2 : ℝ) ^ J / (4 * M) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * M)]
        linarith
      exact (hd2 r).trans_lt h1
    have hex : ∃ k : ℕ, d r < η k := ⟨J, hr_hi⟩
    set k₀ := Nat.find hex
    have hk₀_lt : d r < η k₀ := Nat.find_spec hex
    have hk₀_leJ : k₀ ≤ J := Nat.find_min' hex hr_hi
    have hk₀_ne0 : k₀ ≠ 0 := by
      intro h0
      rw [h0] at hk₀_lt
      simp only [η, pow_zero, one_div] at hk₀_lt
      linarith
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne0
    have hj_lt : j < J := by omega
    have hj_lo : η j ≤ d r := le_of_not_gt (Nat.find_min hex (by omega : j < k₀))
    have hj_hi : d r < 2 * η j := by
      rw [hj] at hk₀_lt
      simpa [η, pow_succ, mul_div_assoc, mul_comm] using hk₀_lt
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, hj_lo, hj_hi⟩⟩
  have hsum_biUnion : (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.range J, (2 * η j) * ∑ r ∈ Δ j, w r := by
    calc (1 / 2 : ℝ)
      _ ≤ ∑ r ∈ Shi, w r * d r := hhi_ge
      _ ≤ ∑ r ∈ (Finset.range J).biUnion A, w r * d r :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun r _ _ ↦ mul_nonneg (hw r) (hd0 r)
      _ ≤ ∑ j ∈ Finset.range J, ∑ r ∈ A j, w r * d r :=
          sum_biUnion_le_of_nonneg (Finset.range J) A fun r ↦ mul_nonneg (hw r) (hd0 r)
      _ ≤ ∑ j ∈ Finset.range J, (2 * η j) * ∑ r ∈ Δ j, w r := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hsub : A j ⊆ Δ j := fun r hr ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.1⟩
          calc (∑ r ∈ A j, w r * d r)
            _ ≤ ∑ r ∈ A j, w r * (2 * η j) :=
                Finset.sum_le_sum fun r hr ↦
                  mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hr).2.2.le (hw r)
            _ = (2 * η j) * ∑ r ∈ A j, w r := by rw [← Finset.sum_mul, mul_comm]
            _ ≤ (2 * η j) * ∑ r ∈ Δ j, w r :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hw r) (by positivity)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
  obtain ⟨j, hj_mem, hj_big⟩ : ∃ j ∈ Finset.range J,
      (1 / 2 : ℝ) / (J : ℝ) ≤ (2 * η j) * ∑ r ∈ Δ j, w r := by
    by_contra hno
    push Not at hno
    have hlt : (∑ j ∈ Finset.range J, (2 * η j) * ∑ r ∈ Δ j, w r) <
        ∑ _j ∈ Finset.range J, (1 / 2 : ℝ) / (J : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by positivity : J ≠ 0)) hno
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ hJ_pos.ne'] at hlt
    linarith
  have hj_lt : j < J := Finset.mem_range.mp hj_mem
  have hηj_pos : 0 < η j := by positivity
  have hηj_lo : (4 * M)⁻¹ ≤ η j := by
    dsimp only [η]
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
  have hηj_hi : η j ≤ 2 := by
    dsimp only [η]
    have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (J - 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * M)]
    linarith
  have hΔ_ge : 1 / (4 * (J : ℝ) * η j) ≤ ∑ r ∈ Δ j, w r := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (J : ℝ) * η j)]
    have hmul := mul_le_mul_of_nonneg_left hj_big hJ_pos.le
    rw [mul_div_cancel₀ _ hJ_pos.ne'] at hmul
    linarith
  exact ⟨η j, hηj_lo, hηj_hi, hΔ_ge⟩

end DyadicPigeonhole

section BohrDescent

private structure DescentState (q : ℕ) [NeZero q] (ψ : ZMod q → ℝ)
    (M L : ℝ) (J k : ℕ) where
  Γ : Finset (ZMod q)
  ρ : ℝ
  U : Finset (ZMod q)
  S : ℝ
  hρ0 : 0 < ρ
  hρ1 : ρ ≤ 1
  hreg : ∀ κ : ℝ, 0 < κ → κ ≤ (1000 * ((Γ.card : ℝ) + 1))⁻¹ →
    ((bohrSet q Γ (ρ * (1 + κ)) \ bohrSet q Γ (ρ * (1 - κ))).card : ℝ) ≤
      600 * (Γ.card : ℝ) * κ * ((bohrSet q Γ ρ).card : ℝ)
  hphase : ∀ r ∈ U, ∀ y ∈ bohrSet q Γ ρ, ‖ZMod.stdAddChar (r * y) - 1‖ ≤ (16 * M)⁻¹
  hS_lo : (k : ℝ) / (8 * (J : ℝ)) ≤ S
  hS_hi : S ≤ ∑ r ∈ U, ‖invDFTReal ψ r‖
  hcard : (Γ.card : ℝ) ≤ 640 * L * (J : ℝ) * M * S
  hlogρ : Real.log ρ⁻¹ ≤ 140 * L * (J : ℝ) * S

private lemma descent_base {q : ℕ} [NeZero q] (ψ : ZMod q → ℝ) (M L : ℝ) (J : ℕ) :
    Nonempty (DescentState q ψ M L J 0) := by
  refine ⟨⟨∅, 1, ∅, 0, zero_lt_one, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro κ _ _; simp
  · intro r hr; exact absurd hr (Finset.notMem_empty _)
  · simp
  · simp
  · simp
  · simp

private lemma norm_charAvg_sub_one_le {q : ℕ} [NeZero q] {A : Finset (ZMod q)}
    (hA : A.Nonempty) {r : ZMod q} {ε : ℝ}
    (h : ∀ y ∈ A, ‖ZMod.stdAddChar (r * y) - 1‖ ≤ ε) :
    ‖charAvg A r - 1‖ ≤ ε := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hA_ne : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have heq : charAvg A r - 1 = (A.card : ℂ)⁻¹ * ∑ y ∈ A, (ZMod.stdAddChar (-(r * y)) - 1) := by
    rw [charAvg_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub,
      inv_mul_cancel₀ hA_ne]
  rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
  calc (A.card : ℝ)⁻¹ * ‖∑ y ∈ A, (ZMod.stdAddChar (-(r * y)) - 1)‖
    _ ≤ (A.card : ℝ)⁻¹ * ∑ y ∈ A, ‖ZMod.stdAddChar (-(r * y)) - 1‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hApos.le)
    _ ≤ (A.card : ℝ)⁻¹ * ∑ _y ∈ A, ε := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy ↦ ?_)
          (inv_nonneg.mpr hApos.le)
        rw [norm_stdAddChar_neg_sub_one]
        exact h y hy
    _ = ε := by simp [hApos.ne']

private lemma descent_fine_bohr_card_gt_one {q : ℕ} [Fact q.Prime]
    (Γ : Finset (ZMod q)) {ρ M : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hM1 : 1 ≤ M)
    (hΓ_le : (Γ.card : ℝ) ≤ 1920 * M ^ 2 * (Real.log (8 * M)) ^ 2)
    (hlogρ_le : Real.log ρ⁻¹ ≤ 420 * M * (Real.log (8 * M)) ^ 2)
    (hlogq : 2000000 * M ^ 3 * (Real.log (8 * M)) ^ 4 < Real.log (q : ℝ)) :
    1 < (bohrSet q Γ ((4800 * ((Γ.card : ℝ) + 1) * M)⁻¹ * ρ)).card := by
  set L : ℝ := Real.log (8 * M)
  have hMpos : 0 < M := by linarith
  have hL2 : 2 < L := two_lt_log_eight_mul hM1
  have hL_le : L ≤ 8 * M := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 8 * M)
    linarith
  have hΓ1_le : (Γ.card : ℝ) + 1 ≤ 2000 * M ^ 2 * L ^ 2 := by
    have hM2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM1
    have hL2' : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    have hML : (1 : ℝ) ≤ M ^ 2 * L ^ 2 := one_le_mul_of_one_le_of_one_le hM2 hL2'
    linarith
  set κ_sm : ℝ := (4800 * ((Γ.card : ℝ) + 1) * M)⁻¹
  have hκ_sm_pos : 0 < κ_sm := by positivity
  have hκ_sm_le1 : κ_sm ≤ 1 := by
    dsimp only [κ_sm]
    exact inv_le_one_of_one_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) Γ.card])
  have hrad_pos : 0 < κ_sm * ρ := mul_pos hκ_sm_pos hρ0
  have hrad_le1 : κ_sm * ρ ≤ 1 := (mul_le_of_le_one_left hρ0.le hκ_sm_le1).trans hρ1
  set K : ℕ := max 1 ⌈2 * Real.sqrt 2 / (κ_sm * ρ)⌉₊
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have : 1 ≤ K := le_max_left _ _
    exact_mod_cast (by omega : 0 < K)
  have hK_le : (K : ℝ) ≤ 4 / (κ_sm * ρ) := by
    have hsqrt : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hceil : (⌈2 * Real.sqrt 2 / (κ_sm * ρ)⌉₊ : ℝ) ≤ 4 / (κ_sm * ρ) := by
      have h1 : (⌈2 * Real.sqrt 2 / (κ_sm * ρ)⌉₊ : ℝ) <
          2 * Real.sqrt 2 / (κ_sm * ρ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 * Real.sqrt 2 / (κ_sm * ρ) ≤ 3 / (κ_sm * ρ) :=
        div_le_div_of_nonneg_right (by linarith) hrad_pos.le
      have h3 : (1 : ℝ) ≤ 1 / (κ_sm * ρ) := by
        rw [le_div_iff₀ hrad_pos]
        linarith
      have h4 : 3 / (κ_sm * ρ) + 1 / (κ_sm * ρ) = 4 / (κ_sm * ρ) := by ring
      linarith
    have h1_le : (1 : ℝ) ≤ 4 / (κ_sm * ρ) := by
      rw [le_div_iff₀ hrad_pos]
      linarith
    dsimp only [K]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le h1_le hceil
  have hlogK : Real.log (K : ℝ) ≤ 440 * M * L ^ 2 := by
    have harg_eq : 4 / (κ_sm * ρ) = (19200 * ((Γ.card : ℝ) + 1) * M) * ρ⁻¹ := by
      dsimp only [κ_sm]
      field_simp [hρ0.ne']
      ring
    have hpre_le : 19200 * ((Γ.card : ℝ) + 1) * M ≤ (8 * M) ^ (11 : ℕ) := by
      have h1 : 19200 * ((Γ.card : ℝ) + 1) * M ≤ 19200 * (2000 * M ^ 2 * L ^ 2) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hΓ1_le (by norm_num : (0 : ℝ) ≤ 19200)) hMpos.le
      have h2 : L ^ 2 ≤ (8 * M) ^ 2 := sq_le_sq' (by linarith) hL_le
      have hMpow : M ^ 5 ≤ M ^ 11 := pow_le_pow_right₀ hM1 (by decide)
      calc 19200 * ((Γ.card : ℝ) + 1) * M
        _ ≤ 19200 * (2000 * M ^ 2 * L ^ 2) * M := h1
        _ ≤ 19200 * (2000 * M ^ 2 * (8 * M) ^ 2) * M := by gcongr
        _ = 2457600000 * M ^ 5 := by ring
        _ ≤ 8 ^ (11 : ℕ) * M ^ 11 :=
            mul_le_mul (by norm_num) hMpow (by positivity) (by positivity)
        _ = (8 * M) ^ (11 : ℕ) := by ring
    have hlog_pre : Real.log (19200 * ((Γ.card : ℝ) + 1) * M) ≤ 11 * L := by
      calc Real.log (19200 * ((Γ.card : ℝ) + 1) * M)
        _ ≤ Real.log ((8 * M) ^ (11 : ℕ)) := Real.log_le_log (by positivity) hpre_le
        _ = 11 * L := by rw [Real.log_pow]; norm_num; rfl
    have h11L : 11 * L ≤ 20 * M * L ^ 2 := by nlinarith
    calc Real.log (K : ℝ)
      _ ≤ Real.log (4 / (κ_sm * ρ)) := Real.log_le_log hK_pos hK_le
      _ = Real.log (19200 * ((Γ.card : ℝ) + 1) * M) + Real.log ρ⁻¹ := by
          rw [harg_eq, Real.log_mul (by positivity) (inv_pos.mpr hρ0).ne']
      _ ≤ 11 * L + 420 * M * L ^ 2 := add_le_add hlog_pre hlogρ_le
      _ ≤ 440 * M * L ^ 2 := by linarith
  have hpow_lt : ((K : ℝ) ^ (2 * Γ.card)) < (q : ℝ) := by
    have hlog_pow : Real.log ((K : ℝ) ^ (2 * Γ.card)) < Real.log (q : ℝ) := by
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      have hlogK_nn : 0 ≤ Real.log (K : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (le_max_left 1 _ : 1 ≤ K))
      have hmul_le : 2 * (Γ.card : ℝ) * Real.log (K : ℝ) ≤
          2 * (1920 * M ^ 2 * L ^ 2) * (440 * M * L ^ 2) :=
        mul_le_mul (by linarith) hlogK hlogK_nn (by positivity)
      have hnum : 2 * (1920 * M ^ 2 * L ^ 2) * (440 * M * L ^ 2) = 1689600 * M ^ 3 * L ^ 4 := by
        ring
      have hstrict : 1689600 * M ^ 3 * L ^ 4 < 2000000 * M ^ 3 * L ^ 4 := by
        have : 0 < M ^ 3 * L ^ 4 := by positivity
        linarith
      linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
    calc (K : ℝ) ^ (2 * Γ.card)
      _ = Real.exp (Real.log ((K : ℝ) ^ (2 * Γ.card))) := (Real.exp_log (by positivity)).symm
      _ < Real.exp (Real.log (q : ℝ)) := Real.exp_lt_exp.mpr hlog_pow
      _ = (q : ℝ) := Real.exp_log hq_pos
  have hpig : (q : ℝ) ≤ (K : ℝ) ^ (2 * Γ.card) * ((bohrSet q Γ (κ_sm * ρ)).card : ℝ) := by
    exact_mod_cast card_le_grid_pow_mul_card_bohrSet Γ hrad_pos
  by_contra hle1
  push Not at hle1
  have hle1_r : ((bohrSet q Γ (κ_sm * ρ)).card : ℝ) ≤ 1 := by exact_mod_cast hle1
  have hle_q : (q : ℝ) ≤ (K : ℝ) ^ (2 * Γ.card) := by
    calc (q : ℝ)
      _ ≤ (K : ℝ) ^ (2 * Γ.card) * ((bohrSet q Γ (κ_sm * ρ)).card : ℝ) := hpig
      _ ≤ (K : ℝ) ^ (2 * Γ.card) * 1 := mul_le_mul_of_nonneg_left hle1_r (by positivity)
      _ = (K : ℝ) ^ (2 * Γ.card) := mul_one _
  linarith

private lemma descent_phase_bound {q : ℕ} [NeZero q]
    (Γ U Δ Λ : Finset (ZMod q)) {ρ ρ' M τ : ℝ}
    (hρ0 : 0 < ρ) (hM1 : 1 ≤ M) (hτ_pos : 0 < τ) (hτ_le1 : τ ≤ 1)
    (hreg : ∀ κ : ℝ, 0 < κ → κ ≤ (1000 * ((Γ.card : ℝ) + 1))⁻¹ →
      ((bohrSet q Γ (ρ * (1 + κ)) \ bohrSet q Γ (ρ * (1 - κ))).card : ℝ) ≤
        600 * (Γ.card : ℝ) * κ * ((bohrSet q Γ ρ).card : ℝ))
    (hphase : ∀ r ∈ U, ∀ y ∈ bohrSet q Γ ρ, ‖ZMod.stdAddChar (r * y) - 1‖ ≤ (16 * M)⁻¹)
    (hdecomp : ∀ r ∈ Δ, ∃ (s : ZMod q) (σ : ZMod q → ℤ),
      τ ≤ ‖charAvg (bohrSet q Γ ρ) s‖ ∧
      (∀ a ∈ Λ, σ a = -1 ∨ σ a = 0 ∨ σ a = 1) ∧
      r = s + ∑ a ∈ Λ, (σ a : ZMod q) * a)
    (hρ'_hi : ρ' ≤ min ((τ / (38400 * ((Γ.card : ℝ) + 1) * M)) * ρ)
      (32 * M * ((Λ.card : ℝ) + 1))⁻¹) :
    ∀ r ∈ U ∪ Δ, ∀ y ∈ bohrSet q (Γ ∪ Λ) ρ', ‖ZMod.stdAddChar (r * y) - 1‖ ≤ (16 * M)⁻¹ := by
  have hMpos : 0 < M := by linarith
  set κ_step : ℝ := τ / (38400 * ((Γ.card : ℝ) + 1) * M)
  have hκ_pos : 0 < κ_step := by positivity
  have hκ_reg : κ_step ≤ (1000 * ((Γ.card : ℝ) + 1))⁻¹ := by
    dsimp only [κ_step]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 38400 * ((Γ.card : ℝ) + 1) * M)]
    have h1 : (1000 * ((Γ.card : ℝ) + 1))⁻¹ * (38400 * ((Γ.card : ℝ) + 1) * M) =
        (38400 / 1000) * M := by
      field_simp [(by positivity : (0 : ℝ) < (Γ.card : ℝ) + 1).ne']
    rw [h1]
    nlinarith
  have hκ_le1 : κ_step ≤ 1 :=
    hκ_reg.trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) Γ.card]))
  intro r hrU' y hy
  have hy_κ : y ∈ bohrSet q Γ (κ_step * ρ) :=
    bohrSet_mono Finset.subset_union_left (hρ'_hi.trans (min_le_left _ _)) hy
  have hy_B : y ∈ bohrSet q Γ ρ :=
    bohrSet_mono subset_rfl (mul_le_of_le_one_left hρ0.le hκ_le1) hy_κ
  have hy_Λ : y ∈ bohrSet q Λ (32 * M * ((Λ.card : ℝ) + 1))⁻¹ :=
    bohrSet_mono Finset.subset_union_right (hρ'_hi.trans (min_le_right _ _)) hy
  rcases Finset.mem_union.mp hrU' with hrU | hrΔ
  · exact hphase r hrU y hy_B
  · obtain ⟨s, σ, hs_big, hσ_mem, rfl⟩ := hdecomp r hrΔ
    have hs_phase : ‖ZMod.stdAddChar (s * y) - 1‖ ≤ (32 * M)⁻¹ := by
      have h1 := norm_stdAddChar_sub_one_mul_charAvg_le Γ hρ0 hκ_pos
        (hreg κ_step hκ_pos hκ_reg) s hy_κ
      have h2 : ‖ZMod.stdAddChar (s * y) - 1‖ * τ ≤ 1200 * (Γ.card : ℝ) * κ_step :=
        (mul_le_mul_of_nonneg_left hs_big (norm_nonneg _)).trans h1
      have h3 : 1200 * (Γ.card : ℝ) * κ_step ≤ (32 * M)⁻¹ * τ := by
        dsimp only [κ_step]
        have hden : (0 : ℝ) < 38400 * ((Γ.card : ℝ) + 1) * M := by positivity
        rw [show 1200 * (Γ.card : ℝ) * (τ / (38400 * ((Γ.card : ℝ) + 1) * M)) =
            (1200 * (Γ.card : ℝ) * τ) / (38400 * ((Γ.card : ℝ) + 1) * M) by ring]
        rw [div_le_iff₀ hden]
        have hcancel : (32 * M)⁻¹ * τ * (38400 * ((Γ.card : ℝ) + 1) * M) =
            1200 * ((Γ.card : ℝ) + 1) * τ := by
          field_simp [hMpos.ne']
          ring
        rw [hcancel]
        nlinarith
      exact le_of_mul_le_mul_right (h2.trans h3) hτ_pos
    have hΛ_phase : ‖ZMod.stdAddChar ((∑ a ∈ Λ, (σ a : ZMod q) * a) * y) - 1‖ ≤ (32 * M)⁻¹ := by
      calc ‖ZMod.stdAddChar ((∑ a ∈ Λ, (σ a : ZMod q) * a) * y) - 1‖
        _ ≤ ∑ a ∈ Λ, ‖ZMod.stdAddChar (a * y) - 1‖ := norm_stdAddChar_sum_sub_one_le Λ hσ_mem y
        _ ≤ ∑ _a ∈ Λ, (32 * M * ((Λ.card : ℝ) + 1))⁻¹ :=
            Finset.sum_le_sum fun a ha ↦ mem_bohrSet.mp hy_Λ a ha
        _ = (Λ.card : ℝ) / (32 * M * ((Λ.card : ℝ) + 1)) := by simp [div_eq_mul_inv]
        _ ≤ (32 * M)⁻¹ := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < 32 * M * ((Λ.card : ℝ) + 1))]
            have hcancel : (32 * M)⁻¹ * (32 * M * ((Λ.card : ℝ) + 1)) = (Λ.card : ℝ) + 1 := by
              field_simp [hMpos.ne']
            rw [hcancel]
            linarith
    rw [add_mul]
    calc ‖ZMod.stdAddChar (s * y + (∑ a ∈ Λ, (σ a : ZMod q) * a) * y) - 1‖
      _ ≤ ‖ZMod.stdAddChar (s * y) - 1‖ +
            ‖ZMod.stdAddChar ((∑ a ∈ Λ, (σ a : ZMod q) * a) * y) - 1‖ :=
          norm_stdAddChar_add_sub_one_le _ _
      _ ≤ (32 * M)⁻¹ + (32 * M)⁻¹ := add_le_add hs_phase hΛ_phase
      _ = (16 * M)⁻¹ := by field_simp [hMpos.ne']; ring

private lemma descent_log_radius_bound {q : ℕ}
    (Γ Λ : Finset (ZMod q)) {ρ ρ' M S η τ : ℝ} {J : ℕ}
    (hρ0 : 0 < ρ) (hρ'0 : 0 < ρ') (hM1 : 1 ≤ M) (hS_nn : 0 ≤ S) (hJ_pos : (0 : ℝ) < (J : ℝ))
    (hη_lo : (4 * M)⁻¹ ≤ η) (hη_hi : η ≤ 2) (hτ_pos : 0 < τ)
    (hΓ1_le : (Γ.card : ℝ) + 1 ≤ 2000 * M ^ 2 * (Real.log (8 * M)) ^ 2)
    (hΛ_card : (Λ.card : ℝ) ≤ 40 * Real.log (8 * M) / η ^ 2)
    (hτ_lo : Real.exp (-5 * Real.log (8 * M) / η) ≤ τ)
    (hlogρ : Real.log ρ⁻¹ ≤ 140 * Real.log (8 * M) * (J : ℝ) * S)
    (hρ'_lo : min ((τ / (38400 * ((Γ.card : ℝ) + 1) * M)) * ρ)
      (32 * M * ((Λ.card : ℝ) + 1))⁻¹ / 2 ≤ ρ') :
    Real.log ρ'⁻¹ ≤ 140 * Real.log (8 * M) * (J : ℝ) * (S + 1 / (4 * (J : ℝ) * η)) := by
  set L : ℝ := Real.log (8 * M)
  have hMpos : 0 < M := by linarith
  have hL2 : 2 < L := two_lt_log_eight_mul hM1
  have hL_le : L ≤ 8 * M := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 8 * M)
    linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη_lo
  set κ_step : ℝ := τ / (38400 * ((Γ.card : ℝ) + 1) * M)
  set ρ₀' : ℝ := min (κ_step * ρ) (32 * M * ((Λ.card : ℝ) + 1))⁻¹
  have hρ₀'_pos : 0 < ρ₀' := lt_min (by positivity) (by positivity)
  have hinc_eq : 140 * L * (J : ℝ) * (S + 1 / (4 * (J : ℝ) * η)) =
      140 * L * (J : ℝ) * S + 35 * L / η := by
    field_simp [hJ_pos.ne', hη_pos.ne']
    ring
  rw [hinc_eq]
  have hinv_le : ρ'⁻¹ ≤ 2 * ρ₀'⁻¹ := by
    have h1 : ρ'⁻¹ ≤ (ρ₀' / 2)⁻¹ := inv_anti₀ (by positivity) hρ'_lo
    simpa [inv_div, div_eq_mul_inv, mul_comm] using h1
  rcases le_total (κ_step * ρ) (32 * M * ((Λ.card : ℝ) + 1))⁻¹ with hmin | hmin
  · have hρ₀'_eq : ρ₀' = κ_step * ρ := min_eq_left hmin
    have hpre_le : 76800 * ((Γ.card : ℝ) + 1) * M ≤ (8 * M) ^ (12 : ℕ) := by
      have h1 : 76800 * ((Γ.card : ℝ) + 1) * M ≤ 76800 * (2000 * M ^ 2 * L ^ 2) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hΓ1_le (by norm_num : (0 : ℝ) ≤ 76800)) hMpos.le
      have h2 : L ^ 2 ≤ (8 * M) ^ 2 := sq_le_sq' (by linarith) hL_le
      have hMpow : M ^ 5 ≤ M ^ 12 := pow_le_pow_right₀ hM1 (by decide)
      calc 76800 * ((Γ.card : ℝ) + 1) * M
        _ ≤ 76800 * (2000 * M ^ 2 * L ^ 2) * M := h1
        _ ≤ 76800 * (2000 * M ^ 2 * (8 * M) ^ 2) * M := by gcongr
        _ = 9830400000 * M ^ 5 := by ring
        _ ≤ 8 ^ (12 : ℕ) * M ^ 12 :=
            mul_le_mul (by norm_num) hMpow (by positivity) (by positivity)
        _ = (8 * M) ^ (12 : ℕ) := by ring
    have hlog_pre : Real.log (76800 * ((Γ.card : ℝ) + 1) * M) ≤ 12 * L := by
      calc Real.log (76800 * ((Γ.card : ℝ) + 1) * M)
        _ ≤ Real.log ((8 * M) ^ (12 : ℕ)) := Real.log_le_log (by positivity) hpre_le
        _ = 12 * L := by rw [Real.log_pow]; norm_num; rfl
    have hlog_τ : Real.log τ⁻¹ ≤ 5 * L / η := by
      have hτ_inv : τ⁻¹ ≤ Real.exp (5 * L / η) := by
        have h1 := inv_anti₀ (Real.exp_pos _) hτ_lo
        rwa [← Real.exp_neg, show -(-5 * L / η) = 5 * L / η by ring] at h1
      calc Real.log τ⁻¹
        _ ≤ Real.log (Real.exp (5 * L / η)) := Real.log_le_log (inv_pos.mpr hτ_pos) hτ_inv
        _ = 5 * L / η := Real.log_exp _
    have hprod_eq : 2 * ρ₀'⁻¹ = (76800 * ((Γ.card : ℝ) + 1) * M) * τ⁻¹ * ρ⁻¹ := by
      rw [hρ₀'_eq]
      dsimp only [κ_step]
      field_simp [hτ_pos.ne', hρ0.ne']
      ring
    have hlog_step : Real.log ρ'⁻¹ ≤ Real.log ρ⁻¹ + 12 * L + 5 * L / η := by
      calc Real.log ρ'⁻¹
        _ ≤ Real.log (2 * ρ₀'⁻¹) := Real.log_le_log (inv_pos.mpr hρ'0) hinv_le
        _ = Real.log ((76800 * ((Γ.card : ℝ) + 1) * M) * τ⁻¹) + Real.log ρ⁻¹ := by
            rw [hprod_eq, Real.log_mul (by positivity) (inv_pos.mpr hρ0).ne']
        _ = Real.log (76800 * ((Γ.card : ℝ) + 1) * M) + Real.log τ⁻¹ + Real.log ρ⁻¹ := by
            rw [Real.log_mul (by positivity) (inv_pos.mpr hτ_pos).ne']
        _ ≤ 12 * L + 5 * L / η + Real.log ρ⁻¹ := by linarith
        _ = Real.log ρ⁻¹ + 12 * L + 5 * L / η := by ring
    have h12_le : 12 * L ≤ 24 * L / η := by
      rw [le_div_iff₀ hη_pos]
      nlinarith
    have h29 : 24 * L / η + 5 * L / η ≤ 35 * L / η := by
      have h1 : 24 * L / η + 5 * L / η = 29 * L / η := by ring
      have h2 : 29 * L / η ≤ 35 * L / η := div_le_div_of_nonneg_right (by linarith) hη_pos.le
      linarith
    linarith
  · have hρ₀'_eq : ρ₀' = (32 * M * ((Λ.card : ℝ) + 1))⁻¹ := min_eq_right hmin
    have hinvη : 1 / η ≤ 4 * M := by
      rw [div_le_iff₀ hη_pos]
      have := mul_le_mul_of_nonneg_left hη_lo (by positivity : (0 : ℝ) ≤ 4 * M)
      rw [mul_inv_cancel₀ (by positivity : (4 * M : ℝ) ≠ 0)] at this
      linarith
    have hΛ_M3 : (Λ.card : ℝ) ≤ 5120 * M ^ 3 := by
      have h1 : (1 / η) ^ 2 ≤ (4 * M) ^ 2 :=
        sq_le_sq' (by linarith [div_pos zero_lt_one hη_pos]) hinvη
      calc (Λ.card : ℝ)
        _ ≤ 40 * L / η ^ 2 := hΛ_card
        _ = 40 * L * (1 / η) ^ 2 := by ring
        _ ≤ 40 * (8 * M) * (4 * M) ^ 2 :=
            mul_le_mul (by linarith) h1 (by positivity) (by positivity)
        _ = 5120 * M ^ 3 := by ring
    have hbound_le : 64 * M * ((Λ.card : ℝ) + 1) ≤ (8 * M) ^ (7 : ℕ) := by
      have h1 : (Λ.card : ℝ) + 1 ≤ 5121 * M ^ 3 := by
        have : (1 : ℝ) ≤ M ^ 3 := one_le_pow₀ hM1
        linarith
      have hMpow : M ^ 4 ≤ M ^ 7 := pow_le_pow_right₀ hM1 (by decide)
      calc 64 * M * ((Λ.card : ℝ) + 1)
        _ ≤ 64 * M * (5121 * M ^ 3) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 327744 * M ^ 4 := by ring
        _ ≤ 8 ^ (7 : ℕ) * M ^ 7 :=
            mul_le_mul (by norm_num) hMpow (by positivity) (by positivity)
        _ = (8 * M) ^ (7 : ℕ) := by ring
    have h2ρ₀' : 2 * ρ₀'⁻¹ = 64 * M * ((Λ.card : ℝ) + 1) := by
      rw [hρ₀'_eq, inv_inv]
      ring
    have hlog7 : Real.log ρ'⁻¹ ≤ 7 * L := by
      calc Real.log ρ'⁻¹
        _ ≤ Real.log (2 * ρ₀'⁻¹) := Real.log_le_log (inv_pos.mpr hρ'0) hinv_le
        _ = Real.log (64 * M * ((Λ.card : ℝ) + 1)) := by rw [h2ρ₀']
        _ ≤ Real.log ((8 * M) ^ (7 : ℕ)) := Real.log_le_log (by positivity) hbound_le
        _ = 7 * L := by rw [Real.log_pow]; norm_num; rfl
    have h7_le : 7 * L ≤ 35 * L / η := by
      rw [le_div_iff₀ hη_pos]
      nlinarith
    have hS_term_nn : 0 ≤ 140 * L * (J : ℝ) * S := by positivity
    linarith

private lemma bohr_descent_step {q : ℕ} [Fact q.Prime] {ψ : ZMod q → ℝ}
    (hmean : (∑ ξ : ZMod q, ψ ξ) = 0)
    (hge1 : ∀ ξ : ZMod q, 1 ≤ |ψ ξ|)
    (hlogq : 2000000 * (∑ r : ZMod q, ‖invDFTReal ψ r‖) ^ 3 *
      (Real.log (8 * ∑ r : ZMod q, ‖invDFTReal ψ r‖)) ^ 4 < Real.log (q : ℝ))
    {k : ℕ}
    (st : DescentState q ψ (∑ r : ZMod q, ‖invDFTReal ψ r‖)
      (Real.log (8 * ∑ r : ZMod q, ‖invDFTReal ψ r‖))
      (⌊Real.log (8 * ∑ r : ZMod q, ‖invDFTReal ψ r‖) / Real.log 2⌋₊ + 1) k) :
    Nonempty (DescentState q ψ (∑ r : ZMod q, ‖invDFTReal ψ r‖)
      (Real.log (8 * ∑ r : ZMod q, ‖invDFTReal ψ r‖))
      (⌊Real.log (8 * ∑ r : ZMod q, ‖invDFTReal ψ r‖) / Real.log 2⌋₊ + 1) (k + 1)) := by
  classical
  set M : ℝ := ∑ r : ZMod q, ‖invDFTReal ψ r‖
  set L : ℝ := Real.log (8 * M)
  set J : ℕ := ⌊L / Real.log 2⌋₊ + 1
  have hM1 : 1 ≤ M := (hge1 0).trans (abs_le_sum_norm_invDFTReal ψ 0)
  have hMpos : 0 < M := by linarith
  have hL2 : 2 < L := two_lt_log_eight_mul hM1
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
  have hJ_le : (J : ℝ) ≤ 3 * L := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hfl : (⌊L / Real.log 2⌋₊ : ℝ) ≤ L / Real.log 2 := Nat.floor_le (by positivity)
    have hdiv : L / Real.log 2 ≤ 2 * L := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
      nlinarith
    dsimp only [J]
    push_cast
    linarith
  have hS_nn : 0 ≤ st.S := le_trans (by positivity) st.hS_lo
  have hS_leM : st.S ≤ M :=
    st.hS_hi.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ norm_nonneg _)
  have hΓ_le : (st.Γ.card : ℝ) ≤ 1920 * M ^ 2 * L ^ 2 := by
    have h2 : 640 * L * (J : ℝ) * M * st.S ≤ 640 * L * (3 * L) * M * M := by
      have ha : 0 ≤ 640 * L := by positivity
      have hb : (J : ℝ) * M ≤ (3 * L) * M := mul_le_mul_of_nonneg_right hJ_le hMpos.le
      calc 640 * L * (J : ℝ) * M * st.S
        _ = (640 * L) * ((J : ℝ) * M) * st.S := by ring
        _ ≤ (640 * L) * ((3 * L) * M) * M :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb ha) hS_leM hS_nn (by positivity)
        _ = 640 * L * (3 * L) * M * M := by ring
    linarith [st.hcard]
  have hΓ1_le : (st.Γ.card : ℝ) + 1 ≤ 2000 * M ^ 2 * L ^ 2 := by
    have hM2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM1
    have hL2' : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    have hML : (1 : ℝ) ≤ M ^ 2 * L ^ 2 := one_le_mul_of_one_le_of_one_le hM2 hL2'
    linarith
  have hlogρ_le : Real.log st.ρ⁻¹ ≤ 420 * M * L ^ 2 := by
    have h2 : 140 * L * (J : ℝ) * st.S ≤ 140 * L * (3 * L) * M := by
      have ha : 0 ≤ 140 * L := by positivity
      calc 140 * L * (J : ℝ) * st.S
        _ = (140 * L) * (J : ℝ) * st.S := by ring
        _ ≤ (140 * L) * (3 * L) * M :=
            mul_le_mul (mul_le_mul_of_nonneg_left hJ_le ha) hS_leM hS_nn (by positivity)
        _ = 140 * L * (3 * L) * M := by ring
    linarith [st.hlogρ]
  have hbig : 1 < (bohrSet q st.Γ ((4800 * ((st.Γ.card : ℝ) + 1) * M)⁻¹ * st.ρ)).card :=
    descent_fine_bohr_card_gt_one st.Γ st.hρ0 st.hρ1 hM1 hΓ_le hlogρ_le hlogq
  set B : Finset (ZMod q) := bohrSet q st.Γ st.ρ
  have hBne : B.Nonempty := bohrSet_nonempty st.Γ st.hρ0.le
  obtain ⟨X, hXB, hXne, hXcard, hl1⟩ :=
    exists_pos_subset_of_regular_bohrSet st.Γ st.hρ0 st.hreg hmean hge1 hbig
  obtain ⟨η, hη_lo, hη_hi, hΔ_wt⟩ :=
    exists_dyadic_scale (w := fun r ↦ ‖invDFTReal ψ r‖)
      (d := fun r ↦ ‖charAvg X r - charAvg B r‖)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (fun r ↦ by
        calc ‖charAvg X r - charAvg B r‖
          _ ≤ ‖charAvg X r‖ + ‖charAvg B r‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (norm_charAvg_le_one X r) (norm_charAvg_le_one B r)
          _ = 2 := by norm_num)
      hM1 hl1
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη_lo
  set Δ : Finset (ZMod q) := Finset.univ.filter fun r : ZMod q ↦ η ≤ ‖charAvg X r - charAvg B r‖
  have hdisj : Disjoint st.U Δ := by
    rw [Finset.disjoint_left]
    intro r hrU hrΔ
    have hX1 : ‖charAvg X r - 1‖ ≤ (16 * M)⁻¹ :=
      norm_charAvg_sub_one_le hXne fun y hy ↦ st.hphase r hrU y (hXB hy)
    have hB1 : ‖charAvg B r - 1‖ ≤ (16 * M)⁻¹ :=
      norm_charAvg_sub_one_le hBne fun y hy ↦ st.hphase r hrU y hy
    have hdiff_le : ‖charAvg X r - charAvg B r‖ ≤ (8 * M)⁻¹ := by
      calc ‖charAvg X r - charAvg B r‖
        _ = ‖(charAvg X r - 1) - (charAvg B r - 1)‖ := by congr 1; ring
        _ ≤ ‖charAvg X r - 1‖ + ‖charAvg B r - 1‖ := norm_sub_le _ _
        _ ≤ (16 * M)⁻¹ + (16 * M)⁻¹ := add_le_add hX1 hB1
        _ = (8 * M)⁻¹ := by field_simp [hMpos.ne']; ring
    have hlt : (8 * M)⁻¹ < (4 * M)⁻¹ :=
      inv_strictAnti₀ (by positivity : (0 : ℝ) < 4 * M) (by linarith)
    have hrΔ' : η ≤ ‖charAvg X r - charAvg B r‖ := (Finset.mem_filter.mp hrΔ).2
    linarith
  obtain ⟨Λ, τ, _, hΛ_card, hτ_lo, hτ_pos, hτ_le1, hdecomp⟩ :=
    relative_chang hXB hBne hM1 hXcard hη_pos hη_hi
  let ρ₀' : ℝ :=
    min ((τ / (38400 * ((st.Γ.card : ℝ) + 1) * M)) * st.ρ) (32 * M * ((Λ.card : ℝ) + 1))⁻¹
  have hρ_pos : 0 < st.ρ := st.hρ0
  have hρ₀'_pos : 0 < ρ₀' := lt_min (by positivity) (by positivity)
  obtain ⟨ρ', hρ'_lo, hρ'_hi, hreg'⟩ := exists_regular_bohrSet (st.Γ ∪ Λ) hρ₀'_pos
  have hρ'0 : 0 < ρ' := by linarith
  have hρ'1 : ρ' ≤ 1 := by
    have hle : ρ₀' ≤ 1 :=
      (min_le_right _ _).trans
        (inv_le_one_of_one_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) Λ.card]))
    exact hρ'_hi.trans hle
  have hphase' :=
    descent_phase_bound st.Γ st.U Δ Λ st.hρ0 hM1 hτ_pos hτ_le1 st.hreg st.hphase hdecomp hρ'_hi
  have hS'_lo : ((k + 1 : ℕ) : ℝ) / (8 * (J : ℝ)) ≤ st.S + 1 / (4 * (J : ℝ) * η) := by
    have hstep_ge : 1 / (8 * (J : ℝ)) ≤ 1 / (4 * (J : ℝ) * η) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    push_cast
    rw [add_div]
    linarith [st.hS_lo]
  have hS'_hi : st.S + 1 / (4 * (J : ℝ) * η) ≤ ∑ r ∈ st.U ∪ Δ, ‖invDFTReal ψ r‖ := by
    rw [Finset.sum_union hdisj]
    linarith [st.hS_hi, hΔ_wt]
  have hcard' : ((st.Γ ∪ Λ).card : ℝ) ≤
      640 * L * (J : ℝ) * M * (st.S + 1 / (4 * (J : ℝ) * η)) := by
    have hunion : ((st.Γ ∪ Λ).card : ℝ) ≤ (st.Γ.card : ℝ) + (Λ.card : ℝ) := by
      exact_mod_cast Finset.card_union_le st.Γ Λ
    have hinvη : 1 / η ≤ 4 * M := by
      rw [div_le_iff₀ hη_pos]
      have := mul_le_mul_of_nonneg_left hη_lo (by positivity : (0 : ℝ) ≤ 4 * M)
      rw [mul_inv_cancel₀ (by positivity : (4 * M : ℝ) ≠ 0)] at this
      linarith
    have hΛ_bound : (Λ.card : ℝ) ≤ 640 * L * (J : ℝ) * M * (1 / (4 * (J : ℝ) * η)) := by
      have heq : 640 * L * (J : ℝ) * M * (1 / (4 * (J : ℝ) * η)) = 160 * L * M / η := by
        field_simp [hJ_pos.ne', hη_pos.ne']
        ring
      rw [heq]
      calc (Λ.card : ℝ)
        _ ≤ 40 * L / η ^ 2 := hΛ_card
        _ = (40 * L / η) * (1 / η) := by field_simp [hη_pos.ne']
        _ ≤ (40 * L / η) * (4 * M) := mul_le_mul_of_nonneg_left hinvη (by positivity)
        _ = 160 * L * M / η := by ring
    linarith [st.hcard]
  have hlogρ' :=
    descent_log_radius_bound st.Γ Λ st.hρ0 hρ'0 hM1 hS_nn hJ_pos hη_lo hη_hi hτ_pos
      hΓ1_le hΛ_card hτ_lo st.hlogρ hρ'_lo
  exact ⟨⟨st.Γ ∪ Λ, ρ', st.U ∪ Δ, st.S + 1 / (4 * (J : ℝ) * η),
    hρ'0, hρ'1, hreg', hphase', hS'_lo, hS'_hi, hcard', hlogρ'⟩⟩

/-- **Quantitative Green–Konyagin log-vs-`ℓ¹` bound on prime `ZMod q`**: for every prime `q` and
every real mean-zero `ψ : ZMod q → ℝ` with `|ψ ξ| ≥ 1` everywhere, writing `M` for the `ℓ¹` norm of
`invDFTReal ψ`, we have `Real.log q ≤ 2000000 * M ^ 3 * (Real.log (8 * M)) ^ 4`. -/
theorem log_le_mul_l1_cube_log_pow {q : ℕ} [Fact q.Prime] {ψ : ZMod q → ℝ}
    (hmean : (∑ ξ : ZMod q, ψ ξ) = 0)
    (hge1 : ∀ ξ : ZMod q, 1 ≤ |ψ ξ|) :
    let M := ∑ r : ZMod q, ‖invDFTReal ψ r‖
    Real.log (q : ℝ) ≤ 2000000 * M ^ 3 * (Real.log (8 * M)) ^ 4 := by
  intro M
  by_contra hlt
  push Not at hlt
  set L : ℝ := Real.log (8 * M)
  set J : ℕ := ⌊L / Real.log 2⌋₊ + 1
  have hM1 : 1 ≤ M := (hge1 0).trans (abs_le_sum_norm_invDFTReal ψ 0)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
  have hall : ∀ k : ℕ, Nonempty (DescentState q ψ M L J k) := by
    intro k
    induction k with
    | zero => exact descent_base ψ M L J
    | succ k ih =>
      obtain ⟨st⟩ := ih
      exact bohr_descent_step hmean hge1 hlt st
  let k₀ : ℕ := ⌊8 * (J : ℝ) * M⌋₊ + 1
  obtain ⟨st⟩ := hall k₀
  have hS_leM : st.S ≤ M :=
    st.hS_hi.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ norm_nonneg _)
  have hk₀_gt : 8 * (J : ℝ) * M < (k₀ : ℝ) := by
    dsimp only [k₀]
    push_cast
    exact Nat.lt_floor_add_one _
  have hM_lt : M < (k₀ : ℝ) / (8 * (J : ℝ)) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * (J : ℝ))]
    linarith
  linarith [st.hS_lo]

/-- Complete proof under standard Lean axioms of `ZMod.greenKonyagin_polylog_bound` for every `α <
1 / 3`. -/
theorem greenKonyagin_polylog_bound_proof {α : ℝ} (hα : α < 1 / 3) :
    ∃ C > 0, ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧
      ∀ (q : ℕ) [Fact q.Prime], Q₀ ≤ q →
        ∀ ψ : ZMod q → ℝ,
          (∑ ξ : ZMod q, ψ ξ) = 0 →
          (∀ ξ : ZMod q, 1 ≤ |ψ ξ|) →
          C * (Real.log (q : ℝ)) ^ α ≤
            ∑ x : ZMod q,
              ‖(q : ℂ)⁻¹ * ∑ η : ZMod q, (ψ η : ℂ) * ZMod.stdAddChar (η * x)‖ := by
  by_cases hα0 : α ≤ 0
  · refine ⟨1, zero_lt_one, 3, le_rfl, fun q _ hq3 ψ _ hge1 ↦ ?_⟩
    have hq_exp : Real.exp 1 < (q : ℝ) := by
      have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      linarith [Real.exp_one_lt_d9]
    have hlog_gt1 : 1 < Real.log (q : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < (q : ℝ))]
      exact hq_exp
    have hrpow_le1 : (Real.log (q : ℝ)) ^ α ≤ 1 := by
      calc (Real.log (q : ℝ)) ^ α
        _ ≤ (Real.log (q : ℝ)) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog_gt1.le hα0
        _ = 1 := Real.rpow_zero _
    have hM1 : 1 ≤ ∑ x : ZMod q, ‖invDFTReal ψ x‖ :=
      (hge1 0).trans (abs_le_sum_norm_invDFTReal ψ 0)
    simpa [invDFTReal_apply] using hrpow_le1.trans hM1
  · push Not at hα0
    let δ : ℝ := (1 / α - 3) / 4
    have hinv_gt3 : 3 < 1 / α := by
      rw [lt_div_iff₀ hα0]
      linarith
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have h34δ : 3 + 4 * δ = 1 / α := by dsimp only [δ]; ring
    let K : ℝ := 2000000 * ((8 : ℝ) ^ δ / δ) ^ (4 : ℕ)
    have hK_pos : 0 < K := by positivity
    let C : ℝ := K ^ (-α)
    have hC_pos : 0 < C := Real.rpow_pos_of_pos hK_pos (-α)
    refine ⟨C, hC_pos, 3, le_rfl, fun q _ hq3 ψ hmean hge1 ↦ ?_⟩
    set M : ℝ := ∑ x : ZMod q, ‖invDFTReal ψ x‖
    have hM1 : 1 ≤ M := (hge1 0).trans (abs_le_sum_norm_invDFTReal ψ 0)
    have hMpos : 0 < M := by linarith
    have hlog_bound := log_le_mul_l1_cube_log_pow hmean hge1
    have hlog8M_nn : 0 ≤ Real.log (8 * M) := Real.log_nonneg (by linarith)
    have hlog8M_le : Real.log (8 * M) ≤ ((8 : ℝ) ^ δ / δ) * M ^ δ := by
      calc Real.log (8 * M)
        _ ≤ (8 * M) ^ δ / δ := log_le_rpow_div (by positivity) hδ_pos
        _ = ((8 : ℝ) ^ δ * M ^ δ) / δ := by rw [Real.mul_rpow (by norm_num) hMpos.le]
        _ = ((8 : ℝ) ^ δ / δ) * M ^ δ := by ring
    have hlog4_le : (Real.log (8 * M)) ^ (4 : ℕ) ≤ ((8 : ℝ) ^ δ / δ) ^ (4 : ℕ) * M ^ (4 * δ) := by
      calc (Real.log (8 * M)) ^ (4 : ℕ)
        _ ≤ (((8 : ℝ) ^ δ / δ) * M ^ δ) ^ (4 : ℕ) :=
            pow_le_pow_left₀ hlog8M_nn hlog8M_le 4
        _ = ((8 : ℝ) ^ δ / δ) ^ (4 : ℕ) * (M ^ δ) ^ (4 : ℕ) := mul_pow _ _ 4
        _ = ((8 : ℝ) ^ δ / δ) ^ (4 : ℕ) * M ^ (4 * δ) := by
            congr 1
            rw [← Real.rpow_natCast (M ^ δ) 4, ← Real.rpow_mul hMpos.le]
            congr 1
            norm_num
            ring
    have hlogq_le : Real.log (q : ℝ) ≤ K * M ^ (1 / α) := by
      calc Real.log (q : ℝ)
        _ ≤ 2000000 * M ^ (3 : ℕ) * (Real.log (8 * M)) ^ (4 : ℕ) := hlog_bound
        _ ≤ 2000000 * M ^ (3 : ℕ) * (((8 : ℝ) ^ δ / δ) ^ (4 : ℕ) * M ^ (4 * δ)) :=
            mul_le_mul_of_nonneg_left hlog4_le (by positivity)
        _ = K * (M ^ (3 : ℝ) * M ^ (4 * δ)) := by
            dsimp only [K]
            rw [← Real.rpow_natCast M 3]
            norm_num
            ring
        _ = K * M ^ (1 / α) := by
            rw [← Real.rpow_add hMpos, h34δ]
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hrpow : (Real.log (q : ℝ)) ^ α ≤ K ^ α * M := by
      calc (Real.log (q : ℝ)) ^ α
        _ ≤ (K * M ^ (1 / α)) ^ α := Real.rpow_le_rpow hlogq_nn hlogq_le hα0.le
        _ = K ^ α * (M ^ (1 / α)) ^ α :=
            Real.mul_rpow hK_pos.le (Real.rpow_nonneg hMpos.le _)
        _ = K ^ α * M := by
            rw [← Real.rpow_mul hMpos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    have hfinal : C * (Real.log (q : ℝ)) ^ α ≤ M := by
      calc C * (Real.log (q : ℝ)) ^ α
        _ ≤ C * (K ^ α * M) := mul_le_mul_of_nonneg_left hrpow hC_pos.le
        _ = (K ^ (-α) * K ^ α) * M := by dsimp only [C]; ring
        _ = M := by rw [← Real.rpow_add hK_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    simpa only [M, invDFTReal_apply] using hfinal

end BohrDescent

end ZMod
