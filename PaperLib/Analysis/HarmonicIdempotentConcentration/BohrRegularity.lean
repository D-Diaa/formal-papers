module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Compactness.Compact

/-!
# Chordal Bohr Sets and Bourgain Regularity on `ZMod q`

This module develops chordal Bohr sets on $\mathbb{Z}/q\mathbb{Z}$ ($q \neq 0$), their pigeonhole
cardinality and doubling bounds, and Bourgain's full regularity lemma via a 1D greedy interval
chain covering argument:
1. Elementary real exponential/logarithmic inequalities and unit-circle character Lipschitz bounds.
2. Chordal Bohr sets `ZMod.bohrSet` on `ZMod q`, grid pigeonhole lower bound
   `ZMod.card_le_grid_pow_mul_card_bohrSet`, and uniform doubling bound
   `ZMod.card_bohrSet_le_pow_mul_half`.
3. Greedy 1D interval chain selection and full Bourgain regularity `ZMod.exists_regular_bohrSet`,
   together with translation smoothness for `ZMod.bohrAvg` and Fourier-amplitude phase decay for
   `ZMod.charAvg`.

## Main declarations

- `ZMod.bohrSet`, `ZMod.bohrAvg`, `ZMod.charAvg`
- `ZMod.card_le_grid_pow_mul_card_bohrSet`, `ZMod.card_bohrSet_le_pow_mul_half`
- `ZMod.exists_regular_bohrSet`, `ZMod.abs_bohrAvg_add_sub_le`,
  `ZMod.norm_stdAddChar_sub_one_mul_charAvg_le`
-/

@[expose] public section

namespace ZMod

section ElementaryBounds

/-- For every `u ∈ [-1/2, 1/2]`, `Real.exp (u - 2 * u ^ 2) ≤ 1 + u`. -/
theorem exp_sub_two_mul_sq_le_one_add {u : ℝ} (hu1 : -(1 / 2 : ℝ) ≤ u) :
    Real.exp (u - 2 * u ^ 2) ≤ 1 + u := by
  have hpos : 0 < 1 + u := by linarith
  have hlog_inv : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog_inv
  have hdiv : u / (1 + u) ≤ Real.log (1 + u) := by
    have heq : 1 - (1 + u)⁻¹ = u / (1 + u) := by
      field_simp [hpos.ne']
      ring
    linarith
  have hpoly : u - 2 * u ^ 2 ≤ u / (1 + u) := by
    rw [le_div_iff₀ hpos]
    have h1 : 0 ≤ 1 + 2 * u := by linarith
    have h2 : 0 ≤ u ^ 2 * (1 + 2 * u) := mul_nonneg (sq_nonneg u) h1
    nlinarith
  calc Real.exp (u - 2 * u ^ 2)
    _ ≤ Real.exp (Real.log (1 + u)) := Real.exp_le_exp.mpr (hpoly.trans hdiv)
    _ = 1 + u := Real.exp_log hpos

/-- For every `0 ≤ x ≤ 1/2`, `Real.exp x ≤ 1 + 2 * x`. -/
theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have hneg : 1 - x ≤ Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x)
    linarith
  rw [Real.exp_neg] at hneg
  have hexp_le : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x)]
    exact inv_anti₀ hpos hneg
  have hinv_le : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith
  exact hexp_le.trans hinv_le

/-- For every `x > 0` and `δ > 0`, `Real.log x ≤ x ^ δ / δ`. -/
theorem log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  rw [le_div_iff₀ hδ, mul_comm, ← Real.log_rpow hx]
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  linarith

/-- Numerical bound `Real.log 36 < 4`. -/
theorem log_thirty_six_lt_four : Real.log (36 : ℝ) < 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (5 / 2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h4 : (5 / 2 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at h4
  norm_num at h4 ⊢
  linarith

/-- Conjugation symmetry of `ZMod.stdAddChar` under negation. -/
theorem stdAddChar_neg_eq_conj {q : ℕ} [NeZero q] (z : ZMod q) :
    ZMod.stdAddChar (-z) = starRingEnd ℂ (ZMod.stdAddChar z) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

/-- Distance to `1` of `ZMod.stdAddChar` is invariant under negation. -/
theorem norm_stdAddChar_neg_sub_one {q : ℕ} [NeZero q] (z : ZMod q) :
    ‖ZMod.stdAddChar (-z) - 1‖ = ‖ZMod.stdAddChar z - 1‖ := by
  calc ‖ZMod.stdAddChar (-z) - 1‖
    _ = ‖starRingEnd ℂ (ZMod.stdAddChar z - 1)‖ := by
        rw [stdAddChar_neg_eq_conj, map_sub, map_one]
    _ = ‖ZMod.stdAddChar z - 1‖ := RCLike.norm_conj _

/-- Triangle-inequality phase bound on the unit circle: if `‖u‖ = 1`, then
`‖u * v - 1‖ ≤ ‖u - 1‖ + ‖v - 1‖`. -/
theorem norm_mul_sub_one_le {u v : ℂ} (hu : ‖u‖ = 1) :
    ‖u * v - 1‖ ≤ ‖u - 1‖ + ‖v - 1‖ := by
  calc ‖u * v - 1‖
    _ = ‖u * (v - 1) + (u - 1)‖ := by congr 1; ring
    _ ≤ ‖u * (v - 1)‖ + ‖u - 1‖ := norm_add_le _ _
    _ = ‖v - 1‖ + ‖u - 1‖ := by rw [norm_mul, hu, one_mul]
    _ = ‖u - 1‖ + ‖v - 1‖ := add_comm _ _

/-- Subadditivity of `z ↦ ‖ZMod.stdAddChar z - 1‖`. -/
theorem norm_stdAddChar_add_sub_one_le {q : ℕ} [NeZero q] (a b : ZMod q) :
    ‖ZMod.stdAddChar (a + b) - 1‖ ≤
      ‖ZMod.stdAddChar a - 1‖ + ‖ZMod.stdAddChar b - 1‖ := by
  rw [ZMod.stdAddChar.map_add_eq_mul]
  exact norm_mul_sub_one_le (by rw [ZMod.stdAddChar_apply, Circle.norm_coe])

/-- Sign-coefficient bound for `ZMod.stdAddChar` at `ε ∈ {-1, 0, 1}`. -/
theorem norm_stdAddChar_intCast_mul_sub_one_le {q : ℕ} [NeZero q] {ε : ℤ}
    (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) (z : ZMod q) :
    ‖ZMod.stdAddChar ((ε : ZMod q) * z) - 1‖ ≤ ‖ZMod.stdAddChar z - 1‖ := by
  rcases hε with rfl | rfl | rfl
  · simp [norm_stdAddChar_neg_sub_one]
  · simp
  · simp

/-- `{-1, 0, 1}`-linear combination phase bound for `ZMod.stdAddChar`. -/
theorem norm_stdAddChar_sum_sub_one_le {q : ℕ} [NeZero q] (Λ : Finset (ZMod q))
    {σ : ZMod q → ℤ} (hσ : ∀ r ∈ Λ, σ r = -1 ∨ σ r = 0 ∨ σ r = 1) (y : ZMod q) :
    ‖ZMod.stdAddChar ((∑ r ∈ Λ, (σ r : ZMod q) * r) * y) - 1‖ ≤
      ∑ r ∈ Λ, ‖ZMod.stdAddChar (r * y) - 1‖ := by
  classical
  induction Λ using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_mul, Finset.sum_insert ha]
    have h1 := norm_stdAddChar_add_sub_one_le ((σ a : ZMod q) * a * y)
      ((∑ r ∈ s, (σ r : ZMod q) * r) * y)
    have h2 : ‖ZMod.stdAddChar ((σ a : ZMod q) * a * y) - 1‖ ≤ ‖ZMod.stdAddChar (a * y) - 1‖ := by
      rw [mul_assoc]
      exact norm_stdAddChar_intCast_mul_sub_one_le (hσ a (Finset.mem_insert_self a s)) (a * y)
    have h3 := ih fun r hr ↦ hσ r (Finset.mem_insert_of_mem hr)
    linarith

end ElementaryBounds

section BohrSetDefs

/-- The chordal Bohr set `{x : ZMod q | ∀ r ∈ Γ, ‖stdAddChar (r * x) - 1‖ ≤ ρ}` on `ZMod q`. -/
noncomputable def bohrSet (q : ℕ) [NeZero q] (Γ : Finset (ZMod q)) (ρ : ℝ) : Finset (ZMod q) :=
  Finset.univ.filter fun x ↦ ∀ r ∈ Γ, ‖ZMod.stdAddChar (r * x) - 1‖ ≤ ρ

@[simp]
lemma mem_bohrSet {q : ℕ} [NeZero q] {Γ : Finset (ZMod q)} {ρ : ℝ} {x : ZMod q} :
    x ∈ bohrSet q Γ ρ ↔ ∀ r ∈ Γ, ‖ZMod.stdAddChar (r * x) - 1‖ ≤ ρ := by
  simp [bohrSet]

@[simp]
lemma bohrSet_empty {q : ℕ} [NeZero q] {ρ : ℝ} :
    bohrSet q ∅ ρ = Finset.univ := by
  ext x; simp

lemma zero_mem_bohrSet {q : ℕ} [NeZero q] (Γ : Finset (ZMod q)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : ZMod q) ∈ bohrSet q Γ ρ := by
  simp [hρ]

lemma bohrSet_nonempty {q : ℕ} [NeZero q] (Γ : Finset (ZMod q)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (bohrSet q Γ ρ).Nonempty :=
  ⟨0, zero_mem_bohrSet Γ hρ⟩

lemma neg_mem_bohrSet {q : ℕ} [NeZero q] {Γ : Finset (ZMod q)} {ρ : ℝ} {x : ZMod q}
    (hx : x ∈ bohrSet q Γ ρ) : -x ∈ bohrSet q Γ ρ := by
  rw [mem_bohrSet] at hx ⊢
  intro r hr
  rw [mul_neg, norm_stdAddChar_neg_sub_one]
  exact hx r hr

lemma bohrSet_mono {q : ℕ} [NeZero q] {Γ₁ Γ₂ : Finset (ZMod q)} {ρ₁ ρ₂ : ℝ}
    (hΓ : Γ₁ ⊆ Γ₂) (hρ : ρ₁ ≤ ρ₂) :
    bohrSet q Γ₂ ρ₁ ⊆ bohrSet q Γ₁ ρ₂ := fun _ hx ↦
  mem_bohrSet.mpr fun r hr ↦ (mem_bohrSet.mp hx r (hΓ hr)).trans hρ

lemma add_mem_bohrSet {q : ℕ} [NeZero q] {Γ : Finset (ZMod q)} {ρ₁ ρ₂ : ℝ} {x y : ZMod q}
    (hx : x ∈ bohrSet q Γ ρ₁) (hy : y ∈ bohrSet q Γ ρ₂) :
    x + y ∈ bohrSet q Γ (ρ₁ + ρ₂) := by
  rw [mem_bohrSet] at hx hy ⊢
  intro r hr
  rw [mul_add]
  exact (norm_stdAddChar_add_sub_one_le (r * x) (r * y)).trans (add_le_add (hx r hr) (hy r hr))

/-- Spatial average of a real-valued function `ψ` over a translate `ξ + B` of a finset `B`. -/
noncomputable def bohrAvg {q : ℕ} (B : Finset (ZMod q)) (ψ : ZMod q → ℝ) (ξ : ZMod q) : ℝ :=
  (B.card : ℝ)⁻¹ * ∑ y ∈ B, ψ (ξ + y)

@[simp]
lemma bohrAvg_apply {q : ℕ} (B : Finset (ZMod q)) (ψ : ZMod q → ℝ) (ξ : ZMod q) :
    bohrAvg B ψ ξ = (B.card : ℝ)⁻¹ * ∑ y ∈ B, ψ (ξ + y) := rfl

/-- Normalized character average `|B|⁻¹ ∑_{y ∈ B} stdAddChar (-(r * y))` of a finset `B`. -/
noncomputable def charAvg {q : ℕ} [NeZero q] (B : Finset (ZMod q)) (r : ZMod q) : ℂ :=
  (B.card : ℂ)⁻¹ * ∑ y ∈ B, ZMod.stdAddChar (-(r * y))

@[simp]
lemma charAvg_apply {q : ℕ} [NeZero q] (B : Finset (ZMod q)) (r : ZMod q) :
    charAvg B r = (B.card : ℂ)⁻¹ * ∑ y ∈ B, ZMod.stdAddChar (-(r * y)) := rfl

lemma charAvg_zero {q : ℕ} [NeZero q] {B : Finset (ZMod q)} (hB : B.Nonempty) :
    charAvg B 0 = 1 := by
  have hne : (B.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  simp [charAvg, hne]

lemma norm_charAvg_le_one {q : ℕ} [NeZero q] (B : Finset (ZMod q)) (r : ZMod q) :
    ‖charAvg B r‖ ≤ 1 := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  have hpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  rw [charAvg_apply, norm_mul, norm_inv, Complex.norm_natCast]
  calc (B.card : ℝ)⁻¹ * ‖∑ y ∈ B, ZMod.stdAddChar (-(r * y))‖
    _ ≤ (B.card : ℝ)⁻¹ * ∑ y ∈ B, ‖ZMod.stdAddChar (-(r * y))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
    _ = (B.card : ℝ)⁻¹ * (B.card : ℝ) := by
        congr 1
        simp [ZMod.stdAddChar_apply]
    _ = 1 := inv_mul_cancel₀ hpos.ne'

lemma charAvg_neg {q : ℕ} [NeZero q] (B : Finset (ZMod q)) (r : ZMod q) :
    charAvg B (-r) = starRingEnd ℂ (charAvg B r) := by
  rw [charAvg_apply, charAvg_apply, map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [neg_mul, neg_neg, ← stdAddChar_neg_eq_conj, neg_neg]

lemma norm_charAvg_neg {q : ℕ} [NeZero q] (B : Finset (ZMod q)) (r : ZMod q) :
    ‖charAvg B (-r)‖ = ‖charAvg B r‖ := by
  rw [charAvg_neg, RCLike.norm_conj]

end BohrSetDefs

section BohrPigeonhole

private lemma card_le_card_mul_bohrSet_of_sig {q : ℕ} [NeZero q] {α : Type*} [Fintype α]
    (S : Finset (ZMod q)) (Γ : Finset (ZMod q)) (ρ : ℝ) (f : ZMod q → α)
    (hf : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x - y ∈ bohrSet q Γ ρ) :
    S.card ≤ Fintype.card α * (bohrSet q Γ ρ).card := by
  classical
  have hpart : S.card = ∑ a : α, (S.filter fun x ↦ f x = a).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  rw [hpart]
  calc ∑ a : α, (S.filter fun x ↦ f x = a).card
    _ ≤ ∑ _a : α, (bohrSet q Γ ρ).card := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rcases (S.filter fun x ↦ f x = a).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
        · simp [hemp]
        · have hx₀' := Finset.mem_filter.mp hx₀
          refine Finset.card_le_card_of_injOn (fun x ↦ x - x₀) (fun x hx ↦ ?_)
            (fun x₁ _ x₂ _ hsub ↦ sub_left_injective hsub)
          simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
          exact hf x hx.1 x₀ hx₀'.1 (hx.2.trans hx₀'.2.symm)
    _ = Fintype.card α * (bohrSet q Γ ρ).card := by simp

private noncomputable def gridBin (K : ℕ) (hK : 0 < K) (t : ℝ) : Fin K :=
  ⟨min (K - 1) ⌊(t + 1) * (K : ℝ) / 2⌋₊,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hK Nat.zero_lt_one)⟩

private lemma abs_sub_le_of_gridBin_eq {K : ℕ} (hK : 0 < K) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1)
    (heq : gridBin K hK t₁ = gridBin K hK t₂) :
    |t₁ - t₂| ≤ 2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  set i := (gridBin K hK t₁).1
  have hbin : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (gridBin K hK t).1 = i →
      (i : ℝ) ≤ (t + 1) * K / 2 ∧ (t + 1) * K / 2 ≤ (i : ℝ) + 1 := by
    intro t ht hti
    have hnn : 0 ≤ (t + 1) * K / 2 := by
      have : 0 ≤ t + 1 := by linarith [ht.1]
      positivity
    have htop : (t + 1) * K / 2 ≤ K := by
      have : t + 1 ≤ 2 := by linarith [ht.2]
      calc (t + 1) * K / 2 ≤ 2 * K / 2 := by gcongr
        _ = K := by ring
    dsimp [gridBin] at hti
    set n := ⌊(t + 1) * (K : ℝ) / 2⌋₊
    rcases le_total (K - 1) n with hkn | hnk
    · have hi_eq : K - 1 = i := by simpa [min_eq_left hkn] using hti
      have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub hK, Nat.cast_one]
      constructor
      · have hle : ((K - 1 : ℕ) : ℝ) ≤ (t + 1) * K / 2 :=
          (Nat.cast_le.mpr hkn).trans (Nat.floor_le hnn)
        rwa [hi_eq] at hle
      · rw [← hi_eq, hcast]
        linarith
    · have hi_eq : n = i := by simpa [min_eq_right hnk] using hti
      rw [← hi_eq]
      exact ⟨Nat.floor_le hnn, (Nat.lt_floor_add_one _).le⟩
  obtain ⟨hl₁, hu₁⟩ := hbin t₁ ht₁ rfl
  obtain ⟨hl₂, hu₂⟩ := hbin t₂ ht₂ (congr_arg Fin.val heq.symm)
  have hdiff : |(t₁ - t₂) * K| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hKpos] at hdiff
  rwa [le_div_iff₀ hKpos]

private lemma norm_stdAddChar_sub_eq_sub_one {q : ℕ} [NeZero q] (r x y : ZMod q) :
    ‖ZMod.stdAddChar (r * (x - y)) - 1‖ = ‖ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)‖ := by
  have hy1 : ‖ZMod.stdAddChar (r * y)‖ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  calc ‖ZMod.stdAddChar (r * (x - y)) - 1‖
    _ = ‖ZMod.stdAddChar (r * y)‖ * ‖ZMod.stdAddChar (r * (x - y)) - 1‖ := by rw [hy1, one_mul]
    _ = ‖ZMod.stdAddChar (r * y) * (ZMod.stdAddChar (r * (x - y)) - 1)‖ := (norm_mul _ _).symm
    _ = ‖ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)‖ := by
        congr 1
        rw [mul_sub, mul_one, ← ZMod.stdAddChar.map_add_eq_mul]
        congr 2
        ring

/-- **Grid pigeonhole density bound for Bohr sets on `ZMod q`**: for every `0 < ρ` and `Γ`,
`q ≤ (max 1 ⌈2 * √2 / ρ⌉₊) ^ (2 * Γ.card) * (bohrSet q Γ ρ).card`. -/
theorem card_le_grid_pow_mul_card_bohrSet {q : ℕ} [NeZero q] (Γ : Finset (ZMod q))
    {ρ : ℝ} (hρ : 0 < ρ) :
    q ≤ (max 1 ⌈2 * Real.sqrt 2 / ρ⌉₊) ^ (2 * Γ.card) * (bohrSet q Γ ρ).card := by
  classical
  set K : ℕ := max 1 ⌈2 * Real.sqrt 2 / ρ⌉₊
  have hK : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hK_ge : 2 * Real.sqrt 2 / ρ ≤ K :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hrad : 2 * Real.sqrt 2 / K ≤ ρ := by
    rw [div_le_iff₀ hKpos]
    have := (div_le_iff₀ hρ).mp hK_ge
    linarith
  let c : ℂ → Fin K × Fin K := fun z ↦ (gridBin K hK z.re, gridBin K hK z.im)
  let C : ZMod q → (Γ → Fin K × Fin K) := fun x r ↦ c (ZMod.stdAddChar (r.1 * x))
  have hcard : Fintype.card (Γ → Fin K × Fin K) = K ^ (2 * Γ.card) := by
    simp [pow_mul, sq]
  refine le_trans (by simp [ZMod.card] : q ≤ (Finset.univ : Finset (ZMod q)).card) ?_
  rw [← hcard]
  refine card_le_card_mul_bohrSet_of_sig Finset.univ Γ ρ C fun x _ y _ hxy ↦ ?_
  rw [mem_bohrSet]
  intro r hr
  have hc : c (ZMod.stdAddChar (r * x)) = c (ZMod.stdAddChar (r * y)) := congr_fun hxy ⟨r, hr⟩
  have hre_mem : ∀ z : ZMod q, (ZMod.stdAddChar z).re ∈ Set.Icc (-1 : ℝ) 1 := fun z ↦ by
    have h := Complex.abs_re_le_norm (ZMod.stdAddChar z)
    rw [ZMod.stdAddChar_apply, Circle.norm_coe] at h
    exact abs_le.mp h
  have him_mem : ∀ z : ZMod q, (ZMod.stdAddChar z).im ∈ Set.Icc (-1 : ℝ) 1 := fun z ↦ by
    have h := Complex.abs_im_le_norm (ZMod.stdAddChar z)
    rw [ZMod.stdAddChar_apply, Circle.norm_coe] at h
    exact abs_le.mp h
  have hre_diff : |(ZMod.stdAddChar (r * x)).re - (ZMod.stdAddChar (r * y)).re| ≤ 2 / K :=
    abs_sub_le_of_gridBin_eq hK (hre_mem _) (hre_mem _) (Prod.ext_iff.mp hc).1
  have him_diff : |(ZMod.stdAddChar (r * x)).im - (ZMod.stdAddChar (r * y)).im| ≤ 2 / K :=
    abs_sub_le_of_gridBin_eq hK (him_mem _) (him_mem _) (Prod.ext_iff.mp hc).2
  rw [norm_stdAddChar_sub_eq_sub_one]
  have hsq : ‖ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)‖ ^ 2 ≤
      (2 * Real.sqrt 2 / K) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre_sq : ((ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)).re) ^ 2 ≤
        (2 / (K : ℝ)) ^ 2 := by
      rw [Complex.sub_re, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg ((ZMod.stdAddChar (r * x)).re -
        (ZMod.stdAddChar (r * y)).re)]) hre_diff
    have him_sq : ((ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)).im) ^ 2 ≤
        (2 / (K : ℝ)) ^ 2 := by
      rw [Complex.sub_im, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg ((ZMod.stdAddChar (r * x)).im -
        (ZMod.stdAddChar (r * y)).im)]) him_diff
    have hrhs : (2 * Real.sqrt 2 / (K : ℝ)) ^ 2 = (2 / (K : ℝ)) ^ 2 + (2 / (K : ℝ)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [hrhs, ← sq ((ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)).re),
      ← sq ((ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)).im)]
    linarith
  have hle_grid : ‖ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)‖ ≤ 2 * Real.sqrt 2 / K := by
    have hpos_rhs : 0 ≤ 2 * Real.sqrt 2 / (K : ℝ) := by positivity
    nlinarith [norm_nonneg (ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y))]
  exact hle_grid.trans hrad

/-- **Uniform doubling bound for Bohr sets on `ZMod q`**: for every `0 < ρ` and `Γ`,
`(bohrSet q Γ ρ).card ≤ 36 ^ Γ.card * (bohrSet q Γ (ρ / 2)).card`. -/
theorem card_bohrSet_le_pow_mul_half {q : ℕ} [NeZero q] (Γ : Finset (ZMod q))
    {ρ : ℝ} (hρ : 0 < ρ) :
    (bohrSet q Γ ρ).card ≤ 36 ^ Γ.card * (bohrSet q Γ (ρ / 2)).card := by
  classical
  have h6 : 0 < (6 : ℕ) := by norm_num
  let c : ℂ → Fin 6 × Fin 6 := fun z ↦
    (gridBin 6 h6 (z.re / ρ), gridBin 6 h6 (z.im / ρ))
  let C : ZMod q → (Γ → Fin 6 × Fin 6) := fun x r ↦ c (ZMod.stdAddChar (r.1 * x) - 1)
  have hcard : Fintype.card (Γ → Fin 6 × Fin 6) = 36 ^ Γ.card := by
    simp
  rw [← hcard]
  refine card_le_card_mul_bohrSet_of_sig (bohrSet q Γ ρ) Γ (ρ / 2) C fun x hx y hy hxy ↦ ?_
  rw [mem_bohrSet] at hx hy ⊢
  intro r hr
  have hc : c (ZMod.stdAddChar (r * x) - 1) = c (ZMod.stdAddChar (r * y) - 1) :=
    congr_fun hxy ⟨r, hr⟩
  have hmem_re : ∀ u : ZMod q, ‖ZMod.stdAddChar (r * u) - 1‖ ≤ ρ →
      (ZMod.stdAddChar (r * u) - 1).re / ρ ∈ Set.Icc (-1 : ℝ) 1 := fun u hu ↦ by
    have habs : |(ZMod.stdAddChar (r * u) - 1).re| ≤ ρ :=
      (Complex.abs_re_le_norm _).trans hu
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hρ]
    exact (div_le_one hρ).mpr habs
  have hmem_im : ∀ u : ZMod q, ‖ZMod.stdAddChar (r * u) - 1‖ ≤ ρ →
      (ZMod.stdAddChar (r * u) - 1).im / ρ ∈ Set.Icc (-1 : ℝ) 1 := fun u hu ↦ by
    have habs : |(ZMod.stdAddChar (r * u) - 1).im| ≤ ρ :=
      (Complex.abs_im_le_norm _).trans hu
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hρ]
    exact (div_le_one hρ).mpr habs
  have hre_div := abs_sub_le_of_gridBin_eq h6 (hmem_re x (hx r hr)) (hmem_re y (hy r hr))
    (Prod.ext_iff.mp hc).1
  have him_div := abs_sub_le_of_gridBin_eq h6 (hmem_im x (hx r hr)) (hmem_im y (hy r hr))
    (Prod.ext_iff.mp hc).2
  have hre_diff : |(ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)).re| ≤ ρ / 3 := by
    have hsub : (ZMod.stdAddChar (r * x) - 1).re / ρ - (ZMod.stdAddChar (r * y) - 1).re / ρ =
        (ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)).re / ρ := by
      simp [sub_div]
    rw [hsub, abs_div, abs_of_pos hρ, div_le_iff₀ hρ] at hre_div
    rw [Complex.sub_re]
    norm_num at hre_div
    linarith
  have him_diff : |(ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)).im| ≤ ρ / 3 := by
    have hsub : (ZMod.stdAddChar (r * x) - 1).im / ρ - (ZMod.stdAddChar (r * y) - 1).im / ρ =
        (ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)).im / ρ := by
      simp [sub_div]
    rw [hsub, abs_div, abs_of_pos hρ, div_le_iff₀ hρ] at him_div
    rw [Complex.sub_im]
    norm_num at him_div
    linarith
  rw [norm_stdAddChar_sub_eq_sub_one]
  have hsq : ‖ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)‖ ^ 2 ≤ (ρ / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : ((ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)).re) ^ 2 ≤ (ρ / 3) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg ((ZMod.stdAddChar (r * x) -
        ZMod.stdAddChar (r * y)).re)]) hre_diff
    have h2 : ((ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)).im) ^ 2 ≤ (ρ / 3) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg ((ZMod.stdAddChar (r * x) -
        ZMod.stdAddChar (r * y)).im)]) him_diff
    rw [← sq ((ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)).re),
      ← sq ((ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y)).im)]
    nlinarith
  nlinarith [norm_nonneg (ZMod.stdAddChar (r * x) - ZMod.stdAddChar (r * y))]

end BohrPigeonhole

section BourgainRegularity

private lemma sum_monotone_disjoint_list {F : ℝ → ℝ} (hF : Monotone F) :
    ∀ (l : List (ℝ × ℝ)) (lo hi : ℝ),
      (∀ p ∈ l, lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ hi) →
      l.Pairwise (fun p q ↦ p.2 ≤ q.1) →
      lo ≤ hi →
      (l.map fun p ↦ F p.2 - F p.1).sum ≤ F hi - F lo
  | [], lo, hi, _, _, hle => by
      simp only [List.map_nil, List.sum_nil, sub_nonneg]
      exact hF hle
  | p :: rest, lo, hi, hmem, hpw, _ => by
      simp only [List.map_cons, List.sum_cons]
      have hp := hmem p (List.mem_cons_self)
      have hpw_cons := List.pairwise_cons.mp hpw
      have hrest := sum_monotone_disjoint_list hF rest p.2 hi
        (fun q hq ↦ ⟨hpw_cons.1 q hq, (hmem q (List.mem_cons_of_mem p hq)).2⟩)
        hpw_cons.2 hp.2.2
      have hlo : F lo ≤ F p.1 := hF hp.1
      linarith

private lemma exists_two_disjoint_lists_of_cover_aux (S : Finset (ℝ × ℝ))
    (hS : ∀ p ∈ S, p.1 < p.2) :
    ∀ (n : ℕ) (prev cur R : ℝ),
      (S.filter fun p ↦ cur < p.2).card ≤ n →
      prev ≤ cur →
      cur ≤ R →
      (∀ x ∈ Set.Icc cur R, ∃ p ∈ S, p.1 < x ∧ x < p.2) →
      (∀ p ∈ S, cur < p.2 → prev ≤ p.1) →
      ∃ l₁ l₂ : List (ℝ × ℝ),
        (∀ p ∈ l₁, p ∈ S) ∧ (∀ p ∈ l₂, p ∈ S) ∧
        (∀ p ∈ l₁, prev ≤ p.1) ∧ (∀ p ∈ l₂, cur ≤ p.1) ∧
        l₁.Pairwise (fun p q ↦ p.2 ≤ q.1) ∧ l₂.Pairwise (fun p q ↦ p.2 ≤ q.1) ∧
        R - cur < (l₁.map fun p ↦ p.2 - p.1).sum + (l₂.map fun p ↦ p.2 - p.1).sum
  | 0, prev, cur, R, hcard, _, hcurR, hcov, _ => by
      obtain ⟨p, hpS, _, hcurp⟩ := hcov cur ⟨le_rfl, hcurR⟩
      have hmem : p ∈ S.filter fun q ↦ cur < q.2 := Finset.mem_filter.mpr ⟨hpS, hcurp⟩
      have hpos : 0 < (S.filter fun q ↦ cur < q.2).card := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
  | n + 1, prev, cur, R, hcard, hpc, hcurR, hcov, hprev => by
      let T : Finset (ℝ × ℝ) := S.filter fun p ↦ p.1 < cur ∧ cur < p.2
      have hT_ne : T.Nonempty := by
        obtain ⟨p, hpS, hp1, hp2⟩ := hcov cur ⟨le_rfl, hcurR⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨hpS, hp1, hp2⟩⟩
      obtain ⟨p₀, hp₀T, hp₀max⟩ := Finset.exists_max_image T Prod.snd hT_ne
      have hp₀S : p₀ ∈ S := (Finset.mem_filter.mp hp₀T).1
      have hp₀1 : p₀.1 < cur := (Finset.mem_filter.mp hp₀T).2.1
      have hp₀2 : cur < p₀.2 := (Finset.mem_filter.mp hp₀T).2.2
      have hp₀prev : prev ≤ p₀.1 := hprev p₀ hp₀S hp₀2
      by_cases hR : R < p₀.2
      · refine ⟨[p₀], [], by simp [hp₀S], by simp, by simp [hp₀prev], by simp,
          by simp, by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        linarith
      · push Not at hR
        have hssub : (S.filter fun p ↦ p₀.2 < p.2) ⊂ (S.filter fun p ↦ cur < p.2) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩
          · rw [Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, hp₀2.trans hp.2⟩
          · have hmem : p₀ ∈ S.filter fun p ↦ cur < p.2 := Finset.mem_filter.mpr ⟨hp₀S, hp₀2⟩
            rw [← heq, Finset.mem_filter] at hmem
            exact lt_irrefl _ hmem.2
        have hcard' : (S.filter fun p ↦ p₀.2 < p.2).card ≤ n := by
          have hlt := Finset.card_lt_card hssub
          omega
        have hcov' : ∀ x ∈ Set.Icc p₀.2 R, ∃ p ∈ S, p.1 < x ∧ x < p.2 := fun x hx ↦
          hcov x ⟨hp₀2.le.trans hx.1, hx.2⟩
        have hprev' : ∀ p ∈ S, p₀.2 < p.2 → cur ≤ p.1 := fun p hpS hp2 ↦ by
          by_contra hlt
          push Not at hlt
          have hpT : p ∈ T := Finset.mem_filter.mpr ⟨hpS, hlt, hp₀2.trans hp2⟩
          have hle := hp₀max p hpT
          linarith
        obtain ⟨l₁', l₂', hl₁'S, hl₂'S, hl₁'lb, hl₂'lb, hl₁'pw, hl₂'pw, hsum'⟩ :=
          exists_two_disjoint_lists_of_cover_aux S hS n cur p₀.2 R hcard' hp₀2.le hR hcov' hprev'
        refine ⟨p₀ :: l₂', l₁', ?_, hl₁'S, ?_, hl₁'lb, ?_, hl₁'pw, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hp₀S
          · exact hl₂'S p hp'
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hp₀prev
          · exact hpc.trans (hp₀2.le.trans (hl₂'lb p hp'))
        · exact List.pairwise_cons.mpr ⟨fun q hq ↦ hl₂'lb q hq, hl₂'pw⟩
        · simp only [List.map_cons, List.sum_cons]
          linarith

private lemma exists_regular_point_of_monotone {F : ℝ → ℝ} (hF : Monotone F) {D : ℝ} (hD : 0 < D)
    (hFD : F 1 - F 0 ≤ D) :
    ∃ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      ∀ h : ℝ, 0 < h → h ≤ 1 / 4 → F (t + h) - F (t - h) ≤ 24 * D * h := by
  by_contra hno
  push Not at hno
  have hopen : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 4 ∧ 24 * D * h < F (t + h) - F (t - h) := hno
  let U : Set.Icc (1 / 4 : ℝ) (3 / 4) → Set ℝ := fun t ↦
    let h := (hopen t.1 t.2).choose
    Set.Ioo (t.1 - h) (t.1 + h)
  have hU_open : ∀ t, IsOpen (U t) := fun _ ↦ isOpen_Ioo
  have hU_cov : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ ⋃ t, U t := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    have hh := (hopen x hx).choose_spec.1
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ι, hι⟩ := isCompact_Icc.elim_finite_subcover U hU_open hU_cov
  classical
  let toPair : Set.Icc (1 / 4 : ℝ) (3 / 4) → ℝ × ℝ := fun t ↦
    let h := (hopen t.1 t.2).choose
    (t.1 - h, t.1 + h)
  let S : Finset (ℝ × ℝ) := ι.image toPair
  have hS_prop : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧ 12 * D * (p.2 - p.1) < F p.2 - F p.1 := by
    intro p hp
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    have hspec := (hopen t.1 t.2).choose_spec
    have ht1 : (1 / 4 : ℝ) ≤ t.1 := t.2.1
    have ht2 : t.1 ≤ 3 / 4 := t.2.2
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    have hdiff : (t.1 + (hopen t.1 t.2).choose) - (t.1 - (hopen t.1 t.2).choose) =
        2 * (hopen t.1 t.2).choose := by ring
    rw [hdiff]
    linarith [hspec.2.2]
  have hS_lt : ∀ p ∈ S, p.1 < p.2 := fun p hp ↦ (hS_prop p hp).2.1
  have hcov : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), ∃ p ∈ S, p.1 < x ∧ x < p.2 := by
    intro x hx
    have hx' := hι hx
    simp only [Set.mem_iUnion, exists_prop] at hx'
    obtain ⟨t, htι, hxt⟩ := hx'
    exact ⟨toPair t, Finset.mem_image_of_mem toPair htι, hxt.1, hxt.2⟩
  obtain ⟨l₁, l₂, hl₁S, hl₂S, _, _, hl₁pw, hl₂pw, hsum⟩ :=
    exists_two_disjoint_lists_of_cover_aux S hS_lt S.card 0 (1 / 4) (3 / 4)
      (Finset.card_filter_le _ _) (by norm_num) (by norm_num) hcov
      (fun p hp _ ↦ (hS_prop p hp).1)
  have hbound_list : ∀ l : List (ℝ × ℝ), (∀ p ∈ l, p ∈ S) →
      l.Pairwise (fun p q ↦ p.2 ≤ q.1) →
      12 * D * (l.map fun p ↦ p.2 - p.1).sum ≤ F 1 - F 0 := by
    intro l hlS hlpw
    have hmul : 12 * D * (l.map fun p ↦ p.2 - p.1).sum ≤
        (l.map fun p ↦ F p.2 - F p.1).sum := by
      clear hlpw
      induction l with
      | nil => simp
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        have hp := (hS_prop p (hlS p List.mem_cons_self)).2.2.2
        have hrest := ih fun q hq ↦ hlS q (List.mem_cons_of_mem p hq)
        linarith
    have hmono := sum_monotone_disjoint_list hF l 0 1
      (fun p hp ↦ ⟨(hS_prop p (hlS p hp)).1, (hS_prop p (hlS p hp)).2.1.le,
        (hS_prop p (hlS p hp)).2.2.1⟩) hlpw zero_le_one
    linarith
  have h1 := hbound_list l₁ hl₁S hl₁pw
  have h2 := hbound_list l₂ hl₂S hl₂pw
  have hcomb : 12 * D * ((3 / 4 : ℝ) - 1 / 4) <
      12 * D * ((l₁.map fun p ↦ p.2 - p.1).sum + (l₂.map fun p ↦ p.2 - p.1).sum) :=
    mul_lt_mul_of_pos_left hsum (by positivity)
  linarith

/-- **Bourgain's full regularity lemma for chordal Bohr sets on `ZMod q`**: for every finite
frequency set `Γ ⊆ ZMod q` and every initial radius `ρ₀ > 0`, there exists `ρ ∈ [ρ₀ / 2, ρ₀]`
such that for all `0 < κ ≤ (1000 * (Γ.card + 1))⁻¹`,
`#(bohrSet q Γ (ρ * (1 + κ)) \ bohrSet q Γ (ρ * (1 - κ))) ≤ 600 * Γ.card * κ * #(bohrSet q Γ ρ)`. -/
theorem exists_regular_bohrSet {q : ℕ} [NeZero q] (Γ : Finset (ZMod q)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ ρ : ℝ, ρ₀ / 2 ≤ ρ ∧ ρ ≤ ρ₀ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ (1000 * ((Γ.card : ℝ) + 1))⁻¹ →
        ((bohrSet q Γ (ρ * (1 + κ)) \ bohrSet q Γ (ρ * (1 - κ))).card : ℝ) ≤
          600 * (Γ.card : ℝ) * κ * ((bohrSet q Γ ρ).card : ℝ) := by
  by_cases hΓ : Γ = ∅
  · subst hΓ
    refine ⟨ρ₀, by linarith, le_rfl, fun κ hκ _ ↦ ?_⟩
    simp
  · have hd_pos : 0 < Γ.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hΓ)
    have hd_real : (0 : ℝ) < (Γ.card : ℝ) := Nat.cast_pos.mpr hd_pos
    let clamp : ℝ → ℝ := fun u ↦ max 0 (min 1 u)
    let F : ℝ → ℝ := fun u ↦
      Real.log ((bohrSet q Γ (ρ₀ * (1 / 2 + clamp u / 2))).card : ℝ)
    have hclamp_mono : Monotone clamp := fun a b hab ↦
      max_le_max_left 0 (min_le_min_left 1 hab)
    have hclamp_nn : ∀ u, 0 ≤ clamp u := fun u ↦ le_max_left 0 _
    have hcard_pos : ∀ r : ℝ, 0 ≤ r → (0 : ℝ) < ((bohrSet q Γ r).card : ℝ) := fun r hr ↦
      Nat.cast_pos.mpr (bohrSet_nonempty Γ hr).card_pos
    have hF_mono : Monotone F := by
      intro a b hab
      have hra : 0 ≤ ρ₀ * (1 / 2 + clamp a / 2) := by
        have := hclamp_nn a; positivity
      have hle_r : ρ₀ * (1 / 2 + clamp a / 2) ≤ ρ₀ * (1 / 2 + clamp b / 2) := by
        have := hclamp_mono hab
        nlinarith
      exact Real.log_le_log (hcard_pos _ hra)
        (Nat.cast_le.mpr (Finset.card_le_card (bohrSet_mono subset_rfl hle_r)))
    have hF0 : F 0 = Real.log ((bohrSet q Γ (ρ₀ / 2)).card : ℝ) := by
      simp only [F, clamp]
      norm_num
      ring_nf
    have hF1 : F 1 = Real.log ((bohrSet q Γ ρ₀).card : ℝ) := by
      simp only [F, clamp]
      norm_num
    have hFD : F 1 - F 0 ≤ 4 * (Γ.card : ℝ) := by
      rw [hF1, hF0, ← Real.log_div (hcard_pos ρ₀ hρ₀.le).ne' (hcard_pos (ρ₀ / 2) (by linarith)).ne']
      have hdoub : ((bohrSet q Γ ρ₀).card : ℝ) ≤
          (36 : ℝ) ^ Γ.card * ((bohrSet q Γ (ρ₀ / 2)).card : ℝ) := by
        exact_mod_cast card_bohrSet_le_pow_mul_half Γ hρ₀
      have hdiv_le : ((bohrSet q Γ ρ₀).card : ℝ) / ((bohrSet q Γ (ρ₀ / 2)).card : ℝ) ≤
          (36 : ℝ) ^ Γ.card :=
        (div_le_iff₀ (hcard_pos (ρ₀ / 2) (by linarith))).mpr hdoub
      have hdiv_pos : 0 < ((bohrSet q Γ ρ₀).card : ℝ) / ((bohrSet q Γ (ρ₀ / 2)).card : ℝ) :=
        div_pos (hcard_pos ρ₀ hρ₀.le) (hcard_pos (ρ₀ / 2) (by linarith))
      calc Real.log (((bohrSet q Γ ρ₀).card : ℝ) / ((bohrSet q Γ (ρ₀ / 2)).card : ℝ))
        _ ≤ Real.log ((36 : ℝ) ^ Γ.card) := Real.log_le_log hdiv_pos hdiv_le
        _ = (Γ.card : ℝ) * Real.log 36 := by rw [Real.log_pow]
        _ ≤ (Γ.card : ℝ) * 4 := mul_le_mul_of_nonneg_left log_thirty_six_lt_four.le hd_real.le
        _ = 4 * (Γ.card : ℝ) := mul_comm _ _
    obtain ⟨t, ht, hreg⟩ := exists_regular_point_of_monotone hF_mono (by positivity) hFD
    let ρ : ℝ := ρ₀ * (1 / 2 + t / 2)
    have hρ_lo : ρ₀ / 2 ≤ ρ := by dsimp only [ρ]; nlinarith [ht.1]
    have hρ_hi : ρ ≤ ρ₀ := by dsimp only [ρ]; nlinarith [ht.2]
    have hρ_pos : 0 < ρ := by linarith
    refine ⟨ρ, hρ_lo, hρ_hi, fun κ hκ hκ_le ↦ ?_⟩
    have hκ_small : κ ≤ 1 / 1000 := by
      have h1 : (1000 : ℝ) ≤ 1000 * ((Γ.card : ℝ) + 1) := by linarith
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 1000) h1
      linarith
    have hκd : (Γ.card : ℝ) * κ ≤ 1 / 1000 := by
      have hpos_den : (0 : ℝ) < 1000 * ((Γ.card : ℝ) + 1) := by positivity
      have h1 : κ * (1000 * ((Γ.card : ℝ) + 1)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hκ_le hpos_den.le
        rwa [inv_mul_cancel₀ hpos_den.ne'] at this
      nlinarith
    let h : ℝ := 2 * κ
    have hh_pos : 0 < h := by dsimp only [h]; linarith
    have hh_le : h ≤ 1 / 4 := by dsimp only [h]; linarith
    have hstep := hreg h hh_pos hh_le
    have hclamp_plus : clamp (t + h) = t + h := by
      dsimp only [clamp]
      rw [min_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]
    have hclamp_minus : clamp (t - h) = t - h := by
      dsimp only [clamp]
      rw [min_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]
    have hρk : ρ * κ ≤ ρ₀ * κ := mul_le_mul_of_nonneg_right hρ_hi hκ.le
    have hr_plus : ρ * (1 + κ) ≤ ρ₀ * (1 / 2 + clamp (t + h) / 2) := by
      rw [hclamp_plus]; dsimp only [ρ, h] at hρk ⊢; linarith
    have hr_minus : ρ₀ * (1 / 2 + clamp (t - h) / 2) ≤ ρ * (1 - κ) := by
      rw [hclamp_minus]; dsimp only [ρ, h] at hρk ⊢; linarith
    have hrm_pos : 0 ≤ ρ * (1 - κ) := by nlinarith
    have hr_minus_nn : 0 ≤ ρ₀ * (1 / 2 + clamp (t - h) / 2) := by
      have := hclamp_nn (t - h); positivity
    have hlog_ratio :
        Real.log (((bohrSet q Γ (ρ * (1 + κ))).card : ℝ) /
          ((bohrSet q Γ (ρ * (1 - κ))).card : ℝ)) ≤ 192 * (Γ.card : ℝ) * κ := by
      rw [Real.log_div (hcard_pos _ (by positivity)).ne' (hcard_pos _ hrm_pos).ne']
      have hle1 : Real.log ((bohrSet q Γ (ρ * (1 + κ))).card : ℝ) ≤ F (t + h) :=
        Real.log_le_log (hcard_pos _ (by positivity))
          (Nat.cast_le.mpr (Finset.card_le_card (bohrSet_mono subset_rfl hr_plus)))
      have hle2 : F (t - h) ≤ Real.log ((bohrSet q Γ (ρ * (1 - κ))).card : ℝ) :=
        Real.log_le_log (hcard_pos _ hr_minus_nn)
          (Nat.cast_le.mpr (Finset.card_le_card (bohrSet_mono subset_rfl hr_minus)))
      dsimp only [h] at hstep
      linarith
    have hratio :
        ((bohrSet q Γ (ρ * (1 + κ))).card : ℝ) / ((bohrSet q Γ (ρ * (1 - κ))).card : ℝ) ≤
          1 + 384 * (Γ.card : ℝ) * κ := by
      have hdiv_pos : 0 < ((bohrSet q Γ (ρ * (1 + κ))).card : ℝ) /
          ((bohrSet q Γ (ρ * (1 - κ))).card : ℝ) :=
        div_pos (hcard_pos _ (by positivity)) (hcard_pos _ hrm_pos)
      calc ((bohrSet q Γ (ρ * (1 + κ))).card : ℝ) / ((bohrSet q Γ (ρ * (1 - κ))).card : ℝ)
        _ = Real.exp (Real.log (((bohrSet q Γ (ρ * (1 + κ))).card : ℝ) /
              ((bohrSet q Γ (ρ * (1 - κ))).card : ℝ))) := (Real.exp_log hdiv_pos).symm
        _ ≤ Real.exp (192 * (Γ.card : ℝ) * κ) := Real.exp_le_exp.mpr hlog_ratio
        _ ≤ 1 + 2 * (192 * (Γ.card : ℝ) * κ) :=
            exp_le_one_add_two_mul (by positivity) (by nlinarith)
        _ = 1 + 384 * (Γ.card : ℝ) * κ := by ring
    have hsub : bohrSet q Γ (ρ * (1 - κ)) ⊆ bohrSet q Γ (ρ * (1 + κ)) :=
      bohrSet_mono subset_rfl (by nlinarith)
    have hsub_mid : bohrSet q Γ (ρ * (1 - κ)) ⊆ bohrSet q Γ ρ :=
      bohrSet_mono subset_rfl (by nlinarith)
    have hsdiff_card :
        ((bohrSet q Γ (ρ * (1 + κ)) \ bohrSet q Γ (ρ * (1 - κ))).card : ℝ) =
          ((bohrSet q Γ (ρ * (1 + κ))).card : ℝ) - ((bohrSet q Γ (ρ * (1 - κ))).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have hmul := (div_le_iff₀ (hcard_pos _ hrm_pos)).mp hratio
    have hmid_le : ((bohrSet q Γ (ρ * (1 - κ))).card : ℝ) ≤ ((bohrSet q Γ ρ).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_mid)
    rw [hsdiff_card]
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 384) hd_real.le) hκ.le]

section RegularityConsequences

private lemma shift_sdiff_card_le {q : ℕ} [NeZero q] (Γ : Finset (ZMod q)) {ρ κ : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ)
    {y : ZMod q} (hy : y ∈ bohrSet q Γ (κ * ρ)) :
    let B := bohrSet q Γ ρ
    ((B.image (· + y) \ B).card ≤
        (bohrSet q Γ (ρ * (1 + κ)) \ bohrSet q Γ (ρ * (1 - κ))).card) ∧
      ((B \ B.image (· + y)).card ≤
        (bohrSet q Γ (ρ * (1 + κ)) \ bohrSet q Γ (ρ * (1 - κ))).card) := by
  intro B
  have hinc_hi : B.image (· + y) ⊆ bohrSet q Γ (ρ * (1 + κ)) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have hadd := add_mem_bohrSet hw hy
    exact bohrSet_mono subset_rfl (le_of_eq (by ring)) hadd
  have hinc_lo : bohrSet q Γ (ρ * (1 - κ)) ⊆ B.image (· + y) := by
    intro z hz
    refine Finset.mem_image.mpr ⟨z - y, ?_, sub_add_cancel z y⟩
    have hadd := add_mem_bohrSet hz (neg_mem_bohrSet hy)
    rw [← sub_eq_add_neg] at hadd
    exact bohrSet_mono subset_rfl (le_of_eq (by ring)) hadd
  have hB_hi : B ⊆ bohrSet q Γ (ρ * (1 + κ)) := bohrSet_mono subset_rfl (by nlinarith)
  have hB_lo : bohrSet q Γ (ρ * (1 - κ)) ⊆ B := bohrSet_mono subset_rfl (by nlinarith)
  constructor
  · refine Finset.card_le_card fun z hz ↦ ?_
    rw [Finset.mem_sdiff] at hz ⊢
    exact ⟨hinc_hi hz.1, fun hlo ↦ hz.2 (hB_lo hlo)⟩
  · refine Finset.card_le_card fun z hz ↦ ?_
    rw [Finset.mem_sdiff] at hz ⊢
    exact ⟨hB_hi hz.1, fun hlo ↦ hz.2 (hinc_lo hlo)⟩

/-- **Translation smoothness of `ZMod.bohrAvg` on a regular Bohr set**: if `B = bohrSet q Γ ρ`
satisfies the regularity boundary bound at `κ`, `y ∈ bohrSet q Γ (κ * ρ)`, and `|ψ ξ| ≤ M`
everywhere, then `|bohrAvg B ψ (ξ + y) - bohrAvg B ψ ξ| ≤ 1200 * Γ.card * κ * M`. -/
theorem abs_bohrAvg_add_sub_le {q : ℕ} [NeZero q] (Γ : Finset (ZMod q)) {ρ κ M : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ) (hM : 0 ≤ M)
    (hreg : ((bohrSet q Γ (ρ * (1 + κ)) \ bohrSet q Γ (ρ * (1 - κ))).card : ℝ) ≤
      600 * (Γ.card : ℝ) * κ * ((bohrSet q Γ ρ).card : ℝ))
    {ψ : ZMod q → ℝ} (hψ : ∀ x, |ψ x| ≤ M)
    (ξ : ZMod q) {y : ZMod q} (hy : y ∈ bohrSet q Γ (κ * ρ)) :
    |bohrAvg (bohrSet q Γ ρ) ψ (ξ + y) - bohrAvg (bohrSet q Γ ρ) ψ ξ| ≤
      1200 * (Γ.card : ℝ) * κ * M := by
  set B := bohrSet q Γ ρ
  set B' := B.image (· + y)
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (bohrSet_nonempty Γ hρ.le).card_pos
  have hshift_sum : (∑ z ∈ B, ψ (ξ + y + z)) = ∑ w ∈ B', ψ (ξ + w) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ add_right_cancel h)]
    refine Finset.sum_congr rfl fun z _ ↦ by ring_nf
  have hdiff : ∑ w ∈ B', ψ (ξ + w) - ∑ w ∈ B, ψ (ξ + w) =
      ∑ w ∈ B' \ B, ψ (ξ + w) - ∑ w ∈ B \ B', ψ (ξ + w) := by
    have h1 : (∑ w ∈ B' \ B, ψ (ξ + w)) + ∑ w ∈ B' ∩ B, ψ (ξ + w) = ∑ w ∈ B', ψ (ξ + w) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B' B), Finset.sdiff_union_inter]
    have h2 : (∑ w ∈ B \ B', ψ (ξ + w)) + ∑ w ∈ B ∩ B', ψ (ξ + w) = ∑ w ∈ B, ψ (ξ + w) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B B'), Finset.sdiff_union_inter]
    rw [Finset.inter_comm] at h2
    linarith
  have habs_diff : |∑ w ∈ B', ψ (ξ + w) - ∑ w ∈ B, ψ (ξ + w)| ≤
      ((B' \ B).card : ℝ) * M + ((B \ B').card : ℝ) * M := by
    rw [hdiff]
    have h1 : |∑ w ∈ B' \ B, ψ (ξ + w)| ≤ ((B' \ B).card : ℝ) * M := by
      calc |∑ w ∈ B' \ B, ψ (ξ + w)|
        _ ≤ ∑ w ∈ B' \ B, |ψ (ξ + w)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w ∈ B' \ B, M := Finset.sum_le_sum fun w _ ↦ hψ _
        _ = ((B' \ B).card : ℝ) * M := by simp
    have h2 : |∑ w ∈ B \ B', ψ (ξ + w)| ≤ ((B \ B').card : ℝ) * M := by
      calc |∑ w ∈ B \ B', ψ (ξ + w)|
        _ ≤ ∑ w ∈ B \ B', |ψ (ξ + w)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w ∈ B \ B', M := Finset.sum_le_sum fun w _ ↦ hψ _
        _ = ((B \ B').card : ℝ) * M := by simp
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  obtain ⟨hc1, hc2⟩ := shift_sdiff_card_le Γ hρ hκ hy
  have hc1' : ((B' \ B).card : ℝ) ≤ 600 * (Γ.card : ℝ) * κ * (B.card : ℝ) :=
    (Nat.cast_le.mpr hc1).trans hreg
  have hc2' : ((B \ B').card : ℝ) ≤ 600 * (Γ.card : ℝ) * κ * (B.card : ℝ) :=
    (Nat.cast_le.mpr hc2).trans hreg
  rw [bohrAvg_apply, bohrAvg_apply, ← mul_sub, hshift_sum, abs_mul,
    abs_of_pos (inv_pos.mpr hBpos)]
  calc (B.card : ℝ)⁻¹ * |∑ w ∈ B', ψ (ξ + w) - ∑ w ∈ B, ψ (ξ + w)|
    _ ≤ (B.card : ℝ)⁻¹ * (((B' \ B).card : ℝ) * M + ((B \ B').card : ℝ) * M) :=
        mul_le_mul_of_nonneg_left habs_diff (inv_pos.mpr hBpos).le
    _ ≤ (B.card : ℝ)⁻¹ * (1200 * (Γ.card : ℝ) * κ * (B.card : ℝ) * M) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hBpos).le
        nlinarith
    _ = 1200 * (Γ.card : ℝ) * κ * M := by field_simp [hBpos.ne']

/-- **Fourier-amplitude phase decay on a regular Bohr set**: if `B = bohrSet q Γ ρ` satisfies the
regularity boundary bound at `κ` and `y ∈ bohrSet q Γ (κ * ρ)`, then for every `r : ZMod q`,
`‖stdAddChar (r * y) - 1‖ * ‖charAvg B r‖ ≤ 1200 * Γ.card * κ`. -/
theorem norm_stdAddChar_sub_one_mul_charAvg_le {q : ℕ} [NeZero q] (Γ : Finset (ZMod q))
    {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ)
    (hreg : ((bohrSet q Γ (ρ * (1 + κ)) \ bohrSet q Γ (ρ * (1 - κ))).card : ℝ) ≤
      600 * (Γ.card : ℝ) * κ * ((bohrSet q Γ ρ).card : ℝ))
    (r : ZMod q) {y : ZMod q} (hy : y ∈ bohrSet q Γ (κ * ρ)) :
    ‖ZMod.stdAddChar (r * y) - 1‖ * ‖charAvg (bohrSet q Γ ρ) r‖ ≤
      1200 * (Γ.card : ℝ) * κ := by
  set B := bohrSet q Γ ρ
  set B' := B.image (· + y)
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (bohrSet_nonempty Γ hρ.le).card_pos
  have hmul : (ZMod.stdAddChar (-(r * y)) - 1) * charAvg B r =
      (B.card : ℂ)⁻¹ * (∑ w ∈ B', ZMod.stdAddChar (-(r * w)) -
        ∑ w ∈ B, ZMod.stdAddChar (-(r * w))) := by
    rw [sub_mul, one_mul, charAvg_apply, ← mul_assoc, mul_comm (ZMod.stdAddChar _) ((B.card : ℂ)⁻¹),
      mul_assoc, Finset.mul_sum, ← mul_sub]
    congr 1
    congr 1
    rw [Finset.sum_image (fun a _ b _ h ↦ add_right_cancel h)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← ZMod.stdAddChar.map_add_eq_mul]
    congr 1
    ring
  have hdiff : ∑ w ∈ B', ZMod.stdAddChar (-(r * w)) - ∑ w ∈ B, ZMod.stdAddChar (-(r * w)) =
      ∑ w ∈ B' \ B, ZMod.stdAddChar (-(r * w)) - ∑ w ∈ B \ B', ZMod.stdAddChar (-(r * w)) := by
    have h1 : (∑ w ∈ B' \ B, ZMod.stdAddChar (-(r * w))) +
        ∑ w ∈ B' ∩ B, ZMod.stdAddChar (-(r * w)) = ∑ w ∈ B', ZMod.stdAddChar (-(r * w)) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B' B), Finset.sdiff_union_inter]
    have h2 : (∑ w ∈ B \ B', ZMod.stdAddChar (-(r * w))) +
        ∑ w ∈ B ∩ B', ZMod.stdAddChar (-(r * w)) = ∑ w ∈ B, ZMod.stdAddChar (-(r * w)) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B B'), Finset.sdiff_union_inter]
    rw [Finset.inter_comm] at h2
    rw [← h1, ← h2]
    ring
  have hnorm_diff : ‖∑ w ∈ B', ZMod.stdAddChar (-(r * w)) -
      ∑ w ∈ B, ZMod.stdAddChar (-(r * w))‖ ≤ ((B' \ B).card : ℝ) + ((B \ B').card : ℝ) := by
    rw [hdiff]
    have h1 : ‖∑ w ∈ B' \ B, ZMod.stdAddChar (-(r * w))‖ ≤ ((B' \ B).card : ℝ) := by
      refine (norm_sum_le _ _).trans_eq ?_
      simp [ZMod.stdAddChar_apply]
    have h2 : ‖∑ w ∈ B \ B', ZMod.stdAddChar (-(r * w))‖ ≤ ((B \ B').card : ℝ) := by
      refine (norm_sum_le _ _).trans_eq ?_
      simp [ZMod.stdAddChar_apply]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  obtain ⟨hc1, hc2⟩ := shift_sdiff_card_le Γ hρ hκ hy
  have hc1' : ((B' \ B).card : ℝ) ≤ 600 * (Γ.card : ℝ) * κ * (B.card : ℝ) :=
    (Nat.cast_le.mpr hc1).trans hreg
  have hc2' : ((B \ B').card : ℝ) ≤ 600 * (Γ.card : ℝ) * κ * (B.card : ℝ) :=
    (Nat.cast_le.mpr hc2).trans hreg
  rw [← norm_stdAddChar_neg_sub_one (r * y), ← norm_mul, hmul, norm_mul, norm_inv,
    Complex.norm_natCast]
  calc (B.card : ℝ)⁻¹ * ‖∑ w ∈ B', ZMod.stdAddChar (-(r * w)) -
        ∑ w ∈ B, ZMod.stdAddChar (-(r * w))‖
    _ ≤ (B.card : ℝ)⁻¹ * (((B' \ B).card : ℝ) + ((B \ B').card : ℝ)) :=
        mul_le_mul_of_nonneg_left hnorm_diff (inv_pos.mpr hBpos).le
    _ ≤ (B.card : ℝ)⁻¹ * (1200 * (Γ.card : ℝ) * κ * (B.card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hBpos).le
        linarith
    _ = 1200 * (Γ.card : ℝ) * κ := by field_simp [hBpos.ne']

end RegularityConsequences

end BourgainRegularity

end ZMod
