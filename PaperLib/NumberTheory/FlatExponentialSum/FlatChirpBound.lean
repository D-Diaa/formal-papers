module

public import PaperLib.NumberTheory.FlatExponentialSum.QuadraticDispersion

import PaperLib.Combinatorics.Additive.SchoenBSG

/-!
# Flat Exponential-Sum Cancellation for Quadratic Chirp Dictionaries

This module proves polynomial cancellation for bilinear sums of inner products between disjoint
subsets $\Omega_1, \Omega_2 \subseteq \mathcal{A} \times \mathcal{B}$ of size at most $\sqrt{p}$ in
the quadratic chirp dictionary over $\mathbb{Z}/p\mathbb{Z}$, assuming $\mathcal{A}$ has size at
most $p^\alpha$ and is reciprocally $m$-dissociative while $\mathcal{B}$ has subcubic additive
energy on all subsets of size at least $p^{1/3}$.

## Main declarations

- `FlatExponentialSum.HasSubcubicEnergyAboveCubeRoot`: subset additive-energy hypothesis
  $\forall S \subseteq \mathcal{B},\, |S| \ge p^{1/3} \implies E(S, S) \le p^{-\gamma} |S|^3$.
- `FlatExponentialSum.flatChirpExp`: flat chirp saving exponent
  $\varepsilon_1 = \frac{c_0 \gamma}{20} - \frac{43 \alpha}{m}$ with $c_0 = \frac{1}{6}$.
- `FlatExponentialSum.quadPhaseBilinearSum`,
  `FlatExponentialSum.norm_quadPhaseBilinearSum_comm`: Legendre-weighted bilinear quadratic-phase
  sum and its swap symmetry.
- `FlatExponentialSum.exists_flat_chirp_sum_bound`: polynomial saving bound
  $\left|\sum_{p_1 \in \Omega_1} \sum_{p_2 \in \Omega_2} \langle u_{p_1}, u_{p_2}\rangle\right|
  \le p^{1/2 - \varepsilon_1}$ for all primes $p \ge p_0$.
-/

@[expose] public section

open scoped Pointwise

namespace FlatExponentialSum

section Definitions

/-- Subset additive-energy hypothesis: every `S ⊆ B` with `|S| ≥ p^(1/3)` satisfies
`E(S, S) ≤ p^(-γ) |S|^3`. -/
def HasSubcubicEnergyAboveCubeRoot {p : ℕ} (B : Finset (ZMod p)) (γ : ℝ) : Prop :=
  ∀ S ⊆ B, (p : ℝ) ^ (1 / 3 : ℝ) ≤ (S.card : ℝ) →
    (Finset.addEnergy S S : ℝ) ≤ (p : ℝ) ^ (-γ) * (S.card : ℝ) ^ 3

/-- Definitional expansion of `HasSubcubicEnergyAboveCubeRoot`. -/
lemma hasSubcubicEnergyAboveCubeRoot_def {p : ℕ} (B : Finset (ZMod p)) (γ : ℝ) :
    HasSubcubicEnergyAboveCubeRoot B γ ↔
      ∀ S ⊆ B, (p : ℝ) ^ (1 / 3 : ℝ) ≤ (S.card : ℝ) →
        (Finset.addEnergy S S : ℝ) ≤ (p : ℝ) ^ (-γ) * (S.card : ℝ) ^ 3 :=
  Iff.rfl

/-- For `1 ≤ p`, the empty subset vacuously satisfies `HasSubcubicEnergyAboveCubeRoot`. -/
@[simp] theorem hasSubcubicEnergyAboveCubeRoot_empty {p : ℕ} [NeZero p] (γ : ℝ) :
    HasSubcubicEnergyAboveCubeRoot (∅ : Finset (ZMod p)) γ := by
  intro S hS hcard
  rw [Finset.subset_empty.mp hS] at hcard
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  exact absurd hcard (not_le.mpr (by simpa using Real.rpow_pos_of_pos hp_pos (1 / 3 : ℝ)))

/-- Saving exponent `ε₁ = (c₀ * γ) / 20 - 43 * α / m` for flat chirp inner-product sums. -/
noncomputable def flatChirpExp (α γ : ℝ) (m : ℕ) : ℝ :=
  bourgainExp * γ / 20 - 43 * α / (m : ℝ)

/-- Definitional expansion of `flatChirpExp`. -/
lemma flatChirpExp_def (α γ : ℝ) (m : ℕ) :
    flatChirpExp α γ m = bourgainExp * γ / 20 - 43 * α / (m : ℝ) :=
  rfl

/-- Legendre-weighted bilinear quadratic-phase sum over `Ω₁, Ω₂ ⊆ ZMod p × ZMod p`. -/
noncomputable def quadPhaseBilinearSum (p : ℕ) [Fact p.Prime]
    (Ω₁ Ω₂ : Finset (ZMod p × ZMod p)) : ℂ :=
  ∑ p₁ ∈ Ω₁, ∑ p₂ ∈ Ω₂,
    (quadraticChar (ZMod p) (p₁.1 - p₂.1) : ℂ) *
      ZMod.stdAddChar ((p₁.2 - p₂.2) ^ 2 * (4 * (p₁.1 - p₂.1))⁻¹)

/-- Definitional expansion of `quadPhaseBilinearSum`. -/
lemma quadPhaseBilinearSum_def (p : ℕ) [Fact p.Prime]
    (Ω₁ Ω₂ : Finset (ZMod p × ZMod p)) :
    quadPhaseBilinearSum p Ω₁ Ω₂ =
      ∑ p₁ ∈ Ω₁, ∑ p₂ ∈ Ω₂,
        (quadraticChar (ZMod p) (p₁.1 - p₂.1) : ℂ) *
          ZMod.stdAddChar ((p₁.2 - p₂.2) ^ 2 * (4 * (p₁.1 - p₂.1))⁻¹) :=
  rfl

/-- `quadPhaseBilinearSum` vanishes when the left parameter set is empty. -/
@[simp] theorem quadPhaseBilinearSum_empty_left (p : ℕ) [Fact p.Prime]
    (Ω₂ : Finset (ZMod p × ZMod p)) :
    quadPhaseBilinearSum p ∅ Ω₂ = 0 := by
  simp [quadPhaseBilinearSum]

/-- `quadPhaseBilinearSum` vanishes when the right parameter set is empty. -/
@[simp] theorem quadPhaseBilinearSum_empty_right (p : ℕ) [Fact p.Prime]
    (Ω₁ : Finset (ZMod p × ZMod p)) :
    quadPhaseBilinearSum p Ω₁ ∅ = 0 := by
  simp [quadPhaseBilinearSum]

/-- Symmetry of the modulus of `quadPhaseBilinearSum` under swapping `Ω₁` and `Ω₂`. -/
theorem norm_quadPhaseBilinearSum_comm {p : ℕ} [Fact p.Prime]
    (Ω₁ Ω₂ : Finset (ZMod p × ZMod p)) :
    ‖quadPhaseBilinearSum p Ω₁ Ω₂‖ = ‖quadPhaseBilinearSum p Ω₂ Ω₁‖ := by
  have h1_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hq_neg1 : ‖(quadraticChar (ZMod p) (-1) : ℂ)‖ = 1 := by
    rcases quadraticChar_dichotomy h1_ne with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hconj : starRingEnd ℂ (quadPhaseBilinearSum p Ω₂ Ω₁) =
      (quadraticChar (ZMod p) (-1) : ℂ) * quadPhaseBilinearSum p Ω₁ Ω₂ := by
    rw [quadPhaseBilinearSum, quadPhaseBilinearSum]
    simp_rw [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [map_mul, map_intCast, conj_stdAddChar]
    have hq_sub : quadraticChar (ZMod p) (p₂.1 - p₁.1) =
        quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (p₁.1 - p₂.1) := by
      rw [← map_mul]; congr 1; ring
    have hph : -((p₂.2 - p₁.2) ^ 2 * (4 * (p₂.1 - p₁.1))⁻¹) =
        (p₁.2 - p₂.2) ^ 2 * (4 * (p₁.1 - p₂.1))⁻¹ := by
      have hneg4 : (4 : ZMod p) * (p₂.1 - p₁.1) = -(4 * (p₁.1 - p₂.1)) := by ring
      rw [hneg4, inv_neg, mul_neg, neg_neg]
      congr 1; ring
    rw [hq_sub, Int.cast_mul, hph, mul_assoc]
  have hn := congrArg norm hconj
  rw [RCLike.norm_conj, norm_mul, hq_neg1, one_mul] at hn
  exact hn.symm

end Definitions

section ElementaryHelpers

private lemma four_mul_sub_inv_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a₁ a₂ : ZMod p}
    (hne : a₁ ≠ a₂) : (4 * (a₁ - a₂))⁻¹ ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := fun h0 ↦
    hp2 (((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h0)).resolve_left
      (Fact.out : p.Prime).ne_one)
  apply inv_ne_zero
  rw [show (4 : ZMod p) = 2 * 2 by ring]
  exact mul_ne_zero (mul_ne_zero h2 h2) (sub_ne_zero.mpr hne)

private lemma addEnergy_self_le_cube {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) :
    Finset.addEnergy S S ≤ S.card ^ 3 := by
  rw [Finset.addEnergy_eq_card_filter]
  let proj : (G × G) × (G × G) → (G × G) × G := fun x ↦ (x.1, x.2.1)
  have hinj : Set.InjOn proj
      ((((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun x : (G × G) × (G × G) ↦
        x.1.1 + x.1.2 = x.2.1 + x.2.2) : Set ((G × G) × (G × G))) := by
    rintro ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ h1 ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ h2 hp
    simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
    simp only [proj, Prod.mk.injEq] at hp
    rcases hp with ⟨⟨rfl, rfl⟩, rfl⟩
    have hd : d₁ = d₂ := add_left_cancel (h1.2.symm.trans h2.2)
    subst hd; rfl
  have hsub : (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun x : (G × G) × (G × G) ↦
      x.1.1 + x.1.2 = x.2.1 + x.2.2).image proj ⊆ (S ×ˢ S) ×ˢ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hx, rfl⟩
    rcases (Finset.mem_filter.mp hx).1 with hp
    rcases Finset.mem_product.mp hp with ⟨hab, hcd⟩
    exact Finset.mem_product.mpr ⟨hab, (Finset.mem_product.mp hcd).1⟩
  calc (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun x ↦ x.1.1 + x.1.2 = x.2.1 + x.2.2).card
      = ((((S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun x ↦ x.1.1 + x.1.2 = x.2.1 + x.2.2).image proj).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((S ×ˢ S) ×ˢ S).card := Finset.card_le_card hsub
    _ = S.card ^ 3 := by rw [Finset.card_product, Finset.card_product]; ring

private lemma norm_quadPhaseBilinearSum_le_card_mul {p : ℕ} [Fact p.Prime]
    (Ω₁ Ω₂ : Finset (ZMod p × ZMod p)) :
    ‖quadPhaseBilinearSum p Ω₁ Ω₂‖ ≤ (Ω₁.card : ℝ) * (Ω₂.card : ℝ) := by
  rw [quadPhaseBilinearSum]
  refine (norm_sum_le Ω₁ _).trans ?_
  have hinner : ∀ p₁ ∈ Ω₁,
      ‖∑ p₂ ∈ Ω₂, (quadraticChar (ZMod p) (p₁.1 - p₂.1) : ℂ) *
        ZMod.stdAddChar ((p₁.2 - p₂.2) ^ 2 * (4 * (p₁.1 - p₂.1))⁻¹)‖ ≤ (Ω₂.card : ℝ) := by
    intro p₁ _
    refine (norm_sum_le Ω₂ _).trans ?_
    have hpt : ∀ p₂ ∈ Ω₂,
        ‖(quadraticChar (ZMod p) (p₁.1 - p₂.1) : ℂ) *
          ZMod.stdAddChar ((p₁.2 - p₂.2) ^ 2 * (4 * (p₁.1 - p₂.1))⁻¹)‖ ≤ (1 : ℝ) := by
      intro p₂ _
      rw [norm_mul, norm_stdAddChar, mul_one]
      rcases quadraticChar_isQuadratic (ZMod p) (p₁.1 - p₂.1) with h0 | h1 | hm1 <;> simp [*]
    exact (Finset.sum_le_sum hpt).trans_eq (by simp [Finset.sum_const])
  exact (Finset.sum_le_sum hinner).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])

private lemma card_mul_rpow_seven_eighths_le {A_card M : ℕ} {p : ℕ} {e : ℝ}
    (hp_pos : (0 : ℝ) < (p : ℝ))
    (hA_le : (A_card : ℝ) ≤ (p : ℝ) ^ e)
    (hbal : (A_card : ℝ) * (M : ℝ) ≤ 2 * Real.sqrt (p : ℝ)) :
    (A_card : ℝ) * (M : ℝ) ^ (7 / 8 : ℝ) ≤ 2 * (p : ℝ) ^ (7 / 16 + e / 8) := by
  by_cases hA0 : A_card = 0
  · subst hA0
    simp only [CharP.cast_eq_zero, zero_mul]
    positivity
  · have hA_pos : (0 : ℝ) < (A_card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
    have hsplit : (A_card : ℝ) * (M : ℝ) ^ (7 / 8 : ℝ) =
        (A_card : ℝ) ^ (1 / 8 : ℝ) * ((A_card : ℝ) * (M : ℝ)) ^ (7 / 8 : ℝ) := by
      rw [Real.mul_rpow hA_pos.le (Nat.cast_nonneg M), ← mul_assoc, ← Real.rpow_add hA_pos]
      norm_num
    have h1 : (A_card : ℝ) ^ (1 / 8 : ℝ) ≤ (p : ℝ) ^ (e / 8) := by
      have h := Real.rpow_le_rpow (z := 1 / 8) hA_pos.le hA_le (by norm_num)
      rwa [← Real.rpow_mul hp_pos.le, show e * (1 / 8 : ℝ) = e / 8 by ring] at h
    have h2 : ((A_card : ℝ) * (M : ℝ)) ^ (7 / 8 : ℝ) ≤ 2 * (p : ℝ) ^ (7 / 16 : ℝ) := by
      have h := Real.rpow_le_rpow (z := 7 / 8) (by positivity) hbal (by norm_num)
      rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hp_pos.le, show (1 / 2 : ℝ) * (7 / 8 : ℝ) = 7 / 16 by norm_num] at h
      have h2_le : (2 : ℝ) ^ (7 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h2_le
      exact h.trans (mul_le_mul_of_nonneg_right h2_le (by positivity))
    rw [hsplit]
    calc (A_card : ℝ) ^ (1 / 8 : ℝ) * ((A_card : ℝ) * (M : ℝ)) ^ (7 / 8 : ℝ)
        ≤ (p : ℝ) ^ (e / 8) * (2 * (p : ℝ) ^ (7 / 16 : ℝ)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 * ((p : ℝ) ^ (7 / 16 : ℝ) * (p : ℝ) ^ (e / 8)) := by ring
      _ = 2 * (p : ℝ) ^ (7 / 16 + e / 8) := by rw [← Real.rpow_add hp_pos]

private lemma quadPhaseBilinear_eq_sum_trilinear {p : ℕ} [Fact p.Prime]
    {Ω₁ Ω₂ : Finset (ZMod p × ZMod p)} {A₁ A₂ : Finset (ZMod p)}
    (hΩ₁_fst : ∀ q ∈ Ω₁, q.1 ∈ A₁) (hΩ₂_fst : ∀ q ∈ Ω₂, q.1 ∈ A₂) :
    quadPhaseBilinearSum p Ω₁ Ω₂ =
      ∑ a₁ ∈ A₁, quadPhaseTrilinearSum Ω₂ a₁ A₂ (paramSlice Ω₁ a₁) := by
  classical
  have hpart : ∀ (Ω : Finset (ZMod p × ZMod p)) (S : Finset (ZMod p)),
      (∀ q ∈ Ω, q.1 ∈ S) → Ω = S.biUnion fun a ↦ ({a} : Finset (ZMod p)) ×ˢ paramSlice Ω a := by
    intro Ω S hS
    ext ⟨a, b⟩
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_singleton, mem_paramSlice]
    exact ⟨fun h ↦ ⟨a, hS _ h, rfl, h⟩, fun ⟨a', _, heq, h⟩ ↦ heq ▸ h⟩
  have hdisj : ∀ (Ω : Finset (ZMod p × ZMod p)) (S : Finset (ZMod p)),
      (S : Set (ZMod p)).PairwiseDisjoint
        (fun a ↦ ({a} : Finset (ZMod p)) ×ˢ paramSlice Ω a) := by
    intro Ω S x _ y _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro q h1 h2; simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact hne (h1.1.symm.trans h2.1)
  conv_lhs => rw [quadPhaseBilinearSum, hpart Ω₁ A₁ hΩ₁_fst, Finset.sum_biUnion (hdisj Ω₁ A₁)]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [Finset.sum_product, Finset.sum_singleton, quadPhaseTrilinearSum_def]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  conv_lhs => rw [hpart Ω₂ A₂ hΩ₂_fst, Finset.sum_biUnion (hdisj Ω₂ A₂)]
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [Finset.sum_product, Finset.sum_singleton]

end ElementaryHelpers

section BalancedSliceBounds

private lemma trilinear_energy_upper_bound {p M₂ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {α : ℝ}
    {Ω₂ : Finset (ZMod p × ZMod p)} {A₂ B₁ : Finset (ZMod p)} (a₁ : ZMod p)
    (hA₂_le : (A₂.card : ℝ) ≤ (p : ℝ) ^ α)
    (hslice₂ : ∀ a₂ ∈ A₂, (paramSlice Ω₂ a₂).card ≤ M₂)
    (hbal₂ : (A₂.card : ℝ) * (M₂ : ℝ) ≤ 2 * Real.sqrt (p : ℝ)) :
    ‖quadPhaseTrilinearSum Ω₂ a₁ A₂ B₁‖ ≤
      2 * (B₁.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy B₁ B₁ : ℝ) ^ (1 / 8 : ℝ) *
        (p : ℝ) ^ (9 / 16 + α / 8) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hswap : quadPhaseTrilinearSum Ω₂ a₁ A₂ B₁ =
      ∑ a₂ ∈ A₂.erase a₁, (quadraticChar (ZMod p) (a₁ - a₂) : ℂ) *
        ∑ b₁ ∈ B₁, ∑ b₂ ∈ paramSlice Ω₂ a₂,
          ZMod.stdAddChar ((4 * (a₁ - a₂))⁻¹ * (b₁ - b₂) ^ 2) := by
    rw [quadPhaseTrilinearSum_def, Finset.sum_comm]
    have her : (∑ a₂ ∈ A₂, ∑ b₁ ∈ B₁, ∑ b₂ ∈ paramSlice Ω₂ a₂,
          (quadraticChar (ZMod p) (a₁ - a₂) : ℂ) *
            ZMod.stdAddChar ((b₁ - b₂) ^ 2 * (4 * (a₁ - a₂))⁻¹)) =
        ∑ a₂ ∈ A₂.erase a₁, ∑ b₁ ∈ B₁, ∑ b₂ ∈ paramSlice Ω₂ a₂,
          (quadraticChar (ZMod p) (a₁ - a₂) : ℂ) *
            ZMod.stdAddChar ((b₁ - b₂) ^ 2 * (4 * (a₁ - a₂))⁻¹) := by
      by_cases hm : a₁ ∈ A₂
      · rw [← Finset.sum_erase_add _ _ hm]; simp
      · rw [Finset.erase_eq_of_notMem hm]
    rw [her]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b₂ _ ↦ by rw [mul_comm ((b₁ - b₂) ^ 2)]
  rw [hswap]
  have hterm : ∀ a₂ ∈ A₂.erase a₁,
      ‖(quadraticChar (ZMod p) (a₁ - a₂) : ℂ) *
          ∑ b₁ ∈ B₁, ∑ b₂ ∈ paramSlice Ω₂ a₂,
            ZMod.stdAddChar ((4 * (a₁ - a₂))⁻¹ * (b₁ - b₂) ^ 2)‖ ≤
        (B₁.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy B₁ B₁ : ℝ) ^ (1 / 8 : ℝ) *
          (M₂ : ℝ) ^ (7 / 8 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ) := by
    intro a₂ ha₂
    have hne : a₁ ≠ a₂ := Ne.symm (Finset.ne_of_mem_erase ha₂)
    have hq : ‖(quadraticChar (ZMod p) (a₁ - a₂) : ℂ)‖ = 1 := by
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr hne) with h1 | hm1 <;> simp [*]
    rw [norm_mul, hq, one_mul]
    have hlem9 := norm_quadPhase_sum_le_addEnergy (four_mul_sub_inv_ne_zero hp2 hne)
      B₁ (paramSlice Ω₂ a₂)
    have hS₂_card : ((paramSlice Ω₂ a₂).card : ℝ) ≤ (M₂ : ℝ) :=
      Nat.cast_le.mpr (hslice₂ a₂ (Finset.erase_subset a₁ A₂ ha₂))
    have hE₂ : (Finset.addEnergy (paramSlice Ω₂ a₂) (paramSlice Ω₂ a₂) : ℝ) ≤ (M₂ : ℝ) ^ 3 :=
      (Nat.cast_le.mpr (addEnergy_self_le_cube _)).trans
        (by exact_mod_cast Nat.pow_le_pow_left (hslice₂ a₂ (Finset.erase_subset a₁ A₂ ha₂)) 3)
    have hM_prod : ((paramSlice Ω₂ a₂).card : ℝ) ^ (1 / 2 : ℝ) *
        (Finset.addEnergy (paramSlice Ω₂ a₂) (paramSlice Ω₂ a₂) : ℝ) ^ (1 / 8 : ℝ) ≤
        (M₂ : ℝ) ^ (7 / 8 : ℝ) := by
      have h1 := Real.rpow_le_rpow (z := 1 / 2) (Nat.cast_nonneg _) hS₂_card (by norm_num)
      have h2 := Real.rpow_le_rpow (z := 1 / 8) (Nat.cast_nonneg _) hE₂ (by norm_num)
      rw [← Real.rpow_natCast (M₂ : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _)] at h2
      by_cases hM0 : M₂ = 0
      · subst hM0
        have hc0 : (paramSlice Ω₂ a₂).card = 0 :=
          Nat.le_zero.mp (hslice₂ a₂ (Finset.erase_subset a₁ A₂ ha₂))
        simp [hc0]
      · have hM_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
        refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
        rw [← Real.rpow_add hM_pos]; congr 1; push_cast; ring
    refine hlem9.trans ?_
    calc (B₁.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy B₁ B₁ : ℝ) ^ (1 / 8 : ℝ) *
            ((paramSlice Ω₂ a₂).card : ℝ) ^ (1 / 2 : ℝ) *
            (Finset.addEnergy (paramSlice Ω₂ a₂) (paramSlice Ω₂ a₂) : ℝ) ^ (1 / 8 : ℝ) *
            (p : ℝ) ^ (1 / 8 : ℝ)
        = (B₁.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy B₁ B₁ : ℝ) ^ (1 / 8 : ℝ) *
            (((paramSlice Ω₂ a₂).card : ℝ) ^ (1 / 2 : ℝ) *
              (Finset.addEnergy (paramSlice Ω₂ a₂) (paramSlice Ω₂ a₂) : ℝ) ^ (1 / 8 : ℝ)) *
            (p : ℝ) ^ (1 / 8 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM_prod (by positivity)) (by positivity)
  have hsum := (norm_sum_le (A₂.erase a₁) _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard_er : ((A₂.erase a₁).card : ℝ) ≤ (A₂.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset a₁ A₂))
  have hAM := card_mul_rpow_seven_eighths_le hp_pos hA₂_le hbal₂
  calc ‖_‖ ≤ (A₂.card : ℝ) * ((B₁.card : ℝ) ^ (1 / 2 : ℝ) *
          (Finset.addEnergy B₁ B₁ : ℝ) ^ (1 / 8 : ℝ) * (M₂ : ℝ) ^ (7 / 8 : ℝ) *
          (p : ℝ) ^ (1 / 8 : ℝ)) :=
        hsum.trans (mul_le_mul_of_nonneg_right hcard_er (by positivity))
    _ = (B₁.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy B₁ B₁ : ℝ) ^ (1 / 8 : ℝ) *
          ((A₂.card : ℝ) * (M₂ : ℝ) ^ (7 / 8 : ℝ)) * (p : ℝ) ^ (1 / 8 : ℝ) := by ring
    _ ≤ (B₁.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy B₁ B₁ : ℝ) ^ (1 / 8 : ℝ) *
          (2 * (p : ℝ) ^ (7 / 16 + α / 8)) * (p : ℝ) ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAM (by positivity)) (by positivity)
    _ = 2 * (B₁.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy B₁ B₁ : ℝ) ^ (1 / 8 : ℝ) *
          ((p : ℝ) ^ (7 / 16 + α / 8) * (p : ℝ) ^ (1 / 8 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hp_pos]; congr 2; ring

private lemma balanced_case_b_le {p M₁ M₂ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {γ : ℝ}
    {B_set A₁ A₂ : Finset (ZMod p)} {Ω₁ Ω₂ : Finset (ZMod p × ZMod p)}
    (hB_en : HasSubcubicEnergyAboveCubeRoot B_set γ)
    (hΩ₁_fst : ∀ q ∈ Ω₁, q.1 ∈ A₁) (hΩ₂_fst : ∀ q ∈ Ω₂, q.1 ∈ A₂)
    (hΩ₁_snd : ∀ a₁ ∈ A₁, paramSlice Ω₁ a₁ ⊆ B_set)
    (hΩ₂_snd : ∀ a₂ ∈ A₂, paramSlice Ω₂ a₂ ⊆ B_set)
    (hA₁_lt : (A₁.card : ℝ) ≤ (p : ℝ) ^ (γ / 2))
    (hA₂_lt : (A₂.card : ℝ) ≤ (p : ℝ) ^ (γ / 2))
    (hslice₁_lb : ∀ a₁ ∈ A₁, (p : ℝ) ^ (1 / 3 : ℝ) ≤ ((paramSlice Ω₁ a₁).card : ℝ))
    (hslice₂_lb : ∀ a₂ ∈ A₂, (p : ℝ) ^ (1 / 3 : ℝ) ≤ ((paramSlice Ω₂ a₂).card : ℝ))
    (hslice₁_ub : ∀ a₁ ∈ A₁, (paramSlice Ω₁ a₁).card ≤ M₁)
    (hslice₂_ub : ∀ a₂ ∈ A₂, (paramSlice Ω₂ a₂).card ≤ M₂)
    (hbal₁ : (A₁.card : ℝ) * (M₁ : ℝ) ≤ 2 * Real.sqrt (p : ℝ))
    (hbal₂ : (A₂.card : ℝ) * (M₂ : ℝ) ≤ 2 * Real.sqrt (p : ℝ)) :
    ‖quadPhaseBilinearSum p Ω₁ Ω₂‖ ≤ 4 * (p : ℝ) ^ (1 - γ / 8) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [quadPhaseBilinear_eq_sum_trilinear hΩ₁_fst hΩ₂_fst]
  have hfactor : ∀ {S_c : ℕ} {M_c E_c : ℝ}, 0 < M_c → (S_c : ℝ) ≤ M_c →
      0 ≤ E_c → E_c ≤ (p : ℝ) ^ (-γ) * (S_c : ℝ) ^ 3 →
      (S_c : ℝ) ^ (1 / 2 : ℝ) * E_c ^ (1 / 8 : ℝ) ≤
        M_c ^ (7 / 8 : ℝ) * (p : ℝ) ^ (-γ / 8) := by
    intro S_c M_c E_c hMp hSM hE0 hEb
    have h1 := Real.rpow_le_rpow (z := 1 / 2) (Nat.cast_nonneg _) hSM (by norm_num)
    have hEb' : E_c ≤ (p : ℝ) ^ (-γ) * M_c ^ 3 :=
      hEb.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hSM 3) (by positivity))
    have h2 := Real.rpow_le_rpow (z := 1 / 8) hE0 hEb' (by norm_num)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast M_c 3, ← Real.rpow_mul hMp.le] at h2
    refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
    calc M_c ^ (1 / 2 : ℝ) * ((p : ℝ) ^ (-γ * (1 / 8 : ℝ)) * M_c ^ ((3 : ℕ) * (1 / 8 : ℝ)))
        = (M_c ^ (1 / 2 : ℝ) * M_c ^ ((3 : ℕ) * (1 / 8 : ℝ))) *
            (p : ℝ) ^ (-γ * (1 / 8 : ℝ)) := by ring
      _ = M_c ^ (7 / 8 : ℝ) * (p : ℝ) ^ (-γ / 8) := by
          rw [← Real.rpow_add hMp]; congr 1
          · congr 1; push_cast; ring
          · congr 1; ring
  have hper_a₁ : ∀ a₁ ∈ A₁,
      ‖quadPhaseTrilinearSum Ω₂ a₁ A₂ (paramSlice Ω₁ a₁)‖ ≤
        (M₁ : ℝ) ^ (7 / 8 : ℝ) * 2 * (p : ℝ) ^ (9 / 16 - 3 * γ / 16) := by
    intro a₁ ha₁
    let S₁ := paramSlice Ω₁ a₁
    have hE₁ := hB_en S₁ (hΩ₁_snd a₁ ha₁) (hslice₁_lb a₁ ha₁)
    have hS₁_le : (S₁.card : ℝ) ≤ (M₁ : ℝ) := Nat.cast_le.mpr (hslice₁_ub a₁ ha₁)
    have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) :=
      lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (hslice₁_lb a₁ ha₁)) hS₁_le
    have hswap : quadPhaseTrilinearSum Ω₂ a₁ A₂ S₁ =
        ∑ a₂ ∈ A₂.erase a₁, (quadraticChar (ZMod p) (a₁ - a₂) : ℂ) *
          ∑ b₁ ∈ S₁, ∑ b₂ ∈ paramSlice Ω₂ a₂,
            ZMod.stdAddChar ((4 * (a₁ - a₂))⁻¹ * (b₁ - b₂) ^ 2) := by
      rw [quadPhaseTrilinearSum_def, Finset.sum_comm]
      have her : (∑ a₂ ∈ A₂, ∑ b₁ ∈ S₁, ∑ b₂ ∈ paramSlice Ω₂ a₂,
            (quadraticChar (ZMod p) (a₁ - a₂) : ℂ) *
              ZMod.stdAddChar ((b₁ - b₂) ^ 2 * (4 * (a₁ - a₂))⁻¹)) =
          ∑ a₂ ∈ A₂.erase a₁, ∑ b₁ ∈ S₁, ∑ b₂ ∈ paramSlice Ω₂ a₂,
            (quadraticChar (ZMod p) (a₁ - a₂) : ℂ) *
              ZMod.stdAddChar ((b₁ - b₂) ^ 2 * (4 * (a₁ - a₂))⁻¹) := by
        by_cases hm : a₁ ∈ A₂
        · rw [← Finset.sum_erase_add _ _ hm]; simp
        · rw [Finset.erase_eq_of_notMem hm]
      rw [her]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b₂ _ ↦ by rw [mul_comm ((b₁ - b₂) ^ 2)]
    rw [hswap]
    have hpair : ∀ a₂ ∈ A₂.erase a₁,
        ‖(quadraticChar (ZMod p) (a₁ - a₂) : ℂ) *
            ∑ b₁ ∈ S₁, ∑ b₂ ∈ paramSlice Ω₂ a₂,
              ZMod.stdAddChar ((4 * (a₁ - a₂))⁻¹ * (b₁ - b₂) ^ 2)‖ ≤
          (M₁ : ℝ) ^ (7 / 8 : ℝ) * (M₂ : ℝ) ^ (7 / 8 : ℝ) * (p : ℝ) ^ (1 / 8 - γ / 4) := by
      intro a₂ ha₂
      have ha₂A : a₂ ∈ A₂ := Finset.erase_subset a₁ A₂ ha₂
      have hne : a₁ ≠ a₂ := Ne.symm (Finset.ne_of_mem_erase ha₂)
      have hq : ‖(quadraticChar (ZMod p) (a₁ - a₂) : ℂ)‖ = 1 := by
        rcases quadraticChar_dichotomy (sub_ne_zero.mpr hne) with h1 | hm1 <;> simp [*]
      rw [norm_mul, hq, one_mul]
      let S₂ := paramSlice Ω₂ a₂
      have hS₂_le : (S₂.card : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr (hslice₂_ub a₂ ha₂A)
      have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) :=
        lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (hslice₂_lb a₂ ha₂A)) hS₂_le
      have hf1 := hfactor hM₁_pos hS₁_le (Nat.cast_nonneg _) hE₁
      have hf2 := hfactor hM₂_pos hS₂_le (Nat.cast_nonneg _)
        (hB_en S₂ (hΩ₂_snd a₂ ha₂A) (hslice₂_lb a₂ ha₂A))
      refine (norm_quadPhase_sum_le_addEnergy (four_mul_sub_inv_ne_zero hp2 hne) S₁ S₂).trans ?_
      calc (S₁.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy S₁ S₁ : ℝ) ^ (1 / 8 : ℝ) *
              (S₂.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy S₂ S₂ : ℝ) ^ (1 / 8 : ℝ) *
              (p : ℝ) ^ (1 / 8 : ℝ)
          = ((S₁.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy S₁ S₁ : ℝ) ^ (1 / 8 : ℝ)) *
              ((S₂.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy S₂ S₂ : ℝ) ^ (1 / 8 : ℝ)) *
              (p : ℝ) ^ (1 / 8 : ℝ) := by ring
        _ ≤ ((M₁ : ℝ) ^ (7 / 8 : ℝ) * (p : ℝ) ^ (-γ / 8)) *
              ((M₂ : ℝ) ^ (7 / 8 : ℝ) * (p : ℝ) ^ (-γ / 8)) * (p : ℝ) ^ (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hf1 hf2 (by positivity) (by positivity)) (by positivity)
        _ = (M₁ : ℝ) ^ (7 / 8 : ℝ) * (M₂ : ℝ) ^ (7 / 8 : ℝ) *
              ((p : ℝ) ^ (-γ / 8) * (p : ℝ) ^ (-γ / 8) * (p : ℝ) ^ (1 / 8 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; congr 2; ring
    have hsum := (norm_sum_le (A₂.erase a₁) _).trans (Finset.sum_le_sum hpair)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard_er : ((A₂.erase a₁).card : ℝ) ≤ (A₂.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset a₁ A₂))
    have hAM₂ := card_mul_rpow_seven_eighths_le hp_pos hA₂_lt hbal₂
    calc ‖_‖ ≤ (A₂.card : ℝ) *
            ((M₁ : ℝ) ^ (7 / 8 : ℝ) * (M₂ : ℝ) ^ (7 / 8 : ℝ) * (p : ℝ) ^ (1 / 8 - γ / 4)) :=
          hsum.trans (mul_le_mul_of_nonneg_right hcard_er (by positivity))
      _ = (M₁ : ℝ) ^ (7 / 8 : ℝ) * ((A₂.card : ℝ) * (M₂ : ℝ) ^ (7 / 8 : ℝ)) *
            (p : ℝ) ^ (1 / 8 - γ / 4) := by ring
      _ ≤ (M₁ : ℝ) ^ (7 / 8 : ℝ) * (2 * (p : ℝ) ^ (7 / 16 + (γ / 2) / 8)) *
            (p : ℝ) ^ (1 / 8 - γ / 4) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hAM₂ (by positivity)) (by positivity)
      _ = (M₁ : ℝ) ^ (7 / 8 : ℝ) * 2 *
            ((p : ℝ) ^ (7 / 16 + (γ / 2) / 8) * (p : ℝ) ^ (1 / 8 - γ / 4)) := by ring
      _ = _ := by rw [← Real.rpow_add hp_pos]; congr 2; ring
  have htot := (norm_sum_le A₁ _).trans (Finset.sum_le_sum hper_a₁)
  rw [Finset.sum_const, nsmul_eq_mul] at htot
  have hAM₁ := card_mul_rpow_seven_eighths_le hp_pos hA₁_lt hbal₁
  calc ‖_‖ ≤ ((A₁.card : ℝ) * (M₁ : ℝ) ^ (7 / 8 : ℝ)) * 2 * (p : ℝ) ^ (9 / 16 - 3 * γ / 16) :=
        htot.trans_eq (by ring)
    _ ≤ (2 * (p : ℝ) ^ (7 / 16 + (γ / 2) / 8)) * 2 * (p : ℝ) ^ (9 / 16 - 3 * γ / 16) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAM₁ (by positivity)) (by positivity)
    _ = 4 * ((p : ℝ) ^ (7 / 16 + (γ / 2) / 8) * (p : ℝ) ^ (9 / 16 - 3 * γ / 16)) := by ring
    _ = 4 * (p : ℝ) ^ (1 - γ / 8) := by rw [← Real.rpow_add hp_pos]; congr 2; ring

private lemma bsg_complement_energy_le {p M₁ m : ℕ} [Fact p.Prime] {α γ : ℝ}
    {Ω₂ : Finset (ZMod p × ZMod p)} {A₂ S₁ B₀ : Finset (ZMod p)} (a₁ : ZMod p)
    (hB₀_sub : B₀ ⊆ S₁)
    (hB₀_est : ‖quadPhaseTrilinearSum Ω₂ a₁ A₂ B₀‖ ≤
      (B₀.card : ℝ) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m))
    (hB₀_max : ∀ B ∈ S₁.powerset.filter (fun B ↦ ‖quadPhaseTrilinearSum Ω₂ a₁ A₂ B‖ ≤
      (B.card : ℝ) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m)), B.card ≤ B₀.card)
    (hM₁_ge : (p : ℝ) ^ (1 / 2 - α - γ / 10) ≤ (M₁ : ℝ))
    (hS₁_ub : S₁.card ≤ M₁)
    (hS₁_sqrt : (S₁.card : ℝ) ≤ Real.sqrt (p : ℝ))
    (hγ_le_α : γ ≤ α) (hα_pos : 0 < α)
    (hp_bsg1 : (4 : ℝ) ≤ (p : ℝ) ^ (9 * α / 10))
    (hp_bsg2 : (4096 : ℝ) ≤ (p : ℝ) ^ (16 * α))
    (hdisp_a₁ : ∀ B : Finset (ZMod p),
      (p : ℝ) ^ (1 / 2 - 6 * α) ≤ (B.card : ℝ) →
      (B.card : ℝ) ≤ Real.sqrt (p : ℝ) →
      ((B - B).card : ℝ) ≤ (p : ℝ) ^ (28 * α) * (B.card : ℝ) →
      ‖quadPhaseTrilinearSum Ω₂ a₁ A₂ B‖ ≤
        (B.card : ℝ) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m)) :
    (Finset.addEnergy (S₁ \ B₀) (S₁ \ B₀) : ℝ) ≤ (p : ℝ) ^ (-3 * α) * (M₁ : ℝ) ^ 3 := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let B₁ := S₁ \ B₀
  by_contra! hgt
  have hB₁_cube : (p : ℝ) ^ (-3 * α) * (M₁ : ℝ) ^ 3 < (B₁.card : ℝ) ^ 3 :=
    hgt.trans_le (by exact_mod_cast addEnergy_self_le_cube B₁)
  have hB₁_gt : (p : ℝ) ^ (-α) * (M₁ : ℝ) < (B₁.card : ℝ) := by
    have hpow3 : ((p : ℝ) ^ (-α) * (M₁ : ℝ)) ^ 3 = (p : ℝ) ^ (-3 * α) * (M₁ : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (-α)) 3, ← Real.rpow_mul hp_pos.le]
      congr 2; push_cast; ring
    rw [← hpow3] at hB₁_cube
    by_contra! hle
    exact not_lt_of_ge (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 3) hB₁_cube
  have hB₁_ne : B₁.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hB₁_gt))
  let K : ℝ := (p : ℝ) ^ (3 * α)
  have hK_ge1 : 1 ≤ K := Real.one_le_rpow hp1 (by positivity)
  have hB₁_le_M₁ : (B₁.card : ℝ) ≤ (M₁ : ℝ) :=
    Nat.cast_le.mpr ((Finset.card_le_card Finset.sdiff_subset).trans hS₁_ub)
  have hE_bsg : (B₁.card : ℝ) ^ 3 / K ≤ (Finset.addEnergy B₁ B₁ : ℝ) := by
    calc (B₁.card : ℝ) ^ 3 / K ≤ (M₁ : ℝ) ^ 3 / K :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hB₁_le_M₁ 3) (by positivity)
      _ = (p : ℝ) ^ (-3 * α) * (M₁ : ℝ) ^ 3 := by
          dsimp [K]
          rw [div_eq_inv_mul, ← Real.rpow_neg hp_pos.le]
          congr 2; ring
      _ ≤ _ := hgt.le
  obtain ⟨B₁', hB₁'_sub, hB₁'_lb, hB₁'_diff⟩ :=
    Finset.schoen_balog_szemeredi_gowers_sub hK_ge1 hB₁_ne hE_bsg
  have hB₁'_ge : (p : ℝ) ^ (1 / 2 - 6 * α) ≤ (B₁'.card : ℝ) := by
    have h4K : (p : ℝ) ^ (1 / 2 - 6 * α) * (4 * K) ≤ (B₁.card : ℝ) := by
      calc (p : ℝ) ^ (1 / 2 - 6 * α) * (4 * K)
          ≤ (p : ℝ) ^ (1 / 2 - 6 * α) * ((p : ℝ) ^ (9 * α / 10) * (p : ℝ) ^ (3 * α)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hp_bsg1 (by positivity)) (by positivity)
        _ = (p : ℝ) ^ (-α) * (p : ℝ) ^ (1 / 2 - 11 * α / 10) := by
            rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
            congr 1; ring
        _ ≤ (p : ℝ) ^ (-α) * (p : ℝ) ^ (1 / 2 - α - γ / 10) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) (by positivity)
        _ ≤ (p : ℝ) ^ (-α) * (M₁ : ℝ) := mul_le_mul_of_nonneg_left hM₁_ge (by positivity)
        _ ≤ (B₁.card : ℝ) := hB₁_gt.le
    exact ((le_div_iff₀ (by positivity : 0 < 4 * K)).mpr h4K).trans hB₁'_lb
  have hB₁'_sqrt : (B₁'.card : ℝ) ≤ Real.sqrt (p : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card (hB₁'_sub.trans Finset.sdiff_subset))).trans hS₁_sqrt
  have hB₁'_sub_ub : ((B₁' - B₁').card : ℝ) ≤ (p : ℝ) ^ (28 * α) * (B₁'.card : ℝ) := by
    refine hB₁'_diff.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    calc 4096 * K ^ 4 ≤ (p : ℝ) ^ (16 * α) * ((p : ℝ) ^ (3 * α)) ^ 4 :=
          mul_le_mul_of_nonneg_right hp_bsg2 (by positivity)
      _ = (p : ℝ) ^ (28 * α) := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ (3 * α)) 4, ← Real.rpow_mul hp_pos.le,
            ← Real.rpow_add hp_pos]
          congr 1; push_cast; ring
  have hB₁'_est := hdisp_a₁ B₁' hB₁'_ge hB₁'_sqrt hB₁'_sub_ub
  have hdisj : Disjoint B₀ B₁' := Disjoint.mono_right hB₁'_sub disjoint_sdiff_self_right
  have hunion_good : B₀ ∪ B₁' ∈ S₁.powerset.filter (fun B ↦
      ‖quadPhaseTrilinearSum Ω₂ a₁ A₂ B‖ ≤
        (B.card : ℝ) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset hB₀_sub (hB₁'_sub.trans Finset.sdiff_subset)), ?_⟩
    rw [quadPhaseTrilinearSum_def, Finset.sum_union hdisj,
      ← quadPhaseTrilinearSum_def, ← quadPhaseTrilinearSum_def,
      Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add hB₀_est hB₁'_est)
  have hB₁'_pos : 0 < B₁'.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hB₁'_ge)
  have hle_max := hB₀_max (B₀ ∪ B₁') hunion_good
  rw [Finset.card_union_of_disjoint hdisj] at hle_max
  omega

private lemma balanced_case_c_le {p M₁ M₂ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {m : ℕ} {α γ : ℝ}
    {A A₁ A₂ : Finset (ZMod p)} {Ω₁ Ω₂ : Finset (ZMod p × ZMod p)}
    (hΩ₁_fst : ∀ q ∈ Ω₁, q.1 ∈ A₁) (hΩ₂_fst : ∀ q ∈ Ω₂, q.1 ∈ A₂)
    (hA₁_sub : A₁ ⊆ A) (hA₂_sub : A₂ ⊆ A)
    (hA_card : (A.card : ℝ) ≤ (p : ℝ) ^ α)
    (hM₁_ge : (p : ℝ) ^ (1 / 2 - α - γ / 10) ≤ (M₁ : ℝ))
    (hslice₁_ub : ∀ a₁ ∈ A₁, (paramSlice Ω₁ a₁).card ≤ M₁)
    (hslice₁_sqrt : ∀ a₁ ∈ A₁, ((paramSlice Ω₁ a₁).card : ℝ) ≤ Real.sqrt (p : ℝ))
    (hslice₂_ub : ∀ a₂ ∈ A₂, (paramSlice Ω₂ a₂).card ≤ M₂)
    (hbal₁ : (A₁.card : ℝ) * (M₁ : ℝ) ≤ 2 * Real.sqrt (p : ℝ))
    (hbal₂ : (A₂.card : ℝ) * (M₂ : ℝ) ≤ 2 * Real.sqrt (p : ℝ))
    (hγ_le_α : γ ≤ α) (hα_pos : 0 < α)
    (hp_bsg1 : (4 : ℝ) ≤ (p : ℝ) ^ (9 * α / 10))
    (hp_bsg2 : (4096 : ℝ) ≤ (p : ℝ) ^ (16 * α))
    (hdisp : ∀ (a₁ : ZMod p) (B : Finset (ZMod p)),
      a₁ ∈ A →
      (p : ℝ) ^ (1 / 2 - 6 * α) ≤ (B.card : ℝ) →
      (B.card : ℝ) ≤ Real.sqrt (p : ℝ) →
      ((B - B).card : ℝ) ≤ (p : ℝ) ^ (28 * α) * (B.card : ℝ) →
      ‖quadPhaseTrilinearSum Ω₂ a₁ A₂ B‖ ≤
        (B.card : ℝ) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m)) :
    ‖quadPhaseBilinearSum p Ω₁ Ω₂‖ ≤
      2 * (p : ℝ) ^ (1 - dispersionExp α γ m) + 4 * (p : ℝ) ^ (1 - α / 8) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hA₂_card : (A₂.card : ℝ) ≤ (p : ℝ) ^ α :=
    (Nat.cast_le.mpr (Finset.card_le_card hA₂_sub)).trans hA_card
  have hA₁_card : (A₁.card : ℝ) ≤ (p : ℝ) ^ α :=
    (Nat.cast_le.mpr (Finset.card_le_card hA₁_sub)).trans hA_card
  rw [quadPhaseBilinear_eq_sum_trilinear hΩ₁_fst hΩ₂_fst]
  have hper_a₁ : ∀ a₁ ∈ A₁,
      ‖quadPhaseTrilinearSum Ω₂ a₁ A₂ (paramSlice Ω₁ a₁)‖ ≤
        (M₁ : ℝ) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m) +
          2 * (M₁ : ℝ) ^ (7 / 8 : ℝ) * (p : ℝ) ^ (9 / 16 - α / 4) := by
    intro a₁ ha₁
    let S₁ := paramSlice Ω₁ a₁
    let Good := S₁.powerset.filter fun B ↦
      ‖quadPhaseTrilinearSum Ω₂ a₁ A₂ B‖ ≤
        (B.card : ℝ) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m)
    obtain ⟨B₀, hB₀_mem, hB₀_max⟩ := Finset.exists_max_image Good Finset.card ⟨∅, by simp [Good]⟩
    have hB₀_sub : B₀ ⊆ S₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hB₀_mem).1
    have hB₀_est := (Finset.mem_filter.mp hB₀_mem).2
    let B₁ := S₁ \ B₀
    have hEB₁ := bsg_complement_energy_le a₁ hB₀_sub hB₀_est hB₀_max hM₁_ge
      (hslice₁_ub a₁ ha₁) (hslice₁_sqrt a₁ ha₁) hγ_le_α hα_pos hp_bsg1 hp_bsg2
      (hdisp a₁ · (hA₁_sub ha₁))
    have hB₁_est : ‖quadPhaseTrilinearSum Ω₂ a₁ A₂ B₁‖ ≤
        2 * (M₁ : ℝ) ^ (7 / 8 : ℝ) * (p : ℝ) ^ (9 / 16 - α / 4) := by
      have htri := trilinear_energy_upper_bound hp2 a₁ hA₂_card hslice₂_ub hbal₂ (B₁ := B₁)
      have hB₁_le_M₁ : (B₁.card : ℝ) ≤ (M₁ : ℝ) :=
        Nat.cast_le.mpr ((Finset.card_le_card Finset.sdiff_subset).trans (hslice₁_ub a₁ ha₁))
      have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := lt_of_lt_of_le (by positivity) hM₁_ge
      have h1 := Real.rpow_le_rpow (z := 1 / 2) (Nat.cast_nonneg _) hB₁_le_M₁ (by norm_num)
      have h2 := Real.rpow_le_rpow (z := 1 / 8) (Nat.cast_nonneg _) hEB₁ (by norm_num)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_natCast (M₁ : ℝ) 3, ← Real.rpow_mul hM₁_pos.le] at h2
      refine htri.trans ?_
      calc 2 * (B₁.card : ℝ) ^ (1 / 2 : ℝ) * (Finset.addEnergy B₁ B₁ : ℝ) ^ (1 / 8 : ℝ) *
              (p : ℝ) ^ (9 / 16 + α / 8)
          ≤ 2 * (M₁ : ℝ) ^ (1 / 2 : ℝ) *
              ((p : ℝ) ^ (-3 * α * (1 / 8 : ℝ)) * (M₁ : ℝ) ^ ((3 : ℕ) * (1 / 8 : ℝ))) *
              (p : ℝ) ^ (9 / 16 + α / 8) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
                (by positivity) (by positivity)) (by positivity)
        _ = 2 * ((M₁ : ℝ) ^ (1 / 2 : ℝ) * (M₁ : ℝ) ^ ((3 : ℕ) * (1 / 8 : ℝ))) *
              ((p : ℝ) ^ (-3 * α * (1 / 8 : ℝ)) * (p : ℝ) ^ (9 / 16 + α / 8)) := by ring
        _ = 2 * (M₁ : ℝ) ^ (7 / 8 : ℝ) * (p : ℝ) ^ (9 / 16 - α / 4) := by
            rw [← Real.rpow_add hM₁_pos, ← Real.rpow_add hp_pos]
            congr 1
            · congr 2; push_cast; ring
            · congr 1; ring
    have hS₁_union : S₁ = B₀ ∪ B₁ := (Finset.union_sdiff_of_subset hB₀_sub).symm
    have hB₀_le_M₁ : (B₀.card : ℝ) ≤ (M₁ : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hB₀_sub).trans (hslice₁_ub a₁ ha₁))
    change ‖quadPhaseTrilinearSum Ω₂ a₁ A₂ S₁‖ ≤ _
    rw [hS₁_union, quadPhaseTrilinearSum_def, Finset.sum_union disjoint_sdiff_self_right,
      ← quadPhaseTrilinearSum_def, ← quadPhaseTrilinearSum_def]
    exact (norm_add_le _ _).trans (add_le_add
      (hB₀_est.trans (mul_le_mul_of_nonneg_right hB₀_le_M₁ (by positivity))) hB₁_est)
  have htot := (norm_sum_le A₁ _).trans (Finset.sum_le_sum hper_a₁)
  rw [Finset.sum_const, nsmul_eq_mul, mul_add] at htot
  have h1 : (A₁.card : ℝ) * ((M₁ : ℝ) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m)) ≤
      2 * (p : ℝ) ^ (1 - dispersionExp α γ m) := by
    calc (A₁.card : ℝ) * ((M₁ : ℝ) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m))
        = ((A₁.card : ℝ) * (M₁ : ℝ)) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m) := by ring
      _ ≤ (2 * Real.sqrt (p : ℝ)) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m) :=
          mul_le_mul_of_nonneg_right hbal₁ (by positivity)
      _ = 2 * (p : ℝ) ^ (1 - dispersionExp α γ m) := by
          rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]; congr 2; ring
  have hAM₁ := card_mul_rpow_seven_eighths_le hp_pos hA₁_card hbal₁
  have h2 : (A₁.card : ℝ) * (2 * (M₁ : ℝ) ^ (7 / 8 : ℝ) * (p : ℝ) ^ (9 / 16 - α / 4)) ≤
      4 * (p : ℝ) ^ (1 - α / 8) := by
    calc (A₁.card : ℝ) * (2 * (M₁ : ℝ) ^ (7 / 8 : ℝ) * (p : ℝ) ^ (9 / 16 - α / 4))
        = 2 * ((A₁.card : ℝ) * (M₁ : ℝ) ^ (7 / 8 : ℝ)) * (p : ℝ) ^ (9 / 16 - α / 4) := by ring
      _ ≤ 2 * (2 * (p : ℝ) ^ (7 / 16 + α / 8)) * (p : ℝ) ^ (9 / 16 - α / 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAM₁ (by norm_num)) (by positivity)
      _ = 4 * ((p : ℝ) ^ (7 / 16 + α / 8) * (p : ℝ) ^ (9 / 16 - α / 4)) := by ring
      _ = 4 * (p : ℝ) ^ (1 - α / 8) := by rw [← Real.rpow_add hp_pos]; congr 2; ring
  exact htot.trans (add_le_add h1 h2)

end BalancedSliceBounds

section DyadicAssemblyAndMainTheorem

private lemma nat_log2_succ_sq_le_rpow {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    ((Nat.log 2 p + 1 : ℕ) : ℝ) ^ 2 ≤
      (1 + 1 / ((2 : ℝ) ^ (δ / 4) - 1)) ^ 2 * (p : ℝ) ^ (δ / 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let r : ℕ := Nat.log 2 p
  let η : ℝ := (2 : ℝ) ^ (δ / 4) - 1
  have hη_pos : 0 < η := by
    dsimp [η]
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (δ / 4) := Real.one_lt_rpow (by norm_num) (by positivity)
    linarith
  have h2r_le : (2 : ℝ) ^ r ≤ (p : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hbern : 1 + (r : ℝ) * η ≤ (p : ℝ) ^ (δ / 4) := by
    have h1 : 1 + (r : ℝ) * η ≤ (1 + η) ^ r := by
      have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ η) r
      linarith
    have h1η : 1 + η = (2 : ℝ) ^ (δ / 4) := by dsimp [η]; ring
    rw [h1η, ← Real.rpow_natCast ((2 : ℝ) ^ (δ / 4)) r,
      ← Real.rpow_mul (by norm_num), mul_comm (δ / 4), Real.rpow_mul (by norm_num),
      Real.rpow_natCast] at h1
    exact h1.trans (Real.rpow_le_rpow (z := δ / 4) (by positivity) h2r_le (by positivity))
  have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (1 + 1 / η) * (p : ℝ) ^ (δ / 4) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ (δ / 4) :=
      Real.one_le_rpow (by exact_mod_cast hp) (by positivity)
    have hr_le : (r : ℝ) ≤ (1 / η) * (p : ℝ) ^ (δ / 4) := by
      rw [one_div, le_inv_mul_iff₀ hη_pos]
      linarith
    push_cast
    calc (r : ℝ) + 1 ≤ (1 / η) * (p : ℝ) ^ (δ / 4) + 1 * (p : ℝ) ^ (δ / 4) :=
          add_le_add hr_le (by linarith)
      _ = (1 + 1 / η) * (p : ℝ) ^ (δ / 4) := by ring
  have hsq := pow_le_pow_left₀ (by positivity) hr1 2
  refine hsq.trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (δ / 4)) 2, ← Real.rpow_mul hp_pos.le]
  congr 2; push_cast; ring

private lemma dyadic_shell_partition {p : ℕ}
    {Ω : Finset (ZMod p × ZMod p)} (hΩ_card : Ω.card ≤ p) :
    Ω = (Finset.range (Nat.log 2 p + 1)).biUnion fun j ↦
      Ω.filter fun q ↦ 2 ^ j ≤ (paramSlice Ω q.1).card ∧ (paramSlice Ω q.1).card < 2 ^ (j + 1) := by
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
  constructor
  · intro hq
    have hmem_sl : q.2 ∈ paramSlice Ω q.1 := mem_paramSlice.mpr hq
    have hc_pos : 1 ≤ (paramSlice Ω q.1).card := Finset.card_pos.mpr ⟨q.2, hmem_sl⟩
    have hc_le : (paramSlice Ω q.1).card ≤ p := by
      have hsub_Ω : ({q.1} : Finset (ZMod p)) ×ˢ paramSlice Ω q.1 ⊆ Ω := by
        rintro ⟨r1, r2⟩ hr
        rcases Finset.mem_product.mp hr with ⟨hr1, hr2⟩
        dsimp only at hr1 hr2
        rw [Finset.mem_singleton.mp hr1]
        exact mem_paramSlice.mp hr2
      have hcard_prod : (({q.1} : Finset (ZMod p)) ×ˢ paramSlice Ω q.1).card =
          (paramSlice Ω q.1).card := by simp
      rw [← hcard_prod]
      exact (Finset.card_le_card hsub_Ω).trans hΩ_card
    let j := Nat.log 2 (paramSlice Ω q.1).card
    exact ⟨j, Nat.lt_succ_of_le (Nat.log_mono_right hc_le), hq,
      Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) _⟩
  · rintro ⟨_, _, hq, _, _⟩
    exact hq

private lemma balanced_shell_bound {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {α γ : ℝ}
    (hm_pos : 1 ≤ m) (hα_pos : 0 < α) (hα_lt : α < 1 / 100)
    (hγ_le_α : γ ≤ α)
    (hε₁_pos : 0 < flatChirpExp α γ m)
    {A B_set A₁ A₂ : Finset (ZMod p)} {Ω₁ Ω₂ : Finset (ZMod p × ZMod p)} {M₁ M₂ : ℕ}
    (hA_card : (A.card : ℝ) ≤ (p : ℝ) ^ α)
    (hB_en : HasSubcubicEnergyAboveCubeRoot B_set γ)
    (hΩ₁_fst : ∀ q ∈ Ω₁, q.1 ∈ A₁) (hΩ₂_fst : ∀ q ∈ Ω₂, q.1 ∈ A₂)
    (hΩ₁_snd : ∀ a₁ ∈ A₁, paramSlice Ω₁ a₁ ⊆ B_set)
    (hΩ₂_snd : ∀ a₂ ∈ A₂, paramSlice Ω₂ a₂ ⊆ B_set)
    (hA₁_sub : A₁ ⊆ A) (hA₂_sub : A₂ ⊆ A)
    (hslice₁_lb : ∀ a₁ ∈ A₁, (M₁ : ℝ) / 2 ≤ ((paramSlice Ω₁ a₁).card : ℝ))
    (hslice₂_lb : ∀ a₂ ∈ A₂, (M₂ : ℝ) / 2 ≤ ((paramSlice Ω₂ a₂).card : ℝ))
    (hslice₁_ub : ∀ a₁ ∈ A₁, (paramSlice Ω₁ a₁).card ≤ M₁)
    (hslice₂_ub : ∀ a₂ ∈ A₂, (paramSlice Ω₂ a₂).card ≤ M₂)
    (hslice₁_sqrt : ∀ a₁ ∈ A₁, ((paramSlice Ω₁ a₁).card : ℝ) ≤ Real.sqrt (p : ℝ))
    (hslice₂_sqrt : ∀ a₂ ∈ A₂, ((paramSlice Ω₂ a₂).card : ℝ) ≤ Real.sqrt (p : ℝ))
    (hbal₁ : (A₁.card : ℝ) * (M₁ : ℝ) ≤ 2 * Real.sqrt (p : ℝ))
    (hbal₂ : (A₂.card : ℝ) * (M₂ : ℝ) ≤ 2 * Real.sqrt (p : ℝ))
    (hp_cube : (2 : ℝ) ≤ (p : ℝ) ^ (3 / 20 : ℝ))
    (hp_bsg1 : (4 : ℝ) ≤ (p : ℝ) ^ (9 * α / 10))
    (hp_bsg2 : (4096 : ℝ) ≤ (p : ℝ) ^ (16 * α))
    (hdisp_all : ∀ (Ω_r : Finset (ZMod p × ZMod p)) (A_r B : Finset (ZMod p))
      (a_l : ZMod p) (M_r : ℕ),
      a_l ∈ A → A_r ⊆ A → (p : ℝ) ^ (γ / 2) ≤ (A_r.card : ℝ) →
      (∀ a ∈ A_r, (paramSlice Ω_r a).card ≤ M_r) →
      (A_r.card : ℝ) * (M_r : ℝ) ≤ 2 * Real.sqrt (p : ℝ) →
      (p : ℝ) ^ (1 / 2 - 6 * α) ≤ (B.card : ℝ) →
      (B.card : ℝ) ≤ Real.sqrt (p : ℝ) →
      ((B - B).card : ℝ) ≤ (p : ℝ) ^ (28 * α) * (B.card : ℝ) →
      ‖quadPhaseTrilinearSum Ω_r a_l A_r B‖ ≤
        (B.card : ℝ) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m)) :
    ‖quadPhaseBilinearSum p Ω₁ Ω₂‖ ≤
      6 * (p : ℝ) ^ (1 - flatChirpExp α γ m - min (γ / 20) (α / (m : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let ε₁ := flatChirpExp α γ m
  let δ := min (γ / 20) (α / (m : ℝ))
  have hε₁_val : ε₁ = γ / 120 - 43 * α / (m : ℝ) := by
    dsimp [ε₁]; rw [flatChirpExp_def, bourgainExp_def]; ring
  have hα_m_lt : α / (m : ℝ) < α / 5160 := by
    have hdiv : 43 * α / (m : ℝ) < α / 120 := by linarith [hε₁_pos, hε₁_val, hγ_le_α]
    have hmul := (div_lt_div_iff₀ hmR_pos (by norm_num : (0 : ℝ) < 120)).mp hdiv
    rw [div_lt_div_iff₀ hmR_pos (by norm_num)]; linarith
  have hΩ_card : ∀ (Ω_s : Finset (ZMod p × ZMod p)) (A_s : Finset (ZMod p)) (M_s : ℕ),
      (∀ q ∈ Ω_s, q.1 ∈ A_s) → (∀ a ∈ A_s, (paramSlice Ω_s a).card ≤ M_s) →
      (Ω_s.card : ℝ) ≤ (A_s.card : ℝ) * (M_s : ℝ) := by
    intro Ω_s A_s M_s hfst hub
    have hsub : Ω_s ⊆ A_s.biUnion fun a ↦ ({a} : Finset (ZMod p)) ×ˢ paramSlice Ω_s a :=
      fun q hq ↦ Finset.mem_biUnion.mpr ⟨q.1, hfst q hq,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, mem_paramSlice.mpr hq⟩⟩
    have hc : Ω_s.card ≤ A_s.card * M_s := by
      calc Ω_s.card ≤ (A_s.biUnion fun a ↦ ({a} : Finset (ZMod p)) ×ˢ paramSlice Ω_s a).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ a ∈ A_s, (({a} : Finset (ZMod p)) ×ˢ paramSlice Ω_s a).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ A_s, M_s := Finset.sum_le_sum fun a ha ↦ by
            rw [Finset.card_product, Finset.card_singleton, one_mul]
            exact hub a ha
        _ = A_s.card * M_s := by rw [Finset.sum_const, smul_eq_mul]
    exact_mod_cast hc
  have hexp_g10 : 1 - γ / 10 ≤ 1 - ε₁ - δ := by
    have hδ_le : δ ≤ γ / 20 := min_le_left _ _
    have hpos : 0 < 43 * α / (m : ℝ) := by positivity
    linarith [hε₁_val]
  by_cases hsmall : (A₁.card : ℝ) * (M₁ : ℝ) < (p : ℝ) ^ (1 / 2 - γ / 10) ∨
      (A₂.card : ℝ) * (M₂ : ℝ) < (p : ℝ) ^ (1 / 2 - γ / 10)
  · have hprod_le : ((A₁.card : ℝ) * (M₁ : ℝ)) * ((A₂.card : ℝ) * (M₂ : ℝ)) ≤
        2 * (p : ℝ) ^ (1 - γ / 10) := by
      rcases hsmall with h1 | h2
      · calc _ ≤ (p : ℝ) ^ (1 / 2 - γ / 10) * (2 * Real.sqrt (p : ℝ)) :=
              mul_le_mul h1.le hbal₂ (by positivity) (by positivity)
          _ = 2 * (p : ℝ) ^ (1 - γ / 10) := by
              rw [mul_left_comm, Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]; congr 2; ring
      · calc _ ≤ (2 * Real.sqrt (p : ℝ)) * (p : ℝ) ^ (1 / 2 - γ / 10) :=
              mul_le_mul hbal₁ h2.le (by positivity) (by positivity)
          _ = 2 * (p : ℝ) ^ (1 - γ / 10) := by
              rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]; congr 2; ring
    exact (norm_quadPhaseBilinearSum_le_card_mul Ω₁ Ω₂).trans
      (((mul_le_mul (hΩ_card Ω₁ A₁ M₁ hΩ₁_fst hslice₁_ub)
        (hΩ_card Ω₂ A₂ M₂ hΩ₂_fst hslice₂_ub)
        (Nat.cast_nonneg _) (by positivity)).trans hprod_le).trans
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 hexp_g10)
          (by norm_num)).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))))
  · push Not at hsmall
    have hM_lb : ∀ {A_s : Finset (ZMod p)} {M_s : ℕ}, A_s ⊆ A →
        (p : ℝ) ^ (1 / 2 - γ / 10) ≤ (A_s.card : ℝ) * (M_s : ℝ) →
        (p : ℝ) ^ (1 / 2 - α - γ / 10) ≤ (M_s : ℝ) := by
      intro A_s M_s hAs hAM
      have hAc : (A_s.card : ℝ) ≤ (p : ℝ) ^ α :=
        (Nat.cast_le.mpr (Finset.card_le_card hAs)).trans hA_card
      have h2 := mul_le_mul_of_nonneg_left
        (hAM.trans (mul_le_mul_of_nonneg_right hAc (Nat.cast_nonneg _)))
        (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (-α))
      rw [← Real.rpow_add hp_pos, ← mul_assoc, ← Real.rpow_add hp_pos,
        neg_add_cancel, Real.rpow_zero, one_mul] at h2
      exact (le_of_eq (by congr 1; ring)).trans h2
    have hM₁_ge := hM_lb hA₁_sub hsmall.1
    have hM₂_ge := hM_lb hA₂_sub hsmall.2
    have hexp_c : 2 * (p : ℝ) ^ (1 - dispersionExp α γ m) + 4 * (p : ℝ) ^ (1 - α / 8) ≤
        6 * (p : ℝ) ^ (1 - ε₁ - δ) := by
      have hδ_le : δ ≤ α / (m : ℝ) := min_le_right _ _
      have hdiff : dispersionExp α γ m - ε₁ = α / (m : ℝ) := by
        dsimp [ε₁]; rw [dispersionExp_def, flatChirpExp_def]; ring
      have hε₁_lt : ε₁ < α / 120 := by
        have : 0 < 43 * α / (m : ℝ) := by positivity
        linarith [hε₁_val, hγ_le_α]
      calc _ ≤ 2 * (p : ℝ) ^ (1 - ε₁ - δ) + 4 * (p : ℝ) ^ (1 - ε₁ - δ) :=
            add_le_add
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) (by norm_num))
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) (by norm_num))
        _ = 6 * (p : ℝ) ^ (1 - ε₁ - δ) := by ring
    by_cases hA₂_large : (p : ℝ) ^ (γ / 2) ≤ (A₂.card : ℝ)
    · exact (balanced_case_c_le hp2 hΩ₁_fst hΩ₂_fst hA₁_sub hA₂_sub hA_card hM₁_ge
        hslice₁_ub hslice₁_sqrt hslice₂_ub hbal₁ hbal₂ hγ_le_α hα_pos hp_bsg1 hp_bsg2
        (fun a₁ B ha₁ ↦ hdisp_all Ω₂ A₂ B a₁ M₂ ha₁ hA₂_sub hA₂_large hslice₂_ub hbal₂)).trans
        hexp_c
    · by_cases hA₁_large : (p : ℝ) ^ (γ / 2) ≤ (A₁.card : ℝ)
      · rw [norm_quadPhaseBilinearSum_comm]
        exact (balanced_case_c_le hp2 hΩ₂_fst hΩ₁_fst hA₂_sub hA₁_sub hA_card hM₂_ge
          hslice₂_ub hslice₂_sqrt hslice₁_ub hbal₂ hbal₁ hγ_le_α hα_pos hp_bsg1 hp_bsg2
          (fun a₂ B ha₂ ↦ hdisp_all Ω₁ A₁ B a₂ M₁ ha₂ hA₁_sub hA₁_large hslice₁_ub hbal₁)).trans
          hexp_c
      · push Not at hA₂_large hA₁_large
        have hsl_cube : ∀ {M_s : ℕ}, (p : ℝ) ^ (1 / 2 - α - γ / 10) ≤ (M_s : ℝ) →
            (p : ℝ) ^ (1 / 3 : ℝ) ≤ (M_s : ℝ) / 2 := fun {M_s} hMg ↦ by
          have h1 : (2 : ℝ) * (p : ℝ) ^ (1 / 3 : ℝ) ≤ (p : ℝ) ^ (1 / 2 - α - γ / 10) := by
            calc (2 : ℝ) * (p : ℝ) ^ (1 / 3 : ℝ)
                ≤ (p : ℝ) ^ (3 / 20 : ℝ) * (p : ℝ) ^ (1 / 3 : ℝ) :=
                  mul_le_mul_of_nonneg_right hp_cube (by positivity)
              _ = (p : ℝ) ^ (29 / 60 : ℝ) := by rw [← Real.rpow_add hp_pos]; norm_num
              _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
          linarith
        have hb := balanced_case_b_le hp2 hB_en hΩ₁_fst hΩ₂_fst hΩ₁_snd hΩ₂_snd
          hA₁_large.le hA₂_large.le
          (fun a₁ ha₁ ↦ (hsl_cube hM₁_ge).trans (hslice₁_lb a₁ ha₁))
          (fun a₂ ha₂ ↦ (hsl_cube hM₂_ge).trans (hslice₂_lb a₂ ha₂))
          hslice₁_ub hslice₂_ub hbal₁ hbal₂
        have hexp : 1 - γ / 8 ≤ 1 - ε₁ - δ := by
          have hδ_le : δ ≤ γ / 20 := min_le_left _ _
          have : 0 < 43 * α / (m : ℝ) := by positivity
          linarith [hε₁_val]
        exact hb.trans ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hp1 hexp) (by norm_num)).trans
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))

private lemma dyadic_shell_balance_and_slice {p : ℕ}
    (A : Finset (ZMod p)) {Ω : Finset (ZMod p × ZMod p)}
    (hcard : (Ω.card : ℝ) ≤ Real.sqrt (p : ℝ)) (j : ℕ) :
    (((A.filter fun a ↦ 2 ^ j ≤ (paramSlice Ω a).card ∧
        (paramSlice Ω a).card < 2 ^ (j + 1)).card : ℝ) * (2 ^ (j + 1) : ℕ) ≤
      2 * Real.sqrt (p : ℝ)) ∧
      ∀ a : ZMod p, ((paramSlice Ω a).card : ℝ) ≤ Real.sqrt (p : ℝ) := by
  refine ⟨?_, fun a ↦ ?_⟩
  · let Aj := A.filter fun a ↦ 2 ^ j ≤ (paramSlice Ω a).card ∧ (paramSlice Ω a).card < 2 ^ (j + 1)
    have hsub_u : (Aj.biUnion fun a ↦ ({a} : Finset (ZMod p)) ×ˢ paramSlice Ω a) ⊆ Ω := by
      rintro ⟨r1, r2⟩ hq
      rcases Finset.mem_biUnion.mp hq with ⟨a, _, hmem⟩
      rcases Finset.mem_product.mp hmem with ⟨ha1, hb⟩
      dsimp only at ha1 hb
      rw [Finset.mem_singleton.mp ha1]; exact mem_paramSlice.mp hb
    have hdisj_a : (Aj : Set (ZMod p)).PairwiseDisjoint
        (fun a ↦ ({a} : Finset (ZMod p)) ×ˢ paramSlice Ω a) := by
      intro x _ y _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro q h1 h2; simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
    have hnat : Aj.card * 2 ^ j ≤ Ω.card := by
      calc Aj.card * 2 ^ j = ∑ _a ∈ Aj, 2 ^ j := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ Aj, (paramSlice Ω a).card :=
            Finset.sum_le_sum fun a ha ↦ (Finset.mem_filter.mp ha).2.1
        _ = (Aj.biUnion fun a ↦ ({a} : Finset (ZMod p)) ×ˢ paramSlice Ω a).card := by
            rw [Finset.card_biUnion hdisj_a]; simp
        _ ≤ Ω.card := Finset.card_le_card hsub_u
    have hcast : (Aj.card : ℝ) * (2 ^ j : ℕ) ≤ (Ω.card : ℝ) := by exact_mod_cast hnat
    calc (Aj.card : ℝ) * (2 ^ (j + 1) : ℕ) = 2 * ((Aj.card : ℝ) * (2 ^ j : ℕ)) := by
          rw [pow_succ]; push_cast; ring
      _ ≤ 2 * Real.sqrt (p : ℝ) := mul_le_mul_of_nonneg_left (hcast.trans hcard) (by norm_num)
  · have hsub_a : ({a} : Finset (ZMod p)) ×ˢ paramSlice Ω a ⊆ Ω := by
      rintro ⟨r1, r2⟩ hq
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      dsimp only at hq1 hq2
      rw [Finset.mem_singleton.mp hq1]; exact mem_paramSlice.mp hq2
    have hc_prod : (({a} : Finset (ZMod p)) ×ˢ paramSlice Ω a).card = (paramSlice Ω a).card := by
      simp
    have hc_le : (paramSlice Ω a).card ≤ Ω.card := by
      rw [← hc_prod]; exact Finset.card_le_card hsub_a
    exact (Nat.cast_le.mpr hc_le).trans hcard

private lemma dyadic_shells_bilinear_le {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {α γ : ℝ}
    (hm_pos : 1 ≤ m) (hα_pos : 0 < α) (hα_lt : α < 1 / 100)
    (hγ_pos : 0 < γ) (hγ_le_α : γ ≤ α) (hε₁_pos : 0 < flatChirpExp α γ m)
    {A B_set : Finset (ZMod p)} {Ω₁ Ω₂ : Finset (ZMod p × ZMod p)}
    (hA_card : (A.card : ℝ) ≤ (p : ℝ) ^ α)
    (hB_en : HasSubcubicEnergyAboveCubeRoot B_set γ)
    (hΩ₁_sub : Ω₁ ⊆ A ×ˢ B_set) (hΩ₂_sub : Ω₂ ⊆ A ×ˢ B_set)
    (hΩ₁_card : (Ω₁.card : ℝ) ≤ Real.sqrt (p : ℝ))
    (hΩ₂_card : (Ω₂.card : ℝ) ≤ Real.sqrt (p : ℝ))
    (hp_cube : (2 : ℝ) ≤ (p : ℝ) ^ (3 / 20 : ℝ))
    (hp_bsg1 : (4 : ℝ) ≤ (p : ℝ) ^ (9 * α / 10))
    (hp_bsg2 : (4096 : ℝ) ≤ (p : ℝ) ^ (16 * α))
    (hp_clog : 6 * (1 + 1 / ((2 : ℝ) ^ (min (γ / 20) (α / (m : ℝ)) / 4) - 1)) ^ 2 ≤
      (p : ℝ) ^ (min (γ / 20) (α / (m : ℝ)) / 2))
    (hdisp_all : ∀ (Ω_r : Finset (ZMod p × ZMod p)) (A_r B : Finset (ZMod p))
      (a_l : ZMod p) (M_r : ℕ),
      a_l ∈ A → A_r ⊆ A → (p : ℝ) ^ (γ / 2) ≤ (A_r.card : ℝ) →
      (∀ a ∈ A_r, (paramSlice Ω_r a).card ≤ M_r) →
      (A_r.card : ℝ) * (M_r : ℝ) ≤ 2 * Real.sqrt (p : ℝ) →
      (p : ℝ) ^ (1 / 2 - 6 * α) ≤ (B.card : ℝ) →
      (B.card : ℝ) ≤ Real.sqrt (p : ℝ) →
      ((B - B).card : ℝ) ≤ (p : ℝ) ^ (28 * α) * (B.card : ℝ) →
      ‖quadPhaseTrilinearSum Ω_r a_l A_r B‖ ≤
        (B.card : ℝ) * (p : ℝ) ^ (1 / 2 - dispersionExp α γ m)) :
    ‖quadPhaseBilinearSum p Ω₁ Ω₂‖ ≤ (p : ℝ) ^ (1 - flatChirpExp α γ m) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let δ : ℝ := min (γ / 20) (α / (m : ℝ))
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hα_pos (Nat.cast_pos.mpr hm_pos))
  have hΩ_le_p : ∀ {Ω_s : Finset (ZMod p × ZMod p)},
      (Ω_s.card : ℝ) ≤ Real.sqrt (p : ℝ) → Ω_s.card ≤ p := fun hcard ↦ by
    have hsqrt_le : Real.sqrt (p : ℝ) ≤ (p : ℝ) := (Real.sqrt_le_left hp_pos.le).mpr (by nlinarith)
    exact_mod_cast hcard.trans hsqrt_le
  let J := Finset.range (Nat.log 2 p + 1)
  let sh : Finset (ZMod p × ZMod p) → ℕ → Finset (ZMod p × ZMod p) := fun Ω j ↦
    Ω.filter fun q ↦ 2 ^ j ≤ (paramSlice Ω q.1).card ∧ (paramSlice Ω q.1).card < 2 ^ (j + 1)
  have hdisj_sh : ∀ Ω : Finset (ZMod p × ZMod p), (J : Set ℕ).PairwiseDisjoint (sh Ω) := by
    intro Ω j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro q h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨hl1, hu1⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨hl2, hu2⟩
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd (hu1.trans_le (Nat.pow_le_pow_right (by decide) hlt)) (not_lt_of_ge hl2)
    · exact hne rfl
    · exact absurd (hu2.trans_le (Nat.pow_le_pow_right (by decide) hgt)) (not_lt_of_ge hl1)
  have hsum_shells : quadPhaseBilinearSum p Ω₁ Ω₂ =
      ∑ j₁ ∈ J, ∑ j₂ ∈ J, quadPhaseBilinearSum p (sh Ω₁ j₁) (sh Ω₂ j₂) := by
    rw [quadPhaseBilinearSum_def]
    conv_lhs => rw [dyadic_shell_partition (hΩ_le_p hΩ₁_card)]
    rw [Finset.sum_biUnion (hdisj_sh Ω₁)]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    trans ∑ p₁ ∈ sh Ω₁ j₁, ∑ j₂ ∈ J, ∑ p₂ ∈ sh Ω₂ j₂,
        (quadraticChar (ZMod p) (p₁.1 - p₂.1) : ℂ) *
          ZMod.stdAddChar ((p₁.2 - p₂.2) ^ 2 * (4 * (p₁.1 - p₂.1))⁻¹)
    · refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      conv_lhs => rw [dyadic_shell_partition (hΩ_le_p hΩ₂_card)]
      exact Finset.sum_biUnion (hdisj_sh Ω₂)
    · exact Finset.sum_comm
  have hsh_sl : ∀ (Ω : Finset (ZMod p × ZMod p)) (j : ℕ) (a : ZMod p),
      a ∈ A.filter (fun x ↦ 2 ^ j ≤ (paramSlice Ω x).card ∧ (paramSlice Ω x).card < 2 ^ (j + 1)) →
      paramSlice (sh Ω j) a = paramSlice Ω a := fun Ω j a ha ↦ by
    ext b; simp only [mem_paramSlice, sh, Finset.mem_filter]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (Finset.mem_filter.mp ha).2⟩⟩
  have hsh_bal : ∀ (Ω : Finset (ZMod p × ZMod p))
      (hcard : (Ω.card : ℝ) ≤ Real.sqrt (p : ℝ)) (j : ℕ),
      ((A.filter fun a ↦ 2 ^ j ≤ (paramSlice Ω a).card ∧
        (paramSlice Ω a).card < 2 ^ (j + 1)).card : ℝ) * (2 ^ (j + 1) : ℕ) ≤
        2 * Real.sqrt (p : ℝ) := fun _ hcard j ↦ (dyadic_shell_balance_and_slice A hcard j).1
  have hslice_sqrt : ∀ (Ω : Finset (ZMod p × ZMod p))
      (hcard : (Ω.card : ℝ) ≤ Real.sqrt (p : ℝ)) (a : ZMod p),
      ((paramSlice Ω a).card : ℝ) ≤ Real.sqrt (p : ℝ) :=
    fun _ hcard a ↦ (dyadic_shell_balance_and_slice A hcard 0).2 a
  have hsh_est : ∀ j₁ ∈ J, ∀ j₂ ∈ J,
      ‖quadPhaseBilinearSum p (sh Ω₁ j₁) (sh Ω₂ j₂)‖ ≤
        6 * (p : ℝ) ^ (1 - flatChirpExp α γ m - δ) := fun j₁ _ j₂ _ ↦
    balanced_shell_bound hp2 hm_pos hα_pos hα_lt hγ_le_α hε₁_pos hA_card hB_en
      (fun q hq ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_product.mp (hΩ₁_sub (Finset.mem_filter.mp hq).1)).1,
          (Finset.mem_filter.mp hq).2⟩)
      (fun q hq ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_product.mp (hΩ₂_sub (Finset.mem_filter.mp hq).1)).1,
          (Finset.mem_filter.mp hq).2⟩)
      (fun _ _ _ hb ↦
        (Finset.mem_product.mp (hΩ₁_sub (Finset.mem_filter.mp (mem_paramSlice.mp hb)).1)).2)
      (fun _ _ _ hb ↦
        (Finset.mem_product.mp (hΩ₂_sub (Finset.mem_filter.mp (mem_paramSlice.mp hb)).1)).2)
      (Finset.filter_subset _ A) (Finset.filter_subset _ A)
      (M₁ := 2 ^ (j₁ + 1)) (M₂ := 2 ^ (j₂ + 1))
      (fun a₁ ha₁ ↦ by
        rw [hsh_sl Ω₁ j₁ a₁ ha₁]
        have hc : ((2 ^ j₁ : ℕ) : ℝ) ≤ ((paramSlice Ω₁ a₁).card : ℝ) :=
          by exact_mod_cast (Finset.mem_filter.mp ha₁).2.1
        exact (by rw [pow_succ]; push_cast; ring : ((2 ^ (j₁ + 1) : ℕ) : ℝ) / 2 = _).trans_le hc)
      (fun a₂ ha₂ ↦ by
        rw [hsh_sl Ω₂ j₂ a₂ ha₂]
        have hc : ((2 ^ j₂ : ℕ) : ℝ) ≤ ((paramSlice Ω₂ a₂).card : ℝ) :=
          by exact_mod_cast (Finset.mem_filter.mp ha₂).2.1
        exact (by rw [pow_succ]; push_cast; ring : ((2 ^ (j₂ + 1) : ℕ) : ℝ) / 2 = _).trans_le hc)
      (fun a₁ ha₁ ↦ by rw [hsh_sl Ω₁ j₁ a₁ ha₁]; exact (Finset.mem_filter.mp ha₁).2.2.le)
      (fun a₂ ha₂ ↦ by rw [hsh_sl Ω₂ j₂ a₂ ha₂]; exact (Finset.mem_filter.mp ha₂).2.2.le)
      (fun a₁ ha₁ ↦ by rw [hsh_sl Ω₁ j₁ a₁ ha₁]; exact hslice_sqrt Ω₁ hΩ₁_card a₁)
      (fun a₂ ha₂ ↦ by rw [hsh_sl Ω₂ j₂ a₂ ha₂]; exact hslice_sqrt Ω₂ hΩ₂_card a₂)
      (hsh_bal Ω₁ hΩ₁_card j₁) (hsh_bal Ω₂ hΩ₂_card j₂)
      hp_cube hp_bsg1 hp_bsg2 hdisp_all
  rw [hsum_shells]
  have h1 : ‖∑ j₁ ∈ J, ∑ j₂ ∈ J, quadPhaseBilinearSum p (sh Ω₁ j₁) (sh Ω₂ j₂)‖ ≤
      ((Nat.log 2 p + 1 : ℕ) : ℝ) ^ 2 * (6 * (p : ℝ) ^ (1 - flatChirpExp α γ m - δ)) := by
    refine (norm_sum_le J _).trans ?_
    have hin : ∀ j₁ ∈ J, ‖∑ j₂ ∈ J, quadPhaseBilinearSum p (sh Ω₁ j₁) (sh Ω₂ j₂)‖ ≤
        (J.card : ℝ) * (6 * (p : ℝ) ^ (1 - flatChirpExp α γ m - δ)) := fun j₁ hj₁ ↦
      ((norm_sum_le J _).trans (Finset.sum_le_sum (hsh_est j₁ hj₁))).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have hout : (∑ j₁ ∈ J, ‖∑ j₂ ∈ J, quadPhaseBilinearSum p (sh Ω₁ j₁) (sh Ω₂ j₂)‖) ≤
        (J.card : ℝ) * ((J.card : ℝ) * (6 * (p : ℝ) ^ (1 - flatChirpExp α γ m - δ))) :=
      (Finset.sum_le_sum hin).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    refine hout.trans_eq ?_
    dsimp [J]; rw [Finset.card_range]; ring
  have hlog := nat_log2_succ_sq_le_rpow (Fact.out : p.Prime).one_lt.le hδ_pos
  calc ‖_‖ ≤ ((1 + 1 / ((2 : ℝ) ^ (δ / 4) - 1)) ^ 2 * (p : ℝ) ^ (δ / 2)) *
          (6 * (p : ℝ) ^ (1 - flatChirpExp α γ m - δ)) :=
        h1.trans (mul_le_mul_of_nonneg_right hlog (by positivity))
    _ = (6 * (1 + 1 / ((2 : ℝ) ^ (δ / 4) - 1)) ^ 2) *
          ((p : ℝ) ^ (δ / 2) * (p : ℝ) ^ (1 - flatChirpExp α γ m - δ)) := by ring
    _ ≤ (p : ℝ) ^ (δ / 2) * ((p : ℝ) ^ (δ / 2) * (p : ℝ) ^ (1 - flatChirpExp α γ m - δ)) :=
        mul_le_mul_of_nonneg_right hp_clog (by positivity)
    _ = (p : ℝ) ^ (1 - flatChirpExp α γ m) := by
        rw [← mul_assoc, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
        congr 1; ring

/-- **Flat Exponential-Sum Bound for Quadratic Chirp Dictionaries**:
for any positive even integer `m`, `0 < α < 1 / 100`, and `0 < γ ≤ min α (1 / (3 * m))`, there
exists an explicit prime threshold `p₀` such that for every prime `p ≥ p₀`, every reciprocally
`m`-dissociative `A ⊆ ZMod p` with `|A| ≤ p^α`, every `B ⊆ ZMod p` satisfying
`HasSubcubicEnergyAboveCubeRoot B γ`, and all disjoint `Ω₁, Ω₂ ⊆ A ×ˢ B` with
`|Ω₁| ≤ √p` and `|Ω₂| ≤ √p`,
`‖∑_{p₁ ∈ Ω₁} ∑_{p₂ ∈ Ω₂} ⟨u_{p₁}, u_{p₂}⟩‖ ≤ p^(1 / 2 - flatChirpExp α γ m)`. -/
theorem exists_flat_chirp_sum_bound {m : ℕ} (hm_pos : 1 ≤ m) (hm_even : Even m)
    {α γ : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / 100)
    (hγ_pos : 0 < γ) (hγ_le_α : γ ≤ α) (hγ_le_m : γ ≤ 1 / (3 * (m : ℝ))) :
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ (A B : Finset (ZMod p)) (Ω₁ Ω₂ : Finset (ZMod p × ZMod p)),
        (A.card : ℝ) ≤ (p : ℝ) ^ α →
        IsReciprocalDissociative A m →
        HasSubcubicEnergyAboveCubeRoot B γ →
        Ω₁ ⊆ A ×ˢ B →
        Ω₂ ⊆ A ×ˢ B →
        Disjoint Ω₁ Ω₂ →
        (Ω₁.card : ℝ) ≤ Real.sqrt (p : ℝ) →
        (Ω₂.card : ℝ) ≤ Real.sqrt (p : ℝ) →
        ‖∑ p₁ ∈ Ω₁, ∑ p₂ ∈ Ω₂, Matrix.cvecInner (chirpCol p p₁) (chirpCol p p₂)‖ ≤
          (p : ℝ) ^ (1 / 2 - flatChirpExp α γ m) := by
  by_cases hε₁_nonpos : flatChirpExp α γ m ≤ 0
  · refine ⟨3, fun p _ hp3 _ _ Ω₁ Ω₂ _ _ _ _ _ hdisj hΩ₁_card hΩ₂_card ↦ ?_⟩
    have hp2 : p ≠ 2 := by omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    rw [norm_sum_cvecInner_chirpCol_eq hp2 hdisj, ← quadPhaseBilinearSum_def]
    calc (1 / Real.sqrt (p : ℝ)) * ‖quadPhaseBilinearSum p Ω₁ Ω₂‖
        ≤ (1 / Real.sqrt (p : ℝ)) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) :=
          mul_le_mul_of_nonneg_left
            ((norm_quadPhaseBilinearSum_le_card_mul Ω₁ Ω₂).trans
              (mul_le_mul hΩ₁_card hΩ₂_card (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
            (by positivity)
      _ = (p : ℝ) ^ (1 / 2 : ℝ) := by
          have hsq : (1 / Real.sqrt (p : ℝ)) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) =
              Real.sqrt (p : ℝ) := by field_simp [(Real.sqrt_pos.mpr hp_pos).ne']
          rw [hsq, Real.sqrt_eq_rpow]
      _ ≤ (p : ℝ) ^ (1 / 2 - flatChirpExp α γ m) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  · push Not at hε₁_nonpos
    obtain ⟨p_disp, hp_disp⟩ := exists_quadPhaseTrilinearSum_bound hm_pos hm_even
      hα_pos hα_lt hγ_pos hγ_le_m
    have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    let δ : ℝ := min (γ / 20) (α / (m : ℝ))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    let C_log : ℝ := 6 * (1 + 1 / ((2 : ℝ) ^ (δ / 4) - 1)) ^ 2
    let Q₁ : ℕ := ⌈(2 : ℝ) ^ (1 / (3 / 20 : ℝ))⌉₊
    let Q₂ : ℕ := ⌈(4 : ℝ) ^ (1 / (9 * α / 10))⌉₊
    let Q₃ : ℕ := ⌈(4096 : ℝ) ^ (1 / (16 * α))⌉₊
    let Q₄ : ℕ := ⌈C_log ^ (1 / (δ / 2))⌉₊
    refine ⟨max 3 (max p_disp (max Q₁ (max Q₂ (max Q₃ Q₄)))), ?_⟩
    intro p _ hp_ge A B_set Ω₁ Ω₂ hA_card hdiss hB_en hΩ₁_sub hΩ₂_sub hdisj hΩ₁_card hΩ₂_card
    have hp3 : 3 ≤ p := (le_max_left _ _).trans hp_ge
    have hp2 : p ≠ 2 := by omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hp_rpow_ge : ∀ {C e : ℝ}, 0 ≤ C → 0 < e → ⌈C ^ (1 / e)⌉₊ ≤ p → C ≤ (p : ℝ) ^ e := by
      intro C e hC he hceil
      have hpR : C ^ (1 / e) ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have h1 := Real.rpow_le_rpow (z := e) (by positivity) hpR he.le
      rwa [← Real.rpow_mul hC, one_div_mul_cancel he.ne', Real.rpow_one] at h1
    have hp_d : p_disp ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp_ge
    have hp_cube : (2 : ℝ) ≤ (p : ℝ) ^ (3 / 20 : ℝ) :=
      hp_rpow_ge (by positivity) (by positivity)
        (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hp_ge)
    have hp_bsg1 : (4 : ℝ) ≤ (p : ℝ) ^ (9 * α / 10) :=
      hp_rpow_ge (by positivity) (by positivity) (((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hp_ge)
    have hp_bsg2 : (4096 : ℝ) ≤ (p : ℝ) ^ (16 * α) :=
      hp_rpow_ge (by positivity) (by positivity) (((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hp_ge)
    have hp_clog : C_log ≤ (p : ℝ) ^ (δ / 2) :=
      hp_rpow_ge (by dsimp [C_log]; positivity) (by positivity)
        (((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))).trans hp_ge)
    rw [norm_sum_cvecInner_chirpCol_eq hp2 hdisj, ← quadPhaseBilinearSum_def]
    have hbilin := dyadic_shells_bilinear_le hp2 hm_pos hα_pos hα_lt hγ_pos hγ_le_α hε₁_nonpos
      hA_card hB_en hΩ₁_sub hΩ₂_sub hΩ₁_card hΩ₂_card hp_cube hp_bsg1 hp_bsg2 hp_clog
      (fun Ω_r A_r B a_l M_r ↦ hp_disp p hp_d Ω_r A A_r B a_l M_r hdiss)
    calc (1 / Real.sqrt (p : ℝ)) * ‖quadPhaseBilinearSum p Ω₁ Ω₂‖
        ≤ (1 / Real.sqrt (p : ℝ)) * (p : ℝ) ^ (1 - flatChirpExp α γ m) :=
          mul_le_mul_of_nonneg_left hbilin (by positivity)
      _ = (p : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ (1 - flatChirpExp α γ m) := by
          rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hp_pos.le]
      _ = (p : ℝ) ^ (1 / 2 - flatChirpExp α γ m) := by
          rw [← Real.rpow_add hp_pos]; congr 1; ring

/-- Concrete non-vacuity witness on `ZMod 5` verifying `HasSubcubicEnergyAboveCubeRoot ∅` and
`quadPhaseBilinearSum` swap symmetry. -/
theorem flatChirpBound_witness :
    HasSubcubicEnergyAboveCubeRoot (∅ : Finset (ZMod 5)) (1 / 100) ∧
      ‖quadPhaseBilinearSum 5 {(0, 1)} {(1, 0)}‖ =
        ‖quadPhaseBilinearSum 5 {(1, 0)} {(0, 1)}‖ := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨hasSubcubicEnergyAboveCubeRoot_empty _, norm_quadPhaseBilinearSum_comm _ _⟩

end DyadicAssemblyAndMainTheorem

end FlatExponentialSum
