module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.InterlacedCBC
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Gevrey-SPOD Weights and Dimension-Independent Higher-Order QMC Error Bounds

This module defines Smoothness-Driven Product and Order Dependent (SPOD) weights adapted to
parametric Gevrey derivative bounds, proves the dimension-independent Sobolev norm bound,
establishes dimension-independent summability of the Gevrey-SPOD CBC sum for all
`0 < p ≤ 1 / s_y` (including the critical Gevrey endpoint `p = 1 / s_y` without any smallness
assumption on `‖β‖_{ℓ^p}`), and derives the dimension-independent higher-order QMC
error bound `O(N^{-1 / p})` for interlaced polynomial lattice rules.

## Main declarations

- `QMC.gevreySpodOrder`: optimal interlacing order `α(p) = ⌊1 / p⌋₊ + 1`.
- `QMC.gevreySpodWeight`: Gevrey-SPOD subset weights `γ_u` (`γ_∅ = 1`).
- `QMC.sobolevNorm_le_of_gevrey_bound`: Gevrey-to-SPOD norm bound `≤ C₁`.
- `QMC.gevreySpodCbcSum`: finite-dimensional Gevrey-SPOD CBC sum for dimension `s`.
- `QMC.gevreySpodSumConst`: dimension-independent supremum `S_SPOD = sup_s gevreySpodCbcSum ... s`.
- `QMC.bddAbove_gevreySpodCbcSum_range`: finiteness of `S_SPOD` for all `0 < p ≤ 1 / s_y`,
  including the critical endpoint `p = 1 / s_y`.
- `QMC.gevreyQmcConst`: dimension-independent QMC error constant `C_QMC = (4 * S_SPOD) ^ (1 / p)`.
- `QMC.exists_interlacedPolyLattice_gevrey_qmc_error`: dimension-independent higher-order QMC
  error bound `≤ C_QMC * ‖F‖ * (b ^ m) ^ (-1 / p)` and `≤ C_QMC * C₁ * (b ^ m) ^ (-1 / p)`
  for Gevrey integrands.
-/

@[expose] public section

open scoped BigOperators ENNReal Polynomial Topology
open MeasureTheory Set Filter Polynomial

namespace QMC

/-! ### Optimal interlacing order and Gevrey-SPOD weights -/

/-- Interlacing order `α(p) = ⌊1 / p⌋₊ + 1` associated to summability exponent `p`. -/
noncomputable def gevreySpodOrder (p : ℝ) : ℕ :=
  ⌊1 / p⌋₊ + 1

lemma gevreySpodOrder_def (p : ℝ) : gevreySpodOrder p = ⌊1 / p⌋₊ + 1 := rfl

@[simp, grind =]
lemma gevreySpodOrder_zero : gevreySpodOrder 0 = 1 := by
  simp [gevreySpodOrder]

lemma two_le_gevreySpodOrder {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    2 ≤ gevreySpodOrder p := by
  rw [gevreySpodOrder_def]
  have h1 : (1 : ℝ) ≤ 1 / p := one_le_one_div hp0 hp1
  have hfl : 1 ≤ ⌊1 / p⌋₊ := Nat.one_le_iff_ne_zero.2 (Nat.floor_pos.2 h1).ne'
  omega

lemma inv_gevreySpodOrder_lt {p : ℝ} (hp0 : 0 < p) :
    1 / (gevreySpodOrder p : ℝ) < p := by
  rw [gevreySpodOrder_def]
  have hlt : 1 / p < (⌊1 / p⌋₊ + 1 : ℕ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / p)
  have hαpos : (0 : ℝ) < (⌊1 / p⌋₊ + 1 : ℕ) := by positivity
  rw [div_lt_iff₀ hαpos]
  rw [div_lt_iff₀ hp0] at hlt
  linarith

/-- Finite index set of multi-indices `ν : Fin s → ℕ` supported on `u` with entries in
`{1, ..., α}` on `u` and `0` outside `u`. -/
def gevreySpodIndexSet {s : ℕ} (α : ℕ) (u : Finset (Fin s)) : Finset (Fin s → ℕ) :=
  Fintype.piFinset fun j : Fin s ↦ if j ∈ u then Finset.Icc 1 α else {0}

lemma gevreySpodIndexSet_def {s : ℕ} (α : ℕ) (u : Finset (Fin s)) :
    gevreySpodIndexSet α u =
      Fintype.piFinset fun j : Fin s ↦ if j ∈ u then Finset.Icc 1 α else {0} := rfl

@[simp, grind =]
lemma mem_gevreySpodIndexSet {s : ℕ} {α : ℕ} {u : Finset (Fin s)} {ν : Fin s → ℕ} :
    ν ∈ gevreySpodIndexSet α u ↔
      ∀ j : Fin s, (j ∈ u → 1 ≤ ν j ∧ ν j ≤ α) ∧ (j ∉ u → ν j = 0) := by
  simp only [gevreySpodIndexSet, Fintype.mem_piFinset]
  constructor
  · intro h j
    have hj := h j
    split_ifs at hj with hju
    · exact ⟨fun _ ↦ Finset.mem_Icc.1 hj, fun hn ↦ absurd hju hn⟩
    · exact ⟨fun hm ↦ absurd hm hju, fun _ ↦ Finset.mem_singleton.1 hj⟩
  · intro h j
    split_ifs with hju
    · exact Finset.mem_Icc.2 ((h j).1 hju)
    · exact Finset.mem_singleton.2 ((h j).2 hju)

/-- Gevrey-SPOD (Smoothness-Driven Product and Order Dependent) weights `γ_u` on subsets
`u ⊆ Fin s`: `γ_∅ = 1`, and for nonempty `u`, summing `C₂^{|ν|} * (|ν|!)^{s_y}` times
`∏_{j ∈ u} (2^{δ(ν_j, α)} β_j^{ν_j})` over `ν ∈ gevreySpodIndexSet α u`. -/
noncomputable def gevreySpodWeight {s : ℕ} (α : ℕ) (C₂ s_y : ℝ) (β : ℕ → ℝ)
    (u : Finset (Fin s)) : ℝ :=
  if u = ∅ then 1
  else
    ∑ ν ∈ gevreySpodIndexSet α u,
      C₂ ^ (∑ j : Fin s, ν j) * (((∑ j : Fin s, ν j).factorial : ℝ) ^ s_y) *
        ∏ j ∈ u, ((if ν j = α then (2 : ℝ) else 1) * (β j.1) ^ (ν j))

lemma gevreySpodWeight_def {s : ℕ} (α : ℕ) (C₂ s_y : ℝ) (β : ℕ → ℝ)
    (u : Finset (Fin s)) :
    gevreySpodWeight α C₂ s_y β u =
      if u = ∅ then 1
      else
        ∑ ν ∈ gevreySpodIndexSet α u,
          C₂ ^ (∑ j : Fin s, ν j) * (((∑ j : Fin s, ν j).factorial : ℝ) ^ s_y) *
            ∏ j ∈ u, ((if ν j = α then (2 : ℝ) else 1) * (β j.1) ^ (ν j)) := rfl

@[simp, grind =]
lemma gevreySpodWeight_empty {s : ℕ} (α : ℕ) (C₂ s_y : ℝ) (β : ℕ → ℝ) :
    gevreySpodWeight α C₂ s_y β (∅ : Finset (Fin s)) = 1 := by
  simp [gevreySpodWeight]

lemma gevreySpodWeight_nonneg {s : ℕ} {α : ℕ} {C₂ s_y : ℝ} {β : ℕ → ℝ}
    (hC₂ : 0 ≤ C₂) (hβ : ∀ j, 0 ≤ β j) (u : Finset (Fin s)) :
    0 ≤ gevreySpodWeight α C₂ s_y β u := by
  rw [gevreySpodWeight_def]
  split_ifs
  · exact zero_le_one
  · refine Finset.sum_nonneg fun ν _ ↦ ?_
    refine mul_nonneg (mul_nonneg (pow_nonneg hC₂ _) (by positivity)) ?_
    refine Finset.prod_nonneg fun j _ ↦ mul_nonneg ?_ (pow_nonneg (hβ j.1) _)
    split_ifs <;> positivity

lemma gevreySpodWeight_pos {s : ℕ} {α : ℕ} {C₂ s_y : ℝ} {β : ℕ → ℝ}
    (hα : 1 ≤ α) (hC₂ : 0 < C₂) (hβ : ∀ j : Fin s, 0 < β j.1) (u : Finset (Fin s)) :
    0 < gevreySpodWeight α C₂ s_y β u := by
  rw [gevreySpodWeight_def]
  split_ifs with hu
  · exact zero_lt_one
  · let f : (Fin s → ℕ) → ℝ := fun ν ↦
      C₂ ^ (∑ j : Fin s, ν j) * (((∑ j : Fin s, ν j).factorial : ℝ) ^ s_y) *
        ∏ j ∈ u, ((if ν j = α then (2 : ℝ) else 1) * (β j.1) ^ (ν j))
    let ν₀ : Fin s → ℕ := fun j ↦ if j ∈ u then 1 else 0
    have hν₀ : ν₀ ∈ gevreySpodIndexSet α u := by
      rw [mem_gevreySpodIndexSet]
      intro j
      by_cases hju : j ∈ u <;> simp [ν₀, hju, hα]
    have hpos₀ : 0 < f ν₀ := by
      dsimp only [f]
      refine mul_pos (mul_pos (pow_pos hC₂ _) (by positivity)) ?_
      refine Finset.prod_pos fun j _ ↦ mul_pos ?_ (pow_pos (hβ j) _)
      split_ifs <;> positivity
    refine lt_of_lt_of_le hpos₀ (Finset.single_le_sum (f := f) (fun ν _ ↦ ?_) hν₀)
    dsimp only [f]
    refine mul_nonneg (mul_nonneg (pow_nonneg hC₂.le _) (by positivity)) ?_
    refine Finset.prod_nonneg fun j _ ↦ mul_nonneg ?_ (pow_nonneg (hβ j).le _)
    split_ifs <;> positivity

/-! ### Gevrey derivative bound implies SPOD Sobolev norm bound -/

/-- Combinatorial identity: summing `g` over pairs `(v, τ)` with `v ⊆ u` and
`τ ∈ sobolevTauSet α u v` equals summing over `ν ∈ gevreySpodIndexSet α u` weighted by
`∏ j ∈ u, (if ν j = α then 2 else 1)`. -/
private lemma sum_sobolevMultiIndex_eq_sum_gevreySpodIndexSet {s α : ℕ} (hα : 1 ≤ α)
    (u : Finset (Fin s)) (g : (Fin s → ℕ) → ℝ) :
    (∑ v ∈ u.powerset, ∑ τ ∈ sobolevTauSet α u v, g (sobolevMultiIndex α u v τ)) =
      ∑ ν ∈ gevreySpodIndexSet α u,
        (∏ j ∈ u, if ν j = α then (2 : ℝ) else 1) * g ν := by
  classical
  let P := u.powerset.sigma (sobolevTauSet α u)
  rw [Finset.sum_sigma' u.powerset (sobolevTauSet α u)
    (fun v τ ↦ g (sobolevMultiIndex α u v τ))]
  have hmaps : ∀ p ∈ P, sobolevMultiIndex α u p.1 p.2 ∈ gevreySpodIndexSet α u := by
    intro ⟨v, τ⟩ hp
    rw [Finset.mem_sigma, Finset.mem_powerset] at hp
    rcases hp with ⟨hvu, hτ⟩
    rw [mem_gevreySpodIndexSet]
    intro j
    rw [sobolevMultiIndex_def]
    by_cases hjv : j ∈ v
    · simp [hjv, hvu hjv, hα]
    · by_cases hju : j ∈ u
      · have hsd : j ∈ u \ v := Finset.mem_sdiff.2 ⟨hju, hjv⟩
        have hbd := (mem_sobolevTauSet.1 hτ j).1 hsd
        simp [hjv, hju, hbd]
      · simp [hjv, hju]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2],
    Finset.sum_const, nsmul_eq_mul]
  congr 1
  let u_max := u.filter fun j ↦ ν j = α
  have hbij : (P.filter fun p ↦ sobolevMultiIndex α u p.1 p.2 = ν).card =
      u_max.powerset.card := by
    refine Finset.card_bij
      (fun p _ ↦ p.1)
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ hv_eq ↦ ?_)
      (fun v hv ↦ ?_)
    · rw [Finset.mem_filter] at hp
      rcases hp with ⟨hpP, hp_eq⟩
      rw [Finset.mem_sigma, Finset.mem_powerset] at hpP
      rw [Finset.mem_powerset]
      intro j hjv
      rw [Finset.mem_filter]
      refine ⟨hpP.1 hjv, ?_⟩
      rw [← hp_eq, sobolevMultiIndex_def]
      simp [hjv]
    · rw [Finset.mem_filter] at hp₁ hp₂
      rcases p₁ with ⟨v₁, τ₁⟩
      rcases p₂ with ⟨v₂, τ₂⟩
      dsimp only at hv_eq
      subst hv_eq
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext j
      have hτ₁ := mem_sobolevTauSet.1 (Finset.mem_sigma.1 hp₁.1).2 j
      have hτ₂ := mem_sobolevTauSet.1 (Finset.mem_sigma.1 hp₂.1).2 j
      by_cases hsd : j ∈ u \ v₁
      · have h1 := congrFun hp₁.2 j
        have h2 := congrFun hp₂.2 j
        rw [sobolevMultiIndex_def] at h1 h2
        rw [Finset.mem_sdiff] at hsd
        simp [hsd.1, hsd.2] at h1 h2
        exact h1.trans h2.symm
      · rw [hτ₁.2 hsd, hτ₂.2 hsd]
    · rw [Finset.mem_powerset] at hv
      have hvu : v ⊆ u := fun j hj ↦ (Finset.mem_filter.1 (hv hj)).1
      let τ : Fin s → ℕ := fun j ↦ if j ∈ u \ v then ν j else 0
      have hτ : τ ∈ sobolevTauSet α u v := by
        rw [mem_sobolevTauSet]
        intro j
        by_cases hsd : j ∈ u \ v
        · have hju : j ∈ u := (Finset.mem_sdiff.1 hsd).1
          have hbd := (mem_gevreySpodIndexSet.1 hν j).1 hju
          refine ⟨fun _ ↦ ?_, fun hn ↦ absurd hsd hn⟩
          dsimp only [τ]
          rw [ite_eq_left_iff.2 fun hn ↦ absurd hsd hn]
          exact hbd
        · refine ⟨fun hm ↦ absurd hm hsd, fun _ ↦ ?_⟩
          dsimp only [τ]
          exact ite_eq_right_iff.2 fun hm ↦ absurd hm hsd
      have heq_ν : sobolevMultiIndex α u v τ = ν := by
        ext j
        rw [sobolevMultiIndex_def]
        by_cases hjv : j ∈ v
        · have hjmax := Finset.mem_filter.1 (hv hjv)
          simp [hjv, hjmax.2]
        · by_cases hju : j ∈ u
          · simp [hjv, hju, τ]
          · have h0 := (mem_gevreySpodIndexSet.1 hν j).2 hju
            simp [hjv, hju, h0]
      exact ⟨⟨v, τ⟩, Finset.mem_filter.2
        ⟨Finset.mem_sigma.2 ⟨Finset.mem_powerset.2 hvu, hτ⟩, heq_ν⟩, rfl⟩
  rw [hbij, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- Gevrey-to-SPOD Sobolev norm bound: if `F` is mixed `C^α` smooth (`α ≥ 1`) and satisfies
`|∂^ν F(y)| ≤ C₁ * (|ν|!)^{s_y} * C₂^{|ν|} * ∏_j β_j^{ν_j}` on `[0, 1]^s` for all `ν ≤ α`,
then for `γ = gevreySpodWeight α C₂ s_y β` (assuming `γ_u > 0` for all `u`),
`‖F‖_{s, α, γ, q, ∞} ≤ C₁` for every `1 ≤ q ≤ ∞`. -/
theorem sobolevNorm_le_of_gevrey_bound {s α : ℕ} (hα : 1 ≤ α) {C₁ C₂ s_y : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {β : ℕ → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (hγ_pos : ∀ u : Finset (Fin s), 0 < gevreySpodWeight α C₂ s_y β u)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {F : (Fin s → ℝ) → ℝ} (hF : IsMixedSmooth α F)
    (hderiv : ∀ ν : Fin s → ℕ, (∀ j, ν j ≤ α) → ∀ y ∈ unitCube s,
      |mixedPartialDeriv ν F y| ≤
        C₁ * (((∑ j : Fin s, ν j).factorial : ℝ) ^ s_y) * C₂ ^ (∑ j : Fin s, ν j) *
          ∏ j : Fin s, (β j.1) ^ (ν j)) :
    sobolevNorm α (gevreySpodWeight α C₂ s_y β) q F ≤ C₁ := by
  let M : (Fin s → ℕ) → ℝ := fun ν ↦
    C₁ * (((∑ j : Fin s, ν j).factorial : ℝ) ^ s_y) * C₂ ^ (∑ j : Fin s, ν j) *
      ∏ j : Fin s, (β j.1) ^ (ν j)
  have hM_nonneg : ∀ ν, 0 ≤ M ν := fun ν ↦ by
    dsimp only [M]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC₁ (by positivity)) (pow_nonneg hC₂ _))
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hβ j.1) _)
  rw [sobolevNorm_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_
  have hblk := sobolevBlock_le_of_deriv_bound hq u hF hM_nonneg hderiv
  have hcomb := sum_sobolevMultiIndex_eq_sum_gevreySpodIndexSet hα u M
  have hsum_eq :
      (∑ ν ∈ gevreySpodIndexSet α u,
          (∏ j ∈ u, if ν j = α then (2 : ℝ) else 1) * M ν) ≤
        C₁ * gevreySpodWeight α C₂ s_y β u := by
    by_cases hu : u = ∅
    · subst hu
      have hidx : gevreySpodIndexSet α (∅ : Finset (Fin s)) = {0} := by
        ext ν
        rw [mem_gevreySpodIndexSet, Finset.mem_singleton]
        constructor
        · intro h; ext j; exact (h j).2 (Finset.notMem_empty j)
        · intro h j; subst h; simp
      rw [hidx, Finset.sum_singleton, Finset.prod_empty, one_mul, gevreySpodWeight_empty, mul_one]
      dsimp only [M]
      simp [Real.one_rpow]
    · rw [gevreySpodWeight_def, ite_eq_right_iff.2 fun h ↦ absurd h hu, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun ν hν ↦ ?_)
      have hprod_u : (∏ j : Fin s, (β j.1) ^ (ν j)) = ∏ j ∈ u, (β j.1) ^ (ν j) := by
        rw [← Finset.prod_subset (Finset.subset_univ u)]
        intro j _ hju
        rw [(mem_gevreySpodIndexSet.1 hν j).2 hju, pow_zero]
      dsimp only [M]
      rw [hprod_u, Finset.prod_mul_distrib]
      ring
  have hpos_u := hγ_pos u
  rw [inv_mul_le_iff₀ hpos_u, mul_comm]
  exact hblk.trans (hcomb.le.trans hsum_eq)

/-! ### Elementary symmetric finset sums and uniform Gevrey-SPOD summability -/

/-- Elementary symmetric sum of degree `ℓ` of `c : ℕ → ℝ` over `S : Finset ℕ`:
`esymmFinset S ℓ c = ∑_{V ∈ S.powersetCard ℓ} ∏_{t ∈ V} c(t)`. -/
private def esymmFinset (S : Finset ℕ) (ℓ : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ V ∈ S.powersetCard ℓ, ∏ t ∈ V, c t

private lemma esymmFinset_nonneg {S : Finset ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ S, 0 ≤ c t) (ℓ : ℕ) :
    0 ≤ esymmFinset S ℓ c :=
  Finset.sum_nonneg fun _ hV ↦ Finset.prod_nonneg fun t ht ↦
    hc t ((Finset.mem_powersetCard.1 hV).1 ht)

/-- Maclaurin-Newton bound: `ℓ! * e_ℓ(c_S) ≤ (∑_{t ∈ S} c_t) ^ ℓ` for `c ≥ 0`. -/
private lemma factorial_mul_esymmFinset_le_pow {S : Finset ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ S, 0 ≤ c t) :
    ∀ ℓ : ℕ, (ℓ.factorial : ℝ) * esymmFinset S ℓ c ≤ (∑ t ∈ S, c t) ^ ℓ
  | 0 => by simp [esymmFinset]
  | ℓ + 1 => by
    have hstep : ((ℓ + 1 : ℕ) : ℝ) * esymmFinset S (ℓ + 1) c ≤
        esymmFinset S ℓ c * ∑ t ∈ S, c t := by
      unfold esymmFinset
      have hlhs : ((ℓ + 1 : ℕ) : ℝ) * (∑ V ∈ S.powersetCard (ℓ + 1), ∏ t ∈ V, c t) =
          ∑ p ∈ (S.powersetCard (ℓ + 1)).sigma (fun V ↦ V), ∏ t ∈ p.1, c t := by
        rw [Finset.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun V hV ↦ ?_
        dsimp only
        rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.1 hV).2]
      have hrhs : (∑ W ∈ S.powersetCard ℓ, ∏ t ∈ W, c t) * (∑ x ∈ S, c x) =
          ∑ q ∈ S.powersetCard ℓ ×ˢ S, (∏ t ∈ q.1, c t) * c q.2 := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
      rw [hlhs, hrhs]
      let P_sig := (S.powersetCard (ℓ + 1)).sigma (fun V ↦ V)
      let φ : (Σ _ : Finset ℕ, ℕ) → Finset ℕ × ℕ := fun p ↦ (p.1.erase p.2, p.2)
      have hsub : P_sig.image φ ⊆ S.powersetCard ℓ ×ˢ S := by
        intro q hq
        rcases Finset.mem_image.1 hq with ⟨⟨V, x⟩, hp, rfl⟩
        rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp
        rcases hp with ⟨⟨hVS, hVcard⟩, hxV⟩
        rw [Finset.mem_product, Finset.mem_powersetCard]
        refine ⟨⟨(Finset.erase_subset x V).trans hVS, ?_⟩, hVS hxV⟩
        rw [Finset.card_erase_of_mem hxV, hVcard, Nat.add_sub_cancel]
      have hinj : Set.InjOn φ ↑P_sig := by
        intro ⟨V₁, x₁⟩ hp₁ ⟨V₂, x₂⟩ hp₂ heq
        rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
        have hx : x₁ = x₂ := (Prod.mk.inj heq).2
        subst hx
        have hV : V₁ = V₂ := by
          have her : V₁.erase x₁ = V₂.erase x₁ := (Prod.mk.inj heq).1
          have h1 : x₁ ∈ V₁ := hp₁.2
          have h2 : x₁ ∈ V₂ := hp₂.2
          rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, her]
        subst hV; rfl
      let f_prod : Finset ℕ × ℕ → ℝ := fun q ↦ (∏ t ∈ q.1, c t) * c q.2
      have hval : ∀ p ∈ P_sig, (∏ t ∈ p.1, c t) = f_prod (φ p) := by
        intro ⟨V, x⟩ hp
        rw [Finset.mem_sigma] at hp
        dsimp only [f_prod, φ]
        rw [mul_comm, Finset.mul_prod_erase V c hp.2]
      calc ∑ p ∈ P_sig, ∏ t ∈ p.1, c t
          = ∑ p ∈ P_sig, f_prod (φ p) := Finset.sum_congr rfl hval
        _ = ∑ q ∈ P_sig.image φ, f_prod q := (Finset.sum_image (f := f_prod) hinj).symm
        _ ≤ ∑ q ∈ S.powersetCard ℓ ×ˢ S, f_prod q := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun ⟨W, x⟩ hq _ ↦ ?_
            rw [Finset.mem_product, Finset.mem_powersetCard] at hq
            exact mul_nonneg (Finset.prod_nonneg fun t ht ↦ hc t (hq.1.1 ht)) (hc x hq.2)
    have hsum_nonneg : 0 ≤ ∑ t ∈ S, c t := Finset.sum_nonneg hc
    have ih := factorial_mul_esymmFinset_le_pow hc ℓ
    calc ((ℓ + 1).factorial : ℝ) * esymmFinset S (ℓ + 1) c
        = (ℓ.factorial : ℝ) * (((ℓ + 1 : ℕ) : ℝ) * esymmFinset S (ℓ + 1) c) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; ring
      _ ≤ (ℓ.factorial : ℝ) * (esymmFinset S ℓ c * ∑ t ∈ S, c t) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = ((ℓ.factorial : ℝ) * esymmFinset S ℓ c) * ∑ t ∈ S, c t := by ring
      _ ≤ (∑ t ∈ S, c t) ^ ℓ * ∑ t ∈ S, c t :=
          mul_le_mul_of_nonneg_right ih hsum_nonneg
      _ = (∑ t ∈ S, c t) ^ (ℓ + 1) := (pow_succ _ _).symm

/-- Disjoint-union splitting of elementary symmetric finset sums:
`e_ℓ(S₁ ∪ S₂) = ∑_{r = 0}^ℓ e_r(S₁) * e_{ℓ - r}(S₂)` when `Disjoint S₁ S₂`. -/
private lemma esymmFinset_disjoint_union {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂)
    (c : ℕ → ℝ) (ℓ : ℕ) :
    esymmFinset (S₁ ∪ S₂) ℓ c =
      ∑ r ∈ Finset.range (ℓ + 1), esymmFinset S₁ r c * esymmFinset S₂ (ℓ - r) c := by
  unfold esymmFinset
  simp_rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_sigma' (Finset.range (ℓ + 1))
    (fun r ↦ S₁.powersetCard r ×ˢ S₂.powersetCard (ℓ - r))
    (fun _ q ↦ (∏ t ∈ q.1, c t) * ∏ t ∈ q.2, c t)]
  refine Finset.sum_nbij'
    (fun V ↦ ⟨(V.filter (· ∈ S₁)).card,
      (V.filter (· ∈ S₁), V.filter (· ∈ S₂))⟩)
    (fun p ↦ p.2.1 ∪ p.2.2)
    (fun V hV ↦ ?_)
    (fun p hp ↦ ?_)
    (fun V hV ↦ ?_)
    (fun p hp ↦ ?_)
    (fun V hV ↦ ?_)
  · rw [Finset.mem_powersetCard] at hV
    rcases hV with ⟨hVsub, hVcard⟩
    have hpart : V.filter (· ∈ S₁) ∪ V.filter (· ∈ S₂) = V := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
        (Finset.mem_union.1 (hVsub hx)).imp (fun h1 ↦ ⟨hx, h1⟩) (fun h2 ↦ ⟨hx, h2⟩)⟩
    have hdV : Disjoint (V.filter (· ∈ S₁)) (V.filter (· ∈ S₂)) :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ Finset.disjoint_left.1 hdisj h1 h2
    have hcard_sum : (V.filter (· ∈ S₁)).card + (V.filter (· ∈ S₂)).card = ℓ := by
      rw [← Finset.card_union_of_disjoint hdV, hpart, hVcard]
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      Finset.mem_powersetCard, Finset.mem_powersetCard]
    dsimp only
    refine ⟨by omega, ⟨fun _ hx ↦ (Finset.mem_filter.1 hx).2, rfl⟩,
      ⟨fun _ hx ↦ (Finset.mem_filter.1 hx).2, by omega⟩⟩
  · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    rcases hp with ⟨hr, ⟨h1, hc1⟩, ⟨h2, hc2⟩⟩
    have hd12 : Disjoint p.2.1 p.2.2 := hdisj.mono h1 h2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.union_subset_union h1 h2, ?_⟩
    rw [Finset.card_union_of_disjoint hd12, hc1, hc2]
    omega
  · rw [Finset.mem_powersetCard] at hV
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
      (Finset.mem_union.1 (hV.1 hx)).imp (fun h1 ↦ ⟨hx, h1⟩) (fun h2 ↦ ⟨hx, h2⟩)⟩
  · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    rcases hp with ⟨_, ⟨h1, hc1⟩, ⟨h2, _⟩⟩
    have hf1 : (p.2.1 ∪ p.2.2).filter (· ∈ S₁) = p.2.1 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨hu, hx1⟩ ↦ hu.elim id fun hx2 ↦
        absurd (h2 hx2) (Finset.disjoint_left.1 hdisj hx1), fun hx ↦ ⟨Or.inl hx, h1 hx⟩⟩
    have hf2 : (p.2.1 ∪ p.2.2).filter (· ∈ S₂) = p.2.2 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨hu, hx2⟩ ↦ hu.elim (fun hx1 ↦
        absurd hx2 (Finset.disjoint_left.1 hdisj (h1 hx1))) id, fun hx ↦ ⟨Or.inr hx, h2 hx⟩⟩
    rcases p with ⟨r, V₁, V₂⟩
    dsimp only at hf1 hf2 hc1 ⊢
    rw [hf1, hf2, hc1]
  · rw [Finset.mem_powersetCard] at hV
    have hpart : V = V.filter (· ∈ S₁) ∪ V.filter (· ∈ S₂) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hx ↦
          (Finset.mem_union.1 (hV.1 hx)).imp (fun h1 ↦ ⟨hx, h1⟩) (fun h2 ↦ ⟨hx, h2⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hdV : Disjoint (V.filter (· ∈ S₁)) (V.filter (· ∈ S₂)) :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ Finset.disjoint_left.1 hdisj h1 h2
    conv_lhs => rw [hpart]
    exact Finset.prod_union hdV

/-- Repeating a summable nonnegative sequence `a : ℕ → ℝ` in blocks of positive length `α`
(`t ↦ a (t / α)`) yields a summable sequence. -/
private lemma summable_div_nat {a : ℕ → ℝ} (ha_nonneg : ∀ j, 0 ≤ a j) (ha : Summable a)
    {α : ℕ} (hαpos : 0 < α) : Summable fun t : ℕ ↦ a (t / α) := by
  refine summable_of_sum_le (fun t ↦ ha_nonneg (t / α))
    (c := (α : ℝ) * ∑' j, a j) fun F ↦ ?_
  let M := F.sup (fun t ↦ t / α + 1)
  have hsub : F ⊆ (Finset.range M ×ˢ Finset.range α).image (fun p ↦ α * p.1 + p.2) := by
    intro t ht
    rw [Finset.mem_image]
    refine ⟨(t / α, t % α), Finset.mem_product.2 ⟨Finset.mem_range.2 ?_,
      Finset.mem_range.2 (Nat.mod_lt t hαpos)⟩, Nat.div_add_mod t α⟩
    have := Finset.le_sup (f := fun t ↦ t / α + 1) ht
    omega
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ α * p.1 + p.2)
      ↑(Finset.range M ×ˢ Finset.range α) := by
    intro ⟨j₁, r₁⟩ h₁ ⟨j₂, r₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h₁ h₂
    dsimp only at heq
    have hj : j₁ = j₂ := by
      have hd1 : (α * j₁ + r₁) / α = j₁ := by
        rw [Nat.mul_add_div hαpos, Nat.div_eq_of_lt h₁.2, add_zero]
      have hd2 : (α * j₂ + r₂) / α = j₂ := by
        rw [Nat.mul_add_div hαpos, Nat.div_eq_of_lt h₂.2, add_zero]
      rw [← hd1, ← hd2, heq]
    subst hj
    exact Prod.ext rfl (by omega)
  calc ∑ t ∈ F, a (t / α)
      ≤ ∑ t ∈ (Finset.range M ×ˢ Finset.range α).image (fun p ↦ α * p.1 + p.2),
          a (t / α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ ha_nonneg (t / α)
    _ = ∑ p ∈ Finset.range M ×ˢ Finset.range α, a ((α * p.1 + p.2) / α) :=
        Finset.sum_image (f := fun t ↦ a (t / α)) hinj
    _ = ∑ j ∈ Finset.range M, ∑ r ∈ Finset.range α, a ((α * j + r) / α) :=
        Finset.sum_product' _ _ (fun j r ↦ a ((α * j + r) / α))
    _ = ∑ j ∈ Finset.range M, (α : ℝ) * a j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdiv : ∀ r ∈ Finset.range α, (α * j + r) / α = j := fun r hr ↦ by
          rw [Nat.mul_add_div hαpos, Nat.div_eq_of_lt (Finset.mem_range.1 hr), add_zero]
        rw [Finset.sum_congr rfl fun r hr ↦ by rw [hdiv r hr],
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (α : ℝ) * ∑ j ∈ Finset.range M, a j := (Finset.mul_sum _ _ _).symm
    _ ≤ (α : ℝ) * ∑' j, a j := by
        gcongr
        exact ha.sum_le_tsum _ fun j _ ↦ ha_nonneg j

/-- Subcritical factorial-geometric series (`θ < 1`): for any `D ≥ 0` and `θ < 1`,
`Summable fun ℓ : ℕ ↦ ((ℓ.factorial : ℝ) ^ (θ - 1)) * D ^ ℓ`. -/
private lemma summable_factorial_rpow_sub_one_mul_pow {θ D : ℝ} (hθ : θ < 1) (hD : 0 ≤ D) :
    Summable fun ℓ : ℕ ↦ ((ℓ.factorial : ℝ) ^ (θ - 1)) * D ^ ℓ := by
  by_cases hD0 : D = 0
  · subst hD0
    refine summable_of_ne_finset_zero (s := {0}) fun ℓ hℓ ↦ ?_
    have hne : ℓ ≠ 0 := Finset.notMem_singleton.1 hℓ
    simp [zero_pow hne]
  · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
    have hlim :
        Tendsto (fun ℓ : ℕ ↦ D * (((ℓ + 1 : ℕ) : ℝ) ^ (θ - 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun ℓ : ℕ ↦ ((ℓ + 1 : ℕ) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).congr fun ℓ ↦ by
          push_cast; rfl
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (y := 1 - θ) (by linarith)).comp h1 |>.const_mul D |>.congr
          fun ℓ ↦ by simp [neg_sub]
    refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
      (Eventually.of_forall fun ℓ ↦ ?_) ?_
    · exact mul_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.factorial_pos ℓ)) _).ne'
        (pow_pos hDpos ℓ).ne'
    · refine hlim.congr fun ℓ ↦ ?_
      have hf1 : (0 : ℝ) < (ℓ.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos ℓ)
      have hf2 : (0 : ℝ) < (((ℓ + 1 : ℕ) : ℝ)) := by positivity
      have hn1 : 0 < ((ℓ.factorial : ℝ) ^ (θ - 1)) * D ^ ℓ :=
        mul_pos (Real.rpow_pos_of_pos hf1 _) (pow_pos hDpos ℓ)
      have hn2 : 0 ≤ (((ℓ + 1).factorial : ℝ) ^ (θ - 1)) * D ^ (ℓ + 1) :=
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hDpos.le _)
      rw [Real.norm_of_nonneg hn2, Real.norm_of_nonneg hn1.le,
        Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow hf2.le hf1.le, pow_succ]
      field_simp

/-- Uniform bound over `N : ℕ` on `∑ ℓ ∈ Icc 1 N, (ℓ!) ^ θ * esymmFinset (range N) ℓ c`
for any nonnegative summable `c : ℕ → ℝ` when `θ ≤ 1`, covering both `θ < 1` and the
critical Gevrey endpoint `θ = 1`. -/
private lemma exists_uniform_bound_esymmFinset_range {c : ℕ → ℝ} (hc0 : ∀ t, 0 ≤ c t)
    (hc_sum : Summable c) {θ : ℝ} (hθ : θ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ,
      (∑ ℓ ∈ Finset.Icc 1 N,
        ((ℓ.factorial : ℝ) ^ θ) * esymmFinset (Finset.range N) ℓ c) ≤ B := by
  rcases lt_or_eq_of_le hθ with hθ_lt | rfl
  · -- Subcase 1: `θ < 1` via Maclaurin bound and factorial-geometric ratio test
    let D : ℝ := ∑' t : ℕ, c t
    have hD_nonneg : 0 ≤ D := tsum_nonneg hc0
    have hser := summable_factorial_rpow_sub_one_mul_pow hθ_lt hD_nonneg
    refine ⟨∑' ℓ : ℕ, ((ℓ.factorial : ℝ) ^ (θ - 1)) * D ^ ℓ,
      tsum_nonneg fun ℓ ↦ mul_nonneg (by positivity) (pow_nonneg hD_nonneg ℓ), fun N ↦ ?_⟩
    have hterm_le : ∀ ℓ ∈ Finset.Icc 1 N,
        ((ℓ.factorial : ℝ) ^ θ) * esymmFinset (Finset.range N) ℓ c ≤
          ((ℓ.factorial : ℝ) ^ (θ - 1)) * D ^ ℓ := by
      intro ℓ _
      have hfpos : (0 : ℝ) < (ℓ.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos ℓ)
      have hmac := factorial_mul_esymmFinset_le_pow (S := Finset.range N) (fun t _ ↦ hc0 t) ℓ
      have hsum_le_D : (∑ t ∈ Finset.range N, c t) ≤ D :=
        hc_sum.sum_le_tsum (Finset.range N) fun t _ ↦ hc0 t
      have hes_le : esymmFinset (Finset.range N) ℓ c ≤ D ^ ℓ / (ℓ.factorial : ℝ) := by
        rw [le_div_iff₀' hfpos]
        exact hmac.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun t _ ↦ hc0 t) hsum_le_D ℓ)
      calc ((ℓ.factorial : ℝ) ^ θ) * esymmFinset (Finset.range N) ℓ c
          ≤ ((ℓ.factorial : ℝ) ^ θ) * (D ^ ℓ / (ℓ.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hes_le (by positivity)
        _ = (((ℓ.factorial : ℝ) ^ θ) / (ℓ.factorial : ℝ) ^ (1 : ℝ)) * D ^ ℓ := by
            rw [Real.rpow_one]; ring
        _ = ((ℓ.factorial : ℝ) ^ (θ - 1)) * D ^ ℓ := by
            rw [← Real.rpow_sub hfpos]
    exact (Finset.sum_le_sum hterm_le).trans
      (hser.sum_le_tsum _ fun ℓ _ ↦ mul_nonneg (by positivity) (pow_nonneg hD_nonneg ℓ))
  · -- Subcase 2: critical Gevrey endpoint `θ = 1` via finite head-tail splitting
    have htend :
        Tendsto (fun J : ℕ ↦ ∑ t ∈ Finset.range J, c t) atTop (𝓝 (∑' t, c t)) :=
      hc_sum.hasSum.comp tendsto_finset_range
    have hev :
        ∀ᶠ J : ℕ in atTop, (∑' t, c t) - (∑ t ∈ Finset.range J, c t) < 1 / 2 := by
      have hsub : Tendsto (fun J : ℕ ↦ (∑' t, c t) - ∑ t ∈ Finset.range J, c t)
          atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := ∑' t, c t)).sub htend
        simpa [sub_self] using h
      exact hsub.eventually (gt_mem_nhds (by norm_num))
    rcases (eventually_atTop.1 hev) with ⟨J, hJ⟩
    let T : ℝ := (∑' t, c t) - ∑ t ∈ Finset.range J, c t
    have hT_lt : T < 1 / 2 := hJ J le_rfl
    have hT_nonneg : 0 ≤ T :=
      sub_nonneg.2 (hc_sum.sum_le_tsum (Finset.range J) fun t _ ↦ hc0 t)
    have hT_norm : ‖T‖ < 1 := by
      rw [Real.norm_of_nonneg hT_nonneg]; linarith
    have hgeom_sum : ∀ r : ℕ,
        Summable fun k : ℕ ↦ (((k + r).choose r : ℕ) : ℝ) * T ^ k :=
      fun r ↦ summable_choose_mul_geometric_of_norm_lt_one r hT_norm
    let B : ℝ := ∑ r ∈ Finset.range (J + 1),
      (r.factorial : ℝ) * esymmFinset (Finset.range J) r c *
        ∑' k : ℕ, (((k + r).choose r : ℕ) : ℝ) * T ^ k
    have hB_nonneg : 0 ≤ B :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (esymmFinset_nonneg (fun t _ ↦ hc0 t) r))
        (tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hT_nonneg k))
    refine ⟨B, hB_nonneg, fun N ↦ ?_⟩
    let M := max J N
    have hJM : J ≤ M := le_max_left J N
    have hNM : N ≤ M := le_max_right J N
    have hes_mono : ∀ ℓ : ℕ,
        esymmFinset (Finset.range N) ℓ c ≤ esymmFinset (Finset.range M) ℓ c := fun ℓ ↦ by
      unfold esymmFinset
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.powersetCard_mono (Finset.range_mono hNM)) fun V hV _ ↦
          Finset.prod_nonneg fun t _ ↦ hc0 t
    let S₂ := Finset.Ico J M
    have hunion : Finset.range J ∪ S₂ = Finset.range M := by
      ext x
      simp only [S₂, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range J) S₂ :=
      Finset.disjoint_left.2 fun x hx1 hx2 ↦ by
        rw [Finset.mem_range] at hx1
        have hx2' := Finset.mem_Ico.1 hx2
        omega
    have hS₂_sum : (∑ t ∈ S₂, c t) ≤ T := by
      have hu_le : (∑ t ∈ Finset.range J ∪ S₂, c t) ≤ ∑' t, c t :=
        hc_sum.sum_le_tsum _ fun t _ ↦ hc0 t
      rw [Finset.sum_union hdisj] at hu_le
      dsimp only [T]
      linarith
    have htail_bd : ∀ k : ℕ,
        esymmFinset S₂ k c ≤ T ^ k / (k.factorial : ℝ) := fun k ↦ by
      have hfpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
      rw [le_div_iff₀' hfpos]
      exact (factorial_mul_esymmFinset_le_pow (S := S₂) (fun t _ ↦ hc0 t) k).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun t _ ↦ hc0 t) hS₂_sum k)
    let eJ : ℕ → ℝ := fun r ↦ esymmFinset (Finset.range J) r c
    have hterm_M : ∀ ℓ : ℕ,
        (ℓ.factorial : ℝ) * esymmFinset (Finset.range M) ℓ c ≤
          ∑ r ∈ Finset.range (J + 1),
            if r ≤ ℓ then
              (r.factorial : ℝ) * eJ r *
                ((((ℓ - r + r).choose r : ℕ) : ℝ) * T ^ (ℓ - r))
            else 0 := by
      intro ℓ
      rw [← hunion, esymmFinset_disjoint_union hdisj c ℓ, Finset.mul_sum]
      have hvanish : ∀ r ∈ Finset.range (ℓ + 1), J < r →
          (ℓ.factorial : ℝ) * (eJ r * esymmFinset S₂ (ℓ - r) c) = 0 := by
        intro r _ hrJ
        have hemp : (Finset.range J).powersetCard r = ∅ := by
          rw [Finset.powersetCard_eq_empty, Finset.card_range]; exact hrJ
        simp [eJ, esymmFinset, hemp]
      have hfilter_eq :
          (∑ r ∈ Finset.range (ℓ + 1),
            (ℓ.factorial : ℝ) * (eJ r * esymmFinset S₂ (ℓ - r) c)) =
          ∑ r ∈ Finset.range (J + 1),
            if r ≤ ℓ then
              (ℓ.factorial : ℝ) * (eJ r * esymmFinset S₂ (ℓ - r) c)
            else 0 := by
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_subset_zero_on_sdiff
          (fun r hr ↦ by
            rw [Finset.mem_filter, Finset.mem_range] at hr
            exact Finset.mem_range.2 (by omega))
          (fun r hr ↦ ?_)
          (fun _ _ ↦ rfl)
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hr
        exact hvanish r (Finset.mem_range.2 hr.1) (by omega)
      rw [hfilter_eq]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      split_ifs with hrℓ
      · have hchoose : (ℓ.factorial : ℝ) =
            (r.factorial : ℝ) * (((ℓ.choose r : ℕ) : ℝ) * ((ℓ - r).factorial : ℝ)) := by
          have hnat := Nat.choose_mul_factorial_mul_factorial hrℓ
          have hcast : ((ℓ.choose r * r.factorial * (ℓ - r).factorial : ℕ) : ℝ) =
              (ℓ.factorial : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_mul, Nat.cast_mul] at hcast
          linarith
        have hsub_add : ℓ - r + r = ℓ := Nat.sub_add_cancel hrℓ
        have hkpos : (0 : ℝ) < ((ℓ - r).factorial : ℝ) :=
          Nat.cast_pos.2 (Nat.factorial_pos _)
        calc (ℓ.factorial : ℝ) * (eJ r * esymmFinset S₂ (ℓ - r) c)
            ≤ (ℓ.factorial : ℝ) * (eJ r * (T ^ (ℓ - r) / ((ℓ - r).factorial : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (htail_bd (ℓ - r))
                  (esymmFinset_nonneg (fun t _ ↦ hc0 t) r))
                (Nat.cast_nonneg _)
          _ = (r.factorial : ℝ) * eJ r *
                ((((ℓ - r + r).choose r : ℕ) : ℝ) * T ^ (ℓ - r)) := by
              rw [hsub_add, hchoose]
              field_simp
      · exact le_rfl
    calc ∑ ℓ ∈ Finset.Icc 1 N,
            ((ℓ.factorial : ℝ) ^ (1 : ℝ)) * esymmFinset (Finset.range N) ℓ c
        ≤ ∑ ℓ ∈ Finset.Icc 1 N,
            (ℓ.factorial : ℝ) * esymmFinset (Finset.range M) ℓ c := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_left (hes_mono ℓ) (Nat.cast_nonneg _)
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 N,
            ∑ r ∈ Finset.range (J + 1),
              if r ≤ ℓ then
                (r.factorial : ℝ) * eJ r *
                  ((((ℓ - r + r).choose r : ℕ) : ℝ) * T ^ (ℓ - r))
              else 0 := Finset.sum_le_sum fun ℓ _ ↦ hterm_M ℓ
      _ = ∑ r ∈ Finset.range (J + 1),
            (r.factorial : ℝ) * eJ r *
              ∑ ℓ ∈ (Finset.Icc 1 N).filter (r ≤ ·),
                (((ℓ - r + r).choose r : ℕ) : ℝ) * T ^ (ℓ - r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
      _ ≤ B := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (Nat.cast_nonneg _) (esymmFinset_nonneg (fun t _ ↦ hc0 t) r))
          let S_k := ((Finset.Icc 1 N).filter (r ≤ ·)).image (· - r)
          have hinj_sub : Set.InjOn (· - r) ↑((Finset.Icc 1 N).filter (r ≤ ·)) := by
            intro ℓ₁ h₁ ℓ₂ h₂ heq
            rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
            dsimp only at heq
            omega
          let g_r : ℕ → ℝ := fun k ↦ (((k + r).choose r : ℕ) : ℝ) * T ^ k
          have hsum_img : (∑ ℓ ∈ (Finset.Icc 1 N).filter (r ≤ ·), g_r (ℓ - r)) =
              ∑ k ∈ S_k, g_r k := (Finset.sum_image (f := g_r) hinj_sub).symm
          exact (le_of_eq hsum_img).trans <|
            (hgeom_sum r).sum_le_tsum S_k fun k _ ↦
              mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hT_nonneg k)

/-! ### Dimension-independent Gevrey-SPOD CBC sum (`S_SPOD`) -/

/-- The `s`-dimensional Gevrey-SPOD CBC sum
`∑_{∅ ≠ u ⊆ Fin s} (gevreySpodWeight α C₂ s_y β u) ^ p * (cbcRho b α p) ^ |u|`. -/
noncomputable def gevreySpodCbcSum
    (b α : ℕ) (C₂ s_y p : ℝ) (β : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
    (gevreySpodWeight α C₂ s_y β u) ^ p * (cbcRho b α p) ^ u.card

lemma gevreySpodCbcSum_def (b α : ℕ) (C₂ s_y p : ℝ) (β : ℕ → ℝ) (s : ℕ) :
    gevreySpodCbcSum b α C₂ s_y p β s =
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        (gevreySpodWeight α C₂ s_y β u) ^ p * (cbcRho b α p) ^ u.card := rfl

@[simp, grind =]
lemma gevreySpodCbcSum_zero_dim (b α : ℕ) (C₂ s_y p : ℝ) (β : ℕ → ℝ) :
    gevreySpodCbcSum b α C₂ s_y p β 0 = 0 := by
  rw [gevreySpodCbcSum_def]
  have hemp : (Finset.univ : Finset (Finset (Fin 0))).erase ∅ = ∅ := by
    ext u; simp [Finset.eq_empty_of_isEmpty u]
  rw [hemp, Finset.sum_empty]

lemma gevreySpodCbcSum_nonneg {b α : ℕ} {C₂ s_y p : ℝ} {β : ℕ → ℝ}
    (hb : 1 < b) (hα : 1 ≤ α) (hp : 1 / (α : ℝ) < p) (hC₂ : 0 ≤ C₂)
    (hβ : ∀ j, 0 ≤ β j) (s : ℕ) :
    0 ≤ gevreySpodCbcSum b α C₂ s_y p β s := by
  rw [gevreySpodCbcSum_def]
  exact Finset.sum_nonneg fun u _ ↦ mul_nonneg
    (Real.rpow_nonneg (gevreySpodWeight_nonneg hC₂ hβ u) _)
    (pow_nonneg (cbcRho_pos hb hα hp).le _)

/-- Dimension-independent Gevrey-SPOD constant
`S_SPOD = sup_{s ∈ ℕ} gevreySpodCbcSum b α C₂ s_y p β s`. -/
noncomputable def gevreySpodSumConst (b α : ℕ) (C₂ s_y p : ℝ) (β : ℕ → ℝ) : ℝ :=
  sSup (Set.range (gevreySpodCbcSum b α C₂ s_y p β))

lemma gevreySpodSumConst_def (b α : ℕ) (C₂ s_y p : ℝ) (β : ℕ → ℝ) :
    gevreySpodSumConst b α C₂ s_y p β =
      sSup (Set.range (gevreySpodCbcSum b α C₂ s_y p β)) := rfl

/-- Helper: finite product of real `rpow` for nonnegative factors. -/
private lemma rpow_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ S, f i) ^ r = ∏ i ∈ S, (f i) ^ r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a S))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Dimension-independent Gevrey-SPOD summability: for any `s_y ≥ 1`, `0 < p ≤ 1 / s_y`,
`C₂ ≥ 0`, prime `b`, interlacing order `α ≥ 2` with `1 / α < p` (in particular
`α = gevreySpodOrder p`), and nonnegative `β : ℕ → ℝ` with `Summable fun j ↦ (β j) ^ p`,
the set of `s`-dimensional Gevrey-SPOD CBC sums is bounded above. -/
theorem bddAbove_gevreySpodCbcSum_range {b α : ℕ} [Fact b.Prime]
    (hα : 2 ≤ α) {C₂ s_y p : ℝ} (hs_y : 1 ≤ s_y) (hp0 : 0 < p) (hps : p ≤ 1 / s_y)
    (hαp : 1 / (α : ℝ) < p) (hC₂ : 0 ≤ C₂) {β : ℕ → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (hβ_sum : Summable fun j : ℕ ↦ (β j) ^ p) :
    BddAbove (Set.range (gevreySpodCbcSum b α C₂ s_y p β)) := by
  have hb : 1 < b := (Fact.out : b.Prime).one_lt
  have hα1 : 1 ≤ α := by omega
  have hαpos : 0 < α := by omega
  have hp1 : p ≤ 1 := hps.trans (div_le_one_of_le₀ hs_y (by positivity))
  have hs_y_pos : 0 < s_y := by linarith
  have hθ_le : s_y * p ≤ 1 := (le_div_iff₀' hs_y_pos).1 hps
  have hρ_pos : 0 < cbcRho b α p := cbcRho_pos hb hα1 hαp
  let K : ℝ := (cbcRho b α p) ^ (1 / p)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hρ_pos _
  have hmaxK_nn : 0 ≤ max K 1 := zero_le_one.trans (le_max_right K 1)
  let β_tilde : ℕ → ℝ := fun j ↦ 2 * C₂ * max K 1 * β j
  have hβt_nonneg : ∀ j, 0 ≤ β_tilde j := fun j ↦ by
    dsimp only [β_tilde]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC₂) hmaxK_nn) (hβ j)
  have hβt_sum : Summable fun j : ℕ ↦ (β_tilde j) ^ p := by
    have hconst : (fun j : ℕ ↦ (β_tilde j) ^ p) =
        fun j : ℕ ↦ ((2 * C₂ * max K 1) ^ p) * (β j) ^ p := by
      ext j
      dsimp only [β_tilde]
      exact Real.mul_rpow (mul_nonneg (mul_nonneg zero_le_two hC₂) hmaxK_nn) (hβ j)
    rw [hconst]
    exact hβ_sum.mul_left _
  let c : ℕ → ℝ := fun t ↦ (β_tilde (t / α)) ^ p
  have hc0 : ∀ t, 0 ≤ c t := fun t ↦ Real.rpow_nonneg (hβt_nonneg _) _
  have hc_sum : Summable c :=
    summable_div_nat (fun j ↦ Real.rpow_nonneg (hβt_nonneg j) _) hβt_sum hαpos
  obtain ⟨B, _, hB⟩ := exists_uniform_bound_esymmFinset_range hc0 hc_sum hθ_le
  refine ⟨B, ?_⟩
  rintro _ ⟨s, rfl⟩
  -- Step 1: Bound `gevreySpodCbcSum ... s` by multi-index sum over `0 ≠ ν ∈ {0, ..., α}^s`
  let NuSet := (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 0 α).erase 0
  have hstep1 : gevreySpodCbcSum b α C₂ s_y p β s ≤
      ∑ ν ∈ NuSet,
        (((∑ j : Fin s, ν j).factorial : ℝ) ^ (s_y * p)) *
          ∏ j : Fin s, ((β_tilde j.1) ^ p) ^ (ν j) := by
    rw [gevreySpodCbcSum_def]
    have hu_bound : ∀ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        (gevreySpodWeight α C₂ s_y β u) ^ p * (cbcRho b α p) ^ u.card ≤
          ∑ ν ∈ gevreySpodIndexSet α u,
            (((∑ j : Fin s, ν j).factorial : ℝ) ^ (s_y * p)) *
              ∏ j : Fin s, ((β_tilde j.1) ^ p) ^ (ν j) := by
      intro u hu
      have hu_ne : u ≠ ∅ := (Finset.mem_erase.1 hu).1
      rw [gevreySpodWeight_def, ite_eq_right_iff.2 fun h ↦ absurd h hu_ne]
      have hterm_nn : ∀ ν ∈ gevreySpodIndexSet α u,
          0 ≤ C₂ ^ (∑ j : Fin s, ν j) * (((∑ j : Fin s, ν j).factorial : ℝ) ^ s_y) *
            ∏ j ∈ u, ((if ν j = α then (2 : ℝ) else 1) * (β j.1) ^ (ν j)) := by
        intro ν _
        refine mul_nonneg (mul_nonneg (pow_nonneg hC₂ _) (by positivity)) ?_
        refine Finset.prod_nonneg fun j _ ↦ mul_nonneg ?_ (pow_nonneg (hβ j.1) _)
        split_ifs <;> positivity
      have hsubadd := rpow_sum_le_sum_rpow (gevreySpodIndexSet α u) hterm_nn hp0 hp1
      calc (∑ ν ∈ gevreySpodIndexSet α u,
              C₂ ^ (∑ j : Fin s, ν j) * (((∑ j : Fin s, ν j).factorial : ℝ) ^ s_y) *
                ∏ j ∈ u, ((if ν j = α then (2 : ℝ) else 1) * (β j.1) ^ (ν j))) ^ p *
              (cbcRho b α p) ^ u.card
          ≤ (∑ ν ∈ gevreySpodIndexSet α u,
              (C₂ ^ (∑ j : Fin s, ν j) * (((∑ j : Fin s, ν j).factorial : ℝ) ^ s_y) *
                ∏ j ∈ u, ((if ν j = α then (2 : ℝ) else 1) * (β j.1) ^ (ν j))) ^ p) *
              (cbcRho b α p) ^ u.card :=
            mul_le_mul_of_nonneg_right hsubadd (pow_nonneg hρ_pos.le _)
        _ = ∑ ν ∈ gevreySpodIndexSet α u,
              (C₂ ^ (∑ j : Fin s, ν j) * (((∑ j : Fin s, ν j).factorial : ℝ) ^ s_y) *
                ∏ j ∈ u, ((if ν j = α then (2 : ℝ) else 1) * (β j.1) ^ (ν j))) ^ p *
                (cbcRho b α p) ^ u.card := Finset.sum_mul _ _ _
        _ ≤ ∑ ν ∈ gevreySpodIndexSet α u,
              (((∑ j : Fin s, ν j).factorial : ℝ) ^ (s_y * p)) *
                ∏ j : Fin s, ((β_tilde j.1) ^ p) ^ (ν j) := by
            refine Finset.sum_le_sum fun ν hν ↦ ?_
            have hν_mem := mem_gevreySpodIndexSet.1 hν
            have hsum_u : (∑ j : Fin s, ν j) = ∑ j ∈ u, ν j := by
              rw [← Finset.sum_subset (Finset.subset_univ u)]
              intro j _ hju; exact (hν_mem j).2 hju
            have hC2_prod : C₂ ^ (∑ j : Fin s, ν j) = ∏ j ∈ u, C₂ ^ (ν j) := by
              rw [hsum_u, Finset.prod_pow_eq_pow_sum]
            have hρ_prod : (cbcRho b α p) ^ u.card = ∏ _ ∈ u, K ^ p := by
              have hKp : K ^ p = cbcRho b α p := by
                dsimp only [K]
                rw [← Real.rpow_mul hρ_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
              rw [Finset.prod_const, hKp]
            have hfact_p : ((((∑ j : Fin s, ν j).factorial : ℝ) ^ s_y)) ^ p =
                ((∑ j : Fin s, ν j).factorial : ℝ) ^ (s_y * p) := by
              rw [← Real.rpow_mul (Nat.cast_nonneg _)]
            have hprod_nn : ∀ j ∈ u,
                0 ≤ (if ν j = α then (2 : ℝ) else 1) * (β j.1) ^ (ν j) := fun j _ ↦ by
              refine mul_nonneg ?_ (pow_nonneg (hβ j.1) _)
              split_ifs <;> positivity
            have hrew_lhs :
                (C₂ ^ (∑ j : Fin s, ν j) * (((∑ j : Fin s, ν j).factorial : ℝ) ^ s_y) *
                  ∏ j ∈ u, ((if ν j = α then (2 : ℝ) else 1) * (β j.1) ^ (ν j))) ^ p *
                  (cbcRho b α p) ^ u.card =
                (((∑ j : Fin s, ν j).factorial : ℝ) ^ (s_y * p)) *
                  ∏ j ∈ u,
                    (K * (if ν j = α then (2 : ℝ) else 1) *
                      C₂ ^ (ν j) * (β j.1) ^ (ν j)) ^ p := by
              rw [Real.mul_rpow (mul_nonneg (pow_nonneg hC₂ _) (by positivity))
                (Finset.prod_nonneg hprod_nn),
                Real.mul_rpow (pow_nonneg hC₂ _) (by positivity), hfact_p,
                hC2_prod, rpow_finset_prod u _ (fun j _ ↦ pow_nonneg hC₂ _),
                rpow_finset_prod u _ hprod_nn, hρ_prod,
                mul_comm (∏ j ∈ u, (C₂ ^ ν j) ^ p), mul_assoc, ← Finset.prod_mul_distrib,
                mul_assoc, ← Finset.prod_mul_distrib]
              congr 1
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              have h1 := Real.mul_rpow (z := p) (pow_nonneg hC₂ (ν j)) (hprod_nn j hj)
              have h2 := Real.mul_rpow (z := p)
                (mul_nonneg (pow_nonneg hC₂ (ν j)) (hprod_nn j hj))
                hK_pos.le
              calc (C₂ ^ ν j) ^ p * (((if ν j = α then 2 else 1) * β j.1 ^ ν j) ^ p * K ^ p)
                  = ((C₂ ^ ν j) ^ p * ((if ν j = α then 2 else 1) * β j.1 ^ ν j) ^ p) *
                      K ^ p := by ring
                _ = (C₂ ^ ν j * ((if ν j = α then 2 else 1) * β j.1 ^ ν j) * K) ^ p := by
                    rw [← h1, ← h2]
                _ = (K * (if ν j = α then 2 else 1) * C₂ ^ ν j * β j.1 ^ ν j) ^ p := by
                    congr 1; ring
            rw [hrew_lhs]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hprod_rhs : (∏ j : Fin s, ((β_tilde j.1) ^ p) ^ (ν j)) =
                ∏ j ∈ u, ((β_tilde j.1) ^ (ν j)) ^ p := by
              rw [← Finset.prod_subset (Finset.subset_univ u)]
              · refine Finset.prod_congr rfl fun j _ ↦ ?_
                rw [← Real.rpow_natCast, ← Real.rpow_mul (hβt_nonneg j.1), mul_comm p,
                  Real.rpow_mul (hβt_nonneg j.1), Real.rpow_natCast]
              · intro j _ hju
                rw [(hν_mem j).2 hju, pow_zero]
            rw [hprod_rhs]
            refine Finset.prod_le_prod₀
              (fun j _ ↦ Real.rpow_nonneg
                (mul_nonneg (mul_nonneg (mul_nonneg hK_pos.le
                  (by split_ifs <;> positivity)) (pow_nonneg hC₂ _))
                  (pow_nonneg (hβ j.1) _)) _)
              fun j hju ↦ Real.rpow_le_rpow
                (mul_nonneg (mul_nonneg (mul_nonneg hK_pos.le
                  (by split_ifs <;> positivity)) (pow_nonneg hC₂ _))
                  (pow_nonneg (hβ j.1) _)) ?_ hp0.le
            have hr1 : 1 ≤ ν j := ((hν_mem j).1 hju).1
            have h2pow : (if ν j = α then (2 : ℝ) else 1) ≤ (2 : ℝ) ^ (ν j) := by
              have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (ν j) := by
                simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr1
              split_ifs <;> linarith
            have hKpow : K ≤ (max K 1) ^ (ν j) :=
              (le_max_left K 1).trans (by
                simpa using pow_le_pow_right₀ (le_max_right K 1) hr1)
            let d_j : ℝ := if ν j = α then (2 : ℝ) else 1
            calc K * d_j * C₂ ^ (ν j) * (β j.1) ^ (ν j)
                = (d_j * K) * (C₂ ^ (ν j) * (β j.1) ^ (ν j)) := by ring
              _ ≤ ((2 : ℝ) ^ (ν j) * (max K 1) ^ (ν j)) *
                    (C₂ ^ (ν j) * (β j.1) ^ (ν j)) := by
                  refine mul_le_mul (mul_le_mul h2pow hKpow hK_pos.le (by positivity)) le_rfl
                    (mul_nonneg (pow_nonneg hC₂ _) (pow_nonneg (hβ j.1) _))
                    (by positivity)
              _ = (β_tilde j.1) ^ (ν j) := by
                  dsimp only [β_tilde]; rw [mul_pow, mul_pow, mul_pow]; ring
    calc ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
            (gevreySpodWeight α C₂ s_y β u) ^ p * (cbcRho b α p) ^ u.card
        ≤ ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
            ∑ ν ∈ gevreySpodIndexSet α u,
              (((∑ j : Fin s, ν j).factorial : ℝ) ^ (s_y * p)) *
                ∏ j : Fin s, ((β_tilde j.1) ^ p) ^ (ν j) := Finset.sum_le_sum hu_bound
      _ = ∑ ν ∈ NuSet,
            (((∑ j : Fin s, ν j).factorial : ℝ) ^ (s_y * p)) *
              ∏ j : Fin s, ((β_tilde j.1) ^ p) ^ (ν j) := by
          rw [Finset.sum_sigma'
            ((Finset.univ : Finset (Finset (Fin s))).erase ∅)
            (fun u ↦ gevreySpodIndexSet α u)
            (fun _ ν ↦
              (((∑ j : Fin s, ν j).factorial : ℝ) ^ (s_y * p)) *
                ∏ j : Fin s, ((β_tilde j.1) ^ p) ^ (ν j))]
          refine Finset.sum_nbij'
            (fun p ↦ p.2)
            (fun ν ↦ ⟨Finset.univ.filter (fun j : Fin s ↦ ν j ≠ 0), ν⟩)
            (fun ⟨u, ν⟩ hp ↦ ?_)
            (fun ν hν ↦ ?_)
            (fun ⟨u, ν⟩ hp ↦ ?_)
            (fun _ _ ↦ rfl)
            (fun _ _ ↦ rfl)
          · rw [Finset.mem_sigma, Finset.mem_erase] at hp
            rcases hp with ⟨⟨hu_ne, _⟩, hν⟩
            have hν_mem := mem_gevreySpodIndexSet.1 hν
            rw [Finset.mem_erase, Fintype.mem_piFinset]
            refine ⟨?_, fun j ↦ Finset.mem_Icc.2 ⟨Nat.zero_le _, ?_⟩⟩
            · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.2 hu_ne
              intro h0
              have := ((hν_mem j₀).1 hj₀).1
              rw [h0] at this; simp at this
            · by_cases hju : j ∈ u
              · exact ((hν_mem j).1 hju).2
              · rw [(hν_mem j).2 hju]; exact Nat.zero_le _
          · rw [Finset.mem_erase, Fintype.mem_piFinset] at hν
            rcases hν with ⟨hν_ne, hν_bd⟩
            rw [Finset.mem_sigma, Finset.mem_erase, mem_gevreySpodIndexSet]
            dsimp only
            refine ⟨⟨?_, Finset.mem_univ _⟩, fun j ↦ ?_⟩
            · intro hemp
              apply hν_ne
              ext j
              by_contra hnj
              have hmem : j ∈ Finset.univ.filter (fun i : Fin s ↦ ν i ≠ 0) :=
                Finset.mem_filter.2 ⟨Finset.mem_univ j, hnj⟩
              rw [hemp] at hmem; exact Finset.notMem_empty j hmem
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
              exact ⟨fun hnj ↦
                ⟨Nat.pos_of_ne_zero hnj, (Finset.mem_Icc.1 (hν_bd j)).2⟩, id⟩
          · rw [Finset.mem_sigma] at hp
            have hν_mem := mem_gevreySpodIndexSet.1 hp.2
            refine Sigma.ext ?_ HEq.rfl
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun hnj ↦ by by_contra hju; exact hnj ((hν_mem j).2 hju),
              fun hju ↦ Nat.ne_of_gt ((hν_mem j).1 hju).1⟩
  -- Step 2: Inject `ν ∈ NuSet` into subsets `V(ν) ⊆ Finset.range (α * s)`
  have hdiv_ar : ∀ (j r : ℕ), r < α → (α * j + r) / α = j := fun j r hr ↦ by
    rw [Nat.mul_add_div hαpos, Nat.div_eq_of_lt hr, add_zero]
  have hmod_ar : ∀ (j r : ℕ), r < α → (α * j + r) % α = r := fun j r hr ↦ by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  let embedNu : (Fin s → ℕ) → Finset ℕ := fun ν ↦
    (Finset.range (α * s)).filter fun t ↦
      if h : t / α < s then t % α < ν ⟨t / α, h⟩ else False
  have hembed_sub : ∀ ν, embedNu ν ⊆ Finset.range (α * s) :=
    fun _ ↦ Finset.filter_subset _ _
  have hembed_eq_biUnion : ∀ ν ∈ NuSet,
      embedNu ν = Finset.univ.biUnion fun j : Fin s ↦
        (Finset.range (ν j)).image (fun r ↦ α * j.1 + r) := by
    intro ν hν
    have hν_bd : ∀ j : Fin s, ν j ≤ α := fun j ↦
      (Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 (Finset.mem_erase.1 hν).2) j)).2
    ext t
    simp only [embedNu, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨ht, hdiv⟩
      have hj : t / α < s := Nat.div_lt_of_lt_mul ht
      simp only [hj, ↓reduceDIte] at hdiv
      exact ⟨⟨t / α, hj⟩, t % α, hdiv, Nat.div_add_mod t α⟩
    · rintro ⟨j, r, hr, rfl⟩
      have hrα : r < α := lt_of_lt_of_le hr (hν_bd j)
      refine ⟨by nlinarith [j.2], ?_⟩
      simp only [hdiv_ar j.1 r hrα, j.2, ↓reduceDIte, hmod_ar j.1 r hrα, hr]
  have hembed_disj : ∀ ν ∈ NuSet,
      (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint
        (fun j : Fin s ↦ (Finset.range (ν j)).image (fun r ↦ α * j.1 + r)) := by
    intro ν hν j₁ _ j₂ _ hne
    have hν_bd : ∀ j : Fin s, ν j ≤ α := fun j ↦
      (Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 (Finset.mem_erase.1 hν).2) j)).2
    refine Finset.disjoint_left.2 fun t ht₁ ht₂ ↦ hne ?_
    rcases Finset.mem_image.1 ht₁ with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.1 ht₂ with ⟨r₂, hr₂, heq⟩
    have hr₁α : r₁ < α := lt_of_lt_of_le (Finset.mem_range.1 hr₁) (hν_bd j₁)
    have hr₂α : r₂ < α := lt_of_lt_of_le (Finset.mem_range.1 hr₂) (hν_bd j₂)
    exact Fin.ext (by rw [← hdiv_ar j₁.1 r₁ hr₁α, ← hdiv_ar j₂.1 r₂ hr₂α, heq])
  have hembed_card : ∀ ν ∈ NuSet, (embedNu ν).card = ∑ j : Fin s, ν j := by
    intro ν hν
    rw [hembed_eq_biUnion ν hν, Finset.card_biUnion (hembed_disj ν hν)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
  have hembed_prod : ∀ ν ∈ NuSet,
      (∏ t ∈ embedNu ν, c t) = ∏ j : Fin s, ((β_tilde j.1) ^ p) ^ (ν j) := by
    intro ν hν
    have hν_bd : ∀ j : Fin s, ν j ≤ α := fun j ↦
      (Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 (Finset.mem_erase.1 hν).2) j)).2
    rw [hembed_eq_biUnion ν hν, Finset.prod_biUnion (hembed_disj ν hν)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_image (fun _ _ _ _ h ↦ by omega)]
    have hconst : ∀ r ∈ Finset.range (ν j), c (α * j.1 + r) = (β_tilde j.1) ^ p := by
      intro r hr
      have hrα : r < α := lt_of_lt_of_le (Finset.mem_range.1 hr) (hν_bd j)
      dsimp only [c]
      rw [hdiv_ar j.1 r hrα]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_range]
  have hembed_recover : ∀ ν ∈ NuSet, ∀ j : Fin s,
      ν j = ((Finset.range α).filter (fun r ↦ α * j.1 + r ∈ embedNu ν)).card := by
    intro ν hν j
    have hbd : ν j ≤ α :=
      (Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 (Finset.mem_erase.1 hν).2) j)).2
    have hfilt : (Finset.range α).filter (fun r ↦ α * j.1 + r ∈ embedNu ν) =
        Finset.range (ν j) := by
      ext r
      simp only [embedNu, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hrα, _, hdiv⟩
        simp only [hdiv_ar j.1 r hrα, j.2, ↓reduceDIte, hmod_ar j.1 r hrα] at hdiv
        exact hdiv
      · intro hr
        have hrα : r < α := lt_of_lt_of_le hr hbd
        refine ⟨hrα, by nlinarith [j.2], ?_⟩
        simp only [hdiv_ar j.1 r hrα, j.2, ↓reduceDIte, hmod_ar j.1 r hrα, hr]
    rw [hfilt, Finset.card_range]
  have hembed_inj : Set.InjOn embedNu ↑NuSet := by
    intro ν₁ hν₁ ν₂ hν₂ heq
    rw [Finset.mem_coe] at hν₁ hν₂
    ext j
    rw [hembed_recover ν₁ hν₁ j, hembed_recover ν₂ hν₂ j, heq]
  have himg_sub : NuSet.image embedNu ⊆
      (Finset.Icc 1 (α * s)).biUnion (fun ℓ ↦ (Finset.range (α * s)).powersetCard ℓ) := by
    intro V hV
    rcases Finset.mem_image.1 hV with ⟨ν, hν, rfl⟩
    rw [Finset.mem_biUnion]
    refine ⟨(embedNu ν).card, Finset.mem_Icc.2 ⟨?_, ?_⟩,
      Finset.mem_powersetCard.2 ⟨hembed_sub ν, rfl⟩⟩
    · rw [hembed_card ν hν]
      by_contra h0
      have hsum0 : ∑ j : Fin s, ν j = 0 := by omega
      have hall0 : ν = 0 := by
        ext j
        exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).1 hsum0 j
          (Finset.mem_univ j)
      exact (Finset.mem_erase.1 hν).1 hall0
    · exact (Finset.card_le_card (hembed_sub ν)).trans (by simp)
  have hstep2 :
      (∑ ν ∈ NuSet,
        (((∑ j : Fin s, ν j).factorial : ℝ) ^ (s_y * p)) *
          ∏ j : Fin s, ((β_tilde j.1) ^ p) ^ (ν j)) ≤
      ∑ ℓ ∈ Finset.Icc 1 (α * s),
        ((ℓ.factorial : ℝ) ^ (s_y * p)) * esymmFinset (Finset.range (α * s)) ℓ c := by
    let termV : Finset ℕ → ℝ := fun V ↦
      ((V.card.factorial : ℝ) ^ (s_y * p)) * ∏ t ∈ V, c t
    have hrw_nu : (∑ ν ∈ NuSet,
          (((∑ j : Fin s, ν j).factorial : ℝ) ^ (s_y * p)) *
            ∏ j : Fin s, ((β_tilde j.1) ^ p) ^ (ν j)) =
        ∑ ν ∈ NuSet, termV (embedNu ν) :=
      Finset.sum_congr rfl fun ν hν ↦ by
        dsimp only [termV]; rw [hembed_card ν hν, hembed_prod ν hν]
    have hdisj_cards : (↑(Finset.Icc 1 (α * s)) : Set ℕ).PairwiseDisjoint
        (fun ℓ ↦ (Finset.range (α * s)).powersetCard ℓ) :=
      fun ℓ₁ _ ℓ₂ _ hne ↦ Finset.disjoint_left.2 fun V h₁ h₂ ↦ hne <| by
        rw [← (Finset.mem_powersetCard.1 h₁).2, (Finset.mem_powersetCard.1 h₂).2]
    rw [hrw_nu, ← Finset.sum_image (f := termV) hembed_inj]
    refine (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun V _ _ ↦
      mul_nonneg (by positivity) (Finset.prod_nonneg fun t _ ↦ hc0 t)).trans ?_
    rw [Finset.sum_biUnion hdisj_cards]
    refine le_of_eq (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
    unfold esymmFinset
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV ↦ ?_
    rw [(Finset.mem_powersetCard.1 hV).2]
  exact hstep1.trans (hstep2.trans (hB (α * s)))

lemma gevreySpodCbcSum_le_gevreySpodSumConst {b α : ℕ} [Fact b.Prime]
    (hα : 2 ≤ α) {C₂ s_y p : ℝ} (hs_y : 1 ≤ s_y) (hp0 : 0 < p) (hps : p ≤ 1 / s_y)
    (hαp : 1 / (α : ℝ) < p) (hC₂ : 0 ≤ C₂) {β : ℕ → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (hβ_sum : Summable fun j : ℕ ↦ (β j) ^ p) (s : ℕ) :
    gevreySpodCbcSum b α C₂ s_y p β s ≤ gevreySpodSumConst b α C₂ s_y p β :=
  le_csSup (bddAbove_gevreySpodCbcSum_range hα hs_y hp0 hps hαp hC₂ hβ hβ_sum) ⟨s, rfl⟩

lemma gevreySpodSumConst_nonneg {b α : ℕ} [Fact b.Prime]
    (hα : 2 ≤ α) {C₂ s_y p : ℝ} (hs_y : 1 ≤ s_y) (hp0 : 0 < p) (hps : p ≤ 1 / s_y)
    (hαp : 1 / (α : ℝ) < p) (hC₂ : 0 ≤ C₂) {β : ℕ → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (hβ_sum : Summable fun j : ℕ ↦ (β j) ^ p) :
    0 ≤ gevreySpodSumConst b α C₂ s_y p β := by
  simpa using gevreySpodCbcSum_le_gevreySpodSumConst hα hs_y hp0 hps hαp hC₂ hβ hβ_sum 0

/-! ### Dimension-independent Gevrey QMC error bound -/

/-- Dimension-independent Gevrey QMC constant `C_QMC = (4 * S_SPOD) ^ (1 / p)`, depending on
`b`, `α`, `C₂`, `s_y`, `p`, and `β`, and independent of dimension `s` and point count
`N = b ^ m`. -/
noncomputable def gevreyQmcConst (b α : ℕ) (C₂ s_y p : ℝ) (β : ℕ → ℝ) : ℝ :=
  (4 * gevreySpodSumConst b α C₂ s_y p β) ^ (1 / p)

lemma gevreyQmcConst_def (b α : ℕ) (C₂ s_y p : ℝ) (β : ℕ → ℝ) :
    gevreyQmcConst b α C₂ s_y p β =
      (4 * gevreySpodSumConst b α C₂ s_y p β) ^ (1 / p) := rfl

lemma gevreyQmcConst_nonneg {b α : ℕ} [Fact b.Prime]
    (hα : 2 ≤ α) {C₂ s_y p : ℝ} (hs_y : 1 ≤ s_y) (hp0 : 0 < p) (hps : p ≤ 1 / s_y)
    (hαp : 1 / (α : ℝ) < p) (hC₂ : 0 ≤ C₂) {β : ℕ → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (hβ_sum : Summable fun j : ℕ ↦ (β j) ^ p) :
    0 ≤ gevreyQmcConst b α C₂ s_y p β := by
  rw [gevreyQmcConst_def]
  exact Real.rpow_nonneg
    (mul_nonneg (by positivity)
      (gevreySpodSumConst_nonneg hα hs_y hp0 hps hαp hC₂ hβ hβ_sum)) _

/-- Dimension-independent higher-order QMC error bound for Gevrey-SPOD weights:
for `s_y ≥ 1`, `0 < p ≤ 1 / s_y`, `C₂ > 0`, `β ∈ ℓ^p(ℕ)` positive on active indices,
prime `b`, `m ≥ 1` (`N = b ^ m`), and `α = gevreySpodOrder p = ⌊1 / p⌋₊ + 1`, there exist a
monic irreducible polynomial `P` of degree `m` over `ZMod b` and a CBC-constructed generating
vector `q ∈ 𝒢_{b, m}^{α s}` such that:
1. For every mixed `C^α` function `F : (Fin s → ℝ) → ℝ` and every `1 ≤ q_int ≤ ∞`,
   `|Q_{N, s}(F) - I_s(F)| ≤ C_QMC * ‖F‖_{s, α, γ, q_int, ∞} * N ^ (-1 / p)`.
2. For any `F` satisfying the parametric Gevrey derivative bound with constant `C₁ ≥ 0`,
   `|Q_{N, s}(F) - I_s(F)| ≤ C_QMC * C₁ * N ^ (-1 / p)`. -/
theorem exists_interlacedPolyLattice_gevrey_qmc_error {b m s : ℕ} [hp : Fact b.Prime]
    (hm : 1 ≤ m) {C₂ s_y p : ℝ} (hs_y : 1 ≤ s_y) (hp0 : 0 < p) (hps : p ≤ 1 / s_y)
    (hC₂ : 0 < C₂) {β : ℕ → ℝ} (hβ_nonneg : ∀ j, 0 ≤ β j)
    (hβ_pos : ∀ j : Fin s, 0 < β j.1) (hβ_sum : Summable fun j : ℕ ↦ (β j) ^ p) :
    let α := gevreySpodOrder p
    let γ := gevreySpodWeight (s := s) α C₂ s_y β
    ∃ (P : (ZMod b)[X]) (q : Fin (α * s) → (ZMod b)[X]),
      P.Monic ∧ Irreducible P ∧ P.natDegree = m ∧
      (∀ idx : Fin (α * s), q idx ∈ polyLatticeGenSet b m) ∧
      (∀ (F : (Fin s → ℝ) → ℝ), IsMixedSmooth α F →
        ∀ (q_int : ℝ≥0∞), 1 ≤ q_int →
          |interlacedQMC α m P q F - ∫ x in unitCube s, F x| ≤
            gevreyQmcConst b α C₂ s_y p β * sobolevNorm α γ q_int F *
              (((b ^ m : ℕ) : ℝ) ^ (-1 / p))) ∧
      (∀ (F : (Fin s → ℝ) → ℝ) (C₁ : ℝ), IsMixedSmooth α F → 0 ≤ C₁ →
        (∀ ν : Fin s → ℕ, (∀ j, ν j ≤ α) → ∀ y ∈ unitCube s,
          |mixedPartialDeriv ν F y| ≤
            C₁ * (((∑ j : Fin s, ν j).factorial : ℝ) ^ s_y) * C₂ ^ (∑ j : Fin s, ν j) *
              ∏ j : Fin s, (β j.1) ^ (ν j)) →
          |interlacedQMC α m P q F - ∫ x in unitCube s, F x| ≤
            gevreyQmcConst b α C₂ s_y p β * C₁ * (((b ^ m : ℕ) : ℝ) ^ (-1 / p))) := by
  intro α γ
  have hp1 : p ≤ 1 := hps.trans (div_le_one_of_le₀ hs_y (by positivity))
  have hα : 2 ≤ α := two_le_gevreySpodOrder hp0 hp1
  have hα1 : 1 ≤ α := by omega
  have hαp : 1 / (α : ℝ) < p := inv_gevreySpodOrder_lt hp0
  have hγ_pos : ∀ u : Finset (Fin s), 0 < γ u :=
    gevreySpodWeight_pos hα1 hC₂ hβ_pos
  obtain ⟨P, q, hP_mon, hP_irr, hP_deg, hq_mem, hcbc⟩ :=
    exists_interlacedPolyLattice_ho_qmc_error (b := b) (α := α) hm hα γ hγ_pos
  have hb : 1 < b := hp.out.one_lt
  have hN_ge2 : (2 : ℝ) ≤ ((b ^ m : ℕ) : ℝ) := by
    have : 2 ≤ b ^ m := le_trans hb (Nat.le_self_pow (by omega) b)
    exact_mod_cast this
  have hNm1_pos : (0 : ℝ) < ((b ^ m : ℕ) : ℝ) - 1 := by linarith
  have hN_pos : (0 : ℝ) < ((b ^ m : ℕ) : ℝ) := by linarith
  have h2_div_le : 2 / (((b ^ m : ℕ) : ℝ) - 1) ≤ 4 * (((b ^ m : ℕ) : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hNm1_pos hN_pos]
    linarith
  have hS_le : gevreySpodCbcSum b α C₂ s_y p β s ≤ gevreySpodSumConst b α C₂ s_y p β :=
    gevreySpodCbcSum_le_gevreySpodSumConst hα hs_y hp0 hps hαp hC₂.le hβ_nonneg hβ_sum s
  have hS_nn : 0 ≤ gevreySpodSumConst b α C₂ s_y p β :=
    gevreySpodSumConst_nonneg hα hs_y hp0 hps hαp hC₂.le hβ_nonneg hβ_sum
  have hsum_nn : 0 ≤ gevreySpodCbcSum b α C₂ s_y p β s :=
    gevreySpodCbcSum_nonneg hb hα1 hαp hC₂.le hβ_nonneg s
  have hprefactor :
      ((2 / (((b ^ m : ℕ) : ℝ) - 1)) * gevreySpodCbcSum b α C₂ s_y p β s) ^ (1 / p) ≤
        gevreyQmcConst b α C₂ s_y p β * (((b ^ m : ℕ) : ℝ) ^ (-1 / p)) := by
    have hbase_le :
        (2 / (((b ^ m : ℕ) : ℝ) - 1)) * gevreySpodCbcSum b α C₂ s_y p β s ≤
          (4 * gevreySpodSumConst b α C₂ s_y p β) * (((b ^ m : ℕ) : ℝ))⁻¹ := by
      calc (2 / (((b ^ m : ℕ) : ℝ) - 1)) * gevreySpodCbcSum b α C₂ s_y p β s
          ≤ (4 * (((b ^ m : ℕ) : ℝ))⁻¹) * gevreySpodSumConst b α C₂ s_y p β :=
            mul_le_mul h2_div_le hS_le hsum_nn (by positivity)
        _ = (4 * gevreySpodSumConst b α C₂ s_y p β) * (((b ^ m : ℕ) : ℝ))⁻¹ := by ring
    have hrpow_inv :
        ((((b ^ m : ℕ) : ℝ))⁻¹) ^ (1 / p) = ((b ^ m : ℕ) : ℝ) ^ (-1 / p) := by
      rw [Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le, neg_div]
    calc ((2 / (((b ^ m : ℕ) : ℝ) - 1)) * gevreySpodCbcSum b α C₂ s_y p β s) ^ (1 / p)
        ≤ ((4 * gevreySpodSumConst b α C₂ s_y p β) *
            (((b ^ m : ℕ) : ℝ))⁻¹) ^ (1 / p) :=
          Real.rpow_le_rpow (mul_nonneg (by positivity) hsum_nn) hbase_le (by positivity)
      _ = gevreyQmcConst b α C₂ s_y p β * (((b ^ m : ℕ) : ℝ) ^ (-1 / p)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), gevreyQmcConst_def, hrpow_inv]
  have hpart1 : ∀ (F : (Fin s → ℝ) → ℝ), IsMixedSmooth α F →
      ∀ (q_int : ℝ≥0∞), 1 ≤ q_int →
        |interlacedQMC α m P q F - ∫ x in unitCube s, F x| ≤
          gevreyQmcConst b α C₂ s_y p β * sobolevNorm α γ q_int F *
            (((b ^ m : ℕ) : ℝ) ^ (-1 / p)) := by
    intro F hF q_int hq_int
    have herr := hcbc F hF q_int hq_int p hαp hp1
    rw [← gevreySpodCbcSum_def] at herr
    calc |interlacedQMC α m P q F - ∫ x in unitCube s, F x|
        ≤ ((2 / (((b ^ m : ℕ) : ℝ) - 1)) * gevreySpodCbcSum b α C₂ s_y p β s) ^ (1 / p) *
            sobolevNorm α γ q_int F := herr
      _ ≤ (gevreyQmcConst b α C₂ s_y p β * (((b ^ m : ℕ) : ℝ) ^ (-1 / p))) *
            sobolevNorm α γ q_int F :=
          mul_le_mul_of_nonneg_right hprefactor
            (sobolevNorm_nonneg (fun u ↦ (hγ_pos u).le) hF)
      _ = gevreyQmcConst b α C₂ s_y p β * sobolevNorm α γ q_int F *
            (((b ^ m : ℕ) : ℝ) ^ (-1 / p)) := by ring
  refine ⟨P, q, hP_mon, hP_irr, hP_deg, hq_mem, hpart1, fun F C₁ hF hC₁ hderiv ↦ ?_⟩
  have hnorm := sobolevNorm_le_of_gevrey_bound hα1 hC₁ hC₂.le hβ_nonneg hγ_pos
    (q := ⊤) le_top hF hderiv
  have h1 := hpart1 F hF ⊤ le_top
  have hC_nn := gevreyQmcConst_nonneg (b := b) hα hs_y hp0 hps hαp hC₂.le hβ_nonneg hβ_sum
  calc |interlacedQMC α m P q F - ∫ x in unitCube s, F x|
      ≤ gevreyQmcConst b α C₂ s_y p β * sobolevNorm α γ ⊤ F *
          (((b ^ m : ℕ) : ℝ) ^ (-1 / p)) := h1
    _ ≤ gevreyQmcConst b α C₂ s_y p β * C₁ * (((b ^ m : ℕ) : ℝ) ^ (-1 / p)) := by
        gcongr

/-- Non-vacuity witness: at the critical Gevrey endpoint `s_y = 2`, `p = 1 / 2` (`α = 3`),
with geometric weights `β j = (1 / 4) ^ (j + 1)`, the Gevrey-SPOD QMC error theorem produces a
base-`2` interlaced polynomial lattice rule achieving rate `(2 ^ m) ^ (-2)`. -/
theorem exists_interlacedPolyLattice_gevrey_qmc_error_endpoint_witness (m s : ℕ) (hm : 1 ≤ m) :
    let β : ℕ → ℝ := fun j ↦ (1 / 4 : ℝ) ^ (j + 1)
    let α := gevreySpodOrder (1 / 2 : ℝ)
    ∃ (P : (ZMod 2)[X]) (q : Fin (α * s) → (ZMod 2)[X]),
      P.Monic ∧ Irreducible P ∧ P.natDegree = m ∧
      (∀ idx : Fin (α * s), q idx ∈ polyLatticeGenSet 2 m) ∧
      |interlacedQMC α m P q (fun _ : Fin s → ℝ ↦ (1 : ℝ)) -
          ∫ _ in unitCube s, (1 : ℝ)| ≤
        gevreyQmcConst 2 α 1 2 (1 / 2) β * 1 *
          (((2 ^ m : ℕ) : ℝ) ^ (-1 / (1 / 2 : ℝ))) := by
  intro β α
  have hβ0 : ∀ j, 0 ≤ β j := fun j ↦ by positivity
  have hβpos : ∀ j : Fin s, 0 < β j.1 := fun j ↦ by positivity
  have hβsum : Summable fun j : ℕ ↦ (β j) ^ (1 / 2 : ℝ) := by
    have hgeom : Summable fun j : ℕ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) hgeom
    dsimp only [β]
    have h4 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [h4, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : ((2 * (j + 1) : ℕ) : ℝ) * (1 / 2 : ℝ) = ((j + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_natCast, pow_succ, mul_comm]
  obtain ⟨P, q, hmon, hirr, hdeg, hq, _, hgev⟩ :=
    exists_interlacedPolyLattice_gevrey_qmc_error (b := 2) (m := m) (s := s) hm
      (s_y := 2) (p := 1 / 2) (C₂ := 1) (β := β)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ0 hβpos hβsum
  refine ⟨P, q, hmon, hirr, hdeg, hq,
    hgev (fun _ ↦ 1) 1 (isMixedSmooth_const α 1) zero_le_one ?_⟩
  intro ν _ y _
  rw [mixedPartialDeriv_const]
  split_ifs with h0
  · subst h0; simp
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_one (by positivity)) (by positivity))
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hβ0 j.1) _)

end QMC
