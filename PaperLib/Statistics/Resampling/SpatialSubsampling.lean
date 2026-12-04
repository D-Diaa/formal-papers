module

public import PaperLib.Probability.Cdf.LatticeOscillation
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Statistics.SpatialPeriodogram.Basic

import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Spatial Block Subsampling, Empirical CDF Uniformity, and Moment Consistency

This module develops general theory on `[Fintype d]` for overlapping rectangular
spatial block subsampling on the integer lattice `d → ℤ`:

1. **Spatial subsampling block offsets and averages**:
   `spatialSubsamplingOffsets N B` enumerating all integer translates `j` with `0 ≤ j i ≤ N i - B i`
   so that `j + spatialBox B ⊆ spatialBox N`, exact cardinality `∏ i, (N i - B i + 1)`,
   asymptotic block-count ratio `(#(spatialSubsamplingOffsets N B) / ∏ i, N i) → 1` under
   `B i / N i → 0`, and `spatialBlockAverage N B g`.
2. **Block-separation MSE convergence**:
   general quantitative proximity/separation decomposition bounding
   `𝔼[(spatialBlockAverage N B g - μ)²]` when blocks with `∀ i, λ N i ≤ |j i - k i|` become
   asymptotically uncorrelated (`tendsto_integral_spatialBlockAverage_sub_sq`).
3. **Pólya uniform CDF convergence in probability**:
   `tendsto_prob_sSup_abs_sub_zero_of_monotone` upgrading pointwise convergence in probability of
   random monotone functions `F_n(ω, ·) : ℝ → [a, b]` toward a continuous monotone limit `Φ` with
   finite limits at `±∞` directly to uniform supremum convergence in probability via
   `ProbabilityTheory.exists_monotone_uniform_grid`.
4. **Scheffé truncation-to-moment subsampling consistency**:
   for any `r : ℕ`, upgrading uniform empirical CDF convergence in probability + uniform `Lʳ` tail
   tightness of block statistics to convergence in probability of empirical `r`-th moments
   (`tendsto_prob_spatialBlockAverage_pow_of_uniform_cdf`).

## Main declarations

* `UnitAddTorus.spatialSubsamplingOffsets`, `UnitAddTorus.mem_spatialSubsamplingOffsets`,
  `UnitAddTorus.card_spatialSubsamplingOffsets`,
  `UnitAddTorus.add_mem_spatialBox_of_mem_spatialSubsamplingOffsets`,
  `UnitAddTorus.tendsto_card_spatialSubsamplingOffsets_div`,
  `UnitAddTorus.spatialBlockAverage`, `UnitAddTorus.spatialBlockAverage_const`.
* `ProbabilityTheory.card_close_spatialSubsamplingOffsets_le`,
  `ProbabilityTheory.tendsto_integral_spatialBlockAverage_sub_sq`.
* `ProbabilityTheory.tendsto_prob_sSup_abs_sub_zero_of_monotone`,
  `ProbabilityTheory.tendsto_prob_sSup_abs_sub_shift_zero_of_uniformContinuous`.
* `ProbabilityTheory.exists_delta_abs_spatialBlockAverage_trunc_pow_sub_le`,
  `ProbabilityTheory.tendsto_prob_spatialBlockAverage_pow_of_uniform_cdf`.
-/

public section

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Spatial subsampling block offsets and averages -/

namespace UnitAddTorus

section SpatialSubsamplingBlocks

variable {d : Type*} [Fintype d]

/-- **Spatial subsampling block offset grid**
`{j : d → ℤ | ∀ i, 0 ≤ j i ∧ j i ≤ (N i - B i : ℕ)}` of all integer translates placing a
`B`-sized box inside an `N`-sized box. -/
def spatialSubsamplingOffsets (N B : d → ℕ) : Finset (d → ℤ) := by
  classical
  exact Fintype.piFinset fun i ↦ Finset.Icc (0 : ℤ) ((N i - B i : ℕ) : ℤ)

/-- Definitional unfolding of `spatialSubsamplingOffsets`. -/
theorem spatialSubsamplingOffsets_def [DecidableEq d] (N B : d → ℕ) :
    spatialSubsamplingOffsets N B =
      Fintype.piFinset fun i ↦ Finset.Icc (0 : ℤ) ((N i - B i : ℕ) : ℤ) := by
  dsimp only [spatialSubsamplingOffsets]; ext j; simp

/-- Membership characterization for `spatialSubsamplingOffsets N B`. -/
@[simp]
theorem mem_spatialSubsamplingOffsets {N B : d → ℕ} {j : d → ℤ} :
    j ∈ spatialSubsamplingOffsets N B ↔ ∀ i, 0 ≤ j i ∧ j i ≤ ((N i - B i : ℕ) : ℤ) := by
  classical rw [spatialSubsamplingOffsets_def]; simp

/-- The zero offset always lies in `spatialSubsamplingOffsets N B`. -/
theorem zero_mem_spatialSubsamplingOffsets (N B : d → ℕ) :
    (0 : d → ℤ) ∈ spatialSubsamplingOffsets N B := by
  rw [mem_spatialSubsamplingOffsets]
  intro i
  exact ⟨le_rfl, Nat.cast_nonneg _⟩

/-- `spatialSubsamplingOffsets N B` is always nonempty. -/
theorem spatialSubsamplingOffsets_nonempty (N B : d → ℕ) :
    (spatialSubsamplingOffsets N B).Nonempty :=
  ⟨0, zero_mem_spatialSubsamplingOffsets N B⟩

/-- Exact cardinality `#(spatialSubsamplingOffsets N B) = ∏ i, (N i - B i + 1)`. -/
@[simp, grind =]
theorem card_spatialSubsamplingOffsets (N B : d → ℕ) :
    #(spatialSubsamplingOffsets N B) = ∏ i : d, (N i - B i + 1) := by
  classical
  rw [spatialSubsamplingOffsets_def, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Int.card_Icc]
  omega

/-- Every translated site `j + s` with `j ∈ spatialSubsamplingOffsets N B` and `s ∈ spatialBox B`
lies in `spatialBox N` whenever `∀ i, B i ≤ N i`. -/
theorem add_mem_spatialBox_of_mem_spatialSubsamplingOffsets {N B : d → ℕ}
    (hBN : ∀ i, B i ≤ N i) {j s : d → ℤ} (hj : j ∈ spatialSubsamplingOffsets N B)
    (hs : s ∈ spatialBox B) : j + s ∈ spatialBox N := by
  rw [mem_spatialBox]
  intro i
  have hji := mem_spatialSubsamplingOffsets.mp hj i
  have hsi := mem_spatialBox.mp hs i
  have hle := hBN i
  simp only [Pi.add_apply]
  omega

/-- Under `B_m i / N_m i → 0` and `0 < N_m i` along a filter `l`, the ratio of subsampling block
count `#(spatialSubsamplingOffsets (N m) (B m))` to total grid size `∏ i, N m i` converges to
`1`. -/
theorem tendsto_card_spatialSubsamplingOffsets_div {ι : Type*} {l : Filter ι}
    {N B : ι → d → ℕ} (hN_pos : ∀ᶠ m in l, ∀ i, 0 < N m i)
    (hBN_le : ∀ᶠ m in l, ∀ i, B m i ≤ N m i)
    (hratio : ∀ i, Tendsto (fun m ↦ (B m i : ℝ) / (N m i : ℝ)) l (nhds 0))
    (hN_top : ∀ i, Tendsto (fun m ↦ (N m i : ℝ)) l atTop) :
    Tendsto (fun m ↦ (#(spatialSubsamplingOffsets (N m) (B m)) : ℝ) / ∏ i : d, (N m i : ℝ))
      l (nhds 1) := by
  have hcoord (i : d) :
      Tendsto (fun m ↦ (((N m i - B m i + 1 : ℕ) : ℝ) / (N m i : ℝ))) l (nhds 1) := by
    have hinv : Tendsto (fun m ↦ (N m i : ℝ)⁻¹) l (nhds 0) :=
      tendsto_inv_atTop_zero.comp (hN_top i)
    have hlim : Tendsto (fun m ↦ 1 - (B m i : ℝ) / (N m i : ℝ) + (N m i : ℝ)⁻¹) l (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hratio i)).add hinv
    refine hlim.congr' ?_
    filter_upwards [hN_pos, hBN_le] with m hNp hle
    have hpos : (0 : ℝ) < N m i := Nat.cast_pos.mpr (hNp i)
    rw [Nat.cast_add, Nat.cast_sub (hle i), Nat.cast_one]
    field_simp [hpos.ne']
  have hprod : Tendsto (fun m ↦ ∏ i : d, (((N m i - B m i + 1 : ℕ) : ℝ) / (N m i : ℝ)))
      l (nhds (∏ _i : d, (1 : ℝ))) := by
    have hgen (s : Finset d) :
        Tendsto (fun m ↦ ∏ i ∈ s, (((N m i - B m i + 1 : ℕ) : ℝ) / (N m i : ℝ)))
          l (nhds (∏ _i ∈ s, (1 : ℝ))) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
      | @insert i s hi ih =>
        simp_rw [Finset.prod_insert hi]
        exact (hcoord i).mul ih
    exact hgen Finset.univ
  simp only [Finset.prod_const_one] at hprod
  refine hprod.congr' (Eventually.of_forall fun m ↦ ?_)
  dsimp only
  rw [card_spatialSubsamplingOffsets, Nat.cast_prod, Finset.prod_div_distrib]

/-- **Spatial block subsampling average** `L⁻¹ ∑ j ∈ spatialSubsamplingOffsets N B, g j`. -/
def spatialBlockAverage (N B : d → ℕ) (g : (d → ℤ) → ℝ) : ℝ :=
  (#(spatialSubsamplingOffsets N B) : ℝ)⁻¹ * ∑ j ∈ spatialSubsamplingOffsets N B, g j

/-- Definitional unfolding of `spatialBlockAverage`. -/
theorem spatialBlockAverage_def (N B : d → ℕ) (g : (d → ℤ) → ℝ) :
    spatialBlockAverage N B g =
      (#(spatialSubsamplingOffsets N B) : ℝ)⁻¹ * ∑ j ∈ spatialSubsamplingOffsets N B, g j := by
  rfl

/-- The block average of a constant equals that constant. -/
@[simp]
theorem spatialBlockAverage_const (N B : d → ℕ) (c : ℝ) :
    spatialBlockAverage N B (fun _ ↦ c) = c := by
  have hpos : (0 : ℝ) < #(spatialSubsamplingOffsets N B) :=
    Nat.cast_pos.mpr (spatialSubsamplingOffsets_nonempty N B).card_pos
  rw [spatialBlockAverage_def, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']

/-- Linearity of `spatialBlockAverage` under subtraction. -/
theorem spatialBlockAverage_sub (N B : d → ℕ) (g₁ g₂ : (d → ℤ) → ℝ) :
    spatialBlockAverage N B (fun j ↦ g₁ j - g₂ j) =
      spatialBlockAverage N B g₁ - spatialBlockAverage N B g₂ := by
  rw [spatialBlockAverage_def, spatialBlockAverage_def, spatialBlockAverage_def,
    Finset.sum_sub_distrib, mul_sub]

/-- Linearity of `spatialBlockAverage` under addition. -/
theorem spatialBlockAverage_add (N B : d → ℕ) (g₁ g₂ : (d → ℤ) → ℝ) :
    spatialBlockAverage N B (fun j ↦ g₁ j + g₂ j) =
      spatialBlockAverage N B g₁ + spatialBlockAverage N B g₂ := by
  rw [spatialBlockAverage_def, spatialBlockAverage_def, spatialBlockAverage_def,
    Finset.sum_add_distrib, mul_add]

/-- Absolute value bound `|spatialBlockAverage N B g| ≤ spatialBlockAverage N B (|g ·|)`. -/
theorem abs_spatialBlockAverage_le (N B : d → ℕ) (g : (d → ℤ) → ℝ) :
    |spatialBlockAverage N B g| ≤ spatialBlockAverage N B (fun j ↦ |g j|) := by
  rw [spatialBlockAverage_def, spatialBlockAverage_def, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  gcongr
  exact Finset.abs_sum_le_sum_abs _ _

end SpatialSubsamplingBlocks

end UnitAddTorus

/-! ### 2. Spatial block-separation MSE convergence -/

namespace ProbabilityTheory

section SpatialBlockMSE

variable {d : Type*} [Fintype d]

/-- Deterministic cardinality bound on pairs `(j, k)` of subsampling offsets that fail to be
`λ`-separated in at least one coordinate:
`#{(j, k) ∈ S × S | ∃ i, |j i - k i| < λ N i} ≤ ∑ i, (2 λ N i + 1) * L² / (N i - B i + 1)`. -/
theorem card_close_spatialSubsamplingOffsets_le (N B : d → ℕ) {lam : ℝ} (hlam : 0 < lam) :
    let S := spatialSubsamplingOffsets N B
    let close := (S ×ˢ S).filter fun p ↦ ∃ i : d, |(p.1 i - p.2 i : ℝ)| < lam * (N i : ℝ)
    (#close : ℝ) ≤
      ∑ i : d, (2 * lam * (N i : ℝ) + 1) *
        (#S : ℝ) * ((#S : ℝ) / ((N i - B i + 1 : ℕ) : ℝ)) := by
  classical
  intro S close
  have hsub : close ⊆ Finset.univ.biUnion (fun i : d ↦
      (S ×ˢ S).filter fun p ↦ |(p.1 i - p.2 i : ℝ)| < lam * (N i : ℝ)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨i, hi⟩ := hp.2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hp.1, hi⟩⟩
  have hcard_le : (#close : ℝ) ≤ ∑ i : d,
      (#((S ×ˢ S).filter fun p ↦ |(p.1 i - p.2 i : ℝ)| < lam * (N i : ℝ)) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine hcard_le.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  set A_i := (S ×ˢ S).filter fun p ↦ |(p.1 i - p.2 i : ℝ)| < lam * (N i : ℝ)
  have hfiber : (#A_i : ℝ) = ∑ j ∈ S,
      (#(S.filter fun k ↦ |(j i - k i : ℝ)| < lam * (N i : ℝ)) : ℝ) := by
    have hnat : #A_i = ∑ j ∈ S, #(S.filter fun k ↦ |(j i - k i : ℝ)| < lam * (N i : ℝ)) := by
      let emb (j : d → ℤ) : (d → ℤ) ↪ (d → ℤ) × (d → ℤ) :=
        ⟨fun k ↦ (j, k), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      have hcard_eq : A_i = S.biUnion (fun j ↦
          (S.filter fun k ↦ |(j i - k i : ℝ)| < lam * (N i : ℝ)).map (emb j)) := by
        ext ⟨j, k⟩
        simp only [A_i, emb, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · rintro ⟨⟨hj, hk⟩, hlt⟩
          exact ⟨j, hj, k, ⟨hk, hlt⟩, rfl⟩
        · rintro ⟨j', hj', k', ⟨hk', hlt⟩, hmk⟩
          rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
          exact ⟨⟨hj', hk'⟩, hlt⟩
      rw [hcard_eq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.card_map _
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_map, emb] at hp₁ hp₂
        obtain ⟨k₁, _, rfl⟩ := hp₁
        obtain ⟨k₂, _, hmk⟩ := hp₂
        exact hne (Prod.mk.inj hmk).1.symm
    exact_mod_cast hnat
  rw [hfiber]
  have hM_pos : (0 : ℝ) < ((N i - B i + 1 : ℕ) : ℝ) := by positivity
  have hbound_j (j : d → ℤ) :
      (#(S.filter fun k ↦ |(j i - k i : ℝ)| < lam * (N i : ℝ)) : ℝ) ≤
        (2 * lam * (N i : ℝ) + 1) * ((#S : ℝ) / ((N i - B i + 1 : ℕ) : ℝ)) := by
    let T_j : Finset ℤ := (Finset.Icc (0 : ℤ) ((N i - B i : ℕ) : ℤ)).filter fun a ↦
      |(j i - a : ℝ)| < lam * (N i : ℝ)
    let box_j : Finset (d → ℤ) := Fintype.piFinset fun r ↦
      if r = i then T_j else Finset.Icc (0 : ℤ) ((N r - B r : ℕ) : ℤ)
    have hsub_j : (S.filter fun k ↦ |(j i - k i : ℝ)| < lam * (N i : ℝ)) ⊆ box_j := by
      intro k hk
      rw [Finset.mem_filter, mem_spatialSubsamplingOffsets] at hk
      rw [Fintype.mem_piFinset]
      intro r
      split_ifs with hri
      · subst hri
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hk.1 r), hk.2⟩
      · exact Finset.mem_Icc.mpr (hk.1 r)
    have hcard_T : (#T_j : ℝ) ≤ 2 * lam * (N i : ℝ) + 1 := by
      let lo : ℤ := ⌈(j i : ℝ) - lam * (N i : ℝ)⌉
      let hi : ℤ := ⌊(j i : ℝ) + lam * (N i : ℝ)⌋
      have hT_sub : T_j ⊆ Finset.Icc lo hi := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rw [Finset.mem_Icc]
        have habs := abs_lt.mp ha.2
        exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
      have hcard_Icc : (#(Finset.Icc lo hi) : ℝ) ≤ 2 * lam * (N i : ℝ) + 1 := by
        by_cases hle : lo ≤ hi
        · rw [Int.card_Icc]
          have h1 : (hi : ℝ) ≤ (j i : ℝ) + lam * (N i : ℝ) := Int.floor_le _
          have h2 : (j i : ℝ) - lam * (N i : ℝ) ≤ (lo : ℝ) := Int.le_ceil _
          have hcast : (((hi + 1 - lo).toNat : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
            have hnn : 0 ≤ hi + 1 - lo := by omega
            exact_mod_cast Int.toNat_of_nonneg hnn
          rw [hcast]
          linarith
        · push Not at hle
          rw [Finset.Icc_eq_empty (not_le.mpr hle), Finset.card_empty, Nat.cast_zero]
          positivity
      exact (Nat.cast_le.mpr (Finset.card_le_card hT_sub)).trans hcard_Icc
    have hcard_box : (#box_j : ℝ) = (#T_j : ℝ) * ((#S : ℝ) / ((N i - B i + 1 : ℕ) : ℝ)) := by
      rw [Fintype.card_piFinset, Nat.cast_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrest : (∏ r ∈ Finset.univ.erase i,
          (#(if r = i then T_j else Finset.Icc (0 : ℤ) ((N r - B r : ℕ) : ℤ)) : ℝ)) =
          (#S : ℝ) / ((N i - B i + 1 : ℕ) : ℝ) := by
        have hcongr : (∏ r ∈ Finset.univ.erase i,
            (#(if r = i then T_j else Finset.Icc (0 : ℤ) ((N r - B r : ℕ) : ℤ)) : ℝ)) =
            ∏ r ∈ Finset.univ.erase i, ((N r - B r + 1 : ℕ) : ℝ) := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          rw [ite_eq_right (Finset.mem_erase.mp hr).1, Int.card_Icc]
          have : ((((N r - B r : ℕ) : ℤ) + 1 - 0).toNat) = N r - B r + 1 := by omega
          rw [this]
        rw [hcongr, eq_div_iff hM_pos.ne', mul_comm,
          Finset.mul_prod_erase Finset.univ (fun r ↦ ((N r - B r + 1 : ℕ) : ℝ)) (Finset.mem_univ i),
          card_spatialSubsamplingOffsets, Nat.cast_prod]
      rw [hrest]
    calc (#(S.filter fun k ↦ |(j i - k i : ℝ)| < lam * (N i : ℝ)) : ℝ)
        ≤ (#box_j : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub_j)
      _ = (#T_j : ℝ) * ((#S : ℝ) / ((N i - B i + 1 : ℕ) : ℝ)) := hcard_box
      _ ≤ (2 * lam * (N i : ℝ) + 1) * ((#S : ℝ) / ((N i - B i + 1 : ℕ) : ℝ)) := by
          gcongr
  calc ∑ j ∈ S, (#(S.filter fun k ↦ |(j i - k i : ℝ)| < lam * (N i : ℝ)) : ℝ)
      ≤ ∑ _j ∈ S, (2 * lam * (N i : ℝ) + 1) * ((#S : ℝ) / ((N i - B i + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ hbound_j j
    _ = (2 * lam * (N i : ℝ) + 1) * (#S : ℝ) * ((#S : ℝ) / ((N i - B i + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Spatial block-separation MSE convergence**: if a bounded family of block functionals
`g_m(j, ω)` satisfies `|g_m(j, ω)| ≤ M`, marginal mean convergence uniformly across
`j ∈ spatialSubsamplingOffsets (N m) (B m)` to `μ`, and separated-pair product-expectation
convergence for all `j, k` separated by `λ N_m i` in every coordinate, then
`𝔼[(spatialBlockAverage (N m) (B m) (g_m · ω) - μ)²] → 0`. -/
theorem tendsto_integral_spatialBlockAverage_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} {l : Filter ι}
    {N B : ι → d → ℕ} {g : ι → (d → ℤ) → Ω → ℝ} {μ M : ℝ} (hM : 0 ≤ M)
    (hmeas : ∀ m j, AEStronglyMeasurable (g m j) P)
    (hbdd : ∀ m j ω, |g m j ω| ≤ M)
    (hN_pos : ∀ᶠ m in l, ∀ i, 0 < N m i)
    (hBN_le : ∀ᶠ m in l, ∀ i, B m i ≤ N m i)
    (hratio : ∀ i, Tendsto (fun m ↦ (B m i : ℝ) / (N m i : ℝ)) l (nhds 0))
    (hN_top : ∀ i, Tendsto (fun m ↦ (N m i : ℝ)) l atTop)
    (hmarg : ∀ ε > 0, ∀ᶠ m in l, ∀ j ∈ spatialSubsamplingOffsets (N m) (B m),
      |(∫ ω, g m j ω ∂P) - μ| ≤ ε)
    (hsep : ∀ lam > 0, ∀ ε > 0, ∀ᶠ m in l,
      ∀ j ∈ spatialSubsamplingOffsets (N m) (B m), ∀ k ∈ spatialSubsamplingOffsets (N m) (B m),
        (∀ i : d, lam * (N m i : ℝ) ≤ |(j i - k i : ℝ)|) →
        |(∫ ω, g m j ω * g m k ω ∂P) - μ ^ 2| ≤ ε) :
    Tendsto (fun m ↦ ∫ ω, (spatialBlockAverage (N m) (B m) (fun j ↦ g m j ω) - μ) ^ 2 ∂P)
      l (nhds 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := M + |μ| + 1
  have hK_pos : 0 < K := by positivity
  let cardD : ℝ := (Fintype.card d : ℝ)
  have hcardD_nn : 0 ≤ cardD := Nat.cast_nonneg _
  let lam : ℝ := ε / (16 * K ^ 2 * (cardD + 1))
  have hlam_pos : 0 < lam := by positivity
  let δ : ℝ := ε / 4
  have hδ_pos : 0 < δ := by positivity
  have hmarg_ev := hmarg (δ / (2 * K)) (by positivity)
  have hsep_ev := hsep lam hlam_pos δ hδ_pos
  have hcoord_ev : ∀ᶠ m in l, ∀ i : d,
      (2 * lam * (N m i : ℝ) + 1) / ((N m i - B m i + 1 : ℕ) : ℝ) ≤ 4 * lam := by
    rw [eventually_all]
    intro i
    have hdenom : Tendsto (fun m ↦ ((N m i - B m i + 1 : ℕ) : ℝ) / (N m i : ℝ)) l (nhds 1) := by
      have hinv : Tendsto (fun m ↦ (N m i : ℝ)⁻¹) l (nhds 0) :=
        tendsto_inv_atTop_zero.comp (hN_top i)
      have hlim : Tendsto (fun m ↦ 1 - (B m i : ℝ) / (N m i : ℝ) + (N m i : ℝ)⁻¹) l (nhds 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hratio i)).add hinv
      refine hlim.congr' ?_
      filter_upwards [hN_pos, hBN_le] with m hNp hle
      have hpos : (0 : ℝ) < N m i := Nat.cast_pos.mpr (hNp i)
      rw [Nat.cast_add, Nat.cast_sub (hle i), Nat.cast_one]
      field_simp [hpos.ne']
    have hnum : Tendsto (fun m ↦ (2 * lam * (N m i : ℝ) + 1) / (N m i : ℝ)) l (nhds (2 * lam)) := by
      have hinv : Tendsto (fun m ↦ (N m i : ℝ)⁻¹) l (nhds 0) :=
        tendsto_inv_atTop_zero.comp (hN_top i)
      have hlim : Tendsto (fun m ↦ 2 * lam + (N m i : ℝ)⁻¹) l (nhds (2 * lam)) := by
        simpa using (tendsto_const_nhds (x := 2 * lam)).add hinv
      refine hlim.congr' ?_
      filter_upwards [hN_pos] with m hNp
      have hpos : (0 : ℝ) < N m i := Nat.cast_pos.mpr (hNp i)
      field_simp [hpos.ne']
    have hquot : Tendsto (fun m ↦ (2 * lam * (N m i : ℝ) + 1) / ((N m i - B m i + 1 : ℕ) : ℝ))
        l (nhds (2 * lam)) := by
      have hd := hnum.div hdenom one_ne_zero
      rw [div_one] at hd
      refine hd.congr' ?_
      filter_upwards [hN_pos] with m hNp
      have hpos : (0 : ℝ) < N m i := Nat.cast_pos.mpr (hNp i)
      have hmpos : (0 : ℝ) < ((N m i - B m i + 1 : ℕ) : ℝ) := by positivity
      dsimp only [Pi.div_apply]
      field_simp [hpos.ne', hmpos.ne']
    exact (hquot.eventually (Iio_mem_nhds (by linarith))).mono fun m hm ↦ hm.le
  filter_upwards [hN_pos, hBN_le, hmarg_ev, hsep_ev, hcoord_ev] with m hNp hBN hmg hsp hcd
  set S := spatialSubsamplingOffsets (N m) (B m)
  have hL_pos : (0 : ℝ) < (#S : ℝ) :=
    Nat.cast_pos.mpr (spatialSubsamplingOffsets_nonempty (N m) (B m)).card_pos
  have hint_g (j : d → ℤ) : Integrable (g m j) P :=
    Integrable.of_bound (hmeas m j) M (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hbdd m j ω)
  have hint_mul (j k : d → ℤ) : Integrable (fun ω ↦ g m j ω * g m k ω) P :=
    Integrable.of_bound ((hmeas m j).mul (hmeas m k)) (M ^ 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (hbdd m j ω) (hbdd m k ω) (abs_nonneg _) hM)
  have havg_expand (ω : Ω) :
      (spatialBlockAverage (N m) (B m) (fun j ↦ g m j ω) - μ) ^ 2 =
        (#S : ℝ)⁻¹ ^ 2 * ∑ p ∈ S ×ˢ S,
          ((g m p.1 ω * g m p.2 ω - μ ^ 2) - 2 * μ * (g m p.1 ω - μ)) := by
    have hsum1 : ∑ p ∈ S ×ˢ S, (g m p.1 ω * g m p.2 ω - μ ^ 2) =
        (∑ j ∈ S, g m j ω) ^ 2 - (#S : ℝ) ^ 2 * μ ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, ← sq, Nat.cast_pow]
      rw [← Finset.sum_mul_sum, ← sq]
    have hsum2 : ∑ p ∈ S ×ˢ S, (g m p.1 ω - μ) =
        (#S : ℝ) * (∑ j ∈ S, g m j ω) - (#S : ℝ) ^ 2 * μ := by
      rw [Finset.sum_sub_distrib, Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, ← sq, Nat.cast_pow,
        ← Finset.mul_sum]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, hsum2, spatialBlockAverage_def]
    change (((#S : ℝ)⁻¹ * ∑ j ∈ S, g m j ω) - μ) ^ 2 = _
    field_simp [hL_pos.ne']
    ring
  have hterm_int (p : (d → ℤ) × (d → ℤ)) :
      Integrable (fun ω ↦ (g m p.1 ω * g m p.2 ω - μ ^ 2) - 2 * μ * (g m p.1 ω - μ)) P :=
    ((hint_mul p.1 p.2).sub (integrable_const _)).sub
      (((hint_g p.1).sub (integrable_const _)).const_mul _)
  have hE_eq :
      ∫ ω, (spatialBlockAverage (N m) (B m) (fun j ↦ g m j ω) - μ) ^ 2 ∂P =
        (#S : ℝ)⁻¹ ^ 2 * ∑ p ∈ S ×ˢ S,
          (((∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2) -
            2 * μ * ((∫ ω, g m p.1 ω ∂P) - μ)) := by
    simp_rw [havg_expand]
    rw [integral_const_mul, integral_finsetSum (S ×ˢ S) fun p _ ↦ hterm_int p]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h1 : ∫ ω, (g m p.1 ω * g m p.2 ω - μ ^ 2) ∂P =
        (∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2 := by
      rw [integral_sub (hint_mul p.1 p.2) (integrable_const _), integral_const,
        probReal_univ, one_smul]
    have h2 : ∫ ω, 2 * μ * (g m p.1 ω - μ) ∂P = 2 * μ * ((∫ ω, g m p.1 ω ∂P) - μ) := by
      rw [integral_const_mul, integral_sub (hint_g p.1) (integrable_const _), integral_const,
        probReal_univ, one_smul]
    have hsub : ∫ ω, ((g m p.1 ω * g m p.2 ω - μ ^ 2) - 2 * μ * (g m p.1 ω - μ)) ∂P =
        (∫ ω, (g m p.1 ω * g m p.2 ω - μ ^ 2) ∂P) - ∫ ω, 2 * μ * (g m p.1 ω - μ) ∂P :=
      integral_sub ((hint_mul p.1 p.2).sub (integrable_const _))
        (((hint_g p.1).sub (integrable_const _)).const_mul _)
    rw [hsub, h1, h2]
  have hnn : 0 ≤ ∫ ω, (spatialBlockAverage (N m) (B m) (fun j ↦ g m j ω) - μ) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, hE_eq]
  set close := (S ×ˢ S).filter fun p ↦ ∃ i : d, |(p.1 i - p.2 i : ℝ)| < lam * (N m i : ℝ)
  set far := (S ×ˢ S).filter fun p ↦ ¬ ∃ i : d, |(p.1 i - p.2 i : ℝ)| < lam * (N m i : ℝ)
  have hsplit :
      (∑ p ∈ S ×ˢ S, (((∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2) -
          2 * μ * ((∫ ω, g m p.1 ω ∂P) - μ))) =
        (∑ p ∈ close, ((∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2)) +
        (∑ p ∈ far, ((∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2)) -
        (∑ p ∈ S ×ˢ S, 2 * μ * ((∫ ω, g m p.1 ω ∂P) - μ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_filter_add_sum_filter_not (S ×ˢ S)]
  have hclose_bound :
      |∑ p ∈ close, ((∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2)| ≤ (#close : ℝ) * K ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt (p : (d → ℤ) × (d → ℤ)) :
        |(∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2| ≤ K ^ 2 := by
      have h1 : |∫ ω, g m p.1 ω * g m p.2 ω ∂P| ≤ M ^ 2 := by
        calc |∫ ω, g m p.1 ω * g m p.2 ω ∂P|
            ≤ ∫ ω, |g m p.1 ω * g m p.2 ω| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ _ω, M ^ 2 ∂P := integral_mono (hint_mul p.1 p.2).abs (integrable_const _) fun ω ↦ by
              rw [abs_mul, sq]; exact mul_le_mul (hbdd m p.1 ω) (hbdd m p.2 ω) (abs_nonneg _) hM
          _ = M ^ 2 := by rw [integral_const, probReal_univ, one_smul]
      have h2 : |μ ^ 2| = |μ| ^ 2 := abs_pow μ 2
      have h3 : M ^ 2 + |μ| ^ 2 ≤ K ^ 2 := by
        dsimp only [K]; nlinarith [abs_nonneg μ]
      calc |(∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2|
          ≤ |∫ ω, g m p.1 ω * g m p.2 ω ∂P| + |μ ^ 2| := abs_sub _ _
        _ ≤ M ^ 2 + |μ| ^ 2 := by rw [h2]; linarith
        _ ≤ K ^ 2 := h3
    calc ∑ p ∈ close, |(∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2|
        ≤ ∑ _p ∈ close, K ^ 2 := Finset.sum_le_sum fun p _ ↦ hpt p
      _ = (#close : ℝ) * K ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hfar_bound :
      |∑ p ∈ far, ((∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2)| ≤ (#S : ℝ) ^ 2 * δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcard_far : (#far : ℝ) ≤ (#S : ℝ) ^ 2 := by
      have hsub : far ⊆ S ×ˢ S := Finset.filter_subset _ _
      have hle := Finset.card_le_card hsub
      rw [Finset.card_product, ← sq] at hle
      exact_mod_cast hle
    calc ∑ p ∈ far, |(∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2|
        ≤ ∑ _p ∈ far, δ := Finset.sum_le_sum fun p hp ↦ by
            rw [Finset.mem_filter, Finset.mem_product] at hp
            have hnot : ∀ i : d, lam * (N m i : ℝ) ≤ |(p.1 i - p.2 i : ℝ)| := by
              intro i; by_contra hlt; push Not at hlt; exact hp.2 ⟨i, hlt⟩
            exact hsp p.1 hp.1.1 p.2 hp.1.2 hnot
      _ = (#far : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (#S : ℝ) ^ 2 * δ := by gcongr
  have hmarg_bound :
      |∑ p ∈ S ×ˢ S, 2 * μ * ((∫ ω, g m p.1 ω ∂P) - μ)| ≤ (#S : ℝ) ^ 2 * δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt (p : (d → ℤ) × (d → ℤ)) (hp : p ∈ S ×ˢ S) :
        |2 * μ * ((∫ ω, g m p.1 ω ∂P) - μ)| ≤ δ := by
      have hle := hmg p.1 (Finset.mem_product.mp hp).1
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      have hμK : |μ| ≤ K := by dsimp only [K]; linarith
      calc 2 * |μ| * |(∫ ω, g m p.1 ω ∂P) - μ|
          ≤ 2 * K * (δ / (2 * K)) := by gcongr
        _ = δ := by field_simp [hK_pos.ne']
    calc ∑ p ∈ S ×ˢ S, |2 * μ * ((∫ ω, g m p.1 ω ∂P) - μ)|
        ≤ ∑ _p ∈ S ×ˢ S, δ := Finset.sum_le_sum hpt
      _ = (#S : ℝ) ^ 2 * δ := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, ← sq]
  have hclose_frac : (#S : ℝ)⁻¹ ^ 2 * ((#close : ℝ) * K ^ 2) ≤ ε / 4 := by
    have hcard := card_close_spatialSubsamplingOffsets_le (N m) (B m) hlam_pos
    have hclose_le : (#close : ℝ) ≤ (#S : ℝ) ^ 2 * (4 * lam * cardD) := by
      have hsum_le :
          (∑ i : d, (2 * lam * (N m i : ℝ) + 1) * (#S : ℝ) *
              ((#S : ℝ) / ((N m i - B m i + 1 : ℕ) : ℝ))) ≤
            ∑ _i : d, (#S : ℝ) ^ 2 * (4 * lam) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hrew : (2 * lam * (N m i : ℝ) + 1) * (#S : ℝ) *
            ((#S : ℝ) / ((N m i - B m i + 1 : ℕ) : ℝ)) =
            (#S : ℝ) ^ 2 * ((2 * lam * (N m i : ℝ) + 1) / ((N m i - B m i + 1 : ℕ) : ℝ)) := by
          ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (hcd i) (sq_nonneg _)
      exact hcard.trans (hsum_le.trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [cardD]; ring))
    calc (#S : ℝ)⁻¹ ^ 2 * ((#close : ℝ) * K ^ 2)
        ≤ (#S : ℝ)⁻¹ ^ 2 * (((#S : ℝ) ^ 2 * (4 * lam * cardD)) * K ^ 2) := by gcongr
      _ = 4 * lam * cardD * K ^ 2 := by field_simp [hL_pos.ne']
      _ = (ε / 4) * (cardD / (cardD + 1)) := by
          dsimp only [lam]; field_simp [hK_pos.ne', (show (0 : ℝ) < cardD + 1 by positivity).ne']
          ring
      _ ≤ (ε / 4) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = ε / 4 := mul_one _
  have htot :
      (#S : ℝ)⁻¹ ^ 2 * ∑ p ∈ S ×ˢ S,
        (((∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2) - 2 * μ * ((∫ ω, g m p.1 ω ∂P) - μ)) ≤
        ε / 4 + δ + δ := by
    rw [hsplit]
    have h1 := le_abs_self (∑ p ∈ close, ((∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2))
    have h2 := le_abs_self (∑ p ∈ far, ((∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2))
    have h3 := neg_le_abs (∑ p ∈ S ×ˢ S, 2 * μ * ((∫ ω, g m p.1 ω ∂P) - μ))
    have hsum_le :
        (∑ p ∈ close, ((∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2)) +
        (∑ p ∈ far, ((∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2)) -
        (∑ p ∈ S ×ˢ S, 2 * μ * ((∫ ω, g m p.1 ω ∂P) - μ)) ≤
          (#close : ℝ) * K ^ 2 + (#S : ℝ) ^ 2 * δ + (#S : ℝ) ^ 2 * δ := by
      linarith [h1.trans hclose_bound, h2.trans hfar_bound, h3.trans hmarg_bound]
    calc (#S : ℝ)⁻¹ ^ 2 * ((∑ p ∈ close, ((∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2)) +
            (∑ p ∈ far, ((∫ ω, g m p.1 ω * g m p.2 ω ∂P) - μ ^ 2)) -
            (∑ p ∈ S ×ˢ S, 2 * μ * ((∫ ω, g m p.1 ω ∂P) - μ)))
        ≤ (#S : ℝ)⁻¹ ^ 2 * ((#close : ℝ) * K ^ 2 + (#S : ℝ) ^ 2 * δ + (#S : ℝ) ^ 2 * δ) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = (#S : ℝ)⁻¹ ^ 2 * ((#close : ℝ) * K ^ 2) + δ + δ := by field_simp [hL_pos.ne']
      _ ≤ ε / 4 + δ + δ := by linarith
  exact lt_of_le_of_lt htot (by dsimp only [δ]; linarith)

end SpatialBlockMSE

/-! ### 3. Pólya uniform CDF convergence in probability -/

section PolyaUniformInProb

/-- **Pólya uniform convergence in probability** for random monotone functions: if each
`F_m(ω, ·) : ℝ → [a, b]` is monotone, `Φ : ℝ → ℝ` is continuous and monotone with limits `a` at
`-∞` and `b` at `+∞`, and `F_m(·, x) → Φ(x)` in probability for every `x : ℝ`, then
`sSup_x |F_m(ω, x) - Φ(x)| → 0` in probability. -/
theorem tendsto_prob_sSup_abs_sub_zero_of_monotone {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ι}
    {F : ι → Ω → ℝ → ℝ} {Φ : ℝ → ℝ} {a b : ℝ}
    (hF_mono : ∀ m ω, Monotone (F m ω))
    (hF_range : ∀ m ω x, a ≤ F m ω x ∧ F m ω x ≤ b)
    (hΦ_mono : Monotone Φ) (hΦ_cont : Continuous Φ)
    (hΦ_bot : Tendsto Φ atBot (nhds a)) (hΦ_top : Tendsto Φ atTop (nhds b))
    (hpt : ∀ x : ℝ, ∀ ε > 0, Tendsto (fun m ↦ P.real {ω | ε ≤ |F m ω x - Φ x|}) l (nhds 0)) :
    ∀ ε > 0, Tendsto
      (fun m ↦ P.real {ω | ε ≤ sSup (Set.range fun x : ℝ ↦ |F m ω x - Φ x|)}) l (nhds 0) := by
  intro ε hε
  obtain ⟨k, t, hgrid⟩ := exists_monotone_uniform_grid hΦ_mono hΦ_cont hΦ_bot hΦ_top
    (η := ε / 3) (by positivity)
  have hsum_zero : Tendsto (fun m ↦ ∑ j : Fin (k + 2),
      P.real {ω | ε / 3 ≤ |F m ω (t j) - Φ (t j)|}) l (nhds 0) := by
    have hgen (s : Finset (Fin (k + 2))) :
        Tendsto (fun m ↦ ∑ j ∈ s, P.real {ω | ε / 3 ≤ |F m ω (t j) - Φ (t j)|}) l (nhds 0) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | @insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        simpa using (hpt (t j) (ε / 3) (by positivity)).add ih
    exact hgen Finset.univ
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hsum_zero
  have hsub : {ω | ε ≤ sSup (Set.range fun x : ℝ ↦ |F m ω x - Φ x|)} ⊆
      ⋃ j : Fin (k + 2), {ω | ε / 3 ≤ |F m ω (t j) - Φ (t j)|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hall : ∀ x : ℝ, |F m ω x - Φ x| ≤ 2 * (ε / 3) :=
      hgrid (F m ω) (hF_mono m ω) (hF_range m ω) (fun j ↦ (hnot j).le)
    have hsup : sSup (Set.range fun x : ℝ ↦ |F m ω x - Φ x|) ≤ 2 * (ε / 3) :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hall x)
    simp only [Set.mem_ofPred_eq] at hω
    linarith
  exact (measureReal_mono (μ := P) hsub).trans (measureReal_iUnion_fintype_le _)

/-- **Shift stability of uniform CDF convergence in probability**: if bounded functions
`F_m(ω, ·)` converge uniformly in probability to a bounded uniformly continuous `Φ` and a random
shift `S_m → 0` in probability, then `sSup_x |F_m(ω, x + S_m ω) - Φ(x)| → 0` in probability. -/
theorem tendsto_prob_sSup_abs_sub_shift_zero_of_uniformContinuous {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ι}
    {F : ι → Ω → ℝ → ℝ} {S : ι → Ω → ℝ} {Φ : ℝ → ℝ} {a b : ℝ}
    (hF_range : ∀ m ω x, a ≤ F m ω x ∧ F m ω x ≤ b)
    (hΦ_range : ∀ x, a ≤ Φ x ∧ Φ x ≤ b)
    (hΦ_uc : UniformContinuous Φ)
    (hunif : ∀ ε > 0, Tendsto
      (fun m ↦ P.real {ω | ε ≤ sSup (Set.range fun x : ℝ ↦ |F m ω x - Φ x|)}) l (nhds 0))
    (hS : ∀ δ > 0, Tendsto (fun m ↦ P.real {ω | δ ≤ |S m ω|}) l (nhds 0)) :
    ∀ ε > 0, Tendsto
      (fun m ↦ P.real {ω | ε ≤ sSup (Set.range fun x : ℝ ↦ |F m ω (x + S m ω) - Φ x|)})
      l (nhds 0) := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hΦ_uc (ε / 3) (by positivity)
  have hsum : Tendsto (fun m ↦
      P.real {ω | ε / 3 ≤ sSup (Set.range fun x : ℝ ↦ |F m ω x - Φ x|)} +
        P.real {ω | δ ≤ |S m ω|}) l (nhds 0) := by
    simpa using (hunif (ε / 3) (by positivity)).add (hS δ hδ_pos)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hsum
  have hsub : {ω | ε ≤ sSup (Set.range fun x : ℝ ↦ |F m ω (x + S m ω) - Φ x|)} ⊆
      {ω | ε / 3 ≤ sSup (Set.range fun x : ℝ ↦ |F m ω x - Φ x|)} ∪
        {ω | δ ≤ |S m ω|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hbdd : BddAbove (Set.range fun x : ℝ ↦ |F m ω x - Φ x|) := by
      refine ⟨b - a, ?_⟩
      rintro _ ⟨x, rfl⟩
      have h1 := hF_range m ω x
      have h2 := hΦ_range x
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hpt (x : ℝ) : |F m ω (x + S m ω) - Φ x| ≤ 2 * (ε / 3) := by
      have h1 : |F m ω (x + S m ω) - Φ (x + S m ω)| ≤
          sSup (Set.range fun t : ℝ ↦ |F m ω t - Φ t|) :=
        le_csSup hbdd ⟨x + S m ω, rfl⟩
      have h2 : |Φ (x + S m ω) - Φ x| < ε / 3 := by
        simpa [Real.dist_eq] using hδ (show dist (x + S m ω) x < δ by
          simpa [Real.dist_eq] using hnot.2)
      linarith [abs_sub_le (F m ω (x + S m ω)) (Φ (x + S m ω)) (Φ x), hnot.1]
    have hsup : sSup (Set.range fun x : ℝ ↦ |F m ω (x + S m ω) - Φ x|) ≤ 2 * (ε / 3) :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hpt x)
    simp only [Set.mem_ofPred_eq] at hω
    linarith
  exact (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)

end PolyaUniformInProb

/-! ### 4. Scheffé truncation-to-moment spatial subsampling consistency -/

section SpatialSubsamplingMoments

variable {d : Type*} [Fintype d]

/-- **Deterministic truncated-moment continuity under uniform CDF distance**:
for a discrete average `F(x) = L⁻¹ ∑ j ∈ S, 1_{Y j ≤ x}` and a probability measure `ν` on `ℝ` with
atomless continuous CDF `Φ(x) = cdf ν x`, if `sup_x |F x - Φ x| ≤ η`, then for every cutoff
`C > 0` and exponent `r : ℕ`,
`|L⁻¹ ∑ j ∈ S, (Y j)^r 1_{|Y j| ≤ C} - ∫ y, y^r 1_{|y| ≤ C} ∂ν|` can be made arbitrarily small by
taking `η` sufficiently small. -/
theorem exists_delta_abs_spatialBlockAverage_trunc_pow_sub_le {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (C : ℝ) (hC : 0 < C) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (N B : d → ℕ) (Y : (d → ℤ) → ℝ),
      (∀ x : ℝ, |spatialBlockAverage N B (fun j ↦ if Y j ≤ x then 1 else 0) - cdf ν x| ≤ η) →
      |spatialBlockAverage N B (fun j ↦ if |Y j| ≤ C then (Y j) ^ r else 0) -
        ∫ y : ℝ, (if |y| ≤ C then y ^ r else 0) ∂ν| ≤ ε := by
  have hcont : ContinuousOn (fun y : ℝ ↦ y ^ r) (Set.Icc (-C) C) := (continuous_pow r).continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) (ε / 4) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / δ)
  have hM1 : 1 ≤ M + 1 := Nat.succ_le_succ (Nat.zero_le M)
  let m : ℕ := M + 1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hM1
  let h : ℝ := 2 * C / (m : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < δ := by
    rw [show h = 2 * C / (m : ℝ) from rfl, div_lt_iff₀ hm_pos]
    have hlt : 2 * C / δ < (m : ℝ) := hM.trans (by dsimp only [m]; push_cast; linarith)
    rw [div_lt_iff₀ hδ_pos] at hlt
    linarith
  let a : ℕ → ℝ := fun k ↦ -C + (k : ℝ) * h
  have ha0 : a 0 = -C := by simp [a]
  have ham : a m = C := by
    dsimp only [a, h]
    field_simp [hm_pos.ne']
    ring
  have ha_mono : ∀ k : ℕ, a k < a (k + 1) := fun k ↦ by
    dsimp only [a]; push_cast; linarith
  have ha_mem (k : ℕ) (hk : k ≤ m) : a k ∈ Set.Icc (-C) C := by
    constructor
    · dsimp only [a]; linarith [mul_nonneg (Nat.cast_nonneg k) hh_pos.le]
    · have hk' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
      calc a k = -C + (k : ℝ) * h := rfl
        _ ≤ -C + (m : ℝ) * h := by gcongr
        _ = a m := rfl
        _ = C := ham
  let Bpow : ℝ := C ^ r + 1
  have hBpow_pos : 0 < Bpow := by positivity
  let η : ℝ := ε / (8 * (m : ℝ) * Bpow + 4 * Bpow)
  refine ⟨η, by positivity, fun N B Y hF ↦ ?_⟩
  set S := spatialSubsamplingOffsets N B
  let step (y : ℝ) : ℝ :=
    ∑ k ∈ Finset.range m, (a k) ^ r * (if a k < y ∧ y ≤ a (k + 1) then (1 : ℝ) else 0)
  have hstep_close (y : ℝ) (hy : -C < y ∧ y ≤ C) : |y ^ r - step y| ≤ ε / 4 := by
    have hex : ∃ k₀ ∈ Finset.range m, a k₀ < y ∧ y ≤ a (k₀ + 1) := by
      let S_k := (Finset.range m).filter fun k ↦ a k < y
      have hSne : S_k.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM1, by linarith [ha0]⟩⟩
      let k₀ := S_k.max' hSne
      have hk₀_mem := Finset.mem_filter.mp (Finset.max'_mem S_k hSne)
      refine ⟨k₀, hk₀_mem.1, hk₀_mem.2, ?_⟩
      by_contra hgt
      push Not at hgt
      have hlt_m : k₀ + 1 < m := by
        by_contra hge
        have heq : k₀ + 1 = m := by
          have := Finset.mem_range.mp hk₀_mem.1; omega
        rw [heq, ham] at hgt
        linarith
      have hle := Finset.le_max' S_k (k₀ + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_m, hgt⟩)
      omega
    obtain ⟨k₀, hk₀_rng, hk₀_lo, hk₀_hi⟩ := hex
    have hstep_eq : step y = (a k₀) ^ r := by
      dsimp only [step]
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀_lo, hk₀_hi]
      · intro k _ hne
        have hnot : ¬ (a k < y ∧ y ≤ a (k + 1)) := by
          rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : k + 1 ≤ k₀ := hlt
            have ha_le : a (k + 1) ≤ a k₀ := by dsimp only [a]; gcongr
            linarith
          · have hle : k₀ + 1 ≤ k := hgt
            have ha_le : a (k₀ + 1) ≤ a k := by dsimp only [a]; gcongr
            linarith
        simp [hnot]
      · intro hnot; exact absurd hk₀_rng hnot
    rw [hstep_eq]
    have hdist : dist y (a k₀) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hk₀_lo)]
      have hdiff : a (k₀ + 1) - a k₀ = h := by dsimp only [a]; push_cast; ring
      linarith
    have hy_mem : y ∈ Set.Icc (-C) C := ⟨hy.1.le, hy.2⟩
    have hak_mem : a k₀ ∈ Set.Icc (-C) C := ha_mem k₀ (le_of_lt (Finset.mem_range.mp hk₀_rng))
    exact (hδ y hy_mem (a k₀) hak_mem hdist).le
  have hstep_zero_of_not (y : ℝ) (hy : ¬ (-C < y ∧ y ≤ C)) : step y = 0 := by
    dsimp only [step]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hnot : ¬ (a k < y ∧ y ≤ a (k + 1)) := by
      rintro ⟨h1, h2⟩
      apply hy
      exact ⟨lt_of_le_of_lt (ha_mem k hk_lt.le).1 h1, h2.trans (ha_mem (k + 1) hk_lt).2⟩
    simp [hnot]
  have hnegC_mass :
      spatialBlockAverage N B (fun j ↦ if Y j = -C then (1 : ℝ) else 0) ≤ 2 * η := by
    have hcont_cdf : Continuous (cdf ν) := Measure.continuous_cdf_of_noAtoms ν
    refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousAt_iff.mp
      (hcont_cdf.continuousAt (x := -C)) τ hτ
    have hmono_pt (j : d → ℤ) :
        (if Y j = -C then (1 : ℝ) else 0) ≤
          (if Y j ≤ -C then (1 : ℝ) else 0) - (if Y j ≤ -C - δ' / 2 then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    have havg_le : spatialBlockAverage N B (fun j ↦ if Y j = -C then (1 : ℝ) else 0) ≤
        spatialBlockAverage N B (fun j ↦ if Y j ≤ -C then 1 else 0) -
          spatialBlockAverage N B (fun j ↦ if Y j ≤ -C - δ' / 2 then 1 else 0) := by
      rw [← spatialBlockAverage_sub, spatialBlockAverage_def, spatialBlockAverage_def]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hmono_pt j)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hc1 := hF (-C)
    have hc2 := hF (-C - δ' / 2)
    have hcdiff : |cdf ν (-C) - cdf ν (-C - δ' / 2)| < τ := by
      rw [abs_sub_comm]
      exact hδ' (by
        rw [Real.dist_eq, show -C - δ' / 2 - -C = -(δ' / 2) by ring, abs_neg,
          abs_of_pos (by positivity)]
        linarith)
    linarith [(abs_le.mp hc1).2, (abs_le.mp hc2).1, (abs_lt.mp hcdiff).2]
  have hdisc_step :
      |spatialBlockAverage N B (fun j ↦ if |Y j| ≤ C then (Y j) ^ r else 0) -
        spatialBlockAverage N B (fun j ↦ step (Y j))| ≤ ε / 4 + 2 * η * Bpow := by
    rw [← spatialBlockAverage_sub]
    refine (abs_spatialBlockAverage_le _ _ _).trans ?_
    have hpt (j : d → ℤ) :
        |(if |Y j| ≤ C then (Y j) ^ r else 0) - step (Y j)| ≤
          ε / 4 + Bpow * (if Y j = -C then (1 : ℝ) else 0) := by
      by_cases hmem : -C < Y j ∧ Y j ≤ C
      · have habs : |Y j| ≤ C := abs_le.mpr ⟨hmem.1.le, hmem.2⟩
        rw [ite_eq_left habs]
        have h1 := hstep_close (Y j) hmem
        have h2 : 0 ≤ Bpow * (if Y j = -C then (1 : ℝ) else 0) := by positivity
        linarith
      · rw [hstep_zero_of_not (Y j) hmem, sub_zero]
        by_cases heq : Y j = -C
        · rw [heq, ite_eq_left (by rw [abs_neg, abs_of_pos hC]), ite_eq_left rfl, mul_one,
            abs_pow, abs_neg, abs_of_pos hC]
          dsimp only [Bpow]; linarith
        · have hnotabs : ¬ |Y j| ≤ C := by
            intro habs
            have := abs_le.mp habs
            exact hmem ⟨lt_of_le_of_ne this.1 (Ne.symm heq), this.2⟩
          rw [ite_eq_right hnotabs, ite_eq_right heq, abs_zero, mul_zero, add_zero]
          positivity
    calc spatialBlockAverage N B (fun j ↦ |(if |Y j| ≤ C then (Y j) ^ r else 0) - step (Y j)|)
        ≤ spatialBlockAverage N B (fun j ↦ ε / 4 + Bpow * (if Y j = -C then (1 : ℝ) else 0)) := by
          rw [spatialBlockAverage_def, spatialBlockAverage_def]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt j)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ε / 4 + Bpow * spatialBlockAverage N B (fun j ↦ if Y j = -C then (1 : ℝ) else 0) := by
          rw [spatialBlockAverage_add, spatialBlockAverage_const, spatialBlockAverage_def,
            spatialBlockAverage_def, ← Finset.mul_sum]; ring
      _ ≤ ε / 4 + Bpow * (2 * η) := by gcongr
      _ = ε / 4 + 2 * η * Bpow := by ring
  have hint_trunc : Integrable (fun y : ℝ ↦ if |y| ≤ C then y ^ r else 0) ν := by
    refine Integrable.of_bound ?_ (C ^ r) (ae_of_all _ fun y ↦ ?_)
    · exact ((continuous_pow r).measurable.ite
        (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_const).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      split_ifs with hy
      · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy r
      · rw [abs_zero]; positivity
  have hint_step_k (k : ℕ) :
      Integrable (fun y : ℝ ↦ (a k) ^ r * (if a k < y ∧ y ≤ a (k + 1) then (1 : ℝ) else 0)) ν := by
    have hs : MeasurableSet (Set.Ioc (a k) (a (k + 1))) := measurableSet_Ioc
    refine ((integrable_const (1 : ℝ)).indicator hs).const_mul ((a k) ^ r) |>.congr
      (ae_of_all _ fun y ↦ ?_)
    simp [Set.indicator, Set.mem_Ioc]
  have hint_step : Integrable step ν := integrable_finsetSum _ fun k _ ↦ hint_step_k k
  have hnu_step :
      |∫ y : ℝ, (if |y| ≤ C then y ^ r else 0) ∂ν - ∫ y : ℝ, step y ∂ν| ≤ ε / 4 := by
    rw [← integral_sub hint_trunc hint_step]
    refine abs_integral_le_integral_abs.trans ?_
    have hae_le : ∀ᵐ y ∂ν, |(if |y| ≤ C then y ^ r else 0) - step y| ≤ ε / 4 := by
      have hnull : ν {y : ℝ | ¬ (y ≠ -C)} = 0 := by
        have hset : ({y : ℝ | ¬ (y ≠ -C)} : Set ℝ) = {-C} := by ext y; simp
        rw [hset]; exact measure_singleton (-C)
      filter_upwards [ae_iff.mpr hnull] with y hy
      by_cases hmem : -C < y ∧ y ≤ C
      · rw [ite_eq_left (abs_le.mpr ⟨hmem.1.le, hmem.2⟩)]
        exact hstep_close y hmem
      · rw [hstep_zero_of_not y hmem, sub_zero]
        have hnotabs : ¬ |y| ≤ C := by
          intro habs; have := abs_le.mp habs
          exact hmem ⟨lt_of_le_of_ne this.1 (Ne.symm hy), this.2⟩
        rw [ite_eq_right hnotabs, abs_zero]; positivity
    calc ∫ y, |(if |y| ≤ C then y ^ r else 0) - step y| ∂ν
        ≤ ∫ _y, ε / 4 ∂ν :=
          integral_mono_ae (hint_trunc.sub hint_step).abs (integrable_const _) hae_le
      _ = ε / 4 := by rw [integral_const, probReal_univ, one_smul]
  have hstep_diff :
      |spatialBlockAverage N B (fun j ↦ step (Y j)) - ∫ y : ℝ, step y ∂ν| ≤
        2 * (m : ℝ) * Bpow * η := by
    have hdisc_eq :
        spatialBlockAverage N B (fun j ↦ step (Y j)) =
          ∑ k ∈ Finset.range m, (a k) ^ r *
            (spatialBlockAverage N B (fun j ↦ if Y j ≤ a (k + 1) then 1 else 0) -
              spatialBlockAverage N B (fun j ↦ if Y j ≤ a k then 1 else 0)) := by
      simp_rw [step, spatialBlockAverage_def]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (#S : ℝ)⁻¹, mul_assoc, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt := ha_mono k
      by_cases h1 : Y j ≤ a (k + 1) <;> by_cases h2 : Y j ≤ a k
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (by intro ⟨hlo, _⟩; linarith)]; ring
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left ⟨lt_of_not_ge h2, h1⟩]; ring
      · exact absurd (h2.trans hlt.le) h1
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by intro ⟨_, hhi⟩; exact h1 hhi)]; ring
    have hnu_eq :
        ∫ y : ℝ, step y ∂ν =
          ∑ k ∈ Finset.range m, (a k) ^ r * (cdf ν (a (k + 1)) - cdf ν (a k)) := by
      dsimp only [step]
      rw [integral_finsetSum _ fun k _ ↦ hint_step_k k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      have hrew : (fun y : ℝ ↦ if a k < y ∧ y ≤ a (k + 1) then (1 : ℝ) else 0) =
          (Set.Ioc (a k) (a (k + 1))).indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; simp [Set.indicator, Set.mem_Ioc]
      have hcdf_ioc : ν.real (Set.Ioc (a k) (a (k + 1))) = cdf ν (a (k + 1)) - cdf ν (a k) := by
        have hdiff : Set.Ioc (a k) (a (k + 1)) = Set.Iic (a (k + 1)) \ Set.Iic (a k) := by
          ext y; simp [Set.mem_Ioc, and_comm]
        rw [hdiff, measureReal_sdiff (μ := ν) (Set.Iic_subset_Iic.mpr (ha_mono k).le)
          measurableSet_Iic, ← cdf_eq_real, ← cdf_eq_real]
      rw [hrew, integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_one, hcdf_ioc]
    rw [hdisc_eq, hnu_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le (k : ℕ) (hk : k ∈ Finset.range m) :
        |(a k) ^ r * (spatialBlockAverage N B (fun j ↦ if Y j ≤ a (k + 1) then 1 else 0) -
            spatialBlockAverage N B (fun j ↦ if Y j ≤ a k then 1 else 0)) -
          (a k) ^ r * (cdf ν (a (k + 1)) - cdf ν (a k))| ≤ 2 * Bpow * η := by
      rw [← mul_sub, abs_mul]
      have ha_abs : |(a k) ^ r| ≤ Bpow := by
        have hmem := ha_mem k (le_of_lt (Finset.mem_range.mp hk))
        rw [abs_pow]
        have habs : |a k| ≤ C := abs_le.mpr hmem
        calc |a k| ^ r ≤ C ^ r := pow_le_pow_left₀ (abs_nonneg _) habs r
          _ ≤ Bpow := by dsimp only [Bpow]; linarith
      have hdiff_le :
          |(spatialBlockAverage N B (fun j ↦ if Y j ≤ a (k + 1) then 1 else 0) -
              spatialBlockAverage N B (fun j ↦ if Y j ≤ a k then 1 else 0)) -
            (cdf ν (a (k + 1)) - cdf ν (a k))| ≤ 2 * η := by
        have hrew : (spatialBlockAverage N B (fun j ↦ if Y j ≤ a (k + 1) then 1 else 0) -
              spatialBlockAverage N B (fun j ↦ if Y j ≤ a k then 1 else 0)) -
            (cdf ν (a (k + 1)) - cdf ν (a k)) =
            (spatialBlockAverage N B (fun j ↦ if Y j ≤ a (k + 1) then 1 else 0) -
                cdf ν (a (k + 1))) -
              (spatialBlockAverage N B (fun j ↦ if Y j ≤ a k then 1 else 0) - cdf ν (a k)) := by
          ring
        rw [hrew]
        exact (abs_sub _ _).trans (by linarith [hF (a (k + 1)), hF (a k)])
      calc |(a k) ^ r| *
              |(spatialBlockAverage N B (fun j ↦ if Y j ≤ a (k + 1) then 1 else 0) -
                  spatialBlockAverage N B (fun j ↦ if Y j ≤ a k then 1 else 0)) -
                (cdf ν (a (k + 1)) - cdf ν (a k))|
          ≤ Bpow * (2 * η) := mul_le_mul ha_abs hdiff_le (abs_nonneg _) hBpow_pos.le
        _ = 2 * Bpow * η := by ring
    calc ∑ k ∈ Finset.range m, _
        ≤ ∑ _k ∈ Finset.range m, 2 * Bpow * η := Finset.sum_le_sum hterm_le
      _ = 2 * (m : ℝ) * Bpow * η := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hη_bound : 2 * η * Bpow + 2 * (m : ℝ) * Bpow * η ≤ ε / 2 := by
    have hrew : 2 * η * Bpow + 2 * (m : ℝ) * Bpow * η =
        η * (2 * (m : ℝ) * Bpow + 2 * Bpow) := by ring
    rw [hrew]
    dsimp only [η]
    have hden_pos : 0 < 8 * (m : ℝ) * Bpow + 4 * Bpow := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    have hmp : 0 < (m : ℝ) * Bpow := by positivity
    nlinarith
  have htri1 := abs_sub_le
    (spatialBlockAverage N B (fun j ↦ if |Y j| ≤ C then (Y j) ^ r else 0))
    (spatialBlockAverage N B (fun j ↦ step (Y j)))
    (∫ y : ℝ, (if |y| ≤ C then y ^ r else 0) ∂ν)
  have htri2 := abs_sub_le
    (spatialBlockAverage N B (fun j ↦ step (Y j)))
    (∫ y : ℝ, step y ∂ν)
    (∫ y : ℝ, (if |y| ≤ C then y ^ r else 0) ∂ν)
  rw [abs_sub_comm (∫ y : ℝ, step y ∂ν)] at htri2
  linarith

private lemma integrable_tail_abs_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {r : ℕ} (hZ_meas : AEStronglyMeasurable Z P)
    (hZ_int : Integrable (fun ω ↦ |Z ω| ^ r) P) (C : ℝ) :
    Integrable (fun ω ↦ if C < |Z ω| then |Z ω| ^ r else 0) P := by
  have hf_meas : Measurable (fun y : ℝ ↦ if C < |y| then |y| ^ r else 0) :=
    (continuous_abs.pow r).measurable.ite
      (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const
  refine hZ_int.mono' (hf_meas.comp_aemeasurable hZ_meas.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  split_ifs
  · rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  · rw [abs_zero]; positivity

/-- **Subsampling empirical moment convergence** (`r : ℕ`):
if the empirical subsampling CDF of block statistics `Y_m(j, ω)` converges uniformly in probability
to an atomless limit `ν` with finite `r`-th absolute moment, and the block statistics are uniformly
`L^r`-tail tight (`∀ η > 0, ∃ C > 0, ∀ᶠ m, ∀ j ∈ S_m, 𝔼[|Y_m(j)|^r 1_{|Y_m(j)| > C}] ≤ η`), then
`spatialBlockAverage (N m) (B m) (fun j ↦ (Y m j ω) ^ r) → ∫ y, y ^ r ∂ν` in probability. -/
theorem tendsto_prob_spatialBlockAverage_pow_of_uniform_cdf {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ι}
    {N B : ι → d → ℕ} {Y : ι → (d → ℤ) → Ω → ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [NullSingletonClass ν] {r : ℕ}
    (hY_meas : ∀ m j, AEStronglyMeasurable (Y m j) P)
    (hY_int : ∀ m j, Integrable (fun ω ↦ |Y m j ω| ^ r) P)
    (hν_int : Integrable (fun y : ℝ ↦ |y| ^ r) ν)
    (hunif : ∀ η > 0, Tendsto (fun m ↦
      P.real {ω | η ≤ sSup (Set.range fun x : ℝ ↦
        |spatialBlockAverage (N m) (B m) (fun j ↦ if Y m j ω ≤ x then 1 else 0) - cdf ν x|)})
      l (nhds 0))
    (htail : ∀ η > 0, ∃ C > 0, ∀ᶠ m in l, ∀ j ∈ spatialSubsamplingOffsets (N m) (B m),
      ∫ ω, (if C < |Y m j ω| then |Y m j ω| ^ r else 0) ∂P ≤ η) :
    ∀ ε > 0, Tendsto (fun m ↦
      P.real {ω | ε ≤ |spatialBlockAverage (N m) (B m) (fun j ↦ (Y m j ω) ^ r) -
        ∫ y : ℝ, y ^ r ∂ν|}) l (nhds 0) := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro γ hγ
  have hν_tail : Tendsto (fun C : ℝ ↦ ∫ y : ℝ, (if C < |y| then |y| ^ r else 0) ∂ν)
      atTop (nhds 0) := by
    have hlim : Tendsto (fun C : ℝ ↦ ∫ y : ℝ, (if C < |y| then |y| ^ r else 0) ∂ν)
        atTop (nhds (∫ _y : ℝ, (0 : ℝ) ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun y : ℝ ↦ |y| ^ r)
        (Eventually.of_forall fun C ↦
          (((continuous_abs.pow r).measurable.ite
            (measurableSet_lt measurable_const continuous_abs.measurable)
            measurable_const).aestronglyMeasurable))
        (Eventually.of_forall fun C ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]; split_ifs <;> simp [abs_of_nonneg (pow_nonneg (abs_nonneg y) r)])
        hν_int (ae_of_all _ fun y ↦ ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |y|] with C hC
      rw [ite_eq_right (not_lt.mpr hC)]
    simpa only [integral_zero] using hlim
  obtain ⟨C₁, hC₁⟩ := eventually_atTop.mp
    (hν_tail.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3)))
  obtain ⟨C₂, hC₂_pos, htail_ev⟩ := htail (ε * γ / 6) (by positivity)
  let C : ℝ := max (max C₁ C₂) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₁_le : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂_le : C₂ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hν_tail_C : |∫ y : ℝ, (if |y| ≤ C then y ^ r else 0) ∂ν - ∫ y : ℝ, y ^ r ∂ν| ≤ ε / 3 := by
    have hint_trunc : Integrable (fun y : ℝ ↦ if |y| ≤ C then y ^ r else 0) ν :=
      hν_int.mono' (((continuous_pow r).measurable.ite
        (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_const).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]
          split_ifs
          · rw [abs_pow]
          · rw [abs_zero]; positivity)
    have hint_y : Integrable (fun y : ℝ ↦ y ^ r) ν :=
      hν_int.mono' (continuous_pow r).aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow])
    have hint_tail : Integrable (fun y : ℝ ↦ if C < |y| then |y| ^ r else 0) ν :=
      integrable_tail_abs_pow aestronglyMeasurable_id hν_int C
    rw [← integral_sub hint_trunc hint_y]
    refine abs_integral_le_integral_abs.trans ?_
    have hpt (y : ℝ) : |(if |y| ≤ C then y ^ r else 0) - y ^ r| ≤
        if C < |y| then |y| ^ r else 0 := by
      split_ifs with h1 h2
      · linarith
      · simp
      · rw [zero_sub, abs_neg, abs_pow]
      · linarith
    exact (integral_mono (hint_trunc.sub hint_y).abs hint_tail hpt).trans (hC₁ C hC₁_le).le
  obtain ⟨η, hη_pos, hη_step⟩ :=
    exists_delta_abs_spatialBlockAverage_trunc_pow_sub_le (d := d) (ν := ν) C hC_pos r
      (ε := ε / 3) (by positivity)
  have hunif_ev := (hunif (η / 2) (by positivity)).eventually
    (Iio_mem_nhds (by positivity : 0 < γ / 2))
  filter_upwards [htail_ev, hunif_ev] with m htail_m hunif_m
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  set S := spatialSubsamplingOffsets (N m) (B m)
  let tailAvg : Ω → ℝ := fun ω ↦
    spatialBlockAverage (N m) (B m) (fun j ↦ if C < |Y m j ω| then |Y m j ω| ^ r else 0)
  have hsub :
      {ω | ε ≤ |spatialBlockAverage (N m) (B m) (fun j ↦ (Y m j ω) ^ r) - ∫ y : ℝ, y ^ r ∂ν|} ⊆
        {ω | η / 2 ≤ sSup (Set.range fun x : ℝ ↦
          |spatialBlockAverage (N m) (B m) (fun j ↦ if Y m j ω ≤ x then 1 else 0) - cdf ν x|)} ∪
        {ω | ε / 3 ≤ tailAvg ω} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hF_le : ∀ x : ℝ,
        |spatialBlockAverage (N m) (B m) (fun j ↦ if Y m j ω ≤ x then 1 else 0) - cdf ν x| ≤ η := by
      intro x
      have hbdd : BddAbove (Set.range fun t : ℝ ↦
          |spatialBlockAverage (N m) (B m) (fun j ↦ if Y m j ω ≤ t then 1 else 0) - cdf ν t|) := by
        refine ⟨2, ?_⟩
        rintro _ ⟨t, rfl⟩
        have h1 : 0 ≤ spatialBlockAverage (N m) (B m) (fun j ↦ if Y m j ω ≤ t then 1 else 0) := by
          rw [spatialBlockAverage_def]
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
        have h2 : spatialBlockAverage (N m) (B m) (fun j ↦ if Y m j ω ≤ t then 1 else 0) ≤ 1 := by
          calc _ ≤ spatialBlockAverage (N m) (B m) (fun _ ↦ 1) := by
                rw [spatialBlockAverage_def, spatialBlockAverage_def]
                exact mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num)
                  (inv_nonneg.mpr (Nat.cast_nonneg _))
            _ = 1 := spatialBlockAverage_const _ _ _
        have h3 := (isCdf_cdf ν).mem_Icc t
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg h1, abs_of_nonneg h3.1]; linarith [h3.2])
      have hle := le_csSup hbdd ⟨x, rfl⟩
      linarith [hnot.1]
    have htrunc_close := hη_step (N m) (B m) (fun j ↦ Y m j ω) hF_le
    have hdiff_tail :
        |spatialBlockAverage (N m) (B m) (fun j ↦ (Y m j ω) ^ r) -
          spatialBlockAverage (N m) (B m) (fun j ↦ if |Y m j ω| ≤ C then (Y m j ω) ^ r else 0)| ≤
          tailAvg ω := by
      rw [← spatialBlockAverage_sub]
      refine (abs_spatialBlockAverage_le _ _ _).trans ?_
      dsimp only [tailAvg]
      rw [spatialBlockAverage_def, spatialBlockAverage_def]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
      split_ifs with h1 h2
      · linarith
      · simp
      · rw [sub_zero, abs_pow]
      · linarith
    simp only [Set.mem_ofPred_eq] at hω
    have htri := abs_sub_le
      (spatialBlockAverage (N m) (B m) (fun j ↦ (Y m j ω) ^ r))
      (spatialBlockAverage (N m) (B m) (fun j ↦ if |Y m j ω| ≤ C then (Y m j ω) ^ r else 0))
      (∫ y : ℝ, y ^ r ∂ν)
    have htri2 := abs_sub_le
      (spatialBlockAverage (N m) (B m) (fun j ↦ if |Y m j ω| ≤ C then (Y m j ω) ^ r else 0))
      (∫ y : ℝ, (if |y| ≤ C then y ^ r else 0) ∂ν)
      (∫ y : ℝ, y ^ r ∂ν)
    linarith [hnot.2]
  have htail_int (j : d → ℤ) :
      Integrable (fun ω ↦ if C < |Y m j ω| then |Y m j ω| ^ r else 0) P :=
    integrable_tail_abs_pow (hY_meas m j) (hY_int m j) C
  have htail_int2 (j : d → ℤ) :
      Integrable (fun ω ↦ if C₂ < |Y m j ω| then |Y m j ω| ^ r else 0) P :=
    integrable_tail_abs_pow (hY_meas m j) (hY_int m j) C₂
  have hmarkov : P.real {ω | ε / 3 ≤ tailAvg ω} ≤ γ / 2 := by
    have hint_avg : Integrable tailAvg P := by
      dsimp only [tailAvg]
      simp_rw [spatialBlockAverage_def]
      exact (integrable_finsetSum S fun j _ ↦ htail_int j).const_mul _
    have hnn_avg : ∀ ω, 0 ≤ tailAvg ω := fun ω ↦ by
      dsimp only [tailAvg]
      rw [spatialBlockAverage_def]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hnn_avg) hint_avg (ε / 3)
    have hint_le : ∫ ω, tailAvg ω ∂P ≤ ε * γ / 6 := by
      dsimp only [tailAvg]
      simp_rw [spatialBlockAverage_def]
      rw [integral_const_mul, integral_finsetSum S fun j _ ↦ htail_int j]
      have hsum_le : ∑ j ∈ S, ∫ ω, (if C < |Y m j ω| then |Y m j ω| ^ r else 0) ∂P ≤
          (#S : ℝ) * (ε * γ / 6) := by
        calc ∑ j ∈ S, ∫ ω, (if C < |Y m j ω| then |Y m j ω| ^ r else 0) ∂P
            ≤ ∑ j ∈ S, ∫ ω, (if C₂ < |Y m j ω| then |Y m j ω| ^ r else 0) ∂P := by
              refine Finset.sum_le_sum fun j _ ↦
                integral_mono (htail_int j) (htail_int2 j) fun ω ↦ ?_
              split_ifs <;> first | exact le_rfl | positivity | linarith
          _ ≤ ∑ _j ∈ S, (ε * γ / 6) := Finset.sum_le_sum fun j hj ↦ htail_m j hj
          _ = (#S : ℝ) * (ε * γ / 6) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hL_pos : (0 : ℝ) < (#S : ℝ) :=
        Nat.cast_pos.mpr (spatialSubsamplingOffsets_nonempty (N m) (B m)).card_pos
      calc (#S : ℝ)⁻¹ * ∑ j ∈ S, ∫ ω, (if C < |Y m j ω| then |Y m j ω| ^ r else 0) ∂P
          ≤ (#S : ℝ)⁻¹ * ((#S : ℝ) * (ε * γ / 6)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hL_pos.le)
        _ = ε * γ / 6 := inv_mul_cancel_left₀ hL_pos.ne' _
    have hbound : (ε / 3) * P.real {ω | ε / 3 ≤ tailAvg ω} ≤ ε * γ / 6 := hm.trans hint_le
    nlinarith
  have hunion := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  linarith [hunif_m]

end SpatialSubsamplingMoments

end ProbabilityTheory
