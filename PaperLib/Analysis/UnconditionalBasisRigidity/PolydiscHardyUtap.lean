module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCombinatorics
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCopy
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyPacking

/-!
# Diagonal Hall–Kahane Embedding and Intrinsic Polydisc Hardy UTAP

This module proves two core theorems for `PolydiscHardy p d` (`0 < p < 1`, `1 ≤ d`) over
`𝕜 ∈ {ℝ, ℂ}` acting via `NormedAlgebra 𝕜 ℂ`:

1. **Diagonal Hall–Kahane `M`-to-`1` embedding theorem**
   (`exists_multivalued_equiv_of_diagonal_factor`): given any normalized quasi-unconditional
   basis `(e, ee)` of `PolydiscHardy p d` that is `ℓ^r`-dominated (`0 < r < 1`), any normed
   space `Y : Type u`, any normalized quasi-unconditional basis `(z, ez)` of
   `PolydiscHardy p d × Y`, operators `T : PolydiscHardy p d × Y →L[𝕜] PolydiscHardy p d` and
   `S : PolydiscHardy p d →L[𝕜] PolydiscHardy p d × Y`, and `A : Set ℕ` with uniform diagonal
   lower bound `c₀ ≤ ‖ez n (S (T (z n)))‖` on `A`, there is a finite coloring `χ : ℕ → Fin M`
   and map `φ : ℕ → ℕ` with `(φ, χ)` injective on `A` such that on every color class `(z_n)` is
   uniformly equivalent to `(e_{φ n})`.
2. **Under standard Lean axioms, intrinsic polydisc Hardy UTAP**
   (`polydiscHardy_hasUTAPQuasiUnconditionalBasis`):
   combining the diagonal Hall–Kahane embedding in both directions with uniform `R`-copy
   self-reproduction and Cantor–Bernstein yields
   `NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (PolydiscHardy p d)`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal Real
open PolydiscHardyExpansion PolydiscHardyPacking PolydiscHardyCopy PolydiscHardyCombinatorics

namespace PolydiscHardyUtap

/-! ### Section 1: Elementary Rademacher Cancellation and `ℓ^r` Helpers -/

section Helpers

/-- Summing `radSign (ε i) * radSign (ε j)` over all sign choices `ε : ι → Bool` vanishes
whenever `i ≠ j`. -/
theorem sum_radSign_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    ∑ ε : ι → Bool, radSign (ε i) * radSign (ε j) = 0 := by
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun ε ↦ Function.update ε i (!(ε i))
      invFun := fun ε ↦ Function.update ε i (!(ε i))
      left_inv := fun ε ↦ by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      right_inv := fun ε ↦ by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk] }
  have hflip : ∑ ε : ι → Bool, radSign (ε i) * radSign (ε j) =
      ∑ ε : ι → Bool, -(radSign (ε i) * radSign (ε j)) := by
    conv_lhs => rw [← Equiv.sum_comp flip]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    have hi : flip ε i = !(ε i) := by simp [flip]
    have hj : flip ε j = ε j := by simp [flip, hij.symm]
    rw [hi, hj]
    cases ε i <;> cases ε j <;> simp
  have hneg : ∑ ε : ι → Bool, radSign (ε i) * radSign (ε j) =
      -(∑ ε : ι → Bool, radSign (ε i) * radSign (ε j)) := by
    rw [Finset.sum_neg_distrib] at hflip
    exact hflip
  linarith

/-- In a `𝕜`-vector space `Y`, averaging `w₀ + ∑_{i ≠ j} (radSign (ε i) * radSign (ε j)) • g i j`
over all `ε : ι → Bool` recovers `w₀`. -/
theorem sum_deg2_rademacher_eq {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (w₀ : Y) (g : ι → ι → Y) :
    ∑ ε : ι → Bool, (w₀ + ∑ i : ι, ∑ j : ι,
        if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0) =
      ((2 : ℝ) ^ Fintype.card ι : 𝕜) • w₀ := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool]
  have hcard : (2 ^ Fintype.card ι : ℕ) • w₀ = ((2 : ℝ) ^ Fintype.card ι : 𝕜) • w₀ := by
    rw [← Nat.cast_smul_eq_nsmul 𝕜]; push_cast; rfl
  rw [hcard]
  have hoff : (∑ ε : ι → Bool, ∑ i : ι, ∑ j : ι,
      if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i ≠ j
    · have hrew : (∑ ε : ι → Bool,
          if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0) =
          (∑ ε : ι → Bool, ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜)) • g i j := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun ε _ ↦ by rw [ite_eq_left hij]
      rw [hrew]
      have h0 : (∑ ε : ι → Bool, ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜)) = 0 := by
        rw [← map_sum (algebraMap ℝ 𝕜), RCLike.algebraMap_eq_ofReal]
        simp only [sum_radSign_mul_eq_zero hij, RCLike.ofReal_zero]
      rw [h0, zero_smul]
    · exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right hij
  rw [hoff, add_zero]

/-- In a normed space `Y`, `‖w₀‖` is bounded by the uniform upper bound of the degree-2 Rademacher
polynomial `w₀ + ∑_{i ≠ j} ε_i ε_j • g i j`. -/
theorem norm_le_of_deg2_rademacher_normed {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (w₀ : Y) (g : ι → ι → Y) {B : ℝ}
    (hbound : ∀ ε : ι → Bool,
      ‖w₀ + ∑ i : ι, ∑ j : ι,
        if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0‖ ≤ B) :
    ‖w₀‖ ≤ B := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hsum_norm : (2 : ℝ) ^ Fintype.card ι * ‖w₀‖ ≤ (2 : ℝ) ^ Fintype.card ι * B := by
    have h1 : (2 : ℝ) ^ Fintype.card ι * ‖w₀‖ =
        ‖((2 : ℝ) ^ Fintype.card ι : 𝕜) • w₀‖ := by
      rw [norm_smul, ← RCLike.ofReal_pow, RCLike.norm_ofReal, abs_of_pos h2pos]
    rw [h1, ← sum_deg2_rademacher_eq w₀ g]
    calc
      ‖∑ ε : ι → Bool, (w₀ + ∑ i : ι, ∑ j : ι,
          if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0)‖
          ≤ ∑ ε : ι → Bool, ‖w₀ + ∑ i : ι, ∑ j : ι,
              if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _ε : ι → Bool, B := Finset.sum_le_sum fun ε _ ↦ hbound ε
      _ = (2 : ℝ) ^ Fintype.card ι * B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              nsmul_eq_mul]; push_cast; rfl
  exact le_of_mul_le_mul_left hsum_norm h2pos

/-- In `PolydiscHardy p d` (`0 < p < 2`), `‖g₀‖` is bounded by `27 ^ ((2 - p) / (2 * p))` times any
uniform bound on the degree-2 Rademacher polynomial with real-embedded `𝕜`-scalar action. -/
theorem norm_le_of_deg2_rademacher_polydiscHardy {𝕜 : Type} [RCLike 𝕜] {p : ℝ} {d : ℕ}
    [Fact (0 < p)] (hp2 : p < 2)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g₀ : PolydiscHardy p d) (g : ι → ι → PolydiscHardy p d) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ ε : ι → Bool,
      ‖g₀ + ∑ i : ι, ∑ j : ι,
        if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0‖ ≤ B) :
    ‖g₀‖ ≤ (27 : ℝ) ^ ((2 - p) / (2 * p)) * B := by
  have hp0 : 0 < p := Fact.out
  have hsmul_real : ∀ (r : ℝ) (f : PolydiscHardy p d), (r : 𝕜) • f = (r : ℂ) • f := fun r f ↦ by
    calc
      (r : 𝕜) • f = (algebraMap 𝕜 ℂ (r : 𝕜)) • f := (algebraMap_smul ℂ _ f).symm
      _ = (r : ℂ) • f := by rw [algebraMap_rclike_ofReal_eq 𝕜]
  have hboundC : ∀ ε : ι → Bool,
      ‖g₀ + ∑ i : ι, ∑ j : ι,
        if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : ℂ) • g i j else 0‖ ^ p ≤ B ^ p := by
    intro ε
    have h1 := hbound ε
    simp_rw [hsmul_real] at h1
    exact Real.rpow_le_rpow (PolydiscHardy.norm_nonneg _) h1 hp0.le
  have hkah := kahane_deg2_polydiscHardy hp2 g₀ g
  have havg : ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ ε : ι → Bool, ‖g₀ + ∑ i : ι, ∑ j : ι,
        if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : ℂ) • g i j else 0‖ ^ p ≤ B ^ p := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
    calc
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ ε : ι → Bool, ‖g₀ + ∑ i : ι, ∑ j : ι,
            if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : ℂ) • g i j else 0‖ ^ p
          ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ _ε : ι → Bool, B ^ p :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hboundC ε) (by positivity)
      _ = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ((2 : ℝ) ^ Fintype.card ι * B ^ p) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              nsmul_eq_mul]; push_cast; rfl
      _ = B ^ p := by rw [← mul_assoc, inv_mul_cancel₀ h2pos.ne', one_mul]
  have hrpow : ‖g₀‖ ^ p ≤ (27 : ℝ) ^ ((2 - p) / 2) * B ^ p :=
    hkah.trans (mul_le_mul_of_nonneg_left havg (by positivity))
  calc
    ‖g₀‖ = (‖g₀‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg _), mul_one_div_cancel hp0.ne',
            Real.rpow_one]
    _ ≤ ((27 : ℝ) ^ ((2 - p) / 2) * B ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p) hrpow (by positivity)
    _ = (27 : ℝ) ^ ((2 - p) / (2 * p)) * B := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hB p),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 27),
            ← Real.rpow_mul hB, mul_one_div_cancel hp0.ne', Real.rpow_one]
          congr 2; ring

/-- For `0 < r < 1`, the `ℓ^1`-sum is bounded by the `ℓ^r`-quasi-norm `(∑ ‖b k‖ ^ r) ^ (1 / r)`. -/
theorem sum_norm_le_sum_rpow_inv {ι 𝕜 : Type*} [NormedField 𝕜] (s : Finset ι) (b : ι → 𝕜)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑ k ∈ s, ‖b k‖ ≤ (∑ k ∈ s, ‖b k‖ ^ r) ^ (1 / r) := by
  have hq : 1 ≤ 1 / r := (one_le_div hr0).mpr hr1.le
  have h := sum_rpow_le_rpow_sum s (fun k ↦ ‖b k‖ ^ r)
    (fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) r) hq
  have hrew : ∑ k ∈ s, (‖b k‖ ^ r) ^ (1 / r) = ∑ k ∈ s, ‖b k‖ :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr0.ne', Real.rpow_one]
  rwa [hrew] at h

/-- Any subset `S : Set ℕ` whose finite subsets have uniformly bounded cardinality is finite. -/
private lemma set_finite_of_finset_card_le {S : Set ℕ} {N : ℕ}
    (hcard : ∀ J : Finset ℕ, (J : Set ℕ) ⊆ S → J.card ≤ N) : S.Finite := by
  by_contra hinf
  obtain ⟨J, hJS, hJcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
  have hle := hcard J hJS
  omega

/-- Unconditional projection bound on any finite linear combination of a quasi-unconditional basis:
restricting to a subset `F₁ ⊆ F₂` with scalar multipliers `‖β n‖ ≤ 1` multiplies the norm by at
most the unconditionality constant `K`. -/
theorem norm_sum_mul_le_of_uncond {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
    [TopologicalSpace X] {u : ℕ → X} {eu : ℕ → (X →L[𝕜] 𝕜)}
    (hu : NormedSpace.IsQuasiUnconditionalBasis u eu) {K : ℝ}
    (hK : ∀ (x : X) (σ : Finset ℕ) (β : ℕ → 𝕜),
      (∀ i ∈ σ, ‖β i‖ ≤ 1) → ‖∑ i ∈ σ, (β i * eu i x) • u i‖ ≤ K * ‖x‖)
    {F₁ F₂ : Finset ℕ} (hsub : F₁ ⊆ F₂) (a β : ℕ → 𝕜) (hβ : ∀ i ∈ F₁, ‖β i‖ ≤ 1) :
    ‖∑ i ∈ F₁, (β i * a i) • u i‖ ≤ K * ‖∑ i ∈ F₂, a i • u i‖ := by
  have hrew : (∑ i ∈ F₁, (β i * a i) • u i) =
      ∑ i ∈ F₁, (β i * eu i (∑ j ∈ F₂, a j • u j)) • u i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hu.eval_sum, ite_eq_left (hsub hi)]
  rw [hrew]
  exact hK _ F₁ β hβ

/-- Unconditional multiplier bound along an injective reindexing `φ : ℕ → ℕ` on a finite set `F`. -/
theorem norm_sum_mul_comp_injOn_le {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
    [TopologicalSpace X] {u : ℕ → X} {eu : ℕ → (X →L[𝕜] 𝕜)}
    (hu : NormedSpace.IsQuasiUnconditionalBasis u eu) {K : ℝ}
    (hK : ∀ (x : X) (σ : Finset ℕ) (β : ℕ → 𝕜),
      (∀ i ∈ σ, ‖β i‖ ≤ 1) → ‖∑ i ∈ σ, (β i * eu i x) • u i‖ ≤ K * ‖x‖)
    {F : Finset ℕ} {φ : ℕ → ℕ} (hφ : Set.InjOn φ (F : Set ℕ))
    (a β : ℕ → 𝕜) (hβ : ∀ i ∈ F, ‖β i‖ ≤ 1) :
    ‖∑ i ∈ F, (β i * a i) • u (φ i)‖ ≤ K * ‖∑ i ∈ F, a i • u (φ i)‖ := by
  classical
  let σ : Finset ℕ := F.image φ
  let a' : ℕ → 𝕜 := fun k ↦ if h : ∃ i ∈ F, φ i = k then a (Classical.choose h) else 0
  let β' : ℕ → 𝕜 := fun k ↦ if h : ∃ i ∈ F, φ i = k then β (Classical.choose h) else 0
  have ha' : ∀ i ∈ F, a' (φ i) = a i := fun i hi ↦ by
    have hex : ∃ j ∈ F, φ j = φ i := ⟨i, hi, rfl⟩
    dsimp only [a']
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    rw [hφ hspec.1 hi hspec.2]
  have hβ' : ∀ i ∈ F, β' (φ i) = β i := fun i hi ↦ by
    have hex : ∃ j ∈ F, φ j = φ i := ⟨i, hi, rfl⟩
    dsimp only [β']
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    rw [hφ hspec.1 hi hspec.2]
  have hβ'_bd : ∀ k ∈ σ, ‖β' k‖ ≤ 1 := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    rw [hβ' i hi]
    exact hβ i hi
  have hL : (∑ i ∈ F, (β i * a i) • u (φ i)) = ∑ k ∈ σ, (β' k * a' k) • u k := by
    dsimp only [σ]
    rw [Finset.sum_image hφ]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [ha' i hi, hβ' i hi]
  have hR : (∑ i ∈ F, a i • u (φ i)) = ∑ k ∈ σ, a' k • u k := by
    dsimp only [σ]
    rw [Finset.sum_image hφ]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [ha' i hi]
  rw [hL, hR]
  exact norm_sum_mul_le_of_uncond hu hK Finset.Subset.rfl a' β' hβ'_bd

end Helpers

/-! ### Section 2: Diagonal Hall–Kahane `M`-to-`1` Embedding Theorem -/

section DiagonalHallKahane

/-- **Diagonal Hall–Kahane `M`-to-`1` Embedding Theorem**:
for `0 < p < 1`, `1 ≤ d`, any `ℓ^r`-dominated (`0 < r < 1`) normalized quasi-unconditional basis
`(e, ee)` of `PolydiscHardy p d`, any normed space `Y : Type u` over `𝕜`, any normalized
quasi-unconditional basis `(z, ez)` of `PolydiscHardy p d × Y`, operators
`T : PolydiscHardy p d × Y →L[𝕜] PolydiscHardy p d` and
`S : PolydiscHardy p d →L[𝕜] PolydiscHardy p d × Y`, and `A : Set ℕ` with uniform diagonal lower
bound `c₀ ≤ ‖ez n (S (T (z n)))‖` on `A`, there exist `M ≥ 1`, `φ : ℕ → ℕ`, `χ : ℕ → Fin M`,
and `C₁, C₂ > 0` such that `n ↦ (φ n, χ n)` is injective on `A` and `(z_n)` is uniformly
`(C₁, C₂)`-equivalent to `(e_{φ n})` on every color class in `A`. -/
theorem exists_multivalued_equiv_of_diagonal_factor.{u}
    (𝕜 : Type) [RCLike 𝕜] {p r : ℝ} (d : ℕ) [Fact (0 < p)] (hp1 : p < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)]
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {e : ℕ → PolydiscHardy p d} {ee : ℕ → (PolydiscHardy p d →L[𝕜] 𝕜)}
    (he : NormedSpace.IsNormalizedQuasiUnconditionalBasis e ee)
    {C_r : ℝ} (hCr_pos : 0 < C_r)
    (hlr : ∀ (G : Finset ℕ) (b : ℕ → 𝕜),
      (∑ k ∈ G, ‖b k‖ ^ r) ^ (1 / r) ≤ C_r * ‖∑ k ∈ G, b k • e k‖)
    {z : ℕ → PolydiscHardy p d × Y} {ez : ℕ → (PolydiscHardy p d × Y →L[𝕜] 𝕜)}
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez)
    (T : PolydiscHardy p d × Y →L[𝕜] PolydiscHardy p d)
    (S : PolydiscHardy p d →L[𝕜] PolydiscHardy p d × Y)
    (A : Set ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hdiag : ∀ n ∈ A, c₀ ≤ ‖ez n (S (T (z n)))‖) :
    ∃ (M : ℕ) (φ : ℕ → ℕ) (χ : ℕ → Fin M) (C₁ C₂ : ℝ),
      1 ≤ M ∧ 0 < C₁ ∧ 0 < C₂ ∧
      Set.InjOn (fun n ↦ (φ n, χ n)) A ∧
      ∀ (c : Fin M) (F : Finset ℕ) (a : ℕ → 𝕜), (∀ n ∈ F, n ∈ A ∧ χ n = c) →
        ‖∑ n ∈ F, a n • z n‖ ≤ C₁ * ‖∑ n ∈ F, a n • e (φ n)‖ ∧
        ‖∑ n ∈ F, a n • e (φ n)‖ ≤ C₂ * ‖∑ n ∈ F, a n • z n‖ := by
  classical
  have hp0 : 0 < p := Fact.out
  have hp2 : p < 2 := by linarith
  have hX := polydiscHardy_isQuasiNormedSpace 𝕜 d hp1.le
  have hY := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 Y
  have hZ := hX.prod hY
  obtain ⟨he_ub, he_norm⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff e ee).mp he
  obtain ⟨hz_ub, hz_norm⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff z ez).mp hz
  obtain ⟨_, he_hasSum, Ke, hKe1, hKe⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff e ee).mp he_ub
  obtain ⟨_, _, Kz, hKz1, hKz⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff z ez).mp hz_ub
  obtain ⟨CT, hCT_pos, hCT_op⟩ := hZ.exists_pos_hasQuasiOpBound hX T
  obtain ⟨CS, hCS_pos, hCS_op⟩ := hX.exists_pos_hasQuasiOpBound hZ S
  have hCT : ∀ v, ‖T v‖ ≤ CT * ‖v‖ := ((NormedSpace.hasQuasiOpBound_iff T CT).mp hCT_op).2
  have hCS : ∀ x, ‖S x‖ ≤ CS * ‖x‖ := ((NormedSpace.hasQuasiOpBound_iff S CS).mp hCS_op).2
  have hKe_pos : 0 < Ke := zero_lt_one.trans_le hKe1
  have hKz_pos : 0 < Kz := zero_lt_one.trans_le hKz1
  -- Coordinate bounds
  have hee_bd : ∀ (k : ℕ) (x : PolydiscHardy p d), ‖ee k x‖ ≤ Ke * ‖x‖ := fun k x ↦ by
    have h1 := hKe x {k} (fun _ ↦ 1) (fun _ _ ↦ by simp)
    simpa only [Finset.sum_singleton, one_mul, hX.norm_smul, he_norm k, mul_one] using h1
  have hez_bd : ∀ (n : ℕ) (v : PolydiscHardy p d × Y), ‖ez n v‖ ≤ Kz * ‖v‖ := fun n v ↦ by
    have h1 := hKz v {n} (fun _ ↦ 1) (fun _ _ ↦ by simp)
    simpa only [Finset.sum_singleton, one_mul, hZ.norm_smul, hz_norm n, mul_one] using h1
  -- ℓ^1-domination of (e, ee) follows from ℓ^r-domination with 0 < r < 1
  have hl1 : ∀ (G : Finset ℕ) (b : ℕ → 𝕜), ∑ k ∈ G, ‖b k‖ ≤ C_r * ‖∑ k ∈ G, b k • e k‖ :=
    fun G b ↦ (sum_norm_le_sum_rpow_inv G b hr0 hr1).trans (hlr G b)
  -- Diagonal ℓ^1-domination of (z_n)_{n ∈ A}
  obtain ⟨C_env, hCenv_pos, hCenv⟩ :=
    exists_sum_norm_le_of_diagonal_l1_factor hX hZ he hCr_pos hl1 hz T S A hc₀ hdiag
  -- Uniform ℓ^r and ℓ^1 bounds on coordinates of T (z n) and S (e k)
  set L_X : ℝ := C_r * Ke * CT
  have hLX_pos : 0 < L_X := mul_pos (mul_pos hCr_pos hKe_pos) hCT_pos
  have hTzn_lr : ∀ (n : ℕ) (J : Finset ℕ), ∑ k ∈ J, ‖ee k (T (z n))‖ ^ r ≤ L_X ^ r := fun n J ↦ by
    have h1 : (∑ k ∈ J, ‖ee k (T (z n))‖ ^ r) ^ (1 / r) ≤ L_X := by
      calc
        (∑ k ∈ J, ‖ee k (T (z n))‖ ^ r) ^ (1 / r)
            ≤ C_r * ‖∑ k ∈ J, ee k (T (z n)) • e k‖ := hlr J (fun k ↦ ee k (T (z n)))
        _ = C_r * ‖∑ k ∈ J, ((1 : 𝕜) * ee k (T (z n))) • e k‖ := by simp_rw [one_mul]
        _ ≤ C_r * (Ke * ‖T (z n)‖) :=
              mul_le_mul_of_nonneg_left (hKe _ J (fun _ ↦ 1) (fun _ _ ↦ by simp)) hCr_pos.le
        _ ≤ C_r * (Ke * (CT * ‖z n‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCT _) hKe_pos.le) hCr_pos.le
        _ = L_X := by rw [hz_norm n, mul_one]; dsimp only [L_X]; ring
    have hsum_nn : 0 ≤ ∑ k ∈ J, ‖ee k (T (z n))‖ ^ r :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r
    calc
      ∑ k ∈ J, ‖ee k (T (z n))‖ ^ r
          = ((∑ k ∈ J, ‖ee k (T (z n))‖ ^ r) ^ (1 / r)) ^ r := by
            rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hr0.ne', Real.rpow_one]
      _ ≤ L_X ^ r := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) h1 hr0.le
  have hTzn_l1 : ∀ (n : ℕ) (J : Finset ℕ), ∑ k ∈ J, ‖ee k (T (z n))‖ ≤ L_X := fun n J ↦ by
    calc
      ∑ k ∈ J, ‖ee k (T (z n))‖ ≤ (∑ k ∈ J, ‖ee k (T (z n))‖ ^ r) ^ (1 / r) :=
        sum_norm_le_sum_rpow_inv J _ hr0 hr1
      _ ≤ (L_X ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r)
          (hTzn_lr n J) (by positivity)
      _ = L_X := by rw [← Real.rpow_mul hLX_pos.le, mul_one_div_cancel hr0.ne', Real.rpow_one]
  set B_ez : ℝ := Kz * CS
  have hBez_pos : 0 < B_ez := mul_pos hKz_pos hCS_pos
  have hezS_bd : ∀ n k : ℕ, ‖ez n (S (e k))‖ ≤ B_ez := fun n k ↦ by
    calc
      ‖ez n (S (e k))‖ ≤ Kz * ‖S (e k)‖ := hez_bd n _
      _ ≤ Kz * (CS * ‖e k‖) := mul_le_mul_of_nonneg_left (hCS _) hKz_pos.le
      _ = B_ez := by rw [he_norm k, mul_one]
  set L_Z : ℝ := C_env * Kz * CS
  have hLZ_pos : 0 < L_Z := mul_pos (mul_pos hCenv_pos hKz_pos) hCS_pos
  have hSek_l1 : ∀ (k : ℕ) (F : Finset ℕ), (F : Set ℕ) ⊆ A →
      ∑ n ∈ F, ‖ez n (S (e k))‖ ≤ L_Z := fun k F hFA ↦ by
    calc
      ∑ n ∈ F, ‖ez n (S (e k))‖ ≤ C_env * ‖∑ n ∈ F, ez n (S (e k)) • z n‖ :=
        hCenv F (fun n ↦ ez n (S (e k))) hFA
      _ = C_env * ‖∑ n ∈ F, ((1 : 𝕜) * ez n (S (e k))) • z n‖ := by simp_rw [one_mul]
      _ ≤ C_env * (Kz * ‖S (e k)‖) :=
            mul_le_mul_of_nonneg_left (hKz _ F (fun _ ↦ 1) (fun _ _ ↦ by simp)) hCenv_pos.le
      _ ≤ C_env * (Kz * (CS * ‖e k‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCS _) hKz_pos.le) hCenv_pos.le
      _ = L_Z := by rw [he_norm k, mul_one]; dsimp only [L_Z]; ring
  -- Choose threshold δ > 0 controlling both small-entry tails by c₀ / 4
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  set δ₁ : ℝ := (c₀ / (4 * B_ez * L_X ^ r)) ^ (1 / (1 - r))
  set δ₂ : ℝ := c₀ / (4 * L_X)
  set δ : ℝ := min δ₁ δ₂
  have hδ₁_pos : 0 < δ₁ := Real.rpow_pos_of_pos
    (div_pos hc₀ (mul_pos (mul_pos (by norm_num) hBez_pos) (Real.rpow_pos_of_pos hLX_pos r))) _
  have hδ₂_pos : 0 < δ₂ := div_pos hc₀ (mul_pos (by norm_num) hLX_pos)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hδ_tail1 : δ ^ (1 - r) * (B_ez * L_X ^ r) ≤ c₀ / 4 := by
    have hle : δ ^ (1 - r) ≤ δ₁ ^ (1 - r) :=
      Real.rpow_le_rpow hδ_pos.le (min_le_left _ _) h1mr.le
    have hδ₁_pow : δ₁ ^ (1 - r) = c₀ / (4 * B_ez * L_X ^ r) := by
      dsimp only [δ₁]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1mr.ne', Real.rpow_one]
    calc
      δ ^ (1 - r) * (B_ez * L_X ^ r) ≤ δ₁ ^ (1 - r) * (B_ez * L_X ^ r) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      _ = c₀ / 4 := by
        rw [hδ₁_pow]; field_simp [hBez_pos.ne', (Real.rpow_pos_of_pos hLX_pos r).ne']
  have hδ_tail2 : δ * L_X ≤ c₀ / 4 := by
    calc
      δ * L_X ≤ δ₂ * L_X := mul_le_mul_of_nonneg_right (min_le_right _ _) hLX_pos.le
      _ = c₀ / 4 := by dsimp only [δ₂]; field_simp [hLX_pos.ne']
  -- Build finite bipartite neighborhood G(n) = {k | δ ≤ ‖ee k (T (z n))‖ ∧ δ ≤ ‖ez n (S (e k))‖}
  have hfin_G : ∀ n : ℕ, {k : ℕ | δ ≤ ‖ee k (T (z n))‖ ∧ δ ≤ ‖ez n (S (e k))‖}.Finite := by
    intro n
    refine set_finite_of_finset_card_le (N := Nat.ceil (L_X / δ)) fun J hJ ↦ ?_
    have h1 : (J.card : ℝ) * δ ≤ L_X := by
      calc
        (J.card : ℝ) * δ = ∑ _k ∈ J, δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ J, ‖ee k (T (z n))‖ := Finset.sum_le_sum fun k hk ↦ (hJ hk).1
        _ ≤ L_X := hTzn_l1 n J
    have h2 : (J.card : ℝ) ≤ L_X / δ := (le_div_iff₀ hδ_pos).mpr h1
    have h3 : (J.card : ℝ) ≤ (Nat.ceil (L_X / δ) : ℝ) := h2.trans (Nat.le_ceil _)
    exact_mod_cast h3
  let G : ℕ → Finset ℕ := fun n ↦ (hfin_G n).toFinset
  have hmem_G : ∀ n k : ℕ, k ∈ G n ↔ δ ≤ ‖ee k (T (z n))‖ ∧ δ ≤ ‖ez n (S (e k))‖ := fun n k ↦ by
    dsimp only [G]; rw [Set.Finite.mem_toFinset]; rfl
  -- Lower bound ∑_{k ∈ G n} ‖ee k (T (z n))‖ * ‖ez n (S (e k))‖ ≥ c₀ / 4 for n ∈ A
  have hG_mass : ∀ n ∈ A, c₀ / 4 ≤ ∑ k ∈ G n, ‖ee k (T (z n))‖ * ‖ez n (S (e k))‖ := fun n hnA ↦ by
    have hsum_ez : HasSum (fun k ↦ ee k (T (z n)) * ez n (S (e k))) (ez n (S (T (z n)))) := by
      have h1 := (he_hasSum (T (z n))).map ((ez n).comp S).toLinearMap ((ez n).comp S).continuous
      exact h1.congr_fun fun k ↦ by
        change ee k (T (z n)) * ez n (S (e k)) = ez n (S (ee k (T (z n)) • e k))
        rw [map_smul, map_smul, smul_eq_mul]
    have htend := Metric.tendsto_atTop.mp hsum_ez (c₀ / 4) (by linarith)
    obtain ⟨J₀, hJ₀⟩ := htend
    let J : Finset ℕ := J₀ ∪ G n
    have hdist := hJ₀ J Finset.subset_union_left
    rw [dist_eq_norm] at hdist
    have hJ_ge : 3 * c₀ / 4 ≤ ∑ k ∈ J, ‖ee k (T (z n))‖ * ‖ez n (S (e k))‖ := by
      have htri : ‖ez n (S (T (z n)))‖ ≤
          ‖∑ k ∈ J, ee k (T (z n)) * ez n (S (e k))‖ +
            ‖(∑ k ∈ J, ee k (T (z n)) * ez n (S (e k))) - ez n (S (T (z n)))‖ := by
        calc
          ‖ez n (S (T (z n)))‖
              = ‖(∑ k ∈ J, ee k (T (z n)) * ez n (S (e k))) -
                  ((∑ k ∈ J, ee k (T (z n)) * ez n (S (e k))) - ez n (S (T (z n))))‖ := by
                abel_nf
          _ ≤ _ := norm_sub_le _ _
      have hnorm_sum : ‖∑ k ∈ J, ee k (T (z n)) * ez n (S (e k))‖ ≤
          ∑ k ∈ J, ‖ee k (T (z n))‖ * ‖ez n (S (e k))‖ := by
        calc
          ‖∑ k ∈ J, ee k (T (z n)) * ez n (S (e k))‖
              ≤ ∑ k ∈ J, ‖ee k (T (z n)) * ez n (S (e k))‖ := norm_sum_le _ _
          _ = ∑ k ∈ J, ‖ee k (T (z n))‖ * ‖ez n (S (e k))‖ := by simp_rw [norm_mul]
      linarith [hdiag n hnA]
    have hsplit : ∑ k ∈ J, ‖ee k (T (z n))‖ * ‖ez n (S (e k))‖ =
        (∑ k ∈ G n, ‖ee k (T (z n))‖ * ‖ez n (S (e k))‖) +
          ∑ k ∈ J \ G n, ‖ee k (T (z n))‖ * ‖ez n (S (e k))‖ :=
      (Finset.sum_sdiff Finset.subset_union_right).symm.trans (add_comm _ _)
    have htail_le : ∑ k ∈ J \ G n, ‖ee k (T (z n))‖ * ‖ez n (S (e k))‖ ≤ c₀ / 2 := by
      have hterm : ∀ k ∈ J \ G n,
          ‖ee k (T (z n))‖ * ‖ez n (S (e k))‖ ≤
            (δ ^ (1 - r) * B_ez) * ‖ee k (T (z n))‖ ^ r + δ * ‖ee k (T (z n))‖ := fun k hk ↦ by
        have hnot : ¬ (δ ≤ ‖ee k (T (z n))‖ ∧ δ ≤ ‖ez n (S (e k))‖) := by
          rw [← hmem_G]; exact (Finset.mem_sdiff.mp hk).2
        by_cases h1 : ‖ee k (T (z n))‖ < δ
        · have ha : ‖ee k (T (z n))‖ ≤ δ ^ (1 - r) * ‖ee k (T (z n))‖ ^ r := by
            rcases (norm_nonneg (ee k (T (z n)))).eq_or_lt with h0 | hpos
            · rw [← h0, Real.zero_rpow hr0.ne', mul_zero]
            · calc
                ‖ee k (T (z n))‖ = ‖ee k (T (z n))‖ ^ (1 - r) * ‖ee k (T (z n))‖ ^ r := by
                  rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
                _ ≤ δ ^ (1 - r) * ‖ee k (T (z n))‖ ^ r :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow hpos.le h1.le h1mr.le) (by positivity)
          have hprod : ‖ee k (T (z n))‖ * ‖ez n (S (e k))‖ ≤
              (δ ^ (1 - r) * B_ez) * ‖ee k (T (z n))‖ ^ r := by
            calc
              ‖ee k (T (z n))‖ * ‖ez n (S (e k))‖
                  ≤ (δ ^ (1 - r) * ‖ee k (T (z n))‖ ^ r) * B_ez :=
                    mul_le_mul ha (hezS_bd n k) (norm_nonneg _) (by positivity)
              _ = (δ ^ (1 - r) * B_ez) * ‖ee k (T (z n))‖ ^ r := by ring
          linarith [mul_nonneg hδ_pos.le (norm_nonneg (ee k (T (z n))))]
        · have h2 : ‖ez n (S (e k))‖ < δ := by
            by_contra hge; exact hnot ⟨not_lt.mp h1, not_lt.mp hge⟩
          have hprod : ‖ee k (T (z n))‖ * ‖ez n (S (e k))‖ ≤ δ * ‖ee k (T (z n))‖ := by
            calc
              ‖ee k (T (z n))‖ * ‖ez n (S (e k))‖ ≤ ‖ee k (T (z n))‖ * δ :=
                mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
              _ = δ * ‖ee k (T (z n))‖ := mul_comm _ _
          have hnn : 0 ≤ (δ ^ (1 - r) * B_ez) * ‖ee k (T (z n))‖ ^ r := by positivity
          linarith
      calc
        ∑ k ∈ J \ G n, ‖ee k (T (z n))‖ * ‖ez n (S (e k))‖
            ≤ ∑ k ∈ J \ G n, ((δ ^ (1 - r) * B_ez) * ‖ee k (T (z n))‖ ^ r +
                δ * ‖ee k (T (z n))‖) := Finset.sum_le_sum hterm
        _ = (δ ^ (1 - r) * B_ez) * (∑ k ∈ J \ G n, ‖ee k (T (z n))‖ ^ r) +
              δ * (∑ k ∈ J \ G n, ‖ee k (T (z n))‖) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (δ ^ (1 - r) * B_ez) * L_X ^ r + δ * L_X :=
              add_le_add (mul_le_mul_of_nonneg_left (hTzn_lr n (J \ G n)) (by positivity))
                (mul_le_mul_of_nonneg_left (hTzn_l1 n (J \ G n)) hδ_pos.le)
        _ = δ ^ (1 - r) * (B_ez * L_X ^ r) + δ * L_X := by ring
        _ ≤ c₀ / 4 + c₀ / 4 := add_le_add hδ_tail1 hδ_tail2
        _ = c₀ / 2 := by ring
    linarith
  -- Apply Hall's marriage with multiplicity M to the subtype A
  set M : ℕ := max 1 (Nat.ceil (4 * Ke * CT * L_Z / c₀))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_ge : 4 * Ke * CT * L_Z / c₀ ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hHall : ∀ F : Finset A, F.card ≤ M * (F.biUnion (fun a : A ↦ G a.1)).card := fun F ↦ by
    let F_nat : Finset ℕ := F.image Subtype.val
    have hF_sub : (F_nat : Set ℕ) ⊆ A := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨a, _, rfl⟩
      exact a.2
    have hF_card : F_nat.card = F.card :=
      Finset.card_image_of_injective F Subtype.val_injective
    let U : Finset ℕ := F.biUnion fun a : A ↦ G a.1
    have hmass_lo : (F.card : ℝ) * (c₀ / 4) ≤
        ∑ a ∈ F, ∑ k ∈ G a.1, ‖ee k (T (z a.1))‖ * ‖ez a.1 (S (e k))‖ := by
      calc
        (F.card : ℝ) * (c₀ / 4) = ∑ _a ∈ F, (c₀ / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ F, ∑ k ∈ G a.1, ‖ee k (T (z a.1))‖ * ‖ez a.1 (S (e k))‖ :=
          Finset.sum_le_sum fun a _ ↦ hG_mass a.1 a.2
    have hmass_hi : ∑ a ∈ F, ∑ k ∈ G a.1, ‖ee k (T (z a.1))‖ * ‖ez a.1 (S (e k))‖ ≤
        (U.card : ℝ) * (Ke * CT * L_Z) := by
      calc
        ∑ a ∈ F, ∑ k ∈ G a.1, ‖ee k (T (z a.1))‖ * ‖ez a.1 (S (e k))‖
            ≤ ∑ a ∈ F, ∑ k ∈ U, ‖ee k (T (z a.1))‖ * ‖ez a.1 (S (e k))‖ :=
              Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_biUnion_of_mem (fun a : A ↦ G a.1) ha) (fun _ _ _ ↦ by positivity)
        _ = ∑ k ∈ U, ∑ a ∈ F, ‖ee k (T (z a.1))‖ * ‖ez a.1 (S (e k))‖ := Finset.sum_comm
        _ ≤ ∑ k ∈ U, (Ke * CT) * ∑ a ∈ F, ‖ez a.1 (S (e k))‖ := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              calc
                ‖ee k (T (z a.1))‖ ≤ Ke * ‖T (z a.1)‖ := hee_bd k _
                _ ≤ Ke * (CT * ‖z a.1‖) := mul_le_mul_of_nonneg_left (hCT _) hKe_pos.le
                _ = Ke * CT := by rw [hz_norm a.1, mul_one]
        _ ≤ ∑ _k ∈ U, (Ke * CT) * L_Z := by
              refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hrew : ∑ a ∈ F, ‖ez a.1 (S (e k))‖ = ∑ n ∈ F_nat, ‖ez n (S (e k))‖ := by
                dsimp only [F_nat]
                rw [Finset.sum_image fun x _ y _ h ↦ Subtype.ext h]
              rw [hrew]
              exact hSek_l1 k F_nat hF_sub
        _ = (U.card : ℝ) * (Ke * CT * L_Z) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hreal : (F.card : ℝ) ≤ (M : ℝ) * (U.card : ℝ) := by
      have h1 : (F.card : ℝ) * c₀ ≤ (U.card : ℝ) * (4 * Ke * CT * L_Z) := by linarith
      have h2 : (F.card : ℝ) ≤ (U.card : ℝ) * (4 * Ke * CT * L_Z / c₀) := by
        rw [← mul_div_assoc]; exact (le_div_iff₀ hc₀).mpr h1
      calc
        (F.card : ℝ) ≤ (U.card : ℝ) * (4 * Ke * CT * L_Z / c₀) := h2
        _ ≤ (U.card : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_left hM_ge (Nat.cast_nonneg _)
        _ = (M : ℝ) * (U.card : ℝ) := mul_comm _ _
    exact_mod_cast hreal
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    exists_injective_prod_of_card_le_mul_biUnion M (fun a : A ↦ G a.1) hHall
  let c_def : Fin M := ⟨0, hM1⟩
  let φ : ℕ → ℕ := fun n ↦ if h : n ∈ A then (f ⟨n, h⟩).1 else 0
  let χ : ℕ → Fin M := fun n ↦ if h : n ∈ A then (f ⟨n, h⟩).2 else c_def
  have hφχ_inj : Set.InjOn (fun n ↦ (φ n, χ n)) A := by
    intro n₁ hn₁ n₂ hn₂ heq
    dsimp only [φ, χ] at heq
    rw [dite_eq_left hn₁, dite_eq_left hn₁, dite_eq_left hn₂, dite_eq_left hn₂] at heq
    have hpair : f ⟨n₁, hn₁⟩ = f ⟨n₂, hn₂⟩ :=
      Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    exact congrArg Subtype.val (hf_inj hpair)
  have hdiag_e : ∀ n ∈ A, δ ≤ ‖ee (φ n) (T (z n))‖ := fun n hn ↦ by
    have h1 : (f ⟨n, hn⟩).1 ∈ G n := hf_mem ⟨n, hn⟩
    dsimp only [φ]; rw [dite_eq_left hn]
    exact ((hmem_G n _).mp h1).1
  have hdiag_z : ∀ n ∈ A, δ ≤ ‖ez n (S (e (φ n)))‖ := fun n hn ↦ by
    have h1 : (f ⟨n, hn⟩).1 ∈ G n := hf_mem ⟨n, hn⟩
    dsimp only [φ]; rw [dite_eq_left hn]
    exact ((hmem_G n _).mp h1).2
  -- Two-sided equivalence constants via degree-2 Kahane
  set C_kah : ℝ := (27 : ℝ) ^ ((2 - p) / (2 * p))
  have hCkah_ge1 : 1 ≤ C_kah :=
    Real.one_le_rpow (by norm_num) (div_nonneg (by linarith) (by positivity))
  set C₁ : ℝ := C_kah * (Kz * CS * Ke * δ⁻¹)
  set C₂ : ℝ := C_kah * (Ke * CT * Kz * δ⁻¹)
  have hC₁_pos : 0 < C₁ := by
    have : 0 < C_kah := zero_lt_one.trans_le hCkah_ge1; positivity
  have hC₂_pos : 0 < C₂ := by
    have : 0 < C_kah := zero_lt_one.trans_le hCkah_ge1; positivity
  refine ⟨M, φ, χ, C₁, C₂, hM1, hC₁_pos, hC₂_pos, hφχ_inj, fun col F a hF ↦ ?_⟩
  have hφ_injOn : Set.InjOn φ (F : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := hF n₁ hn₁
    have h2 := hF n₂ hn₂
    exact hφχ_inj h1.1 h2.1 (Prod.ext heq (h1.2.trans h2.2.symm))
  constructor
  · -- Upper bound on ‖∑ n ∈ F, a n • z n‖ via S ∘ e and Kahane on X + averaging on Y
    let d' : ℕ → 𝕜 := fun n ↦ ez n (S (e (φ n)))
    let b' : ℕ → 𝕜 := fun n ↦ (d' n)⁻¹ * a n
    let w₀ : PolydiscHardy p d × Y := ∑ n ∈ F, a n • z n
    let g : F → F → PolydiscHardy p d × Y :=
      fun i j ↦ (b' j.1 * ez i.1 (S (e (φ j.1)))) • z i.1
    let B_rhs : ℝ := Kz * CS * Ke * δ⁻¹ * ‖∑ n ∈ F, a n • e (φ n)‖
    have hBrhs_nn : 0 ≤ B_rhs := mul_nonneg (by positivity) (hX.norm_nonneg _)
    have hW_eq : ∀ ε : F → Bool,
        w₀ + (∑ i : F, ∑ j : F,
          if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0) =
        ∑ i : F, ((radSign (ε i) : 𝕜) *
          ez i.1 (S (∑ j : F, ((radSign (ε j) : 𝕜) * b' j.1) • e (φ j.1)))) • z i.1 := by
      intro ε
      have hdiag_id : ∀ i : F,
          ((radSign (ε i) : 𝕜) * ((radSign (ε i) : 𝕜) * b' i.1 * ez i.1 (S (e (φ i.1))))) •
            z i.1 = a i.1 • z i.1 := fun i ↦ by
        have hdnz : d' i.1 ≠ 0 := norm_pos_iff.mp (hδ_pos.trans_le (hdiag_z i.1 (hF i.1 i.2).1))
        have hsq : (radSign (ε i) : 𝕜) * (radSign (ε i) : 𝕜) = 1 := by
          rw [← RCLike.ofReal_mul, radSign_mul_self, RCLike.ofReal_one]
        congr 1
        dsimp only [b', d']
        calc
          (radSign (ε i) : 𝕜) * ((radSign (ε i) : 𝕜) * ((d' i.1)⁻¹ * a i.1) * d' i.1)
              = ((radSign (ε i) : 𝕜) * (radSign (ε i) : 𝕜)) * ((d' i.1)⁻¹ * d' i.1) * a i.1 := by
                ring
          _ = a i.1 := by rw [hsq, inv_mul_cancel₀ hdnz, one_mul, one_mul]
      have hsum_expand : ∀ i : F,
          ((radSign (ε i) : 𝕜) *
            ez i.1 (S (∑ j : F, ((radSign (ε j) : 𝕜) * b' j.1) • e (φ j.1)))) • z i.1 =
          a i.1 • z i.1 + ∑ j : F,
            if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0 := by
        intro i
        rw [map_sum, map_sum, Finset.mul_sum, Finset.sum_smul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · rw [map_smul, map_smul, smul_eq_mul]
          exact hdiag_id i
        · have hrew : (∑ j ∈ Finset.univ.erase i,
              ((radSign (ε i) : 𝕜) * ez i.1 (S (((radSign (ε j) : 𝕜) * b' j.1) • e (φ j.1)))) •
                z i.1) =
              ∑ j ∈ Finset.univ.erase i,
                if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            rw [ite_eq_left hij, map_smul, map_smul, smul_eq_mul, smul_smul, RCLike.ofReal_mul]
            congr 1; ring
          rw [hrew, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
          simp
      calc
        w₀ + (∑ i : F, ∑ j : F,
            if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0)
            = (∑ i : F, a i.1 • z i.1) + (∑ i : F, ∑ j : F,
                if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0) := by
              dsimp only [w₀]; rw [Finset.sum_coe_sort F (fun n ↦ a n • z n)]
        _ = ∑ i : F, (a i.1 • z i.1 + ∑ j : F,
              if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0) :=
            Finset.sum_add_distrib.symm
        _ = _ := Finset.sum_congr rfl fun i _ ↦ (hsum_expand i).symm
    have hW_bd : ∀ ε : F → Bool,
        ‖w₀ + (∑ i : F, ∑ j : F,
          if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0)‖ ≤ B_rhs := by
      intro ε
      rw [hW_eq ε]
      set xε : PolydiscHardy p d := ∑ j : F, ((radSign (ε j) : 𝕜) * b' j.1) • e (φ j.1)
      let β_z : ℕ → 𝕜 := fun n ↦ if h : n ∈ F then (radSign (ε ⟨n, h⟩) : 𝕜) else 0
      have hβz_bd : ∀ n ∈ F, ‖β_z n‖ ≤ 1 := fun n hn ↦ by
        dsimp only [β_z]; rw [dite_eq_left hn, norm_radSign]
      have hLHS_rew : (∑ i : F, ((radSign (ε i) : 𝕜) * ez i.1 (S xε)) • z i.1) =
          ∑ n ∈ F, (β_z n * ez n (S xε)) • z n := by
        rw [← Finset.sum_coe_sort F (fun n ↦ (β_z n * ez n (S xε)) • z n)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [β_z]; rw [dite_eq_left i.2]
      have h1 : ‖∑ i : F, ((radSign (ε i) : 𝕜) * ez i.1 (S xε)) • z i.1‖ ≤ Kz * CS * ‖xε‖ := by
        rw [hLHS_rew]
        calc
          ‖∑ n ∈ F, (β_z n * ez n (S xε)) • z n‖ ≤ Kz * ‖S xε‖ := hKz (S xε) F β_z hβz_bd
          _ ≤ Kz * (CS * ‖xε‖) := mul_le_mul_of_nonneg_left (hCS xε) hKz_pos.le
          _ = Kz * CS * ‖xε‖ := by ring
      let β_e : ℕ → 𝕜 := fun n ↦
        if h : n ∈ F then (δ : 𝕜) * (radSign (ε ⟨n, h⟩) : 𝕜) * (d' n)⁻¹ else 0
      have hβe_bd : ∀ n ∈ F, ‖β_e n‖ ≤ 1 := fun n hn ↦ by
        dsimp only [β_e]; rw [dite_eq_left hn, norm_mul, norm_mul, RCLike.norm_ofReal,
          abs_of_pos hδ_pos, norm_radSign, mul_one, norm_inv, ← div_eq_mul_inv]
        have hdn := hdiag_z n (hF n hn).1
        exact (div_le_one (hδ_pos.trans_le hdn)).mpr hdn
      have hxε_rew : (δ : 𝕜) • xε = ∑ n ∈ F, (β_e n * a n) • e (φ n) := by
        dsimp only [xε]
        rw [Finset.smul_sum, ← Finset.sum_coe_sort F (fun n ↦ (β_e n * a n) • e (φ n))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]; dsimp only [β_e, b']; rw [dite_eq_left i.2]; congr 1; ring
      have h2 : ‖xε‖ ≤ Ke * δ⁻¹ * ‖∑ n ∈ F, a n • e (φ n)‖ := by
        have hmul : δ * ‖xε‖ ≤ Ke * ‖∑ n ∈ F, a n • e (φ n)‖ := by
          calc
            δ * ‖xε‖ = ‖(δ : 𝕜) • xε‖ := by
              rw [hX.norm_smul, RCLike.norm_ofReal, abs_of_pos hδ_pos]
            _ = ‖∑ n ∈ F, (β_e n * a n) • e (φ n)‖ := by rw [hxε_rew]
            _ ≤ Ke * ‖∑ n ∈ F, a n • e (φ n)‖ :=
              norm_sum_mul_comp_injOn_le he_ub hKe hφ_injOn a β_e hβe_bd
        calc
          ‖xε‖ = δ⁻¹ * (δ * ‖xε‖) := by rw [← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul]
          _ ≤ δ⁻¹ * (Ke * ‖∑ n ∈ F, a n • e (φ n)‖) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ_pos.le)
          _ = Ke * δ⁻¹ * ‖∑ n ∈ F, a n • e (φ n)‖ := by ring
      calc
        ‖∑ i : F, ((radSign (ε i) : 𝕜) * ez i.1 (S xε)) • z i.1‖ ≤ Kz * CS * ‖xε‖ := h1
        _ ≤ Kz * CS * (Ke * δ⁻¹ * ‖∑ n ∈ F, a n • e (φ n)‖) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = B_rhs := by dsimp only [B_rhs]; ring
    have hfst : ‖w₀.1‖ ≤ C_kah * B_rhs := by
      refine norm_le_of_deg2_rademacher_polydiscHardy (𝕜 := 𝕜) hp2 w₀.1
        (fun i j ↦ (g i j).1) hBrhs_nn ?_
      intro ε
      have hproj : w₀.1 + (∑ i : F, ∑ j : F,
          if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • (g i j).1 else 0) =
          (w₀ + ∑ i : F, ∑ j : F,
            if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0).1 := by
        simp only [Prod.fst_add, Prod.fst_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [hproj]
      exact (le_max_left _ _).trans (hW_bd ε)
    have hsnd : ‖w₀.2‖ ≤ C_kah * B_rhs := by
      have h2 : ‖w₀.2‖ ≤ B_rhs := by
        refine norm_le_of_deg2_rademacher_normed (𝕜 := 𝕜) w₀.2 (fun i j ↦ (g i j).2) ?_
        intro ε
        have hproj : w₀.2 + (∑ i : F, ∑ j : F,
            if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • (g i j).2 else 0) =
            (w₀ + ∑ i : F, ∑ j : F,
              if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0).2 := by
          simp only [Prod.snd_add, Prod.snd_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
        rw [hproj]
        exact (le_max_right _ _).trans (hW_bd ε)
      exact h2.trans ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hCkah_ge1 hBrhs_nn))
    calc
      ‖w₀‖ = max ‖w₀.1‖ ‖w₀.2‖ := Prod.norm_def w₀
      _ ≤ C_kah * B_rhs := max_le hfst hsnd
      _ = C₁ * ‖∑ n ∈ F, a n • e (φ n)‖ := by dsimp only [C₁, B_rhs]; ring
  · -- Upper bound on ‖∑ n ∈ F, a n • e (φ n)‖ via T ∘ z and Kahane on X
    let d_e : ℕ → 𝕜 := fun n ↦ ee (φ n) (T (z n))
    let b_e : ℕ → 𝕜 := fun n ↦ (d_e n)⁻¹ * a n
    let g₀ : PolydiscHardy p d := ∑ n ∈ F, a n • e (φ n)
    let g : F → F → PolydiscHardy p d :=
      fun i j ↦ (b_e j.1 * ee (φ i.1) (T (z j.1))) • e (φ i.1)
    let B_rhs : ℝ := Ke * CT * Kz * δ⁻¹ * ‖∑ n ∈ F, a n • z n‖
    have hBrhs_nn : 0 ≤ B_rhs := mul_nonneg (by positivity) (hZ.norm_nonneg _)
    have hw_eq : ∀ ε : F → Bool,
        g₀ + (∑ i : F, ∑ j : F,
          if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0) =
        ∑ i : F, ((radSign (ε i) : 𝕜) *
          ee (φ i.1) (T (∑ j : F, ((radSign (ε j) : 𝕜) * b_e j.1) • z j.1))) • e (φ i.1) := by
      intro ε
      have hdiag_id : ∀ i : F,
          ((radSign (ε i) : 𝕜) * ((radSign (ε i) : 𝕜) * b_e i.1 * ee (φ i.1) (T (z i.1)))) •
            e (φ i.1) = a i.1 • e (φ i.1) := fun i ↦ by
        have hdnz : d_e i.1 ≠ 0 := norm_pos_iff.mp (hδ_pos.trans_le (hdiag_e i.1 (hF i.1 i.2).1))
        have hsq : (radSign (ε i) : 𝕜) * (radSign (ε i) : 𝕜) = 1 := by
          rw [← RCLike.ofReal_mul, radSign_mul_self, RCLike.ofReal_one]
        congr 1
        dsimp only [b_e, d_e]
        calc
          (radSign (ε i) : 𝕜) * ((radSign (ε i) : 𝕜) * ((d_e i.1)⁻¹ * a i.1) * d_e i.1)
              = ((radSign (ε i) : 𝕜) * (radSign (ε i) : 𝕜)) *
                  ((d_e i.1)⁻¹ * d_e i.1) * a i.1 := by ring
          _ = a i.1 := by rw [hsq, inv_mul_cancel₀ hdnz, one_mul, one_mul]
      have hsum_expand : ∀ i : F,
          ((radSign (ε i) : 𝕜) *
            ee (φ i.1) (T (∑ j : F, ((radSign (ε j) : 𝕜) * b_e j.1) • z j.1))) • e (φ i.1) =
          a i.1 • e (φ i.1) + ∑ j : F,
            if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0 := by
        intro i
        rw [map_sum, map_sum, Finset.mul_sum, Finset.sum_smul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · rw [map_smul, map_smul, smul_eq_mul]
          exact hdiag_id i
        · have hrew : (∑ j ∈ Finset.univ.erase i,
              ((radSign (ε i) : 𝕜) * ee (φ i.1) (T (((radSign (ε j) : 𝕜) * b_e j.1) • z j.1))) •
                e (φ i.1)) =
              ∑ j ∈ Finset.univ.erase i,
                if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            rw [ite_eq_left hij, map_smul, map_smul, smul_eq_mul, smul_smul, RCLike.ofReal_mul]
            congr 1; ring
          rw [hrew, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
          simp
      calc
        g₀ + (∑ i : F, ∑ j : F,
            if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0)
            = (∑ i : F, a i.1 • e (φ i.1)) + (∑ i : F, ∑ j : F,
                if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0) := by
              dsimp only [g₀]; rw [Finset.sum_coe_sort F (fun n ↦ a n • e (φ n))]
        _ = ∑ i : F, (a i.1 • e (φ i.1) + ∑ j : F,
              if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0) :=
            Finset.sum_add_distrib.symm
        _ = _ := Finset.sum_congr rfl fun i _ ↦ (hsum_expand i).symm
    have hw_bd : ∀ ε : F → Bool,
        ‖g₀ + (∑ i : F, ∑ j : F,
          if i ≠ j then ((radSign (ε i) * radSign (ε j) : ℝ) : 𝕜) • g i j else 0)‖ ≤ B_rhs := by
      intro ε
      rw [hw_eq ε]
      set vε : PolydiscHardy p d × Y := ∑ j : F, ((radSign (ε j) : 𝕜) * b_e j.1) • z j.1
      let σ : Finset ℕ := F.image φ
      let β_e : ℕ → 𝕜 := fun k ↦
        if h : ∃ i ∈ F, φ i = k then
          (radSign (ε ⟨Classical.choose h, (Classical.choose_spec h).1⟩) : 𝕜)
        else 0
      have hβe_app : ∀ i : F, β_e (φ i.1) = (radSign (ε i) : 𝕜) := fun i ↦ by
        have hex : ∃ j ∈ F, φ j = φ i.1 := ⟨i.1, i.2, rfl⟩
        dsimp only [β_e]; rw [dite_eq_left hex]
        have hspec := Classical.choose_spec hex
        have heq : Classical.choose hex = i.1 := hφ_injOn hspec.1 i.2 hspec.2
        have hsub : (⟨Classical.choose hex, hspec.1⟩ : F) = i := Subtype.ext heq
        rw [hsub]
      have hβe_bd : ∀ k ∈ σ, ‖β_e k‖ ≤ 1 := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        rw [hβe_app ⟨n, hn⟩, norm_radSign]
      have hLHS_rew : (∑ i : F, ((radSign (ε i) : 𝕜) * ee (φ i.1) (T vε)) • e (φ i.1)) =
          ∑ k ∈ σ, (β_e k * ee k (T vε)) • e k := by
        dsimp only [σ]
        rw [Finset.sum_image hφ_injOn, ← Finset.sum_coe_sort F]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [hβe_app i]
      have h1 : ‖∑ i : F, ((radSign (ε i) : 𝕜) * ee (φ i.1) (T vε)) • e (φ i.1)‖ ≤
          Ke * CT * ‖vε‖ := by
        rw [hLHS_rew]
        calc
          ‖∑ k ∈ σ, (β_e k * ee k (T vε)) • e k‖ ≤ Ke * ‖T vε‖ := hKe (T vε) σ β_e hβe_bd
          _ ≤ Ke * (CT * ‖vε‖) := mul_le_mul_of_nonneg_left (hCT vε) hKe_pos.le
          _ = Ke * CT * ‖vε‖ := by ring
      let β_z : ℕ → 𝕜 := fun n ↦
        if h : n ∈ F then (δ : 𝕜) * (radSign (ε ⟨n, h⟩) : 𝕜) * (d_e n)⁻¹ else 0
      have hβz_bd : ∀ n ∈ F, ‖β_z n‖ ≤ 1 := fun n hn ↦ by
        dsimp only [β_z]; rw [dite_eq_left hn, norm_mul, norm_mul, RCLike.norm_ofReal,
          abs_of_pos hδ_pos, norm_radSign, mul_one, norm_inv, ← div_eq_mul_inv]
        have hdn := hdiag_e n (hF n hn).1
        exact (div_le_one (hδ_pos.trans_le hdn)).mpr hdn
      have hvε_rew : (δ : 𝕜) • vε = ∑ n ∈ F, (β_z n * a n) • z n := by
        dsimp only [vε]
        rw [Finset.smul_sum, ← Finset.sum_coe_sort F (fun n ↦ (β_z n * a n) • z n)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]; dsimp only [β_z, b_e]; rw [dite_eq_left i.2]; congr 1; ring
      have h2 : ‖vε‖ ≤ Kz * δ⁻¹ * ‖∑ n ∈ F, a n • z n‖ := by
        have hmul : δ * ‖vε‖ ≤ Kz * ‖∑ n ∈ F, a n • z n‖ := by
          calc
            δ * ‖vε‖ = ‖(δ : 𝕜) • vε‖ := by
              rw [hZ.norm_smul, RCLike.norm_ofReal, abs_of_pos hδ_pos]
            _ = ‖∑ n ∈ F, (β_z n * a n) • z n‖ := by rw [hvε_rew]
            _ ≤ Kz * ‖∑ n ∈ F, a n • z n‖ :=
              norm_sum_mul_le_of_uncond hz_ub hKz Finset.Subset.rfl a β_z hβz_bd
        calc
          ‖vε‖ = δ⁻¹ * (δ * ‖vε‖) := by rw [← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul]
          _ ≤ δ⁻¹ * (Kz * ‖∑ n ∈ F, a n • z n‖) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ_pos.le)
          _ = Kz * δ⁻¹ * ‖∑ n ∈ F, a n • z n‖ := by ring
      calc
        ‖∑ i : F, ((radSign (ε i) : 𝕜) * ee (φ i.1) (T vε)) • e (φ i.1)‖ ≤ Ke * CT * ‖vε‖ := h1
        _ ≤ Ke * CT * (Kz * δ⁻¹ * ‖∑ n ∈ F, a n • z n‖) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = B_rhs := by dsimp only [B_rhs]; ring
    calc
      ‖g₀‖ ≤ C_kah * B_rhs :=
        norm_le_of_deg2_rademacher_polydiscHardy hp2 g₀ g hBrhs_nn hw_bd
      _ = C₂ * ‖∑ n ∈ F, a n • z n‖ := by dsimp only [C₂, B_rhs]; ring

/-- **Diagonal `ℓ^r`-domination corollary**: under the diagonal factorization hypothesis into
`PolydiscHardy p d`, the subsequence `(z_n)_{n ∈ A}` is `ℓ^r`-dominated for every `r > p`. -/
theorem exists_sum_norm_rpow_le_of_diagonal_factor.{u}
    (𝕜 : Type) [RCLike 𝕜] {p r : ℝ} (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d)
    (hr : p < r)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)]
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {z : ℕ → PolydiscHardy p d × Y} {ez : ℕ → (PolydiscHardy p d × Y →L[𝕜] 𝕜)}
    (hz : NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez)
    (T : PolydiscHardy p d × Y →L[𝕜] PolydiscHardy p d)
    (S : PolydiscHardy p d →L[𝕜] PolydiscHardy p d × Y)
    (A : Set ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hdiag : ∀ n ∈ A, c₀ ≤ ‖ez n (S (T (z n)))‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Finset ℕ) (a : ℕ → 𝕜), (F : Set ℕ) ⊆ A →
      (∑ n ∈ F, ‖a n‖ ^ r) ^ (1 / r) ≤ C * ‖∑ n ∈ F, a n • z n‖ := by
  classical
  have hp0 : 0 < p := Fact.out
  have hr0 : 0 < r := hp0.trans hr
  set r₀ : ℝ := (p + 1) / 2
  have hr₀_gt : p < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := hp0.trans hr₀_gt
  obtain ⟨C_r₀, hCr₀_pos, hlr₀⟩ :=
    exists_sum_norm_rpow_le_polyWavBasisK 𝕜 (p := p) (r := r₀) d hp1.le hd hr₀_gt
  obtain ⟨C_r, hCr_pos, hlr⟩ :=
    exists_sum_norm_rpow_le_polyWavBasisK 𝕜 (p := p) (r := r) d hp1.le hd hr
  have he := isNormalizedQuasiUnconditionalBasis_polyWavBasisK 𝕜 (p := p) hp1.le hd
  obtain ⟨M, φ, χ, _, C₂, hM1, _, hC₂_pos, hφχ_inj, hcol⟩ :=
    exists_multivalued_equiv_of_diagonal_factor 𝕜 d hp1 hr₀_pos hr₀_lt he hCr₀_pos hlr₀
      hz T S A hc₀ hdiag
  obtain ⟨hz_ub, _⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff z ez).mp hz
  obtain ⟨_, _, Kz, hKz1, hKz⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff z ez).mp hz_ub
  have hKz_pos : 0 < Kz := zero_lt_one.trans_le hKz1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨(M : ℝ) ^ (1 / r) * C_r * C₂ * Kz, by positivity, fun F a hFA ↦ ?_⟩
  have hsum_rpow : ∑ n ∈ F, ‖a n‖ ^ r ≤
      (M : ℝ) * (C_r * C₂ * Kz * ‖∑ n ∈ F, a n • z n‖) ^ r := by
    have hfib : ∑ n ∈ F, ‖a n‖ ^ r =
        ∑ c : Fin M, ∑ n ∈ F.filter (fun n ↦ χ n = c), ‖a n‖ ^ r :=
      (Finset.sum_fiberwise_of_maps_to (g := χ) (fun _ _ ↦ Finset.mem_univ _) _).symm
    rw [hfib]
    calc
      ∑ c : Fin M, ∑ n ∈ F.filter (fun n ↦ χ n = c), ‖a n‖ ^ r
          ≤ ∑ _c : Fin M, (C_r * C₂ * Kz * ‖∑ n ∈ F, a n • z n‖) ^ r := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            let Fc : Finset ℕ := F.filter fun n ↦ χ n = c
            have hFc_spec : ∀ n ∈ Fc, n ∈ A ∧ χ n = c := fun n hn ↦
              ⟨hFA (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩
            have hφ_inj : Set.InjOn φ (Fc : Set ℕ) := fun n₁ hn₁ n₂ hn₂ heq ↦
              hφχ_inj (hFc_spec n₁ hn₁).1 (hFc_spec n₂ hn₂).1
                (Prod.ext heq ((hFc_spec n₁ hn₁).2.trans (hFc_spec n₂ hn₂).2.symm))
            let a' : ℕ → 𝕜 := fun k ↦ if h : ∃ n ∈ Fc, φ n = k then a (Classical.choose h) else 0
            have ha' : ∀ n ∈ Fc, a' (φ n) = a n := fun n hn ↦ by
              have hex : ∃ m ∈ Fc, φ m = φ n := ⟨n, hn, rfl⟩
              dsimp only [a']; rw [dite_eq_left hex]
              exact congrArg a
                (hφ_inj (Classical.choose_spec hex).1 hn (Classical.choose_spec hex).2)
            have h1 : (∑ n ∈ Fc, ‖a n‖ ^ r) ^ (1 / r) ≤
                C_r * ‖∑ n ∈ Fc, a n • polyWavBasisK 𝕜 p d hd (φ n)‖ := by
              have hL : ∑ n ∈ Fc, ‖a n‖ ^ r = ∑ k ∈ Fc.image φ, ‖a' k‖ ^ r := by
                rw [Finset.sum_image hφ_inj]
                exact Finset.sum_congr rfl fun n hn ↦ by rw [ha' n hn]
              have hR : (∑ n ∈ Fc, a n • polyWavBasisK 𝕜 p d hd (φ n)) =
                  ∑ k ∈ Fc.image φ, a' k • polyWavBasisK 𝕜 p d hd k := by
                rw [Finset.sum_image hφ_inj]
                exact Finset.sum_congr rfl fun n hn ↦ by rw [ha' n hn]
              rw [hL, hR]
              exact hlr (Fc.image φ) a'
            have h2 : ‖∑ n ∈ Fc, a n • polyWavBasisK 𝕜 p d hd (φ n)‖ ≤
                C₂ * ‖∑ n ∈ Fc, a n • z n‖ := (hcol c Fc a hFc_spec).2
            have h3 : ‖∑ n ∈ Fc, a n • z n‖ ≤ Kz * ‖∑ n ∈ F, a n • z n‖ := by
              have hrew : (∑ n ∈ Fc, a n • z n) = ∑ n ∈ Fc, ((1 : 𝕜) * a n) • z n := by
                simp_rw [one_mul]
              rw [hrew]
              exact norm_sum_mul_le_of_uncond hz_ub hKz (Finset.filter_subset _ F) a
                (fun _ ↦ 1) (fun _ _ ↦ by simp)
            have htot : (∑ n ∈ Fc, ‖a n‖ ^ r) ^ (1 / r) ≤
                C_r * C₂ * Kz * ‖∑ n ∈ F, a n • z n‖ := by
              calc
                (∑ n ∈ Fc, ‖a n‖ ^ r) ^ (1 / r)
                    ≤ C_r * (C₂ * (Kz * ‖∑ n ∈ F, a n • z n‖)) :=
                      h1.trans (mul_le_mul_of_nonneg_left
                        (h2.trans (mul_le_mul_of_nonneg_left h3 hC₂_pos.le)) hCr_pos.le)
                _ = C_r * C₂ * Kz * ‖∑ n ∈ F, a n • z n‖ := by ring
            have hnn : 0 ≤ ∑ n ∈ Fc, ‖a n‖ ^ r :=
              Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r
            calc
              ∑ n ∈ Fc, ‖a n‖ ^ r = ((∑ n ∈ Fc, ‖a n‖ ^ r) ^ (1 / r)) ^ r := by
                rw [← Real.rpow_mul hnn, one_div_mul_cancel hr0.ne', Real.rpow_one]
              _ ≤ (C_r * C₂ * Kz * ‖∑ n ∈ F, a n • z n‖) ^ r :=
                Real.rpow_le_rpow (Real.rpow_nonneg hnn _) htot hr0.le
      _ = (M : ℝ) * (C_r * C₂ * Kz * ‖∑ n ∈ F, a n • z n‖) ^ r := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnorm_nn : 0 ≤ ‖∑ n ∈ F, a n • z n‖ :=
    ((polydiscHardy_isQuasiNormedSpace 𝕜 d hp1.le).prod
      (NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 Y)).norm_nonneg _
  calc
    (∑ n ∈ F, ‖a n‖ ^ r) ^ (1 / r)
        ≤ ((M : ℝ) * (C_r * C₂ * Kz * ‖∑ n ∈ F, a n • z n‖) ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r)
            hsum_rpow (by positivity)
    _ = (M : ℝ) ^ (1 / r) * ((C_r * C₂ * Kz * ‖∑ n ∈ F, a n • z n‖) ^ r) ^ (1 / r) :=
          Real.mul_rpow hM_pos.le (by positivity)
    _ = (M : ℝ) ^ (1 / r) * C_r * C₂ * Kz * ‖∑ n ∈ F, a n • z n‖ := by
          rw [← Real.rpow_mul (mul_nonneg (by positivity) hnorm_nn), mul_one_div_cancel hr0.ne',
            Real.rpow_one]
          ring

end DiagonalHallKahane

/-! ### Section 3: standard Lean axioms Intrinsic UTAP for `PolydiscHardy p d` -/

section IntrinsicUTAP

/-- Combining `M` color-class embeddings into `R = M` disjoint copies of a basis produces a single
injective equivalent embedding. -/
private lemma exists_injective_embedding_of_colored_and_copies
    {𝕜 X Y : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
    [AddCommGroup Y] [Module 𝕜 Y] [Norm Y] [UniformSpace Y] [Bornology Y]
    {KX KY : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X KX)
    (hY : NormedSpace.IsQuasiNormedSpace 𝕜 Y KY)
    {z : ℕ → X} {ez : ℕ → (X →L[𝕜] 𝕜)} (hz : NormedSpace.IsQuasiUnconditionalBasis z ez)
    {e : ℕ → Y} {ee : ℕ → (Y →L[𝕜] 𝕜)} (he : NormedSpace.IsQuasiUnconditionalBasis e ee)
    {M : ℕ} {φ : ℕ → ℕ} {χ : ℕ → Fin M} (hφχ : Injective (fun n ↦ (φ n, χ n)))
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hcol : ∀ (c : Fin M) (F : Finset ℕ) (a : ℕ → 𝕜), (∀ n ∈ F, χ n = c) →
      ‖∑ n ∈ F, a n • z n‖ ≤ C₁ * ‖∑ n ∈ F, a n • e (φ n)‖ ∧
      ‖∑ n ∈ F, a n • e (φ n)‖ ≤ C₂ * ‖∑ n ∈ F, a n • z n‖)
    {σ : Fin M × ℕ → ℕ} (hσ_inj : Injective σ)
    {D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hσ : ∀ c : Fin M,
      (∀ (F : Finset ℕ) (a : ℕ → 𝕜),
        ‖∑ n ∈ F, a n • e (σ (c, n))‖ ≤ D₁ * ‖∑ n ∈ F, a n • e n‖) ∧
      (∀ (F : Finset ℕ) (a : ℕ → 𝕜),
        ‖∑ n ∈ F, a n • e n‖ ≤ D₂ * ‖∑ n ∈ F, a n • e (σ (c, n))‖)) :
    ∃ Ψ : ℕ → ℕ, Injective Ψ ∧ NormedSpace.IsQuasiEquivalentSeq 𝕜 z (e ∘ Ψ) := by
  classical
  obtain ⟨_, _, Kz, hKz1, hKz⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff z ez).mp hz
  obtain ⟨_, _, Ke, hKe1, hKe⟩ := (NormedSpace.isQuasiUnconditionalBasis_iff e ee).mp he
  have hKz_pos : 0 < Kz := zero_lt_one.trans_le hKz1
  have hKe_pos : 0 < Ke := zero_lt_one.trans_le hKe1
  let Ψ : ℕ → ℕ := fun n ↦ σ (χ n, φ n)
  have hΨ_inj : Injective Ψ := fun n₁ n₂ h ↦ by
    rcases Prod.mk.inj (hσ_inj h) with ⟨hc, hφ⟩
    exact hφχ (Prod.ext hφ hc)
  have hcol_copy : ∀ (c : Fin M) (F : Finset ℕ) (a : ℕ → 𝕜), (∀ n ∈ F, χ n = c) →
      ‖∑ n ∈ F, a n • z n‖ ≤ (C₁ * D₂) * ‖∑ n ∈ F, a n • e (Ψ n)‖ ∧
      ‖∑ n ∈ F, a n • e (Ψ n)‖ ≤ (D₁ * C₂) * ‖∑ n ∈ F, a n • z n‖ := by
    intro c F a hFc
    have hφ_inj : Set.InjOn φ (F : Set ℕ) := fun n₁ hn₁ n₂ hn₂ heq ↦
      hφχ (Prod.ext heq ((hFc n₁ hn₁).trans (hFc n₂ hn₂).symm))
    let a' : ℕ → 𝕜 := fun k ↦ if h : ∃ n ∈ F, φ n = k then a (Classical.choose h) else 0
    have ha' : ∀ n ∈ F, a' (φ n) = a n := fun n hn ↦ by
      have hex : ∃ m ∈ F, φ m = φ n := ⟨n, hn, rfl⟩
      dsimp only [a']; rw [dite_eq_left hex]
      exact congrArg a (hφ_inj (Classical.choose_spec hex).1 hn (Classical.choose_spec hex).2)
    have hrew_e : (∑ n ∈ F, a n • e (φ n)) = ∑ k ∈ F.image φ, a' k • e k := by
      rw [Finset.sum_image hφ_inj]
      exact Finset.sum_congr rfl fun n hn ↦ by rw [ha' n hn]
    have hrew_Ψ : (∑ n ∈ F, a n • e (Ψ n)) = ∑ k ∈ F.image φ, a' k • e (σ (c, k)) := by
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      dsimp only [Ψ]; rw [hFc n hn, ha' n hn]
    constructor
    · calc
        ‖∑ n ∈ F, a n • z n‖ ≤ C₁ * ‖∑ n ∈ F, a n • e (φ n)‖ := (hcol c F a hFc).1
        _ = C₁ * ‖∑ k ∈ F.image φ, a' k • e k‖ := by rw [hrew_e]
        _ ≤ C₁ * (D₂ * ‖∑ k ∈ F.image φ, a' k • e (σ (c, k))‖) :=
          mul_le_mul_of_nonneg_left ((hσ c).2 (F.image φ) a') hC₁.le
        _ = (C₁ * D₂) * ‖∑ n ∈ F, a n • e (Ψ n)‖ := by rw [← hrew_Ψ]; ring
    · calc
        ‖∑ n ∈ F, a n • e (Ψ n)‖ = ‖∑ k ∈ F.image φ, a' k • e (σ (c, k))‖ := by rw [hrew_Ψ]
        _ ≤ D₁ * ‖∑ k ∈ F.image φ, a' k • e k‖ := (hσ c).1 (F.image φ) a'
        _ = D₁ * ‖∑ n ∈ F, a n • e (φ n)‖ := by rw [← hrew_e]
        _ ≤ D₁ * (C₂ * ‖∑ n ∈ F, a n • z n‖) :=
          mul_le_mul_of_nonneg_left ((hcol c F a hFc).2) hD₁.le
        _ = (D₁ * C₂) * ‖∑ n ∈ F, a n • z n‖ := by ring
  refine ⟨Ψ, hΨ_inj, NormedSpace.isQuasiEquivalentSeq_iff.mpr ⟨?_, ?_⟩⟩
  · rw [NormedSpace.isQuasiDominatedBy_iff]
    have hKX_pos : 0 < KX := zero_lt_one.trans_le hX.one_le
    refine ⟨KX ^ M * (M * (C₁ * D₂ * Ke)) + 1, by positivity, fun F a ↦ ?_⟩
    have hfib : (∑ n ∈ F, a n • z n) =
        ∑ c : Fin M, ∑ n ∈ F.filter (fun n ↦ χ n = c), a n • z n :=
      (Finset.sum_fiberwise_of_maps_to (g := χ) (fun _ _ ↦ Finset.mem_univ _) _).symm
    rw [hfib]
    have htri := norm_sum_le_pow_mul_sum hX (Finset.univ : Finset (Fin M))
      (fun c ↦ ∑ n ∈ F.filter (fun n ↦ χ n = c), a n • z n)
    rw [Finset.card_univ, Fintype.card_fin] at htri
    have hsum_le : ∑ c : Fin M, ‖∑ n ∈ F.filter (fun n ↦ χ n = c), a n • z n‖ ≤
        (M : ℝ) * (C₁ * D₂ * Ke) * ‖∑ n ∈ F, a n • e (Ψ n)‖ := by
      calc
        ∑ c : Fin M, ‖∑ n ∈ F.filter (fun n ↦ χ n = c), a n • z n‖
            ≤ ∑ _c : Fin M, (C₁ * D₂ * Ke) * ‖∑ n ∈ F, a n • e (Ψ n)‖ := by
              refine Finset.sum_le_sum fun c _ ↦ ?_
              let Fc : Finset ℕ := F.filter fun n ↦ χ n = c
              have h1 := (hcol_copy c Fc a (fun n hn ↦ (Finset.mem_filter.mp hn).2)).1
              have h2 : ‖∑ n ∈ Fc, a n • e (Ψ n)‖ ≤ Ke * ‖∑ n ∈ F, a n • e (Ψ n)‖ := by
                let β : ℕ → 𝕜 := fun n ↦ if χ n = c then 1 else 0
                have hrew : (∑ n ∈ Fc, a n • e (Ψ n)) = ∑ n ∈ F, (β n * a n) • e (Ψ n) := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun n _ ↦ ?_
                  dsimp only [β]; split_ifs <;> simp
                rw [hrew]
                exact norm_sum_mul_comp_injOn_le he hKe (hΨ_inj.injOn) a β fun n _ ↦ by
                  dsimp only [β]; split_ifs <;> simp
              calc
                ‖∑ n ∈ Fc, a n • z n‖ ≤ (C₁ * D₂) * (Ke * ‖∑ n ∈ F, a n • e (Ψ n)‖) :=
                  h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
                _ = (C₁ * D₂ * Ke) * ‖∑ n ∈ F, a n • e (Ψ n)‖ := by ring
        _ = (M : ℝ) * (C₁ * D₂ * Ke) * ‖∑ n ∈ F, a n • e (Ψ n)‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hnn := hY.norm_nonneg (∑ n ∈ F, a n • e (Ψ n))
    calc
      ‖∑ c : Fin M, ∑ n ∈ F.filter (fun n ↦ χ n = c), a n • z n‖
          ≤ KX ^ M * ((M : ℝ) * (C₁ * D₂ * Ke) * ‖∑ n ∈ F, a n • e (Ψ n)‖) :=
            htri.trans
              (mul_le_mul_of_nonneg_left hsum_le (pow_nonneg (zero_le_one.trans hX.one_le) _))
      _ ≤ (KX ^ M * ((M : ℝ) * (C₁ * D₂ * Ke)) + 1) * ‖∑ n ∈ F, a n • e (Ψ n)‖ := by
            nlinarith
  · rw [NormedSpace.isQuasiDominatedBy_iff]
    have hKY_pos : 0 < KY := zero_lt_one.trans_le hY.one_le
    refine ⟨KY ^ M * (M * (D₁ * C₂ * Kz)) + 1, by positivity, fun F a ↦ ?_⟩
    have hfib : (∑ n ∈ F, a n • (e ∘ Ψ) n) =
        ∑ c : Fin M, ∑ n ∈ F.filter (fun n ↦ χ n = c), a n • e (Ψ n) :=
      (Finset.sum_fiberwise_of_maps_to (g := χ) (fun _ _ ↦ Finset.mem_univ _) _).symm
    rw [hfib]
    have htri := norm_sum_le_pow_mul_sum hY (Finset.univ : Finset (Fin M))
      (fun c ↦ ∑ n ∈ F.filter (fun n ↦ χ n = c), a n • e (Ψ n))
    rw [Finset.card_univ, Fintype.card_fin] at htri
    have hsum_le : ∑ c : Fin M, ‖∑ n ∈ F.filter (fun n ↦ χ n = c), a n • e (Ψ n)‖ ≤
        (M : ℝ) * (D₁ * C₂ * Kz) * ‖∑ n ∈ F, a n • z n‖ := by
      calc
        ∑ c : Fin M, ‖∑ n ∈ F.filter (fun n ↦ χ n = c), a n • e (Ψ n)‖
            ≤ ∑ _c : Fin M, (D₁ * C₂ * Kz) * ‖∑ n ∈ F, a n • z n‖ := by
              refine Finset.sum_le_sum fun c _ ↦ ?_
              let Fc : Finset ℕ := F.filter fun n ↦ χ n = c
              have h1 := (hcol_copy c Fc a (fun n hn ↦ (Finset.mem_filter.mp hn).2)).2
              have h2 : ‖∑ n ∈ Fc, a n • z n‖ ≤ Kz * ‖∑ n ∈ F, a n • z n‖ := by
                have hrew : (∑ n ∈ Fc, a n • z n) = ∑ n ∈ Fc, ((1 : 𝕜) * a n) • z n := by
                  simp_rw [one_mul]
                rw [hrew]
                exact norm_sum_mul_le_of_uncond hz hKz (Finset.filter_subset _ F) a
                  (fun _ ↦ 1) (fun _ _ ↦ by simp)
              calc
                ‖∑ n ∈ Fc, a n • e (Ψ n)‖ ≤ (D₁ * C₂) * (Kz * ‖∑ n ∈ F, a n • z n‖) :=
                  h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
                _ = (D₁ * C₂ * Kz) * ‖∑ n ∈ F, a n • z n‖ := by ring
        _ = (M : ℝ) * (D₁ * C₂ * Kz) * ‖∑ n ∈ F, a n • z n‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hnn := hX.norm_nonneg (∑ n ∈ F, a n • z n)
    calc
      ‖∑ c : Fin M, ∑ n ∈ F.filter (fun n ↦ χ n = c), a n • e (Ψ n)‖
          ≤ KY ^ M * ((M : ℝ) * (D₁ * C₂ * Kz) * ‖∑ n ∈ F, a n • z n‖) :=
            htri.trans
              (mul_le_mul_of_nonneg_left hsum_le (pow_nonneg (zero_le_one.trans hY.one_le) _))
      _ ≤ (KY ^ M * ((M : ℝ) * (D₁ * C₂ * Kz)) + 1) * ‖∑ n ∈ F, a n • z n‖ := by
            nlinarith

private inductive ZeroNormed : Type
  | zero

private instance : Subsingleton ZeroNormed := ⟨fun a b ↦ by cases a; cases b; rfl⟩

private instance : NormedAddCommGroup ZeroNormed where
  add _ _ := .zero
  zero := .zero
  neg _ := .zero
  nsmul _ _ := .zero
  zsmul _ _ := .zero
  add_assoc _ _ _ := rfl
  zero_add a := by cases a; rfl
  add_zero a := by cases a; rfl
  add_comm _ _ := rfl
  neg_add_cancel _ := rfl
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  norm _ := 0
  dist _ _ := 0
  dist_self _ := rfl
  dist_comm _ _ := rfl
  dist_triangle _ _ _ := by simp
  eq_of_dist_eq_zero _ := Subsingleton.elim _ _
  dist_eq _ _ := by simp

private instance {𝕜 : Type*} [RCLike 𝕜] : NormedSpace 𝕜 ZeroNormed where
  smul _ _ := .zero
  one_smul a := by cases a; rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  zero_smul _ := rfl
  norm_smul_le c _ := by change (0 : ℝ) ≤ ‖c‖ * 0; rw [mul_zero]

/-- **Under standard Lean axioms, intrinsic UTAP of `PolydiscHardy p d`** (`0 < p < 1`, `1 ≤ d`,
`𝕜 ∈ {ℝ, ℂ}`):
every normalized quasi-unconditional basis of `PolydiscHardy p d` is equivalent to a permutation
of the normalized polydisc wavelet basis `polyWavBasisK 𝕜 p d hd`. -/
theorem polydiscHardy_hasUTAPQuasiUnconditionalBasis
    (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)] :
    NormedSpace.HasUTAPQuasiUnconditionalBasis 𝕜 (PolydiscHardy p d) := by
  classical
  have hp0 : 0 < p := Fact.out
  have hX := polydiscHardy_isQuasiNormedSpace 𝕜 d hp1.le
  let e := polyWavBasisK 𝕜 p d hd
  let ee := polyWavDualK 𝕜 p d hd
  have he_norm : NormedSpace.IsNormalizedQuasiUnconditionalBasis e ee :=
    isNormalizedQuasiUnconditionalBasis_polyWavBasisK 𝕜 (p := p) hp1.le hd
  obtain ⟨he_ub, he_n⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff e ee).mp he_norm
  have he_bio : ∀ i j, ee i (e j) = if i = j then 1 else 0 :=
    ((NormedSpace.isQuasiUnconditionalBasis_iff e ee).mp he_ub).1
  set r₀ : ℝ := (p + 1) / 2
  have hr₀_gt : p < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := hp0.trans hr₀_gt
  obtain ⟨C_r₀, hCr₀_pos, hlr₀⟩ :=
    exists_sum_norm_rpow_le_polyWavBasisK 𝕜 (p := p) (r := r₀) d hp1.le hd hr₀_gt
  obtain ⟨D₁, D₂, hD₁_pos, hD₂_pos, hcopies⟩ :=
    exists_disjoint_copies_polyWavBasisK 𝕜 (p := p) d hp1.le hd
  -- Isometric equivalence X ≃L[𝕜] X × ZeroNormed to invoke the diagonal Hall–Kahane theorem
  let iso : PolydiscHardy p d ≃L[𝕜] PolydiscHardy p d × ZeroNormed :=
    (NormedSpace.prodSubsingletonContinuousLinearEquiv 𝕜 (PolydiscHardy p d) ZeroNormed).symm
  have hiso_norm : ∀ x : PolydiscHardy p d, ‖iso x‖ = ‖x‖ := fun x ↦ by
    rw [Prod.norm_def]
    have h1 : iso x = (x, (0 : ZeroNormed)) :=
      NormedSpace.prodSubsingletonContinuousLinearEquiv_symm_apply 𝕜 (PolydiscHardy p d)
        ZeroNormed x
    rw [h1, norm_zero, max_eq_left (hX.norm_nonneg x)]
  -- Show every normalized unconditional basis (z, ez) of X is permutatively equivalent to e
  have hto_e : ∀ (z : ℕ → PolydiscHardy p d) (ez : ℕ → (PolydiscHardy p d →L[𝕜] 𝕜)),
      NormedSpace.IsNormalizedQuasiUnconditionalBasis z ez →
      ∃ p_eq : ℕ ≃ ℕ, NormedSpace.IsQuasiEquivalentSeq 𝕜 z (e ∘ p_eq) := by
    intro z ez hz
    obtain ⟨hz_ub, hz_n⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff z ez).mp hz
    have hz_bio : ∀ i j, ez i (z j) = if i = j then 1 else 0 :=
      ((NormedSpace.isQuasiUnconditionalBasis_iff z ez).mp hz_ub).1
    have hZ := hX.prod (NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 ZeroNormed)
    let z' : ℕ → PolydiscHardy p d × ZeroNormed := fun n ↦ iso (z n)
    let ez' : ℕ → (PolydiscHardy p d × ZeroNormed →L[𝕜] 𝕜) :=
      fun n ↦ (ez n).comp iso.symm.toContinuousLinearMap
    have hz'_ub : NormedSpace.IsQuasiUnconditionalBasis z' ez' :=
      hz_ub.map_equiv hX hZ iso
    have hz'_norm : NormedSpace.IsNormalizedQuasiUnconditionalBasis z' ez' :=
      (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff z' ez').mpr
        ⟨hz'_ub, fun n ↦ by dsimp only [z']; rw [hiso_norm, hz_n n]⟩
    have hdiag_z : ∀ n ∈ (Set.univ : Set ℕ),
        (1 : ℝ) ≤ ‖ez' n (iso.toContinuousLinearMap (iso.symm.toContinuousLinearMap (z' n)))‖ := by
      intro n _
      change 1 ≤ ‖ez n (iso.symm (iso (iso.symm (iso (z n)))))‖
      rw [iso.symm_apply_apply, iso.symm_apply_apply, hz_bio n n, ite_eq_left rfl, norm_one]
    -- Step 1: M-to-1 embedding z ↪ e and ℓ^{r₀}-domination of z
    obtain ⟨M₁, φ₁, χ₁, C₁, C₂, hM₁, hC₁, hC₂, hφ₁χ₁, hcol₁⟩ :=
      exists_multivalued_equiv_of_diagonal_factor 𝕜 d hp1 hr₀_pos hr₀_lt he_norm hCr₀_pos hlr₀
        hz'_norm iso.symm.toContinuousLinearMap iso.toContinuousLinearMap Set.univ zero_lt_one
        hdiag_z
    obtain ⟨Cz, hCz_pos, hzr⟩ :=
      exists_sum_norm_rpow_le_of_diagonal_factor 𝕜 d hp1 hd hr₀_gt hz'_norm
        iso.symm.toContinuousLinearMap iso.toContinuousLinearMap Set.univ zero_lt_one hdiag_z
    have hz_lr : ∀ (F : Finset ℕ) (a : ℕ → 𝕜),
        (∑ n ∈ F, ‖a n‖ ^ r₀) ^ (1 / r₀) ≤ Cz * ‖∑ n ∈ F, a n • z n‖ := fun F a ↦ by
      have h1 := hzr F a (Set.subset_univ _)
      have hrew : (∑ n ∈ F, a n • z' n) = iso (∑ n ∈ F, a n • z n) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun n _ ↦ (map_smul _ _ _).symm
      rwa [hrew, hiso_norm] at h1
    have hcol₁_X : ∀ (c : Fin M₁) (F : Finset ℕ) (a : ℕ → 𝕜), (∀ n ∈ F, χ₁ n = c) →
        ‖∑ n ∈ F, a n • z n‖ ≤ C₁ * ‖∑ n ∈ F, a n • e (φ₁ n)‖ ∧
        ‖∑ n ∈ F, a n • e (φ₁ n)‖ ≤ C₂ * ‖∑ n ∈ F, a n • z n‖ := fun c F a hFc ↦ by
      have h1 := hcol₁ c F a (fun n hn ↦ ⟨Set.mem_univ n, hFc n hn⟩)
      have hrew : (∑ n ∈ F, a n • z' n) = iso (∑ n ∈ F, a n • z n) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun n _ ↦ (map_smul _ _ _).symm
      rwa [hrew, hiso_norm] at h1
    -- Step 2: Turn M₁-to-1 embedding z ↪ e into 1-to-1 embedding Ψ : z ↪ e via M₁ copies of e
    obtain ⟨σ₁, hσ₁_inj, hσ₁⟩ := hcopies M₁ hM₁
    obtain ⟨Ψ, hΨ_inj, hΨ_eq⟩ :=
      exists_injective_embedding_of_colored_and_copies hX hX hz_ub he_ub
        (Set.injOn_univ.mp hφ₁χ₁) hC₁ hC₂ hcol₁_X hσ₁_inj hD₁_pos hD₂_pos hσ₁
    -- Step 3: Symmetrically, M₂-to-1 embedding e ↪ z using ℓ^{r₀}-domination of z
    let e' : ℕ → PolydiscHardy p d × ZeroNormed := fun n ↦ iso (e n)
    let ee' : ℕ → (PolydiscHardy p d × ZeroNormed →L[𝕜] 𝕜) :=
      fun n ↦ (ee n).comp iso.symm.toContinuousLinearMap
    have he'_norm : NormedSpace.IsNormalizedQuasiUnconditionalBasis e' ee' :=
      (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff e' ee').mpr
        ⟨he_ub.map_equiv hX hZ iso, fun n ↦ by dsimp only [e']; rw [hiso_norm, he_n n]⟩
    have hdiag_e : ∀ n ∈ (Set.univ : Set ℕ),
        (1 : ℝ) ≤ ‖ee' n (iso.toContinuousLinearMap (iso.symm.toContinuousLinearMap (e' n)))‖ := by
      intro n _
      change 1 ≤ ‖ee n (iso.symm (iso (iso.symm (iso (e n)))))‖
      rw [iso.symm_apply_apply, iso.symm_apply_apply, he_bio n n, ite_eq_left rfl, norm_one]
    obtain ⟨M₂, φ₂, χ₂, E₁, E₂, hM₂, hE₁, hE₂, hφ₂χ₂, hcol₂⟩ :=
      exists_multivalued_equiv_of_diagonal_factor 𝕜 d hp1 hr₀_pos hr₀_lt hz hCz_pos hz_lr
        he'_norm iso.symm.toContinuousLinearMap iso.toContinuousLinearMap Set.univ zero_lt_one
        hdiag_e
    have hcol₂_X : ∀ (c : Fin M₂) (F : Finset ℕ) (a : ℕ → 𝕜), (∀ n ∈ F, χ₂ n = c) →
        ‖∑ n ∈ F, a n • e n‖ ≤ E₁ * ‖∑ n ∈ F, a n • z (φ₂ n)‖ ∧
        ‖∑ n ∈ F, a n • z (φ₂ n)‖ ≤ E₂ * ‖∑ n ∈ F, a n • e n‖ := fun c F a hFc ↦ by
      have h1 := hcol₂ c F a (fun n hn ↦ ⟨Set.mem_univ n, hFc n hn⟩)
      have hrew : (∑ n ∈ F, a n • e' n) = iso (∑ n ∈ F, a n • e n) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun n _ ↦ (map_smul _ _ _).symm
      rwa [hrew, hiso_norm] at h1
    -- Step 4: Turn M₂-to-1 embedding e ↪ z into 1-to-1 embedding Φ : e ↪ z
    obtain ⟨σ₂, hσ₂_inj, hσ₂⟩ := hcopies (M₂ * (M₂ - 1) + 1) (by omega)
    have hσ₂_eq : ∀ r : Fin (M₂ * (M₂ - 1) + 1),
        NormedSpace.IsQuasiEquivalentSeq 𝕜 (fun n ↦ e (σ₂ (r, n))) e := fun r ↦
      NormedSpace.isQuasiEquivalentSeq_iff.mpr
        ⟨(NormedSpace.isQuasiDominatedBy_iff).mpr ⟨D₁, hD₁_pos, (hσ₂ r).1⟩,
          (NormedSpace.isQuasiDominatedBy_iff).mpr ⟨D₂, hD₂_pos, (hσ₂ r).2⟩⟩
    obtain ⟨Φ, hΦ_inj, hΦ_eq⟩ :=
      exists_injective_isQuasiEquivalentSeq_of_multivalued hX hX he_ub hz_ub hM₂
        hσ₂_inj hσ₂_eq (Set.injOn_univ.mp hφ₂χ₂) hE₁ hE₂ hcol₂_X
    -- Step 5: Cantor–Bernstein gives a permutation equivalence z ~ e ∘ p_eq
    exact exists_equiv_isQuasiEquivalentSeq_of_embeddings hX hX hz_ub he_ub
      hΨ_inj hΦ_inj hΨ_eq hΦ_eq
  rw [NormedSpace.hasUTAPQuasiUnconditionalBasis_iff]
  refine ⟨⟨e, ee, he_norm⟩, fun u v eu ev hu hv ↦ ?_⟩
  obtain ⟨pu, hpu⟩ := hto_e u eu hu
  obtain ⟨pv, hpv⟩ := hto_e v ev hv
  refine ⟨pu.trans pv.symm, ?_⟩
  have hve : NormedSpace.IsQuasiEquivalentSeq 𝕜 (v ∘ pv.symm) e := by
    have h1 := hpv.comp_equiv pv.symm
    have hrew : (e ∘ pv) ∘ pv.symm = e := by
      funext n; simp
    rwa [hrew] at h1
  have h2 : NormedSpace.IsQuasiEquivalentSeq 𝕜 (e ∘ pu) (v ∘ (pu.trans pv.symm)) := by
    have h1 := hve.symm.comp_equiv pu
    have hrew : (v ∘ pv.symm) ∘ pu = v ∘ (pu.trans pv.symm) := by
      funext n; rfl
    rwa [hrew] at h1
  exact hpu.trans h2

end IntrinsicUTAP

end PolydiscHardyUtap
