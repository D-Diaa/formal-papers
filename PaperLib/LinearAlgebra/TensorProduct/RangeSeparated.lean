module

public import PaperLib.LinearAlgebra.TensorProduct.Rank

/-!
# Canonical Tensor Arithmetic, Shift-and-Windowing, and Range-Separated Formats

This module develops entrywise (Hadamard) canonical polyadic (CP) tensor arithmetic, 1D-complexity
Frobenius inner-product formulas, canonical and Tucker storage bounds, the shift-and-windowing
coordinate operator `Matrix.shiftWindow`, and the range-separated canonical tensor format
`Matrix.IsRSCanonical` inside `namespace Matrix`.

## Main declarations

* `Matrix.outerProd_mul`, `Matrix.sum_smul_outerProd_mul`, `Matrix.IsCPDecomp.mul`,
  `Matrix.cpRank_mul_le`: Hadamard (entrywise) product preservation of `Matrix.outerProd` and
  CP decompositions, with multiplicative CP rank bound `cpRank (A * B) ≤ cpRank A * cpRank B`.
* `Matrix.frobeniusInner_sum_smul_outerProd`: 1D-complexity Frobenius inner product of two weighted
  sums of outer products over `ℝ`.
* `Matrix.canonicalStorage`, `Matrix.tuckerStorage`, `Matrix.canonicalStorage_le_uniform`,
  `Matrix.tuckerStorage_le_uniform`: exact and uniform-shape storage counts for CP and Tucker
  tensor formats.
* `Matrix.shiftWindow`, `Matrix.shiftWindowLinearMap`, `Matrix.shiftWindow_outerProd`,
  `Matrix.IsCPDecomp.shiftWindow`, `Matrix.cpRank_shiftWindow_le`,
  `Matrix.sum_smul_shiftWindow_add`, `Matrix.sum_outerProd_disjUnion`: mode-wise partial map
  shift-and-windowing operator, rank-1 and CP rank preservation, and additive range-splitting laws.
* `Matrix.IsRSCanonical`, `Matrix.rsCanonicalStorage`, `Matrix.canonicalStorage_rs_le`,
  `Matrix.gridShiftWindowMap`, `Matrix.gridShiftWindowMap_injOn`: range-separated canonical
  tensor decompositions combining a long-range CP tensor with shifted-windowed short-range
  replicas, total storage bound, and explicit 1D integer-grid shift-and-windowing map.
* `Matrix.exists_isRSCanonical_idTensorFinTwo`, `Matrix.not_isRSCanonical_idTensorFinTwo`:
  concrete nontrivial positive and negative witnesses on `(Fin 2 → Fin 2) → ℝ`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Canonical (CP) tensor arithmetic, Frobenius 1D complexity, and storage counts -/

section CPArithmetic

/-- The entrywise (Hadamard) product of two rank-one `Matrix.outerProd` tensors is the outer
product of the entrywise products of their mode factors. -/
theorem outerProd_mul {ι : Type*} [Fintype ι] {Θ : ι → Type*} {R : Type*} [CommSemiring R]
    (u v : (k : ι) → Θ k → R) :
    outerProd u * outerProd v = outerProd (fun k i ↦ u k i * v k i) := by
  ext θ
  simp only [Pi.mul_apply, outerProd_apply, Finset.prod_mul_distrib]

/-- The Hadamard product of two weighted sums of rank-one outer products expands as an explicit
`Fin r₁ × Fin r₂` weighted sum of outer products. -/
theorem sum_smul_outerProd_mul {ι : Type*} [Fintype ι] {Θ : ι → Type*} {R : Type*}
    [CommSemiring R] {r₁ r₂ : ℕ} (c₁ : Fin r₁ → R)
    (u₁ : Fin r₁ → (k : ι) → Θ k → R) (c₂ : Fin r₂ → R)
    (u₂ : Fin r₂ → (k : ι) → Θ k → R) :
    (∑ t₁ : Fin r₁, c₁ t₁ • outerProd (u₁ t₁)) *
        (∑ t₂ : Fin r₂, c₂ t₂ • outerProd (u₂ t₂)) =
      ∑ p : Fin r₁ × Fin r₂,
        (c₁ p.1 * c₂ p.2) • outerProd (fun k i ↦ u₁ p.1 k i * u₂ p.2 k i) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ext θ
  simp [outerProd_apply, Finset.prod_mul_distrib]
  ring

/-- The Hadamard product of tensors admitting CP decompositions of lengths `r₁` and `r₂` admits
a CP decomposition of length `r₁ * r₂`. -/
theorem IsCPDecomp.mul {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    {A B : ((k : Fin d) → Fin (n k)) → R} {r₁ r₂ : ℕ}
    (hA : IsCPDecomp A r₁) (hB : IsCPDecomp B r₂) : IsCPDecomp (A * B) (r₁ * r₂) := by
  rcases hA with ⟨c₁, u₁, rfl⟩
  rcases hB with ⟨c₂, u₂, rfl⟩
  refine ⟨fun t ↦ c₁ (finProdFinEquiv.symm t).1 * c₂ (finProdFinEquiv.symm t).2,
    fun t k i ↦ u₁ (finProdFinEquiv.symm t).1 k i * u₂ (finProdFinEquiv.symm t).2 k i, ?_⟩
  rw [sum_smul_outerProd_mul, ← finProdFinEquiv.sum_comp]
  exact Finset.sum_congr rfl fun p _ ↦ by simp

/-- Multiplicative subadditivity of CP rank under Hadamard product:
`cpRank (A * B) ≤ cpRank A * cpRank B`. -/
theorem cpRank_mul_le {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (A B : ((k : Fin d) → Fin (n k)) → R) : cpRank (A * B) ≤ cpRank A * cpRank B :=
  cpRank_le_of_isCPDecomp ((isCPDecomp_cpRank A).mul (isCPDecomp_cpRank B))

/-- **1D-complexity Frobenius inner product**: the Frobenius inner product of two weighted sums
of real outer products evaluates to
`∑ k₁, ∑ k₂, ξ k₁ * η k₂ * ∏ d, (u k₁ d ⬝ᵥ v k₂ d)`. -/
theorem frobeniusInner_sum_smul_outerProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} [∀ d, Fintype (Θ d)] {r₁ r₂ : ℕ}
    (ξ : Fin r₁ → ℝ) (u : Fin r₁ → (d : ι) → Θ d → ℝ)
    (η : Fin r₂ → ℝ) (v : Fin r₂ → (d : ι) → Θ d → ℝ) :
    frobeniusInner (∑ k₁ : Fin r₁, ξ k₁ • outerProd (u k₁))
        (∑ k₂ : Fin r₂, η k₂ • outerProd (v k₂)) =
      ∑ k₁ : Fin r₁, ∑ k₂ : Fin r₂,
        ξ k₁ * η k₂ * ∏ d : ι, (u k₁ d ⬝ᵥ v k₂ d) := by
  rw [frobeniusInner_sum_left]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [frobeniusInner_sum_right]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [frobeniusInner_smul_left, frobeniusInner_smul_right, frobeniusInner_outerProd]
  ring

end CPArithmetic

section StorageCounts

/-- Exact scalar storage count `R * ∑ k, n k` for an order-`d` CP tensor of shape `n` and rank
`R`. -/
def canonicalStorage (d : ℕ) (n : Fin d → ℕ) (R : ℕ) : ℕ := R * ∑ k : Fin d, n k

/-- Definitional expansion of `Matrix.canonicalStorage`. -/
theorem canonicalStorage_def (d : ℕ) (n : Fin d → ℕ) (R : ℕ) :
    canonicalStorage d n R = R * ∑ k : Fin d, n k := by rfl

/-- Exact storage count `d * R * N` for a uniform-shape `(n k = N)` CP tensor of rank `R`. -/
theorem canonicalStorage_uniform (d N R : ℕ) :
    canonicalStorage d (fun _ ↦ N) R = d * R * N := by
  simp only [canonicalStorage_def, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  ring

/-- Uniform upper bound `canonicalStorage d n R ≤ d * R * N` when every mode dimension satisfies
`n k ≤ N`. -/
theorem canonicalStorage_le_uniform {d N : ℕ} {n : Fin d → ℕ}
    (hn : ∀ k, n k ≤ N) (R : ℕ) :
    canonicalStorage d n R ≤ d * R * N := by
  calc
    canonicalStorage d n R = R * ∑ k : Fin d, n k := canonicalStorage_def d n R
    _ ≤ R * ∑ _k : Fin d, N := Nat.mul_le_mul_left R (Finset.sum_le_sum fun k _ ↦ hn k)
    _ = d * R * N := by simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring

/-- Exact scalar storage count `(∑ k, n k * r k) + ∏ k, r k` for an order-`d` Tucker tensor of
ambient shape `n` and core shape `r`. -/
def tuckerStorage (d : ℕ) (n r : Fin d → ℕ) : ℕ :=
  (∑ k : Fin d, n k * r k) + ∏ k : Fin d, r k

/-- Definitional expansion of `Matrix.tuckerStorage`. -/
theorem tuckerStorage_def (d : ℕ) (n r : Fin d → ℕ) :
    tuckerStorage d n r = (∑ k : Fin d, n k * r k) + ∏ k : Fin d, r k := by rfl

/-- Uniform upper bound `tuckerStorage d n r ≤ d * rMax * N + rMax ^ d` when `n k ≤ N` and
`r k ≤ rMax` for every mode `k`. -/
theorem tuckerStorage_le_uniform {d N rMax : ℕ} {n r : Fin d → ℕ}
    (hn : ∀ k, n k ≤ N) (hr : ∀ k, r k ≤ rMax) :
    tuckerStorage d n r ≤ d * rMax * N + rMax ^ d := by
  rw [tuckerStorage_def]
  refine Nat.add_le_add ?_ ?_
  · calc
      ∑ k : Fin d, n k * r k ≤ ∑ _k : Fin d, N * rMax :=
        Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul (hn k) (hr k)
      _ = d * rMax * N := by simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
  · calc
      ∏ k : Fin d, r k ≤ ∏ _k : Fin d, rMax := by
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact Nat.mul_le_mul (hr a) ih
      _ = rMax ^ d := by simp

end StorageCounts

/-! ### 2. Shift-and-windowing operator and additive range-splitting laws -/

section ShiftWindow

section Basic
variable {ι : Type*} {Θ M : ι → Type*} {R : Type*}

/-- Shift-and-windowing coordinate operator: given mode-wise partial maps
`Φ : (k : ι) → Θ k → Option (M k)` and a reference tensor `A₀ : ((k : ι) → M k) → R`,
evaluates `A₀` at the mapped multi-index when every mode is defined (`isSome`), and returns `0`
otherwise. -/
noncomputable def shiftWindow [Zero R] (Φ : (k : ι) → Θ k → Option (M k))
    (A₀ : ((k : ι) → M k) → R) : ((k : ι) → Θ k) → R :=
  fun θ ↦ @dite R (∀ k, (Φ k (θ k)).isSome) (Classical.propDecidable _)
    (fun h ↦ A₀ (fun k ↦ (Φ k (θ k)).get (h k))) (fun _ ↦ 0)

/-- Definitional expansion of `Matrix.shiftWindow`. -/
theorem shiftWindow_def [Zero R] (Φ : (k : ι) → Θ k → Option (M k))
    (A₀ : ((k : ι) → M k) → R) :
    shiftWindow Φ A₀ =
      fun θ ↦ @dite R (∀ k, (Φ k (θ k)).isSome) (Classical.propDecidable _)
        (fun h ↦ A₀ (fun k ↦ (Φ k (θ k)).get (h k))) (fun _ ↦ 0) := by rfl

/-- Evaluation of `Matrix.shiftWindow Φ A₀` at a multi-index `θ` where every mode maps to
`some (m k)`. -/
@[simp] theorem shiftWindow_apply_some [Zero R] (Φ : (k : ι) → Θ k → Option (M k))
    (A₀ : ((k : ι) → M k) → R) (θ : (k : ι) → Θ k) (m : (k : ι) → M k)
    (hm : ∀ k, Φ k (θ k) = some (m k)) :
    shiftWindow Φ A₀ θ = A₀ m := by
  have hsome : ∀ k, (Φ k (θ k)).isSome := fun k ↦ by simp [hm k]
  rw [shiftWindow_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hsome)]
  congr 1
  funext k
  exact Option.some.inj (by rw [Option.some_get, hm k])

/-- Evaluation of `Matrix.shiftWindow Φ A₀` at a multi-index `θ` where some mode `k` maps to
`none`. -/
theorem shiftWindow_apply_none [Zero R] (Φ : (k : ι) → Θ k → Option (M k))
    (A₀ : ((k : ι) → M k) → R) (θ : (k : ι) → Θ k) (k : ι) (hk : Φ k (θ k) = none) :
    shiftWindow Φ A₀ θ = 0 := by
  have hnot : ¬ ∀ j, (Φ j (θ j)).isSome := fun hall ↦ by
    have hs := hall k
    simp [hk] at hs
  rw [shiftWindow_def]
  dsimp only
  rw [dite_eq_right (fun h ↦ False.elim (hnot h))]

/-- Helper case split on whether all modes `Φ k (θ k)` are `some`. -/
private lemma shiftWindow_cases (Φ : (k : ι) → Θ k → Option (M k))
    (θ : (k : ι) → Θ k) :
    (∃ m : (k : ι) → M k, ∀ k, Φ k (θ k) = some (m k)) ∨
      (∃ k, Φ k (θ k) = none) := by
  classical
  by_cases hall : ∀ k, (Φ k (θ k)).isSome
  · exact Or.inl ⟨fun k ↦ (Φ k (θ k)).get (hall k),
      fun k ↦ (Option.some_get (hall k)).symm⟩
  · push Not at hall
    rcases hall with ⟨k, hk⟩
    exact Or.inr ⟨k, Option.not_isSome_iff_eq_none.mp hk⟩

/-- `Matrix.shiftWindow Φ` sends the zero tensor to `0`. -/
@[simp, grind =] theorem shiftWindow_zero [Zero R] (Φ : (k : ι) → Θ k → Option (M k)) :
    shiftWindow Φ (0 : ((k : ι) → M k) → R) = 0 := by
  ext θ
  rcases shiftWindow_cases Φ θ with ⟨m, hm⟩ | ⟨k, hk⟩
  · simp [shiftWindow_apply_some Φ (0 : ((k : ι) → M k) → R) θ m hm]
  · simp [shiftWindow_apply_none Φ (0 : ((k : ι) → M k) → R) θ k hk]

end Basic

section Linear
variable {ι : Type*} {Θ M : ι → Type*} {R : Type*}

/-- `Matrix.shiftWindow Φ` is additive in the reference tensor. -/
theorem shiftWindow_add [AddZeroClass R] (Φ : (k : ι) → Θ k → Option (M k))
    (A₀ B₀ : ((k : ι) → M k) → R) :
    shiftWindow Φ (A₀ + B₀) = shiftWindow Φ A₀ + shiftWindow Φ B₀ := by
  ext θ
  rcases shiftWindow_cases Φ θ with ⟨m, hm⟩ | ⟨k, hk⟩
  · simp [shiftWindow_apply_some Φ _ θ m hm]
  · simp [shiftWindow_apply_none Φ _ θ k hk]

/-- `Matrix.shiftWindow Φ` commutes with subtraction over an `AddGroup R`. -/
theorem shiftWindow_sub [AddGroup R] (Φ : (k : ι) → Θ k → Option (M k))
    (A₀ B₀ : ((k : ι) → M k) → R) :
    shiftWindow Φ (A₀ - B₀) = shiftWindow Φ A₀ - shiftWindow Φ B₀ := by
  ext θ
  rcases shiftWindow_cases Φ θ with ⟨m, hm⟩ | ⟨k, hk⟩
  · simp [shiftWindow_apply_some Φ _ θ m hm]
  · simp [shiftWindow_apply_none Φ _ θ k hk]

/-- `Matrix.shiftWindow Φ` commutes with scalar multiplication over `[Semiring R]`. -/
@[simp, grind =] theorem shiftWindow_smul [Semiring R] (Φ : (k : ι) → Θ k → Option (M k))
    (c : R) (A₀ : ((k : ι) → M k) → R) :
    shiftWindow Φ (c • A₀) = c • shiftWindow Φ A₀ := by
  ext θ
  rcases shiftWindow_cases Φ θ with ⟨m, hm⟩ | ⟨k, hk⟩
  · simp [shiftWindow_apply_some Φ _ θ m hm]
  · simp [shiftWindow_apply_none Φ _ θ k hk]

/-- Bundled `R`-linear map `Matrix.shiftWindow Φ` from `((k : ι) → M k) → R` to
`((k : ι) → Θ k) → R`. -/
noncomputable def shiftWindowLinearMap [Semiring R] (Φ : (k : ι) → Θ k → Option (M k)) :
    (((k : ι) → M k) → R) →ₗ[R] (((k : ι) → Θ k) → R) where
  toFun := shiftWindow Φ
  map_add' := shiftWindow_add Φ
  map_smul' := shiftWindow_smul Φ

/-- Definitional expansion of `Matrix.shiftWindowLinearMap`. -/
theorem shiftWindowLinearMap_def [Semiring R] (Φ : (k : ι) → Θ k → Option (M k)) :
    shiftWindowLinearMap (R := R) Φ =
      { toFun := shiftWindow Φ
        map_add' := shiftWindow_add Φ
        map_smul' := shiftWindow_smul Φ } := by rfl

/-- Evaluation of `Matrix.shiftWindowLinearMap` on a reference tensor `A₀`. -/
@[simp, grind =] theorem shiftWindowLinearMap_apply [Semiring R]
    (Φ : (k : ι) → Θ k → Option (M k)) (A₀ : ((k : ι) → M k) → R) :
    shiftWindowLinearMap (R := R) Φ A₀ = shiftWindow Φ A₀ := by rfl

/-- `Matrix.shiftWindow Φ` commutes with finite sums of reference tensors. -/
theorem shiftWindow_sum {α : Type*} [Semiring R] (s : Finset α)
    (Φ : (k : ι) → Θ k → Option (M k)) (A₀ : α → ((k : ι) → M k) → R) :
    shiftWindow Φ (∑ a ∈ s, A₀ a) = ∑ a ∈ s, shiftWindow Φ (A₀ a) :=
  map_sum (shiftWindowLinearMap (R := R) Φ) A₀ s

end Linear

section RankPreservation

/-- Rank-1 preservation: `Matrix.shiftWindow Φ` sends a rank-one `Matrix.outerProd u` to the
rank-one outer product of the zero-padded mode factors `fun k i ↦ (Φ k i).elim 0 (u k)`. -/
theorem shiftWindow_outerProd {ι : Type*} [Fintype ι] {Θ M : ι → Type*} {R : Type*}
    [CommSemiring R] (Φ : (k : ι) → Θ k → Option (M k)) (u : (k : ι) → M k → R) :
    shiftWindow Φ (outerProd u) = outerProd (fun k i ↦ (Φ k i).elim 0 (u k)) := by
  ext θ
  rcases shiftWindow_cases Φ θ with ⟨m, hm⟩ | ⟨k, hk⟩
  · rw [shiftWindow_apply_some Φ (outerProd u) θ m hm, outerProd_apply, outerProd_apply]
    exact Finset.prod_congr rfl fun k _ ↦ by simp [hm k]
  · rw [shiftWindow_apply_none Φ (outerProd u) θ k hk, outerProd_apply]
    exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])).symm

/-- `Matrix.shiftWindow Φ` preserves CP decomposition length `r`. -/
theorem IsCPDecomp.shiftWindow {d : ℕ} {n m : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (Φ : (k : Fin d) → Fin (n k) → Option (Fin (m k)))
    {A₀ : ((k : Fin d) → Fin (m k)) → R} {r : ℕ} (hA₀ : IsCPDecomp A₀ r) :
    IsCPDecomp (shiftWindow Φ A₀) r := by
  rcases hA₀ with ⟨c, u, rfl⟩
  refine ⟨c, fun t k i ↦ (Φ k i).elim 0 (u t k), ?_⟩
  rw [shiftWindow_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [shiftWindow_smul, shiftWindow_outerProd]

/-- `Matrix.shiftWindow Φ` does not increase CP rank:
`cpRank (shiftWindow Φ A₀) ≤ cpRank A₀`. -/
theorem cpRank_shiftWindow_le {d : ℕ} {n m : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (Φ : (k : Fin d) → Fin (n k) → Option (Fin (m k)))
    (A₀ : ((k : Fin d) → Fin (m k)) → R) :
    cpRank (shiftWindow Φ A₀) ≤ cpRank A₀ :=
  cpRank_le_of_isCPDecomp ((isCPDecomp_cpRank A₀).shiftWindow Φ)

/-- Multiparticle additive range-splitting compatibility: summing weighted shifted-windowed images
of `A_s + A_l` splits linearly as the sum of the short- and long-range terms. -/
theorem sum_smul_shiftWindow_add {α ι : Type*} {Θ M : ι → Type*} {R : Type*} [Semiring R]
    (s : Finset α) (z : α → R) (Φ : α → (k : ι) → Θ k → Option (M k))
    (A_s A_l : ((k : ι) → M k) → R) :
    ∑ ν ∈ s, z ν • shiftWindow (Φ ν) (A_s + A_l) =
      (∑ ν ∈ s, z ν • shiftWindow (Φ ν) A_s) +
        ∑ ν ∈ s, z ν • shiftWindow (Φ ν) A_l := by
  simp_rw [shiftWindow_add, smul_add, Finset.sum_add_distrib]

/-- Disjoint-union range splitting of a `Finset`-indexed weighted sum of outer products. -/
theorem sum_outerProd_disjUnion {α ι : Type*} [Fintype ι] {Θ : ι → Type*} {R : Type*}
    [CommSemiring R] (s₁ s₂ : Finset α) (hdisj : Disjoint s₁ s₂)
    (c : α → R) (u : α → (k : ι) → Θ k → R) :
    ∑ t ∈ s₁.disjUnion s₂ hdisj, c t • outerProd (u t) =
      (∑ t ∈ s₁, c t • outerProd (u t)) + ∑ t ∈ s₂, c t • outerProd (u t) :=
  Finset.sum_disjUnion hdisj

end RankPreservation

end ShiftWindow

/-! ### 3. Range-separated canonical tensor format and grid shift-window maps -/

section RangeSeparated

section Format
variable {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]

/-- A multiway coordinate tensor `A : ((k : Fin d) → Fin (n k)) → R` admits a
*range-separated canonical (RS-CP) representation* with long-range rank `R_L`, short-range
reference rank `R_0`, `N` shifted-windowed short-range replicas, and reference grid width bound
`width` if `A = A_L + ∑ ν : Fin N, c ν • shiftWindow (Φ ν) A₀` where `IsCPDecomp A_L R_L`,
`IsCPDecomp A₀ R_0`, and every reference mode dimension satisfies `m k ≤ width`. -/
def IsRSCanonical (A : ((k : Fin d) → Fin (n k)) → R) (R_L R_0 N width : ℕ) : Prop :=
  ∃ (A_L : ((k : Fin d) → Fin (n k)) → R)
    (m : Fin d → ℕ)
    (A₀ : ((k : Fin d) → Fin (m k)) → R)
    (c : Fin N → R)
    (Φ : Fin N → (k : Fin d) → Fin (n k) → Option (Fin (m k))),
      IsCPDecomp A_L R_L ∧ IsCPDecomp A₀ R_0 ∧ (∀ k, m k ≤ width) ∧
        A = A_L + ∑ ν : Fin N, c ν • shiftWindow (Φ ν) A₀

/-- Definitional expansion of `Matrix.IsRSCanonical`. -/
theorem isRSCanonical_def (A : ((k : Fin d) → Fin (n k)) → R) (R_L R_0 N width : ℕ) :
    IsRSCanonical A R_L R_0 N width ↔
      ∃ (A_L : ((k : Fin d) → Fin (n k)) → R)
        (m : Fin d → ℕ)
        (A₀ : ((k : Fin d) → Fin (m k)) → R)
        (c : Fin N → R)
        (Φ : Fin N → (k : Fin d) → Fin (n k) → Option (Fin (m k))),
          IsCPDecomp A_L R_L ∧ IsCPDecomp A₀ R_0 ∧ (∀ k, m k ≤ width) ∧
            A = A_L + ∑ ν : Fin N, c ν • shiftWindow (Φ ν) A₀ :=
  Iff.rfl

/-- Monotonicity of `Matrix.IsRSCanonical` in `(R_L, R_0, N, width)`. -/
theorem IsRSCanonical.mono {A : ((k : Fin d) → Fin (n k)) → R}
    {R_L R_L' R_0 R_0' N N' width width' : ℕ}
    (h : IsRSCanonical A R_L R_0 N width)
    (hRL : R_L ≤ R_L') (hR0 : R_0 ≤ R_0') (hN : N ≤ N') (hw : width ≤ width') :
    IsRSCanonical A R_L' R_0' N' width' := by
  rcases h with ⟨A_L, m, A₀, c, Φ, hAL, hA₀, hm, hsum⟩
  let c' : Fin N' → R := fun ν ↦ if hν : ν.1 < N then c ⟨ν.1, hν⟩ else 0
  let Φ' : Fin N' → (k : Fin d) → Fin (n k) → Option (Fin (m k)) :=
    fun ν ↦ if hν : ν.1 < N then Φ ⟨ν.1, hν⟩ else fun _ _ ↦ none
  refine ⟨A_L, m, A₀, c', Φ', hAL.mono hRL, hA₀.mono hR0, fun k ↦ (hm k).trans hw, ?_⟩
  rw [hsum]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hN)))]
  · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hN hab]
    exact Finset.sum_congr rfl fun ν _ ↦ by simp [c', Φ', ν.isLt]
  · intro ν _ hnot
    have hge : ¬ ν.1 < N := fun hlt ↦
      hnot (Finset.mem_image.mpr ⟨⟨ν.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [c', hge]

/-- The zero tensor admits an RS-canonical representation with parameters `(0, 0, 0, 0)`. -/
theorem IsRSCanonical.zero :
    IsRSCanonical (0 : ((k : Fin d) → Fin (n k)) → R) 0 0 0 0 :=
  ⟨0, fun _ ↦ 0, 0, Fin.elim0, Fin.elim0, isCPDecomp_zero, isCPDecomp_zero,
    fun _ ↦ le_rfl, by simp⟩

/-- Scalar multiplication preserves `Matrix.IsRSCanonical`. -/
theorem IsRSCanonical.smul (a : R) {A : ((k : Fin d) → Fin (n k)) → R}
    {R_L R_0 N width : ℕ} (h : IsRSCanonical A R_L R_0 N width) :
    IsRSCanonical (a • A) R_L R_0 N width := by
  rcases h with ⟨A_L, m, A₀, c, Φ, hAL, hA₀, hm, rfl⟩
  refine ⟨a • A_L, m, A₀, fun ν ↦ a * c ν, Φ, hAL.smul a, hA₀, hm, ?_⟩
  rw [smul_add, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [smul_smul]

/-- Any tensor with a CP decomposition of length `R_L` is RS-canonical with `0` short-range
terms. -/
theorem IsRSCanonical.of_isCPDecomp_long {A : ((k : Fin d) → Fin (n k)) → R} {R_L : ℕ}
    (h : IsCPDecomp A R_L) : IsRSCanonical A R_L 0 0 0 :=
  ⟨A, fun _ ↦ 0, 0, Fin.elim0, Fin.elim0, h, isCPDecomp_zero, fun _ ↦ le_rfl, by simp⟩

/-- Any weighted sum of `N` shifted-windowed copies of a reference tensor `A₀` of CP rank
`≤ R_0` and grid sizes `m k ≤ width` is RS-canonical with `R_L = 0`. -/
theorem IsRSCanonical.of_sum_shiftWindow {m : Fin d → ℕ} {width R_0 N : ℕ}
    (A₀ : ((k : Fin d) → Fin (m k)) → R) (hA₀ : IsCPDecomp A₀ R_0)
    (hm : ∀ k, m k ≤ width) (c : Fin N → R)
    (Φ : Fin N → (k : Fin d) → Fin (n k) → Option (Fin (m k))) :
    IsRSCanonical (∑ ν : Fin N, c ν • shiftWindow (Φ ν) A₀) 0 R_0 N width :=
  ⟨0, m, A₀, c, Φ, isCPDecomp_zero, hA₀, hm, by simp⟩

end Format

section RSStorage

/-- Range-separated canonical storage bound `d * R_L * n + (d + 1) * N + d * R_0 * width`
combining the long-range CP tensor, `N` particle weights and coordinate offsets, and the
single reference short-range CP tensor. -/
def rsCanonicalStorage (d R_L n N R_0 width : ℕ) : ℕ :=
  d * R_L * n + (d + 1) * N + d * R_0 * width

/-- Definitional expansion of `Matrix.rsCanonicalStorage`. -/
theorem rsCanonicalStorage_def (d R_L n N R_0 width : ℕ) :
    rsCanonicalStorage d R_L n N R_0 width =
      d * R_L * n + (d + 1) * N + d * R_0 * width := by rfl

/-- Total RS-canonical component storage (`canonicalStorage` of the long-range part, `(d + 1) * N`
shifts and weights, and `canonicalStorage` of the reference short-range tensor) is bounded by
`rsCanonicalStorage d R_L N_max N R_0 width`. -/
theorem canonicalStorage_rs_le {d N_max width : ℕ} {n m : Fin d → ℕ}
    (hn : ∀ k, n k ≤ N_max) (hm : ∀ k, m k ≤ width) (R_L R_0 N : ℕ) :
    canonicalStorage d n R_L + (d + 1) * N + canonicalStorage d m R_0 ≤
      rsCanonicalStorage d R_L N_max N R_0 width := by
  rw [rsCanonicalStorage_def]
  exact Nat.add_le_add
    (Nat.add_le_add (canonicalStorage_le_uniform hn R_L) le_rfl)
    (canonicalStorage_le_uniform hm R_0)

end RSStorage

section GridShiftWindow

/-- Explicit 1D integer-grid shift-and-windowing partial map: sends `i : Fin n` to
`some ⟨i - shift, ...⟩` when `shift ≤ i` and `i - shift < m`, and `none` outside the shifted
window. -/
def gridShiftWindowMap (n m shift : ℕ) (i : Fin n) : Option (Fin m) :=
  if h : shift ≤ i.1 ∧ i.1 - shift < m then some ⟨i.1 - shift, h.2⟩ else none

/-- Definitional expansion of `Matrix.gridShiftWindowMap`. -/
theorem gridShiftWindowMap_def (n m shift : ℕ) (i : Fin n) :
    gridShiftWindowMap n m shift i =
      if h : shift ≤ i.1 ∧ i.1 - shift < m then some ⟨i.1 - shift, h.2⟩ else none := by rfl

/-- Evaluation of `Matrix.gridShiftWindowMap` inside its active window
`shift ≤ i.1 ∧ i.1 - shift < m`. -/
@[simp, grind =] theorem gridShiftWindowMap_of_mem {n m shift : ℕ} {i : Fin n}
    (hs : shift ≤ i.1) (hm : i.1 - shift < m) :
    gridShiftWindowMap n m shift i = some ⟨i.1 - shift, hm⟩ := by
  simp [gridShiftWindowMap_def, hs, hm]

/-- Evaluation of `Matrix.gridShiftWindowMap` strictly below `shift`. -/
@[simp, grind =] theorem gridShiftWindowMap_of_lt {n m shift : ℕ} {i : Fin n}
    (hi : i.1 < shift) : gridShiftWindowMap n m shift i = none := by
  have hnot : ¬ (shift ≤ i.1 ∧ i.1 - shift < m) := fun h ↦ by omega
  simp [gridShiftWindowMap_def, hnot]

/-- Evaluation of `Matrix.gridShiftWindowMap` at or beyond `shift + m`. -/
@[simp, grind =] theorem gridShiftWindowMap_of_le {n m shift : ℕ} {i : Fin n}
    (hi : shift + m ≤ i.1) : gridShiftWindowMap n m shift i = none := by
  have hnot : ¬ (shift ≤ i.1 ∧ i.1 - shift < m) := fun h ↦ by omega
  simp [gridShiftWindowMap_def, hnot]

/-- `Matrix.gridShiftWindowMap n m shift` is injective on its support
`{i : Fin n | (gridShiftWindowMap n m shift i).isSome}`. -/
theorem gridShiftWindowMap_injOn (n m shift : ℕ) :
    Set.InjOn (gridShiftWindowMap n m shift)
      {i : Fin n | (gridShiftWindowMap n m shift i).isSome} := by
  intro i hi j hj hij
  simp only [Set.mem_ofPred_eq, gridShiftWindowMap_def] at hi hj hij
  split_ifs at hi hj hij with h₁ h₂
  · have hval : i.1 - shift = j.1 - shift :=
      congrArg Fin.val (Option.some.inj hij)
    exact Fin.ext (by omega)
  · simp at hj

end GridShiftWindow

/-! ### 4. Concrete `2 × 2` RS-canonical positive and negative witnesses -/

section Witnesses

/-- Positive witness: `Matrix.idTensorFinTwo` admits an RS-canonical representation with
`R_L = 0`, `R_0 = 2`, `N = 1`, and `width = 2`. -/
theorem exists_isRSCanonical_idTensorFinTwo :
    IsRSCanonical idTensorFinTwo 0 2 1 2 := by
  have hcp : IsCPDecomp idTensorFinTwo 2 := by
    rw [← cpRank_le_iff, cpRank_idTensorFinTwo]
  refine ⟨0, ![2, 2], idTensorFinTwo, fun _ ↦ 1, fun _ _ i ↦ some i, isCPDecomp_zero, hcp,
    fun k ↦ by fin_cases k <;> decide, ?_⟩
  ext x
  simp only [Pi.add_apply, Pi.zero_apply, zero_add, Fin.sum_univ_one, one_smul]
  exact (shiftWindow_apply_some (fun _ i ↦ some i) idTensorFinTwo x x fun _ ↦ rfl).symm

/-- Negative witness: `Matrix.idTensorFinTwo` does not admit an RS-canonical representation
with `R_L = 1`, `R_0 = 0`, `N = 1`, and `width = 2`. -/
theorem not_isRSCanonical_idTensorFinTwo :
    ¬ IsRSCanonical idTensorFinTwo 1 0 1 2 := by
  rintro ⟨A_L, m, A₀, c, Φ, hAL, hA₀, -, heq⟩
  have hzero : A₀ = 0 := by
    rw [← cpRank_eq_zero_iff, ← Nat.le_zero, cpRank_le_iff]
    exact hA₀
  have hAL_eq : idTensorFinTwo = A_L := by
    simpa [hzero, shiftWindow_zero] using heq
  rw [← hAL_eq] at hAL
  exact not_isCPDecomp_idTensorFinTwo_one hAL

end Witnesses

end RangeSeparated

end Matrix
