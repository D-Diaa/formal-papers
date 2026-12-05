module

public import PaperLib.Probability.MarkovProcess.ReverseDuality

/-!
# Kolmogorov's Cycle Criterion and Thermodynamic Cycle Forces

Closed-cycle forward and reverse transition-rate products, microscopic reversibility,
thermodynamic cycle forces (affinities), Kolmogorov's cycle criterion for finite-state
continuous-time Markov generators, and exact row-scaling invariance of cycle ratios and cycle
forces between a Markov generator and its embedded jump chain.

1. **Cyclic index bijections, cycle products, microscopic reversibility, and cycle forces**:
   modular cyclic successor `PaperLib.ProbabilityTheory.cycleNext`, predecessor
   `PaperLib.ProbabilityTheory.cyclePrev`, and permutation
   `PaperLib.ProbabilityTheory.cycleNextEquiv` on `Fin m`; forward and reverse closed-cycle
   products `PaperLib.ProbabilityTheory.cycleForwardProd` and
   `PaperLib.ProbabilityTheory.cycleReverseProd` with explicit `Fin 2`, `Fin 3`, and `Fin 4`
   expansions; microscopic reversibility `PaperLib.ProbabilityTheory.IsMicroscopicallyReversible`;
   and the thermodynamic cycle force `PaperLib.ProbabilityTheory.cycleForce`.
2. **Kolmogorov's cycle criterion for irreducible Markov generators**: necessity of closed-cycle
   product balance under detailed balance
   (`PaperLib.ProbabilityTheory.IsReversibleMeasure.cycleForwardProd_eq_cycleReverseProd`),
   deduction of microscopic reversibility from cycle balance on irreducible generators via
  `PaperLib.ProbabilityTheory.IsMarkovGenerator.isMicroscopicallyReversible_of_cycleForwardProd_eq`
   and path-ratio construction of the unique reversible stationary probability distribution via
  `PaperLib.ProbabilityTheory.IsMarkovGenerator.exists_isReversibleMeasure_iff_cycleForwardProd_eq`
   and `PaperLib.ProbabilityTheory.IsMarkovGenerator.isReversibleMeasure_iff_cycleForwardProd_eq`.
3. **Cycle-force properties and row-scaling invariance**: vanishing of all cycle forces under
   reversibility (`PaperLib.ProbabilityTheory.IsReversibleMeasure.cycleForce_eq_zero`),
   antisymmetry under cycle reversal (`PaperLib.ProbabilityTheory.revCycle`,
   `PaperLib.ProbabilityTheory.cycleForce_revCycle`), and exact invariance of cycle ratios and
   cycle forces under arbitrary positive state-dependent row scalings
   (`PaperLib.ProbabilityTheory.cycleForwardProd_offDiagPart_div_div_cycleReverseProd`,
   `PaperLib.ProbabilityTheory.cycleForce_offDiagPart_div_eq`,
   `PaperLib.ProbabilityTheory.cycleForce_ite_mul_eq`,
   `PaperLib.ProbabilityTheory.cycleForce_eq_of_offDiag_mul`).
4. **Concrete three-state witnesses**: the reversible symmetric generator
   `PaperLib.ProbabilityTheory.symmGeneratorFinThree` with zero cycle forces and the
   microscopically reversible nonreversible biased three-cycle generator
   `PaperLib.ProbabilityTheory.biasedCycleGeneratorFinThree` with cycle force
   `3 * Real.log 2 ≠ 0`.

## Main declarations

* `PaperLib.ProbabilityTheory.cycleNext`, `PaperLib.ProbabilityTheory.cyclePrev`,
  `PaperLib.ProbabilityTheory.cycleNextEquiv`, `PaperLib.ProbabilityTheory.prod_cycleNext`,
  `PaperLib.ProbabilityTheory.ne_cycleNext_of_injective`.
* `PaperLib.ProbabilityTheory.cycleForwardProd`, `PaperLib.ProbabilityTheory.cycleReverseProd`,
  `PaperLib.ProbabilityTheory.IsMicroscopicallyReversible`,
  `PaperLib.ProbabilityTheory.cycleForce`.
* `PaperLib.ProbabilityTheory.IsReversibleMeasure.isMicroscopicallyReversible`,
  `PaperLib.ProbabilityTheory.IsReversibleMeasure.cycleForwardProd_eq_cycleReverseProd`,
  `PaperLib.ProbabilityTheory.IsMarkovGenerator.isMicroscopicallyReversible_of_cycleForwardProd_eq`,
  `PaperLib.ProbabilityTheory.IsMarkovGenerator.exists_isReversibleMeasure_iff_cycleForwardProd_eq`,
  `PaperLib.ProbabilityTheory.IsMarkovGenerator.isReversibleMeasure_iff_cycleForwardProd_eq`.
* `PaperLib.ProbabilityTheory.IsReversibleMeasure.cycleForce_eq_zero`,
  `PaperLib.ProbabilityTheory.revCycle`, `PaperLib.ProbabilityTheory.cycleForwardProd_revCycle`,
  `PaperLib.ProbabilityTheory.cycleReverseProd_revCycle`,
  `PaperLib.ProbabilityTheory.cycleForce_revCycle`,
  `PaperLib.ProbabilityTheory.cycleForwardProd_offDiagPart_div_div_cycleReverseProd`,
  `PaperLib.ProbabilityTheory.cycleForce_offDiagPart_div_eq`,
  `PaperLib.ProbabilityTheory.cycleForce_ite_mul_eq`,
  `PaperLib.ProbabilityTheory.cycleForce_eq_of_offDiag_mul`.
* `PaperLib.ProbabilityTheory.symmGeneratorFinThree`,
  `PaperLib.ProbabilityTheory.biasedCycleGeneratorFinThree`,
  `PaperLib.ProbabilityTheory.cycleForce_biasedCycleGeneratorFinThree_id`,
  `PaperLib.ProbabilityTheory.not_exists_isReversibleMeasure_biasedCycleGeneratorFinThree`,
  `PaperLib.ProbabilityTheory.exists_microscopicallyReversible_not_reversible_fin_three`.
-/

public section

open ProbabilityTheory Matrix
open scoped BigOperators Matrix

namespace PaperLib.ProbabilityTheory

/-! ### 1. Cyclic index bijections, cycle products, microscopic reversibility, and cycle force -/

section CycleIndices

/-- Modular cyclic successor `k ↦ (k + 1) mod m` on `Fin m` for `m ≠ 0`. -/
@[expose] def cycleNext {m : ℕ} [NeZero m] (k : Fin m) : Fin m :=
  ⟨(k.val + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩

/-- Definitional expansion of `PaperLib.ProbabilityTheory.cycleNext`. -/
theorem cycleNext_def {m : ℕ} [NeZero m] (k : Fin m) :
    cycleNext k = ⟨(k.val + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := rfl

/-- Underlying natural-number value of `PaperLib.ProbabilityTheory.cycleNext k`. -/
@[simp, grind =] theorem val_cycleNext {m : ℕ} [NeZero m] (k : Fin m) :
    (cycleNext k).val = (k.val + 1) % m := rfl

/-- Modular cyclic predecessor `k ↦ (k + m - 1) mod m` on `Fin m` for `m ≠ 0`. -/
@[expose] def cyclePrev {m : ℕ} [NeZero m] (k : Fin m) : Fin m :=
  ⟨(k.val + m - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩

/-- Definitional expansion of `PaperLib.ProbabilityTheory.cyclePrev`. -/
theorem cyclePrev_def {m : ℕ} [NeZero m] (k : Fin m) :
    cyclePrev k = ⟨(k.val + m - 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := rfl

/-- Underlying natural-number value of `PaperLib.ProbabilityTheory.cyclePrev k`. -/
@[simp, grind =] theorem val_cyclePrev {m : ℕ} [NeZero m] (k : Fin m) :
    (cyclePrev k).val = (k.val + m - 1) % m := rfl

/-- `PaperLib.ProbabilityTheory.cycleNext` is left-inverse to
`PaperLib.ProbabilityTheory.cyclePrev`. -/
@[simp, grind =] theorem cycleNext_cyclePrev {m : ℕ} [NeZero m] (k : Fin m) :
    cycleNext (cyclePrev k) = k := by
  have hm : 0 < m := NeZero.pos m
  ext; simp only [val_cycleNext, val_cyclePrev]; have hk := k.isLt
  by_cases h0 : k.val = 0
  · have hmod : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h0, zero_add, hmod, Nat.sub_add_cancel hm, Nat.mod_self]
  · have hmod : (k.val + m - 1) % m = k.val - 1 := by
      rw [show k.val + m - 1 = (k.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hk]

/-- `PaperLib.ProbabilityTheory.cyclePrev` is left-inverse to
`PaperLib.ProbabilityTheory.cycleNext`. -/
@[simp, grind =] theorem cyclePrev_cycleNext {m : ℕ} [NeZero m] (k : Fin m) :
    cyclePrev (cycleNext k) = k := by
  have hm : 0 < m := NeZero.pos m
  ext; simp only [val_cyclePrev, val_cycleNext]; have hk := k.isLt
  by_cases hlast : k.val + 1 = m
  · have hmod : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hlast, Nat.mod_self, zero_add, hmod]; omega
  · have hmod : (k.val + 1) % m = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod, show k.val + 1 + m - 1 = k.val + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hk]

/-- Cyclic successor bundled as a permutation `Fin m ≃ Fin m` for `m ≠ 0`. -/
@[expose] def cycleNextEquiv (m : ℕ) [NeZero m] : Fin m ≃ Fin m where
  toFun := cycleNext
  invFun := cyclePrev
  left_inv := cyclePrev_cycleNext
  right_inv := cycleNext_cyclePrev

/-- Definitional expansion of `PaperLib.ProbabilityTheory.cycleNextEquiv`. -/
theorem cycleNextEquiv_def (m : ℕ) [NeZero m] :
    cycleNextEquiv m = ⟨cycleNext, cyclePrev, cyclePrev_cycleNext, cycleNext_cyclePrev⟩ := rfl

/-- Forward evaluation of `PaperLib.ProbabilityTheory.cycleNextEquiv`. -/
@[simp, grind =] theorem cycleNextEquiv_apply {m : ℕ} [NeZero m] (k : Fin m) :
    cycleNextEquiv m k = cycleNext k := rfl

/-- Inverse evaluation of `PaperLib.ProbabilityTheory.cycleNextEquiv`. -/
@[simp, grind =] theorem cycleNextEquiv_symm_apply {m : ℕ} [NeZero m] (k : Fin m) :
    (cycleNextEquiv m).symm k = cyclePrev k := rfl

/-- Reindexing a finite commutative product along `PaperLib.ProbabilityTheory.cycleNext` leaves it
unchanged. -/
theorem prod_cycleNext {M : Type*} [CommMonoid M] {m : ℕ} [NeZero m] (f : Fin m → M) :
    (∏ k : Fin m, f (cycleNext k)) = ∏ k : Fin m, f k :=
  Equiv.prod_comp (cycleNextEquiv m) f

/-- Reindexing a finite commutative sum along `PaperLib.ProbabilityTheory.cycleNext` leaves it
unchanged. -/
theorem sum_cycleNext {M : Type*} [AddCommMonoid M] {m : ℕ} [NeZero m] (f : Fin m → M) :
    (∑ k : Fin m, f (cycleNext k)) = ∑ k : Fin m, f k :=
  Equiv.sum_comp (cycleNextEquiv m) f

/-- On `Fin (r + 1)`, `PaperLib.ProbabilityTheory.cycleNext` maps `j.castSucc` to `j.succ`. -/
@[simp, grind =] theorem cycleNext_castSucc {r : ℕ} (j : Fin r) :
    cycleNext j.castSucc = j.succ := by
  ext; simp only [val_cycleNext, Fin.val_castSucc, Fin.val_succ]
  exact Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt)

/-- On `Fin (r + 1)`, `PaperLib.ProbabilityTheory.cycleNext` wraps `Fin.last r` to `0`. -/
@[simp, grind =] theorem cycleNext_last (r : ℕ) : cycleNext (Fin.last r) = 0 := by
  ext; simp [val_cycleNext]

/-- When `2 ≤ m`, `PaperLib.ProbabilityTheory.cycleNext` has no fixed points on `Fin m`. -/
theorem cycleNext_ne_self {m : ℕ} [NeZero m] (hm : 2 ≤ m) (k : Fin m) : cycleNext k ≠ k := by
  intro h; have hv := congrArg Fin.val h; simp only [val_cycleNext] at hv; have hk := k.isLt
  by_cases hlast : k.val + 1 = m
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Any injective vertex map `c : Fin m → S` on a cycle of length `m ≥ 2` has distinct consecutive
vertices `c k ≠ c (cycleNext k)` at every step. -/
theorem ne_cycleNext_of_injective {S : Type*} {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {c : Fin m → S} (hc : Function.Injective c) (k : Fin m) : c k ≠ c (cycleNext k) :=
  fun h ↦ cycleNext_ne_self hm k (hc h.symm)

end CycleIndices

section CycleProductsAndForce

variable {S : Type*}

/-- Product of forward transition rates `∏ k : Fin m, A (c k) (c (cycleNext k))` around a closed
cycle `c : Fin m → S`. -/
@[expose] noncomputable def cycleForwardProd (A : Matrix S S ℝ) {m : ℕ} [NeZero m]
    (c : Fin m → S) : ℝ :=
  ∏ k : Fin m, A (c k) (c (cycleNext k))

/-- Definitional expansion of `PaperLib.ProbabilityTheory.cycleForwardProd`. -/
theorem cycleForwardProd_def (A : Matrix S S ℝ) {m : ℕ} [NeZero m] (c : Fin m → S) :
    cycleForwardProd A c = ∏ k : Fin m, A (c k) (c (cycleNext k)) := rfl

/-- Product of reverse transition rates `∏ k : Fin m, A (c (cycleNext k)) (c k)` around a closed
cycle `c : Fin m → S`. -/
@[expose] noncomputable def cycleReverseProd (A : Matrix S S ℝ) {m : ℕ} [NeZero m]
    (c : Fin m → S) : ℝ :=
  ∏ k : Fin m, A (c (cycleNext k)) (c k)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.cycleReverseProd`. -/
theorem cycleReverseProd_def (A : Matrix S S ℝ) {m : ℕ} [NeZero m] (c : Fin m → S) :
    cycleReverseProd A c = ∏ k : Fin m, A (c (cycleNext k)) (c k) := rfl

/-- Transposing the matrix swaps forward and reverse cycle products. -/
@[simp, grind =] theorem cycleForwardProd_transpose (A : Matrix S S ℝ) {m : ℕ} [NeZero m]
    (c : Fin m → S) : cycleForwardProd Aᵀ c = cycleReverseProd A c := rfl

/-- Transposing the matrix swaps reverse and forward cycle products. -/
@[simp, grind =] theorem cycleReverseProd_transpose (A : Matrix S S ℝ) {m : ℕ} [NeZero m]
    (c : Fin m → S) : cycleReverseProd Aᵀ c = cycleForwardProd A c := rfl

/-- Along a cycle with `c k ≠ c (cycleNext k)`, `A.offDiagPart` preserves `cycleForwardProd`. -/
theorem cycleForwardProd_offDiagPart [DecidableEq S] (A : Matrix S S ℝ) {m : ℕ} [NeZero m]
    {c : Fin m → S} (hc : ∀ k, c k ≠ c (cycleNext k)) :
    cycleForwardProd A.offDiagPart c = cycleForwardProd A c :=
  Finset.prod_congr rfl fun k _ ↦ offDiagPart_apply_of_ne A (hc k)

/-- Along a cycle with `c k ≠ c (cycleNext k)`, `A.offDiagPart` preserves `cycleReverseProd`. -/
theorem cycleReverseProd_offDiagPart [DecidableEq S] (A : Matrix S S ℝ) {m : ℕ} [NeZero m]
    {c : Fin m → S} (hc : ∀ k, c k ≠ c (cycleNext k)) :
    cycleReverseProd A.offDiagPart c = cycleReverseProd A c :=
  Finset.prod_congr rfl fun k _ ↦ offDiagPart_apply_of_ne A (hc k).symm

/-- Nonnegativity of `PaperLib.ProbabilityTheory.cycleForwardProd` when off-diagonal entries are
nonnegative and consecutive cycle states are distinct. -/
theorem cycleForwardProd_nonneg_of_offDiag {A : Matrix S S ℝ} (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    {m : ℕ} [NeZero m] {c : Fin m → S} (hc : ∀ k, c k ≠ c (cycleNext k)) :
    0 ≤ cycleForwardProd A c :=
  Finset.prod_nonneg fun k _ ↦ hA _ _ (hc k)

/-- Nonnegativity of `PaperLib.ProbabilityTheory.cycleReverseProd` when off-diagonal entries are
nonnegative and consecutive cycle states are distinct. -/
theorem cycleReverseProd_nonneg_of_offDiag {A : Matrix S S ℝ} (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    {m : ℕ} [NeZero m] {c : Fin m → S} (hc : ∀ k, c k ≠ c (cycleNext k)) :
    0 ≤ cycleReverseProd A c :=
  Finset.prod_nonneg fun k _ ↦ hA _ _ (hc k).symm

/-- For a Metzler matrix `A`, `cycleForwardProd A c` is nonnegative when `c k ≠ c (cycleNext k)`. -/
theorem IsMetzler.cycleForwardProd_nonneg {A : Matrix S S ℝ} (hA : A.IsMetzler)
    {m : ℕ} [NeZero m] {c : Fin m → S} (hc : ∀ k, c k ≠ c (cycleNext k)) :
    0 ≤ cycleForwardProd A c :=
  cycleForwardProd_nonneg_of_offDiag (fun _ _ hij ↦ hA.offDiag hij) hc

/-- For a Metzler matrix `A`, `cycleReverseProd A c` is nonnegative when `c k ≠ c (cycleNext k)`. -/
theorem IsMetzler.cycleReverseProd_nonneg {A : Matrix S S ℝ} (hA : A.IsMetzler)
    {m : ℕ} [NeZero m] {c : Fin m → S} (hc : ∀ k, c k ≠ c (cycleNext k)) :
    0 ≤ cycleReverseProd A c :=
  cycleReverseProd_nonneg_of_offDiag (fun _ _ hij ↦ hA.offDiag hij) hc

/-- Strict positivity of `PaperLib.ProbabilityTheory.cycleForwardProd` when all forward steps
along `c` are positive. -/
theorem cycleForwardProd_pos {A : Matrix S S ℝ} {m : ℕ} [NeZero m] {c : Fin m → S}
    (h : ∀ k, 0 < A (c k) (c (cycleNext k))) : 0 < cycleForwardProd A c :=
  Finset.prod_pos fun k _ ↦ h k

/-- Strict positivity of `PaperLib.ProbabilityTheory.cycleReverseProd` when all reverse steps
along `c` are positive. -/
theorem cycleReverseProd_pos {A : Matrix S S ℝ} {m : ℕ} [NeZero m] {c : Fin m → S}
    (h : ∀ k, 0 < A (c (cycleNext k)) (c k)) : 0 < cycleReverseProd A c :=
  Finset.prod_pos fun k _ ↦ h k

/-- When forward steps along `c` are nonnegative, `0 < cycleForwardProd A c` holds iff every
forward transition rate around `c` is strictly positive. -/
theorem cycleForwardProd_pos_iff {A : Matrix S S ℝ} {m : ℕ} [NeZero m] {c : Fin m → S}
    (hnn : ∀ k, 0 ≤ A (c k) (c (cycleNext k))) :
    0 < cycleForwardProd A c ↔ ∀ k, 0 < A (c k) (c (cycleNext k)) :=
  ⟨fun hpos k ↦ lt_of_le_of_ne (hnn k)
    ((Finset.prod_ne_zero_iff.mp hpos.ne') k (Finset.mem_univ k)).symm, cycleForwardProd_pos⟩

/-- When reverse steps along `c` are nonnegative, `0 < cycleReverseProd A c` holds iff every
reverse transition rate around `c` is strictly positive. -/
theorem cycleReverseProd_pos_iff {A : Matrix S S ℝ} {m : ℕ} [NeZero m] {c : Fin m → S}
    (hnn : ∀ k, 0 ≤ A (c (cycleNext k)) (c k)) :
    0 < cycleReverseProd A c ↔ ∀ k, 0 < A (c (cycleNext k)) (c k) :=
  ⟨fun hpos k ↦ lt_of_le_of_ne (hnn k)
    ((Finset.prod_ne_zero_iff.mp hpos.ne') k (Finset.mem_univ k)).symm, cycleReverseProd_pos⟩

/-- Explicit two-step expansion of `PaperLib.ProbabilityTheory.cycleForwardProd` on `Fin 2`. -/
theorem cycleForwardProd_fin_two (A : Matrix S S ℝ) (c : Fin 2 → S) :
    cycleForwardProd A c = A (c 0) (c 1) * A (c 1) (c 0) := by
  rw [cycleForwardProd_def, Fin.prod_univ_two]; rfl

/-- Explicit two-step expansion of `PaperLib.ProbabilityTheory.cycleReverseProd` on `Fin 2`. -/
theorem cycleReverseProd_fin_two (A : Matrix S S ℝ) (c : Fin 2 → S) :
    cycleReverseProd A c = A (c 1) (c 0) * A (c 0) (c 1) := by
  rw [cycleReverseProd_def, Fin.prod_univ_two]; rfl

/-- Explicit three-cycle expansion of `PaperLib.ProbabilityTheory.cycleForwardProd` on `Fin 3`. -/
theorem cycleForwardProd_fin_three (A : Matrix S S ℝ) (c : Fin 3 → S) :
    cycleForwardProd A c = A (c 0) (c 1) * A (c 1) (c 2) * A (c 2) (c 0) := by
  rw [cycleForwardProd_def, Fin.prod_univ_three]; rfl

/-- Explicit three-cycle expansion of `PaperLib.ProbabilityTheory.cycleReverseProd` on `Fin 3`. -/
theorem cycleReverseProd_fin_three (A : Matrix S S ℝ) (c : Fin 3 → S) :
    cycleReverseProd A c = A (c 1) (c 0) * A (c 2) (c 1) * A (c 0) (c 2) := by
  rw [cycleReverseProd_def, Fin.prod_univ_three]; rfl

/-- Explicit four-cycle expansion of `PaperLib.ProbabilityTheory.cycleForwardProd` on `Fin 4`. -/
theorem cycleForwardProd_fin_four (A : Matrix S S ℝ) (c : Fin 4 → S) :
    cycleForwardProd A c = A (c 0) (c 1) * A (c 1) (c 2) * A (c 2) (c 3) * A (c 3) (c 0) := by
  rw [cycleForwardProd_def, Fin.prod_univ_four]; rfl

/-- Explicit four-cycle expansion of `PaperLib.ProbabilityTheory.cycleReverseProd` on `Fin 4`. -/
theorem cycleReverseProd_fin_four (A : Matrix S S ℝ) (c : Fin 4 → S) :
    cycleReverseProd A c = A (c 1) (c 0) * A (c 2) (c 1) * A (c 3) (c 2) * A (c 0) (c 3) := by
  rw [cycleReverseProd_def, Fin.prod_univ_four]; rfl

/-- A real square matrix `A` is **microscopically reversible** if off-diagonal support is symmetric:
for all `i ≠ j`, `0 < A i j ↔ 0 < A j i`. -/
@[expose] def IsMicroscopicallyReversible (A : Matrix S S ℝ) : Prop :=
  ∀ i j : S, i ≠ j → (0 < A i j ↔ 0 < A j i)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.IsMicroscopicallyReversible`. -/
theorem isMicroscopicallyReversible_def (A : Matrix S S ℝ) :
    IsMicroscopicallyReversible A ↔ ∀ i j : S, i ≠ j → (0 < A i j ↔ 0 < A j i) := Iff.rfl

/-- Unfolding equivalence for `PaperLib.ProbabilityTheory.IsMicroscopicallyReversible`. -/
@[grind =] theorem isMicroscopicallyReversible_iff {A : Matrix S S ℝ} :
    IsMicroscopicallyReversible A ↔ ∀ i j : S, i ≠ j → (0 < A i j ↔ 0 < A j i) := Iff.rfl

/-- Off-diagonal positivity equivalence extracted from
`PaperLib.ProbabilityTheory.IsMicroscopicallyReversible`. -/
theorem IsMicroscopicallyReversible.pos_iff {A : Matrix S S ℝ}
    (hA : IsMicroscopicallyReversible A) {i j : S} (hij : i ≠ j) : 0 < A i j ↔ 0 < A j i :=
  hA i j hij

/-- Microscopic reversibility is preserved under matrix transposition. -/
theorem IsMicroscopicallyReversible.transpose {A : Matrix S S ℝ}
    (hA : IsMicroscopicallyReversible A) : IsMicroscopicallyReversible Aᵀ :=
  fun i j hij ↦ hA j i hij.symm

/-- Transposition invariance of `PaperLib.ProbabilityTheory.IsMicroscopicallyReversible`. -/
theorem isMicroscopicallyReversible_transpose_iff (A : Matrix S S ℝ) :
    IsMicroscopicallyReversible Aᵀ ↔ IsMicroscopicallyReversible A :=
  ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Microscopic reversibility depends only on `Matrix.offDiagPart`. -/
theorem isMicroscopicallyReversible_offDiagPart_iff [DecidableEq S] (A : Matrix S S ℝ) :
    IsMicroscopicallyReversible A.offDiagPart ↔ IsMicroscopicallyReversible A :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun hij ↦ by
    rw [offDiagPart_apply_of_ne A hij, offDiagPart_apply_of_ne A hij.symm]

/-- Every symmetric real matrix is microscopically reversible. -/
theorem IsSymm.isMicroscopicallyReversible {A : Matrix S S ℝ} (hA : A.IsSymm) :
    IsMicroscopicallyReversible A :=
  fun i j _ ↦ by rw [hA.apply i j]

/-- Any matrix satisfying detailed balance (`ProbabilityTheory.IsReversibleMeasure`) with respect
to a strictly positive weight vector `π` is automatically microscopically reversible. -/
theorem IsReversibleMeasure.isMicroscopicallyReversible
    {A : Matrix S S ℝ} {π : S → ℝ} (hrev : IsReversibleMeasure A π) (hπ : ∀ i, 0 < π i) :
    IsMicroscopicallyReversible A := fun i j _ ↦ by
  rw [← mul_pos_iff_of_pos_left (hπ i), hrev i j, mul_pos_iff_of_pos_left (hπ j)]

/-- Under microscopic reversibility, strict positivity of `cycleForwardProd A c` along a cycle with
distinct consecutive states is equivalent to strict positivity of `cycleReverseProd A c`. -/
theorem IsMicroscopicallyReversible.cycleForwardProd_pos_iff_cycleReverseProd_pos
    {A : Matrix S S ℝ} (hA : IsMicroscopicallyReversible A) (hoff : ∀ i j, i ≠ j → 0 ≤ A i j)
    {m : ℕ} [NeZero m] {c : Fin m → S} (hc : ∀ k, c k ≠ c (cycleNext k)) :
    0 < cycleForwardProd A c ↔ 0 < cycleReverseProd A c := by
  rw [cycleForwardProd_pos_iff (fun k ↦ hoff _ _ (hc k)),
    cycleReverseProd_pos_iff (fun k ↦ hoff _ _ (hc k).symm)]
  exact forall_congr' fun k ↦ hA.pos_iff (hc k)

/-- Thermodynamic **cycle force** (cycle affinity)
`Real.log (cycleForwardProd A c / cycleReverseProd A c)` around a closed cycle `c : Fin m → S`. -/
@[expose] noncomputable def cycleForce (A : Matrix S S ℝ) {m : ℕ} [NeZero m]
    (c : Fin m → S) : ℝ :=
  Real.log (cycleForwardProd A c / cycleReverseProd A c)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.cycleForce`. -/
theorem cycleForce_def (A : Matrix S S ℝ) {m : ℕ} [NeZero m] (c : Fin m → S) :
    cycleForce A c = Real.log (cycleForwardProd A c / cycleReverseProd A c) := rfl

/-- Difference-of-logarithms expansion of `PaperLib.ProbabilityTheory.cycleForce` when both cycle
products are strictly positive. -/
theorem cycleForce_eq_sub_log {A : Matrix S S ℝ} {m : ℕ} [NeZero m] {c : Fin m → S}
    (hf : 0 < cycleForwardProd A c) (hr : 0 < cycleReverseProd A c) :
    cycleForce A c = Real.log (cycleForwardProd A c) - Real.log (cycleReverseProd A c) :=
  Real.log_div hf.ne' hr.ne'

/-- Sum-of-log-ratios expansion of `PaperLib.ProbabilityTheory.cycleForce` around a cycle whose
forward and reverse transition rates are all strictly positive. -/
theorem cycleForce_eq_sum_log_div {A : Matrix S S ℝ} {m : ℕ} [NeZero m] {c : Fin m → S}
    (hf : ∀ k, 0 < A (c k) (c (cycleNext k))) (hr : ∀ k, 0 < A (c (cycleNext k)) (c k)) :
    cycleForce A c =
      ∑ k : Fin m, Real.log (A (c k) (c (cycleNext k)) / A (c (cycleNext k)) (c k)) := by
  rw [cycleForce_def, cycleForwardProd_def, cycleReverseProd_def, ← Finset.prod_div_distrib,
    Real.log_prod fun k _ ↦ (div_pos (hf k) (hr k)).ne']

/-- Along a cycle with distinct consecutive states, `A.offDiagPart` preserves `cycleForce`. -/
theorem cycleForce_offDiagPart [DecidableEq S] (A : Matrix S S ℝ) {m : ℕ} [NeZero m]
    {c : Fin m → S} (hc : ∀ k, c k ≠ c (cycleNext k)) :
    cycleForce A.offDiagPart c = cycleForce A c := by
  rw [cycleForce_def, cycleForce_def, cycleForwardProd_offDiagPart A hc,
    cycleReverseProd_offDiagPart A hc]

end CycleProductsAndForce

/-! ### 2. Kolmogorov's cycle criterion for irreducible Markov generators -/

section KolmogorovCycleCriterion

/-- **Necessity in Kolmogorov's cycle criterion**: if `A` satisfies detailed balance with respect
to a strictly positive weight vector `π`, then `cycleForwardProd A c = cycleReverseProd A c` for
every closed cycle `c : Fin m → S`. -/
theorem IsReversibleMeasure.cycleForwardProd_eq_cycleReverseProd
    {S : Type*} {A : Matrix S S ℝ} {π : S → ℝ} (hrev : IsReversibleMeasure A π)
    (hπ : ∀ i, 0 < π i) {m : ℕ} [NeZero m] (c : Fin m → S) :
    cycleForwardProd A c = cycleReverseProd A c := by
  have hprod_pos : 0 < ∏ k : Fin m, π (c k) := Finset.prod_pos fun k _ ↦ hπ (c k)
  refine mul_left_cancel₀ hprod_pos.ne' ?_
  calc (∏ k : Fin m, π (c k)) * cycleForwardProd A c
      = ∏ k : Fin m, (π (c k) * A (c k) (c (cycleNext k))) := by
          rw [cycleForwardProd_def, ← Finset.prod_mul_distrib]
    _ = ∏ k : Fin m, (π (c (cycleNext k)) * A (c (cycleNext k)) (c k)) :=
          Finset.prod_congr rfl fun k _ ↦ hrev (c k) (c (cycleNext k))
    _ = (∏ k : Fin m, π (c (cycleNext k))) * cycleReverseProd A c := by
          rw [cycleReverseProd_def, Finset.prod_mul_distrib]
    _ = (∏ k : Fin m, π (c k)) * cycleReverseProd A c := by
          rw [prod_cycleNext (fun k ↦ π (c k))]

private noncomputable def walkForwardProd {S : Type*} (A : Matrix S S ℝ) {r : ℕ}
    (u : Fin (r + 1) → S) : ℝ := ∏ j : Fin r, A (u j.castSucc) (u j.succ)

private noncomputable def walkReverseProd {S : Type*} (A : Matrix S S ℝ) {r : ℕ}
    (u : Fin (r + 1) → S) : ℝ := ∏ j : Fin r, A (u j.succ) (u j.castSucc)

/-- Cross-multiplication identity for any two walks `u` and `v` with matching endpoints under
Kolmogorov's cycle condition, obtained by closing `u` with the reversal of `v`. -/
private lemma walkForwardProd_mul_walkReverseProd_eq {S : Type*} {A : Matrix S S ℝ}
    (hcyc : ∀ (m : ℕ) [NeZero m] (c : Fin m → S), cycleForwardProd A c = cycleReverseProd A c)
    {r s : ℕ} {u : Fin (r + 1) → S} {v : Fin (s + 1) → S}
    (h0 : u 0 = v 0) (hl : u (Fin.last r) = v (Fin.last s)) :
    walkForwardProd A u * walkReverseProd A v = walkReverseProd A u * walkForwardProd A v := by
  by_cases hrs : r + s = 0
  · obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := Nat.add_eq_zero_iff.mp hrs
    simp [walkForwardProd, walkReverseProd]
  have : NeZero (r + s) := ⟨hrs⟩
  let c : Fin (r + s) → S := fun k ↦
    if hk : k.val < r then u ⟨k.val, by omega⟩ else v ⟨r + s - k.val, by omega⟩
  have hc_cast (i : Fin r) :
      c (Fin.castAdd s i) = u i.castSucc ∧ c (cycleNext (Fin.castAdd s i)) = u i.succ := by
    refine ⟨by simp only [c, Fin.val_castAdd, i.isLt, ↓reduceDIte]; rfl, ?_⟩
    by_cases hi : i.val + 1 < r
    · have hmod : (i.val + 1) % (r + s) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [c, cycleNext_def, Fin.val_castAdd, hmod, hi, ↓reduceDIte]; rfl
    · have hir : i.val + 1 = r := by omega
      have hisucc : i.succ = Fin.last r := Fin.ext hir
      by_cases hs0 : s = 0
      · subst hs0
        have hmod : (i.val + 1) % (r + 0) = 0 := by simp [hir]
        have hrpos : 0 < r := by omega
        simp only [c, cycleNext_def, Fin.val_castAdd, hmod, hrpos, ↓reduceDIte]
        exact h0.trans (hl.symm.trans (by rw [hisucc]))
      · have hmod : (i.val + 1) % (r + s) = r := by rw [hir]; exact Nat.mod_eq_of_lt (by omega)
        simp only [c, cycleNext_def, Fin.val_castAdd, hmod, lt_irrefl r, ↓reduceDIte]
        exact (congrArg v (by ext; simp)).trans (hl.symm.trans (by rw [hisucc]))
  have hc_nat (j : Fin s) :
      c (Fin.natAdd r j) = v (Fin.rev j).succ ∧
        c (cycleNext (Fin.natAdd r j)) = v (Fin.rev j).castSucc := by
    have hnot : ¬ r + j.val < r := by omega
    refine ⟨?_, ?_⟩
    · simp only [c, Fin.val_natAdd, hnot, ↓reduceDIte]
      exact congrArg v (by ext; simp only [Fin.val_succ, Fin.val_rev]; omega)
    · by_cases hj : j.val + 1 < s
      · have hmod : (r + j.val + 1) % (r + s) = r + j.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hnot' : ¬ r + j.val + 1 < r := by omega
        simp only [c, cycleNext_def, Fin.val_natAdd, hmod, hnot', ↓reduceDIte]
        exact congrArg v (by ext; simp only [Fin.val_castSucc, Fin.val_rev]; omega)
      · have hrev0 : (Fin.rev j).castSucc = 0 := by
          ext; simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_zero]; omega
        have hmod : (r + j.val + 1) % (r + s) = 0 := by
          rw [show r + j.val + 1 = r + s by omega, Nat.mod_self]
        by_cases hr0 : 0 < r
        · simp only [c, cycleNext_def, Fin.val_natAdd, hmod, hr0, ↓reduceDIte]
          exact h0.trans (by rw [hrev0])
        · have hr_eq : r = 0 := by omega
          subst hr_eq
          simp only [c, cycleNext_def, Fin.val_natAdd, hmod, lt_irrefl (0 : ℕ), ↓reduceDIte]
          exact (congrArg v (by ext; simp)).trans (hl.symm.trans (h0.trans (by rw [hrev0])))
  have hfwd : cycleForwardProd A c = walkForwardProd A u * walkReverseProd A v := by
    rw [cycleForwardProd_def, Fin.prod_univ_add]; congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by rw [(hc_cast i).1, (hc_cast i).2]
    · calc (∏ j : Fin s, A (c (Fin.natAdd r j)) (c (cycleNext (Fin.natAdd r j))))
          = ∏ j : Fin s, A (v (Fin.rev j).succ) (v (Fin.rev j).castSucc) :=
            Finset.prod_congr rfl fun j _ ↦ by rw [(hc_nat j).1, (hc_nat j).2]
        _ = walkReverseProd A v :=
            Equiv.prod_comp Fin.revPerm fun j : Fin s ↦ A (v j.succ) (v j.castSucc)
  have hrev_prod : cycleReverseProd A c = walkReverseProd A u * walkForwardProd A v := by
    rw [cycleReverseProd_def, Fin.prod_univ_add]; congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by rw [(hc_cast i).1, (hc_cast i).2]
    · calc (∏ j : Fin s, A (c (cycleNext (Fin.natAdd r j))) (c (Fin.natAdd r j)))
          = ∏ j : Fin s, A (v (Fin.rev j).castSucc) (v (Fin.rev j).succ) :=
            Finset.prod_congr rfl fun j _ ↦ by rw [(hc_nat j).1, (hc_nat j).2]
        _ = walkForwardProd A v :=
            Equiv.prod_comp Fin.revPerm fun j : Fin s ↦ A (v j.castSucc) (v j.succ)
  rw [← hfwd, ← hrev_prod]; exact hcyc (r + s) c

private lemma pos_of_offDiagPart_pos {S : Type*} [DecidableEq S] {A : Matrix S S ℝ} {x y : S}
    (h : 0 < A.offDiagPart x y) : 0 < A x y := by
  by_cases hxy : x = y
  · subst hxy; simp at h
  · rwa [offDiagPart_apply_of_ne A hxy] at h

section IrreducibleGenerator

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma exists_pos_walk_of_pow_pos {A : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ {r : ℕ} {x y : S}, 0 < (A ^ r) x y →
      ∃ u : Fin (r + 1) → S, u 0 = x ∧ u (Fin.last r) = y ∧
        ∀ j : Fin r, 0 < A (u j.castSucc) (u j.succ)
  | 0, x, y, hpos => by
      have hxy : x = y := by by_contra hne; simp [pow_zero, Matrix.one_apply_ne hne] at hpos
      exact ⟨fun _ ↦ x, rfl, hxy, fun j ↦ j.elim0⟩
  | r + 1, x, y, hpos => by
      rw [pow_succ, Matrix.mul_apply] at hpos
      obtain ⟨z, -, hz_pos⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦
        mul_nonneg (Matrix.pow_apply_nonneg hA r x z) (hA z y)).mp hpos
      have hAr_pos : 0 < (A ^ r) x z := by
        by_contra! hle; rw [le_antisymm hle (Matrix.pow_apply_nonneg hA r x z), zero_mul] at hz_pos
        exact lt_irrefl 0 hz_pos
      have hAz_pos : 0 < A z y := by
        by_contra! hle; rw [le_antisymm hle (hA z y), mul_zero] at hz_pos
        exact lt_irrefl 0 hz_pos
      obtain ⟨u, hu0, hul, hustep⟩ := exists_pos_walk_of_pow_pos hA hAr_pos
      refine ⟨Fin.snoc u y, by simpa using hu0, by simp, fun j ↦ j.lastCases ?_ fun i ↦ ?_⟩
      · rw [Fin.snoc_castSucc, hul, Fin.succ_last, Fin.snoc_last]; exact hAz_pos
      · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hustep i

/-- If an irreducible finite-state Markov generator `Q` satisfies Kolmogorov's cycle product
equality on all closed cycles, then `Q` is microscopically reversible. -/
theorem IsMarkovGenerator.isMicroscopicallyReversible_of_cycleForwardProd_eq
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible)
    (hcyc : ∀ (m : ℕ) [NeZero m] (c : Fin m → S), cycleForwardProd Q c = cycleReverseProd Q c) :
    IsMicroscopicallyReversible Q := by
  have haux : ∀ {a b : S}, a ≠ b → 0 < Q a b → 0 < Q b a := by
    intro a b hab hQab
    obtain ⟨r, -, hr_pos⟩ := (isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr b a
    obtain ⟨v, hv0, hvl, hvstep⟩ := exists_pos_walk_of_pow_pos hIrr.nonneg hr_pos
    have hfpos : 0 < cycleForwardProd Q v := cycleForwardProd_pos fun k ↦ k.lastCases
      (by rw [cycleNext_last, hvl, hv0]; exact hQab)
      (fun j ↦ by rw [cycleNext_castSucc]; exact pos_of_offDiagPart_pos (hvstep j))
    have hrpos : 0 < cycleReverseProd Q v := by rwa [← hcyc (r + 1) v]
    have hne : Q (v (cycleNext (Fin.last r))) (v (Fin.last r)) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hrpos.ne') (Fin.last r) (Finset.mem_univ _)
    rw [cycleNext_last, hv0, hvl] at hne
    exact lt_of_le_of_ne (hQ.offDiag hab.symm) hne.symm
  exact fun i j hij ↦ ⟨haux hij, haux hij.symm⟩

/-- **Kolmogorov's cycle criterion for irreducible finite-state Markov generators** (existence
form): on a nonempty finite state space, an irreducible Markov generator `Q` admits a reversible
stationary probability distribution if and only if `cycleForwardProd Q c = cycleReverseProd Q c`
for every closed cycle `c : Fin m → S`. -/
theorem IsMarkovGenerator.exists_isReversibleMeasure_iff_cycleForwardProd_eq [Nonempty S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) :
    (∃ π : S → ℝ, IsProbDist π ∧ π ᵥ* Q = 0 ∧ IsReversibleMeasure Q π) ↔
      ∀ (m : ℕ) [NeZero m] (c : Fin m → S), cycleForwardProd Q c = cycleReverseProd Q c := by
  constructor
  · rintro ⟨π, hπ_prob, hπ_stat, hrev⟩ m _ c
    exact IsReversibleMeasure.cycleForwardProd_eq_cycleReverseProd hrev
      (hQ.pos_of_isStationary_isProbDist_of_isIrreducible hIrr hπ_prob hπ_stat) c
  · intro hcyc
    have hmicro : IsMicroscopicallyReversible Q :=
      IsMarkovGenerator.isMicroscopicallyReversible_of_cycleForwardProd_eq hQ hIrr hcyc
    obtain ⟨x₀⟩ := ‹Nonempty S›
    have hex_walk (x : S) : ∃ (r : ℕ) (u : Fin (r + 1) → S),
        u 0 = x₀ ∧ u (Fin.last r) = x ∧
          ∀ j : Fin r, 0 < Q.offDiagPart (u j.castSucc) (u j.succ) := by
      obtain ⟨r, -, hr_pos⟩ := (isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr x₀ x
      obtain ⟨u, hu0, hul, hustep⟩ := exists_pos_walk_of_pow_pos hIrr.nonneg hr_pos
      exact ⟨r, u, hu0, hul, hustep⟩
    choose rFn uFn hu0 hul hustep using hex_walk
    have hwalk_fwd_pos (x : S) : 0 < walkForwardProd Q (uFn x) :=
      Finset.prod_pos fun j _ ↦ pos_of_offDiagPart_pos (hustep x j)
    have hwalk_rev_pos (x : S) : 0 < walkReverseProd Q (uFn x) := Finset.prod_pos fun j _ ↦ by
      have hoff := hustep x j
      have hne : uFn x j.castSucc ≠ uFn x j.succ := fun heq ↦ by
        rw [heq, offDiagPart_apply_diag] at hoff; exact lt_irrefl 0 hoff
      exact (hmicro.pos_iff hne).mp (pos_of_offDiagPart_pos hoff)
    let w : S → ℝ := fun x ↦ walkForwardProd Q (uFn x) / walkReverseProd Q (uFn x)
    have hw_pos (x : S) : 0 < w x := div_pos (hwalk_fwd_pos x) (hwalk_rev_pos x)
    have hw_eq {x : S} {s : ℕ} {v : Fin (s + 1) → S} (hv0 : v 0 = x₀) (hvl : v (Fin.last s) = x)
        (hrev_ne : walkReverseProd Q v ≠ 0) :
        w x = walkForwardProd Q v / walkReverseProd Q v := by
      rw [div_eq_div_iff (hwalk_rev_pos x).ne' hrev_ne, mul_comm (walkForwardProd Q v)]
      exact walkForwardProd_mul_walkReverseProd_eq hcyc ((hu0 x).trans hv0.symm)
        ((hul x).trans hvl.symm)
    have hw_bal (x y : S) : w x * Q x y = w y * Q y x := by
      by_cases hxy : x = y
      · subst hxy; rfl
      by_cases hQxy : Q x y = 0
      · have hQyx : Q y x = 0 := by
          by_contra hne
          have hpos_yx : 0 < Q y x := lt_of_le_of_ne (hQ.offDiag (Ne.symm hxy)) (Ne.symm hne)
          exact ((hmicro.pos_iff (Ne.symm hxy)).mp hpos_yx).ne' hQxy
        rw [hQxy, hQyx, mul_zero, mul_zero]
      · have hpos_xy : 0 < Q x y := lt_of_le_of_ne (hQ.offDiag hxy) (Ne.symm hQxy)
        have hpos_yx : 0 < Q y x := (hmicro.pos_iff hxy).mp hpos_xy
        let v : Fin (rFn x + 2) → S := Fin.snoc (uFn x) y
        have hv0 : v 0 = x₀ := by simpa [v] using hu0 x
        have hvl : v (Fin.last (rFn x + 1)) = y := by simp [v]
        have hv_fwd : walkForwardProd Q v = walkForwardProd Q (uFn x) * Q x y := by
          rw [walkForwardProd, Fin.prod_univ_castSucc]; congr 1
          · exact Finset.prod_congr rfl fun j _ ↦ by
              simp only [v, Fin.snoc_castSucc, Fin.succ_castSucc]
          · simp only [v, Fin.snoc_castSucc, hul x, Fin.succ_last, Fin.snoc_last]
        have hv_rev : walkReverseProd Q v = walkReverseProd Q (uFn x) * Q y x := by
          rw [walkReverseProd, Fin.prod_univ_castSucc]; congr 1
          · exact Finset.prod_congr rfl fun j _ ↦ by
              simp only [v, Fin.snoc_castSucc, Fin.succ_castSucc]
          · simp only [v, Fin.snoc_castSucc, hul x, Fin.succ_last, Fin.snoc_last]
        have hv_rev_ne : walkReverseProd Q v ≠ 0 :=
          hv_rev ▸ mul_ne_zero (hwalk_rev_pos x).ne' hpos_yx.ne'
        have hwy := hw_eq hv0 hvl hv_rev_ne
        rw [hv_fwd, hv_rev] at hwy
        calc w x * Q x y = (walkForwardProd Q (uFn x) / walkReverseProd Q (uFn x)) * Q x y := rfl
          _ = ((walkForwardProd Q (uFn x) * Q x y) /
                (walkReverseProd Q (uFn x) * Q y x)) * Q y x := by
                have hden : walkReverseProd Q (uFn x) ≠ 0 := (hwalk_rev_pos x).ne'
                have hyx : Q y x ≠ 0 := hpos_yx.ne'
                field_simp [hden, hyx]
          _ = w y * Q y x := by rw [← hwy]
    let Z : ℝ := ∑ x : S, w x
    have hZ_pos : 0 < Z := Finset.sum_pos (fun x _ ↦ hw_pos x) Finset.univ_nonempty
    let π : S → ℝ := fun x ↦ w x / Z
    have hπ_prob : IsProbDist π := ⟨fun x ↦ (div_pos (hw_pos x) hZ_pos).le, by
      simp only [π, ← Finset.sum_div]; exact div_self hZ_pos.ne'⟩
    have hrev : IsReversibleMeasure Q π := fun x y ↦ by simp [π, div_mul_eq_mul_div, hw_bal x y]
    exact ⟨π, hπ_prob, hrev.vecMul_eq_zero hQ, hrev⟩

/-- **Kolmogorov's cycle criterion for the stationary distribution** of an irreducible finite-state
Markov generator: for any stationary probability distribution `π` (`IsProbDist π` and
`π ᵥ* Q = 0`), `IsReversibleMeasure Q π` holds if and only if
`cycleForwardProd Q c = cycleReverseProd Q c` for every closed cycle `c : Fin m → S`. -/
theorem IsMarkovGenerator.isReversibleMeasure_iff_cycleForwardProd_eq
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : π ᵥ* Q = 0) :
    IsReversibleMeasure Q π ↔
      ∀ (m : ℕ) [NeZero m] (c : Fin m → S), cycleForwardProd Q c = cycleReverseProd Q c := by
  have : Nonempty S := hπ_prob.nonempty
  refine ⟨fun hrev m _ c ↦ IsReversibleMeasure.cycleForwardProd_eq_cycleReverseProd hrev
    (hQ.pos_of_isStationary_isProbDist_of_isIrreducible hIrr hπ_prob hπ_stat) c, fun hcyc ↦ ?_⟩
  obtain ⟨π₀, hπ₀_prob, hπ₀_stat, hrev₀⟩ :=
    (IsMarkovGenerator.exists_isReversibleMeasure_iff_cycleForwardProd_eq hQ hIrr).mpr hcyc
  rwa [hQ.eq_of_vecMul_eq_zero_of_isIrreducible hIrr hπ_stat hπ₀_stat
    hπ_prob.sum_eq_one hπ₀_prob.sum_eq_one]

end IrreducibleGenerator

end KolmogorovCycleCriterion

/-! ### 3. Cycle-force properties, reversal antisymmetry, and row-scaling invariance -/

section CycleForceProperties

variable {S : Type*}

/-- Whenever forward and reverse cycle products agree along `c`, `cycleForce A c = 0`. -/
theorem cycleForce_eq_zero_of_cycleForwardProd_eq {A : Matrix S S ℝ} {m : ℕ} [NeZero m]
    {c : Fin m → S} (h : cycleForwardProd A c = cycleReverseProd A c) :
    cycleForce A c = 0 := by
  rw [cycleForce_def, h]
  by_cases hz : cycleReverseProd A c = 0 <;> [simp [hz]; simp [div_self hz]]

/-- Under detailed balance (`ProbabilityTheory.IsReversibleMeasure`) with strictly positive weights
`π`, every thermodynamic cycle force `cycleForce A c` equals `0`. -/
theorem IsReversibleMeasure.cycleForce_eq_zero
    {A : Matrix S S ℝ} {π : S → ℝ} (hrev : IsReversibleMeasure A π) (hπ : ∀ i, 0 < π i)
    {m : ℕ} [NeZero m] (c : Fin m → S) : cycleForce A c = 0 :=
  cycleForce_eq_zero_of_cycleForwardProd_eq
    (IsReversibleMeasure.cycleForwardProd_eq_cycleReverseProd hrev hπ c)

/-- Reversed closed cycle `k ↦ c (m - 1 - k)` on `Fin m`. -/
@[expose] def revCycle {m : ℕ} (c : Fin m → S) : Fin m → S := fun k ↦ c ⟨m - 1 - k.val, by omega⟩

/-- Definitional expansion of `PaperLib.ProbabilityTheory.revCycle`. -/
theorem revCycle_def {m : ℕ} (c : Fin m → S) :
    revCycle c = fun k ↦ c ⟨m - 1 - k.val, by omega⟩ := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.revCycle`. -/
@[simp, grind =] theorem revCycle_apply {m : ℕ} (c : Fin m → S) (k : Fin m) :
    revCycle c k = c ⟨m - 1 - k.val, by omega⟩ := rfl

/-- Reversing a closed cycle twice recovers the original cycle. -/
@[simp, grind =] theorem revCycle_revCycle {m : ℕ} (c : Fin m → S) :
    revCycle (revCycle c) = c := by
  ext k; simp only [revCycle_apply]; congr 1; ext; dsimp only; have := k.isLt; omega

/-- Reversing a closed cycle swaps the forward product into the reverse product. -/
theorem cycleForwardProd_revCycle (A : Matrix S S ℝ) {m : ℕ} [NeZero m] (c : Fin m → S) :
    cycleForwardProd A (revCycle c) = cycleReverseProd A c := by
  let revIdx : Fin m ≃ Fin m :=
    ⟨fun k ↦ ⟨m - 1 - k.val, by omega⟩, fun k ↦ ⟨m - 1 - k.val, by omega⟩,
      fun k ↦ by ext; dsimp only; omega, fun k ↦ by ext; dsimp only; omega⟩
  let e : Fin m ≃ Fin m := (cycleNextEquiv m).trans revIdx
  have he_next (k : Fin m) : cycleNext (e k) = revIdx k := by
    ext; simp only [e, revIdx, Equiv.trans_apply, cycleNextEquiv_apply, val_cycleNext,
      Equiv.coe_fn_mk]
    have hk := k.isLt
    by_cases hlast : k.val + 1 = m
    · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.sub_add_cancel (NeZero.pos m), Nat.mod_self]; omega
    · have hmod : (k.val + 1) % m = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod, show m - 1 - (k.val + 1) + 1 = m - 1 - k.val by omega,
        Nat.mod_eq_of_lt (by omega)]
  calc cycleForwardProd A (revCycle c)
      = ∏ k : Fin m, A (c (cycleNext (e k))) (c (e k)) :=
          Finset.prod_congr rfl fun k _ ↦ by rw [he_next k]; rfl
    _ = cycleReverseProd A c := Equiv.prod_comp e fun j ↦ A (c (cycleNext j)) (c j)

/-- Reversing a closed cycle swaps the reverse product into the forward product. -/
theorem cycleReverseProd_revCycle (A : Matrix S S ℝ) {m : ℕ} [NeZero m] (c : Fin m → S) :
    cycleReverseProd A (revCycle c) = cycleForwardProd A c :=
  cycleForwardProd_revCycle Aᵀ c

/-- **Cycle-reversal antisymmetry**: when both forward and reverse cycle products are strictly
positive, reversing the cycle negates `PaperLib.ProbabilityTheory.cycleForce`. -/
theorem cycleForce_revCycle (A : Matrix S S ℝ) {m : ℕ} [NeZero m] {c : Fin m → S}
    (hf : 0 < cycleForwardProd A c) (hr : 0 < cycleReverseProd A c) :
    cycleForce A (revCycle c) = -cycleForce A c := by
  rw [cycleForce_def, cycleForce_def, cycleForwardProd_revCycle, cycleReverseProd_revCycle,
    Real.log_div hr.ne' hf.ne', Real.log_div hf.ne' hr.ne']
  ring

/-- Forward cycle product of `(i, j) ↦ A.offDiagPart i j / q i` when `c k ≠ c (cycleNext k)`. -/
theorem cycleForwardProd_offDiagPart_div [DecidableEq S] (A : Matrix S S ℝ) (q : S → ℝ)
    {m : ℕ} [NeZero m] {c : Fin m → S} (hc : ∀ k : Fin m, c k ≠ c (cycleNext k)) :
    cycleForwardProd (Matrix.of fun i j ↦ A.offDiagPart i j / q i) c =
      cycleForwardProd A c / ∏ k : Fin m, q (c k) := by
  rw [cycleForwardProd_def, cycleForwardProd_def, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [Matrix.of_apply, offDiagPart_apply_of_ne A (hc k)]

/-- Reverse cycle product of `(i, j) ↦ A.offDiagPart i j / q i` when `c k ≠ c (cycleNext k)`. -/
theorem cycleReverseProd_offDiagPart_div [DecidableEq S] (A : Matrix S S ℝ) (q : S → ℝ)
    {m : ℕ} [NeZero m] {c : Fin m → S} (hc : ∀ k : Fin m, c k ≠ c (cycleNext k)) :
    cycleReverseProd (Matrix.of fun i j ↦ A.offDiagPart i j / q i) c =
      cycleReverseProd A c / ∏ k : Fin m, q (c k) := by
  rw [cycleReverseProd_def, cycleReverseProd_def, ← prod_cycleNext (fun k ↦ q (c k)),
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [Matrix.of_apply, offDiagPart_apply_of_ne A (hc k).symm]

/-- **Row-scaling invariance of forward-to-reverse cycle product ratios**: dividing `A.offDiagPart`
row-wise by any strictly positive weight function `q : S → ℝ` leaves the ratio
`cycleForwardProd / cycleReverseProd` unchanged along any cycle with `c k ≠ c (cycleNext k)`. -/
theorem cycleForwardProd_offDiagPart_div_div_cycleReverseProd [DecidableEq S]
    (A : Matrix S S ℝ) {q : S → ℝ} (hq : ∀ i, 0 < q i) {m : ℕ} [NeZero m]
    {c : Fin m → S} (hc : ∀ k : Fin m, c k ≠ c (cycleNext k)) :
    cycleForwardProd (Matrix.of fun i j ↦ A.offDiagPart i j / q i) c /
        cycleReverseProd (Matrix.of fun i j ↦ A.offDiagPart i j / q i) c =
      cycleForwardProd A c / cycleReverseProd A c := by
  rw [cycleForwardProd_offDiagPart_div A q hc, cycleReverseProd_offDiagPart_div A q hc,
    div_div_div_cancel_right₀ (Finset.prod_pos fun k _ ↦ hq (c k)).ne']

/-- **Row-scaling invariance of cycle forces under off-diagonal row normalization**: for any real
matrix `A`, strictly positive `q : S → ℝ`, and cycle `c` with `c k ≠ c (cycleNext k)`,
`Matrix.of (fun i j ↦ A.offDiagPart i j / q i)` has the exact same cycle force as `A`. -/
theorem cycleForce_offDiagPart_div_eq [DecidableEq S] (A : Matrix S S ℝ) {q : S → ℝ}
    (hq : ∀ i, 0 < q i) {m : ℕ} [NeZero m] {c : Fin m → S}
    (hc : ∀ k : Fin m, c k ≠ c (cycleNext k)) :
    cycleForce (Matrix.of fun i j ↦ A.offDiagPart i j / q i) c = cycleForce A c := by
  rw [cycleForce_def, cycleForce_def, cycleForwardProd_offDiagPart_div_div_cycleReverseProd A hq hc]

/-- General off-diagonal row-scaling invariance of cycle product ratios: if `Q i j = P i j * q i`
for all `i ≠ j` and `0 < q i` for all `i`, then `Q` and `P` have identical cycle product ratios
along every cycle with `c k ≠ c (cycleNext k)`. -/
theorem cycleForwardProd_div_cycleReverseProd_eq_of_offDiag_mul
    {Q P : Matrix S S ℝ} {q : S → ℝ} (hQP : ∀ i j, i ≠ j → Q i j = P i j * q i)
    (hq : ∀ i, 0 < q i) {m : ℕ} [NeZero m] {c : Fin m → S}
    (hc : ∀ k : Fin m, c k ≠ c (cycleNext k)) :
    cycleForwardProd Q c / cycleReverseProd Q c =
      cycleForwardProd P c / cycleReverseProd P c := by
  have hfwd : cycleForwardProd Q c = cycleForwardProd P c * ∏ k : Fin m, q (c k) := by
    rw [cycleForwardProd_def, cycleForwardProd_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ hQP _ _ (hc k)
  have hrev : cycleReverseProd Q c = cycleReverseProd P c * ∏ k : Fin m, q (c k) := by
    rw [cycleReverseProd_def, cycleReverseProd_def, ← prod_cycleNext (fun k ↦ q (c k)),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ hQP _ _ (hc k).symm
  rw [hfwd, hrev, mul_div_mul_right _ _ (Finset.prod_pos fun k _ ↦ hq (c k)).ne']

/-- General off-diagonal row-scaling invariance of `PaperLib.ProbabilityTheory.cycleForce`: if
`Q i j = P i j * q i` for all `i ≠ j` and `0 < q i` for all `i`, then
`cycleForce Q c = cycleForce P c` along every cycle with `c k ≠ c (cycleNext k)`. -/
theorem cycleForce_eq_of_offDiag_mul {Q P : Matrix S S ℝ} {q : S → ℝ}
    (hQP : ∀ i j, i ≠ j → Q i j = P i j * q i) (hq : ∀ i, 0 < q i)
    {m : ℕ} [NeZero m] {c : Fin m → S} (hc : ∀ k : Fin m, c k ≠ c (cycleNext k)) :
    cycleForce Q c = cycleForce P c := by
  rw [cycleForce_def, cycleForce_def,
    cycleForwardProd_div_cycleReverseProd_eq_of_offDiag_mul hQP hq hc]

/-- **Row-scaling invariance of cycle forces under piecewise generator construction**: replacing the
diagonal by `d` and scaling off-diagonal rows by `q > 0` leaves
`PaperLib.ProbabilityTheory.cycleForce` unchanged along any cycle with `c k ≠ c (cycleNext k)`. -/
theorem cycleForce_ite_mul_eq [DecidableEq S] (P : Matrix S S ℝ) (d : S → ℝ) {q : S → ℝ}
    (hq : ∀ i, 0 < q i) {m : ℕ} [NeZero m] {c : Fin m → S}
    (hc : ∀ k : Fin m, c k ≠ c (cycleNext k)) :
    cycleForce (Matrix.of fun i j ↦ if i = j then d i else P i j * q i) c = cycleForce P c :=
  cycleForce_eq_of_offDiag_mul (fun i j hij ↦ by simp [hij]) hq hc

end CycleForceProperties

/-! ### 4. Concrete three-state reversible and nonreversible witnesses -/

section FinThreeWitnesses

/-- Canonical unit-rate symmetric Markov generator on `Fin 3` (`-2` on the diagonal and `1` off the
diagonal). -/
@[expose] def symmGeneratorFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then -2 else 1

/-- Definitional expansion of `PaperLib.ProbabilityTheory.symmGeneratorFinThree`. -/
theorem symmGeneratorFinThree_def :
    symmGeneratorFinThree = Matrix.of fun i j : Fin 3 ↦ if i = j then -2 else 1 := rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.symmGeneratorFinThree`. -/
theorem symmGeneratorFinThree_apply (i j : Fin 3) :
    symmGeneratorFinThree i j = if i = j then -2 else 1 := rfl

/-- Diagonal entries of `PaperLib.ProbabilityTheory.symmGeneratorFinThree` equal `-2`. -/
@[simp, grind =] theorem symmGeneratorFinThree_diag (i : Fin 3) :
    symmGeneratorFinThree i i = -2 := by simp [symmGeneratorFinThree_apply]

/-- Off-diagonal entries (`i ≠ j`) of `PaperLib.ProbabilityTheory.symmGeneratorFinThree` equal
`1`. -/
@[simp, grind =] theorem symmGeneratorFinThree_of_ne {i j : Fin 3} (hij : i ≠ j) :
    symmGeneratorFinThree i j = 1 := by simp [symmGeneratorFinThree_apply, hij]

/-- `PaperLib.ProbabilityTheory.symmGeneratorFinThree` is a valid Markov generator. -/
theorem isMarkovGenerator_symmGeneratorFinThree : symmGeneratorFinThree.IsMarkovGenerator := by
  rw [isMarkovGenerator_iff, isMetzler_iff]
  refine ⟨fun i j hij ↦ by simp [hij], fun i ↦ ?_⟩
  fin_cases i <;> simp [Fin.sum_univ_three, symmGeneratorFinThree_apply] <;> norm_num

/-- `PaperLib.ProbabilityTheory.symmGeneratorFinThree.offDiagPart` is irreducible. -/
theorem isIrreducible_offDiagPart_symmGeneratorFinThree :
    symmGeneratorFinThree.offDiagPart.IsIrreducible := by
  have hnn : ∀ i j : Fin 3, 0 ≤ symmGeneratorFinThree.offDiagPart i j := fun i j ↦ by
    by_cases hij : i = j <;> simp [hij]
  refine (isIrreducible_iff_exists_pow_pos hnn).mpr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; refine ⟨2, by norm_num, ?_⟩
    fin_cases i <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  · exact ⟨1, by norm_num, by simp [hij]⟩

/-- `PaperLib.ProbabilityTheory.symmGeneratorFinThree` is microscopically reversible. -/
theorem isMicroscopicallyReversible_symmGeneratorFinThree :
    IsMicroscopicallyReversible symmGeneratorFinThree := fun i j hij ↦ by simp [hij, hij.symm]

/-- `PaperLib.ProbabilityTheory.symmGeneratorFinThree` is reversible with respect to the uniform
distribution `fun _ ↦ 1 / 3` on `Fin 3`. -/
theorem isReversibleMeasure_symmGeneratorFinThree :
    IsReversibleMeasure symmGeneratorFinThree (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := fun i j ↦ by
  by_cases hij : i = j <;> [subst hij; simp [hij, Ne.symm hij]]; rfl

/-- Every closed cycle on `Fin 3` has zero cycle force under
`PaperLib.ProbabilityTheory.symmGeneratorFinThree`. -/
theorem cycleForce_symmGeneratorFinThree (m : ℕ) [NeZero m] (c : Fin m → Fin 3) :
    cycleForce symmGeneratorFinThree c = 0 :=
  IsReversibleMeasure.cycleForce_eq_zero isReversibleMeasure_symmGeneratorFinThree
    (fun _ ↦ by norm_num) c

/-- Biased three-cycle Markov generator on `Fin 3` with forward rate `2` along `0 → 1 → 2 → 0`,
reverse rate `1` along `0 → 2 → 1 → 0`, and diagonal `-3`. -/
@[expose] def biasedCycleGeneratorFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then -3 else if j = cycleNext i then 2 else 1

/-- Definitional expansion of `PaperLib.ProbabilityTheory.biasedCycleGeneratorFinThree`. -/
theorem biasedCycleGeneratorFinThree_def :
    biasedCycleGeneratorFinThree =
      Matrix.of fun i j : Fin 3 ↦ if i = j then -3 else if j = cycleNext i then 2 else 1 := rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.biasedCycleGeneratorFinThree`. -/
theorem biasedCycleGeneratorFinThree_apply (i j : Fin 3) :
    biasedCycleGeneratorFinThree i j =
      if i = j then -3 else if j = cycleNext i then 2 else 1 := rfl

/-- Diagonal entries of `PaperLib.ProbabilityTheory.biasedCycleGeneratorFinThree` equal `-3`. -/
@[simp, grind =] theorem biasedCycleGeneratorFinThree_diag (i : Fin 3) :
    biasedCycleGeneratorFinThree i i = -3 := by simp [biasedCycleGeneratorFinThree_apply]

/-- Forward cyclic transitions `i → cycleNext i` of
`PaperLib.ProbabilityTheory.biasedCycleGeneratorFinThree` have rate `2`. -/
theorem biasedCycleGeneratorFinThree_cycleNext (i : Fin 3) :
    biasedCycleGeneratorFinThree i (cycleNext i) = 2 := by
  have hne : i ≠ cycleNext i := (cycleNext_ne_self (by norm_num) i).symm
  simp [biasedCycleGeneratorFinThree_apply, hne]

/-- Reverse cyclic transitions `cycleNext i → i` of
`PaperLib.ProbabilityTheory.biasedCycleGeneratorFinThree` have rate `1`. -/
theorem biasedCycleGeneratorFinThree_cycleNext_left (i : Fin 3) :
    biasedCycleGeneratorFinThree (cycleNext i) i = 1 := by
  fin_cases i <;> simp [biasedCycleGeneratorFinThree_apply, cycleNext_def]

/-- `PaperLib.ProbabilityTheory.biasedCycleGeneratorFinThree` is a valid Markov generator. -/
theorem isMarkovGenerator_biasedCycleGeneratorFinThree :
    biasedCycleGeneratorFinThree.IsMarkovGenerator := by
  rw [isMarkovGenerator_iff, isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [biasedCycleGeneratorFinThree_apply, hij, ↓reduceIte]; split_ifs <;> norm_num
  · fin_cases i <;>
      simp [Fin.sum_univ_three, biasedCycleGeneratorFinThree_apply, cycleNext_def] <;> norm_num

/-- `PaperLib.ProbabilityTheory.biasedCycleGeneratorFinThree.offDiagPart` is irreducible. -/
theorem isIrreducible_offDiagPart_biasedCycleGeneratorFinThree :
    biasedCycleGeneratorFinThree.offDiagPart.IsIrreducible := by
  have hnn : ∀ i j : Fin 3, 0 ≤ biasedCycleGeneratorFinThree.offDiagPart i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · rw [offDiagPart_apply_of_ne _ hij, biasedCycleGeneratorFinThree_apply]; split_ifs <;> norm_num
  refine (isIrreducible_iff_exists_pow_pos hnn).mpr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; refine ⟨2, by norm_num, ?_⟩
    fin_cases i <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three,
        biasedCycleGeneratorFinThree_apply, cycleNext_def]
  · refine ⟨1, by norm_num, ?_⟩
    rw [pow_one, offDiagPart_apply_of_ne _ hij, biasedCycleGeneratorFinThree_apply]
    split_ifs <;> norm_num

/-- `PaperLib.ProbabilityTheory.biasedCycleGeneratorFinThree` is microscopically reversible since
every off-diagonal entry is strictly positive (`1` or `2`). -/
theorem isMicroscopicallyReversible_biasedCycleGeneratorFinThree :
    IsMicroscopicallyReversible biasedCycleGeneratorFinThree := by
  intro i j hij
  have hpos {a b : Fin 3} (hab : a ≠ b) : 0 < biasedCycleGeneratorFinThree a b := by
    simp only [biasedCycleGeneratorFinThree_apply, hab, ↓reduceIte]; split_ifs <;> norm_num
  exact ⟨fun _ ↦ hpos hij.symm, fun _ ↦ hpos hij⟩

/-- Forward rate product around `0 → 1 → 2 → 0` for
`PaperLib.ProbabilityTheory.biasedCycleGeneratorFinThree` is `8`. -/
theorem cycleForwardProd_biasedCycleGeneratorFinThree_id :
    cycleForwardProd biasedCycleGeneratorFinThree id = 8 := by
  rw [cycleForwardProd_fin_three]
  simp only [id_eq, biasedCycleGeneratorFinThree_apply, cycleNext_def]; norm_num

/-- Reverse rate product around `0 → 1 → 2 → 0` for
`PaperLib.ProbabilityTheory.biasedCycleGeneratorFinThree` is `1`. -/
theorem cycleReverseProd_biasedCycleGeneratorFinThree_id :
    cycleReverseProd biasedCycleGeneratorFinThree id = 1 := by
  rw [cycleReverseProd_fin_three]
  simp only [id_eq, biasedCycleGeneratorFinThree_apply, cycleNext_def]; norm_num

/-- The standard cycle `0 → 1 → 2 → 0` (`id : Fin 3 → Fin 3`) of
`PaperLib.ProbabilityTheory.biasedCycleGeneratorFinThree` has thermodynamic cycle force
`3 * Real.log 2`. -/
theorem cycleForce_biasedCycleGeneratorFinThree_id :
    cycleForce biasedCycleGeneratorFinThree id = 3 * Real.log 2 := by
  rw [cycleForce_def, cycleForwardProd_biasedCycleGeneratorFinThree_id,
    cycleReverseProd_biasedCycleGeneratorFinThree_id, div_one,
    show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
  norm_num

/-- The cycle force of `PaperLib.ProbabilityTheory.biasedCycleGeneratorFinThree` around
`0 → 1 → 2 → 0` is nonzero. -/
theorem cycleForce_biasedCycleGeneratorFinThree_id_ne_zero :
    cycleForce biasedCycleGeneratorFinThree id ≠ 0 := by
  rw [cycleForce_biasedCycleGeneratorFinThree_id]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- By Kolmogorov's cycle criterion, `PaperLib.ProbabilityTheory.biasedCycleGeneratorFinThree`
admits no reversible stationary probability distribution on `Fin 3`. -/
theorem not_exists_isReversibleMeasure_biasedCycleGeneratorFinThree :
    ¬ ∃ π : Fin 3 → ℝ, IsProbDist π ∧ π ᵥ* biasedCycleGeneratorFinThree = 0 ∧
        IsReversibleMeasure biasedCycleGeneratorFinThree π := by
  have hiff := IsMarkovGenerator.exists_isReversibleMeasure_iff_cycleForwardProd_eq
    isMarkovGenerator_biasedCycleGeneratorFinThree
    isIrreducible_offDiagPart_biasedCycleGeneratorFinThree
  rw [hiff]; intro hcyc; have hid := hcyc 3 id
  rw [cycleForwardProd_biasedCycleGeneratorFinThree_id,
    cycleReverseProd_biasedCycleGeneratorFinThree_id] at hid
  norm_num at hid

/-- Concrete `Fin 3` benchmark separating microscopic reversibility from detailed balance:
`PaperLib.ProbabilityTheory.biasedCycleGeneratorFinThree` is an irreducible microscopically
reversible Markov generator whose cycle force on `id` is `3 * Real.log 2 ≠ 0` and which admits no
reversible stationary probability distribution. -/
theorem exists_microscopicallyReversible_not_reversible_fin_three :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
      Q.IsMarkovGenerator ∧ Q.offDiagPart.IsIrreducible ∧ IsMicroscopicallyReversible Q ∧
        cycleForce Q id = 3 * Real.log 2 ∧ cycleForce Q id ≠ 0 ∧
        ¬ ∃ π : Fin 3 → ℝ, IsProbDist π ∧ π ᵥ* Q = 0 ∧ IsReversibleMeasure Q π :=
  ⟨biasedCycleGeneratorFinThree, isMarkovGenerator_biasedCycleGeneratorFinThree,
    isIrreducible_offDiagPart_biasedCycleGeneratorFinThree,
    isMicroscopicallyReversible_biasedCycleGeneratorFinThree,
    cycleForce_biasedCycleGeneratorFinThree_id, cycleForce_biasedCycleGeneratorFinThree_id_ne_zero,
    not_exists_isReversibleMeasure_biasedCycleGeneratorFinThree⟩

end FinThreeWitnesses

end PaperLib.ProbabilityTheory
