module

public import PaperLib.AlgebraicGeometry.DuVal.CartanInverse

/-!
# Iterated Partial Crepant Resolutions and Mumford Pullbacks of Type-`A` Du Val Chains

On the minimal resolution of a type-$A_N$ Du Val surface singularity ($N \ge 1$), the exceptional
locus is a chain $E_0, \dots, E_{N-1}$ of smooth rational `(-2)`-curves with intersection matrix
$-C_{A_N}$. Iteratively blowing up the singular origin $s$ times ($2 s \le N + 1$) extracts the
outer pairs $(E_j, E_{N-1-j})$ for $0 \le j < s$ (collapsing to $E_j$ when $2 j + 1 = N$) while
leaving a central residual $A_{N - 2s}$ chain uncontracted when $2 s < N$:

1. **Minimal-resolution intersection form** (`duValAInterForm`, `duValAInterBasis`,
   `duValAInterFormBilin`): symmetric `ℚ`-bilinear pairing, neighbor formula, negative definiteness.
2. **Single-step Mumford pullbacks** (`duValStepL`, `duValStepL'`): integral vectors in `Fin N → ℤ`
   ($2 j < N$, $n_j = N - 2 j$), interior vanishing, boundary pairings, step orthogonality.
3. **Single-step orbifold blowup curves** (`duValBlowupCurve`, `duValBlowupCurve'`): rational
   pullbacks $C_0, C'_0$ ($n \ge 2$) with $C_0^2 = (C'_0)^2 = -n / (n - 1)$ and
   $C_0 \cdot C'_0 = 1 / (n - 1)$.
4. **Multi-step Cartier combinations** (`duValMultiStepDivisor`): diagonalized quadratic form,
   strict-transform pairings, strict-ampleness `iff` criterion, `(1, 3)` counterexample, witnesses.

## Main declarations

* `AlgebraicGeometry.duValAInterForm`, `AlgebraicGeometry.duValAInterBasis`,
  `AlgebraicGeometry.duValAInterFormBilin`, `AlgebraicGeometry.duValAInterForm_self_lt_zero`
* `AlgebraicGeometry.duValStepL'`, `AlgebraicGeometry.duValStepL`,
  `AlgebraicGeometry.duValAInterForm_duValStepL_self`,
  `AlgebraicGeometry.duValAInterForm_duValStepL_of_lt`
* `AlgebraicGeometry.duValBlowupCurve`, `AlgebraicGeometry.duValBlowupCurve'`,
  `AlgebraicGeometry.duValAInterForm_duValBlowupCurve_self`
* `AlgebraicGeometry.duValMultiStepDivisor`,
  `AlgebraicGeometry.duValAInterForm_duValMultiStepDivisor_self`,
  `AlgebraicGeometry.duValMultiStepDivisor_strictAmple_iff`,
  `AlgebraicGeometry.exists_nontrivial_duValPartialResolution_witnesses`
-/

@[expose] public section

open scoped Matrix

namespace AlgebraicGeometry

/-! ### Section 1: Minimal-Resolution Intersection Form for Type-`A` Chains -/

section InterForm

private lemma sum_ite_fin_val {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Fin n → R) (m : ℕ) :
    ∑ j : Fin n, (if j.val = m then f j else 0) = if h : m < n then f ⟨m, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]; exacts [by simp,
      fun j _ hj ↦ ite_eq_right fun hv ↦ hj (Fin.ext hv), fun hm ↦ (hm (Finset.mem_univ _)).elim]
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by have := j.isLt; omega)

private lemma sum_ite_fin_succ {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Fin n → R) (m : ℕ)
    (hm : m < n) : ∑ j : Fin n, (if j.val + 1 = m then f j else 0) =
      if 0 < m then f ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hm⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hm⟩]
    exacts [ite_eq_left (by dsimp only; omega),
      fun j _ hj ↦ ite_eq_right fun hv ↦ hj (Fin.ext (by dsimp only; omega)),
      fun hmem ↦ (hmem (Finset.mem_univ _)).elim]
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)

/-- The rational intersection pairing `-(u ⬝ᵥ (C_{A_n} *ᵥ v))` on a type-$A_n$ Du Val chain. -/
def duValAInterForm (n : ℕ) (u v : Fin n → ℚ) : ℚ :=
  -(u ⬝ᵥ ((cartanMatrixA n).map (Int.cast : ℤ → ℚ) *ᵥ v))

theorem duValAInterForm_def (n : ℕ) :
    duValAInterForm n = fun u v ↦ -(u ⬝ᵥ ((cartanMatrixA n).map (Int.cast : ℤ → ℚ) *ᵥ v)) := rfl

theorem duValAInterForm_apply (n : ℕ) (u v : Fin n → ℚ) :
    duValAInterForm n u v = -(u ⬝ᵥ ((cartanMatrixA n).map (Int.cast : ℤ → ℚ) *ᵥ v)) := rfl

/-- The intersection number `u · E_i` of `u : Fin n → ℚ` with the `i`-th `(-2)`-curve `E_i`. -/
def duValAInterBasis (n : ℕ) (u : Fin n → ℚ) (i : Fin n) : ℚ :=
  -(((cartanMatrixA n).map (Int.cast : ℤ → ℚ) *ᵥ u) i)

theorem duValAInterBasis_def (n : ℕ) :
    duValAInterBasis n = fun u i ↦ -(((cartanMatrixA n).map (Int.cast : ℤ → ℚ) *ᵥ u) i) := rfl

theorem duValAInterBasis_apply (n : ℕ) (u : Fin n → ℚ) (i : Fin n) :
    duValAInterBasis n u i = -(((cartanMatrixA n).map (Int.cast : ℤ → ℚ) *ᵥ u) i) := rfl

@[simp, grind =] theorem duValAInterBasis_zero (n : ℕ) (i : Fin n) :
    duValAInterBasis n 0 i = 0 := by simp [duValAInterBasis_apply]

@[simp, grind =] theorem duValAInterBasis_add (n : ℕ) (u v : Fin n → ℚ) (i : Fin n) :
    duValAInterBasis n (u + v) i = duValAInterBasis n u i + duValAInterBasis n v i := by
  simp only [duValAInterBasis_apply, Matrix.mulVec_add, Pi.add_apply]; ring

@[simp, grind =] theorem duValAInterBasis_neg (n : ℕ) (u : Fin n → ℚ) (i : Fin n) :
    duValAInterBasis n (-u) i = -duValAInterBasis n u i := by
  simp only [duValAInterBasis_apply, Matrix.mulVec_neg, Pi.neg_apply]

@[simp, grind =] theorem duValAInterBasis_sub (n : ℕ) (u v : Fin n → ℚ) (i : Fin n) :
    duValAInterBasis n (u - v) i = duValAInterBasis n u i - duValAInterBasis n v i := by
  simp only [sub_eq_add_neg, duValAInterBasis_add, duValAInterBasis_neg]

@[simp, grind =] theorem duValAInterBasis_smul (n : ℕ) (c : ℚ) (u : Fin n → ℚ) (i : Fin n) :
    duValAInterBasis n (c • u) i = c * duValAInterBasis n u i := by
  simp only [duValAInterBasis_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Linearity of `duValAInterBasis` across finite sums of exceptional divisors. -/
theorem duValAInterBasis_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → Fin n → ℚ) (i : Fin n) :
    duValAInterBasis n (∑ x ∈ s, f x) i = ∑ x ∈ s, duValAInterBasis n (f x) i := by
  simp only [duValAInterBasis_apply, Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_neg_distrib]

/-- Three-term chain neighbor formula for the intersection `u · E_i` on a type-$A_n$ chain. -/
theorem duValAInterBasis_eq_neighbor_sum (n : ℕ) (u : Fin n → ℚ) (i : Fin n) :
    duValAInterBasis n u i = -2 * u i +
      (if 0 < i.val then u ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0) +
      (if h : i.val + 1 < n then u ⟨i.val + 1, h⟩ else 0) := by
  rw [duValAInterBasis_apply, Matrix.mulVec, dotProduct]
  have hterm (j : Fin n) : (cartanMatrixA n).map (Int.cast : ℤ → ℚ) i j * u j =
      (if j = i then 2 * u j else 0) + (if j.val + 1 = i.val then -u j else 0) +
        (if j.val = i.val + 1 then -u j else 0) := by
    rw [Matrix.map_apply, cartanMatrixA_apply]; by_cases hji : j = i; · subst hji; simp
    · rw [ite_eq_right (Ne.symm hji), ite_eq_right hji]
      split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), sum_ite_fin_succ _ i.val i.isLt,
    sum_ite_fin_val _ (i.val + 1)]; split_ifs <;> ring

/-- Symmetry of the type-$A_n$ exceptional intersection pairing `duValAInterForm`. -/
theorem duValAInterForm_comm (n : ℕ) (u v : Fin n → ℚ) :
    duValAInterForm n u v = duValAInterForm n v u := by
  have hsymm : ((cartanMatrixA n).map (Int.cast : ℤ → ℚ)).IsSymm := (isSymm_cartanMatrixA n).map _
  rw [duValAInterForm_apply, duValAInterForm_apply, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hsymm.eq, dotProduct_comm]

@[simp, grind =] theorem duValAInterForm_zero_left (n : ℕ) (v : Fin n → ℚ) :
    duValAInterForm n 0 v = 0 := by simp [duValAInterForm_apply]

@[simp, grind =] theorem duValAInterForm_zero_right (n : ℕ) (u : Fin n → ℚ) :
    duValAInterForm n u 0 = 0 := by simp [duValAInterForm_apply]

@[simp, grind =] theorem duValAInterForm_add_left (n : ℕ) (u₁ u₂ v : Fin n → ℚ) :
    duValAInterForm n (u₁ + u₂) v = duValAInterForm n u₁ v + duValAInterForm n u₂ v := by
  simp only [duValAInterForm_apply, add_dotProduct]; ring

@[simp, grind =] theorem duValAInterForm_add_right (n : ℕ) (u v₁ v₂ : Fin n → ℚ) :
    duValAInterForm n u (v₁ + v₂) = duValAInterForm n u v₁ + duValAInterForm n u v₂ := by
  rw [duValAInterForm_comm, duValAInterForm_add_left, duValAInterForm_comm n v₁,
    duValAInterForm_comm n v₂]

@[simp, grind =] theorem duValAInterForm_neg_left (n : ℕ) (u v : Fin n → ℚ) :
    duValAInterForm n (-u) v = -duValAInterForm n u v := by simp [duValAInterForm_apply]

@[simp, grind =] theorem duValAInterForm_neg_right (n : ℕ) (u v : Fin n → ℚ) :
    duValAInterForm n u (-v) = -duValAInterForm n u v := by
  simp only [duValAInterForm_apply, Matrix.mulVec_neg, dotProduct_neg]

@[simp, grind =] theorem duValAInterForm_sub_left (n : ℕ) (u₁ u₂ v : Fin n → ℚ) :
    duValAInterForm n (u₁ - u₂) v = duValAInterForm n u₁ v - duValAInterForm n u₂ v := by
  simp only [sub_eq_add_neg, duValAInterForm_add_left, duValAInterForm_neg_left]

@[simp, grind =] theorem duValAInterForm_sub_right (n : ℕ) (u v₁ v₂ : Fin n → ℚ) :
    duValAInterForm n u (v₁ - v₂) = duValAInterForm n u v₁ - duValAInterForm n u v₂ := by
  simp only [sub_eq_add_neg, duValAInterForm_add_right, duValAInterForm_neg_right]

@[simp, grind =] theorem duValAInterForm_smul_left (n : ℕ) (c : ℚ) (u v : Fin n → ℚ) :
    duValAInterForm n (c • u) v = c * duValAInterForm n u v := by
  simp only [duValAInterForm_apply, smul_dotProduct, smul_eq_mul]; ring

@[simp, grind =] theorem duValAInterForm_smul_right (n : ℕ) (c : ℚ) (u v : Fin n → ℚ) :
    duValAInterForm n u (c • v) = c * duValAInterForm n u v := by
  rw [duValAInterForm_comm, duValAInterForm_smul_left, duValAInterForm_comm]

/-- Bundled `ℚ`-bilinear form corresponding to `AlgebraicGeometry.duValAInterForm`. -/
def duValAInterFormBilin (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (duValAInterForm n) (duValAInterForm_add_left n) (duValAInterForm_smul_left n)
    (duValAInterForm_add_right n) (duValAInterForm_smul_right n)

@[simp, grind =] theorem duValAInterFormBilin_apply (n : ℕ) (u v : Fin n → ℚ) :
    duValAInterFormBilin n u v = duValAInterForm n u v := rfl

/-- Left-linearity of `duValAInterForm` across finite sums. -/
theorem duValAInterForm_sum_left {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → Fin n → ℚ)
    (v : Fin n → ℚ) : duValAInterForm n (∑ x ∈ s, f x) v = ∑ x ∈ s, duValAInterForm n (f x) v := by
  simp only [← duValAInterFormBilin_apply, map_sum, LinearMap.sum_apply]

/-- Right-linearity of `duValAInterForm` across finite sums. -/
theorem duValAInterForm_sum_right {ι : Type*} (n : ℕ) (u : Fin n → ℚ) (s : Finset ι)
    (f : ι → Fin n → ℚ) :
    duValAInterForm n u (∑ x ∈ s, f x) = ∑ x ∈ s, duValAInterForm n u (f x) := by
  simp only [← duValAInterFormBilin_apply, map_sum]

/-- Coordinate expansion of `duValAInterForm n u v` along `u` against `duValAInterBasis n v`. -/
theorem duValAInterForm_eq_sum_right (n : ℕ) (u v : Fin n → ℚ) :
    duValAInterForm n u v = ∑ i : Fin n, u i * duValAInterBasis n v i := by
  rw [duValAInterForm_apply, dotProduct, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [duValAInterBasis_apply]; ring

/-- Coordinate expansion of `duValAInterForm n u v` along `v` against `duValAInterBasis n u`. -/
theorem duValAInterForm_eq_sum_left (n : ℕ) (u v : Fin n → ℚ) :
    duValAInterForm n u v = ∑ i : Fin n, duValAInterBasis n u i * v i := by
  rw [duValAInterForm_comm, duValAInterForm_eq_sum_right]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Pairing `u` on the right with `Pi.single i 1` recovers `duValAInterBasis n u i`. -/
@[simp, grind =] theorem duValAInterForm_single_right (n : ℕ) (u : Fin n → ℚ) (i : Fin n) :
    duValAInterForm n u (Pi.single i 1) = duValAInterBasis n u i := by
  rw [duValAInterForm_eq_sum_left, Finset.sum_eq_single i]; exacts [by simp,
    fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji], fun hi ↦ (hi (Finset.mem_univ i)).elim]

@[simp, grind =] theorem duValAInterForm_single_left (n : ℕ) (i : Fin n) (v : Fin n → ℚ) :
    duValAInterForm n (Pi.single i 1) v = duValAInterBasis n v i := by
  rw [duValAInterForm_comm, duValAInterForm_single_right]

/-- Strict negative definiteness of `duValAInterForm` on nonzero vectors (`u ≠ 0`). -/
theorem duValAInterForm_self_lt_zero {n : ℕ} {u : Fin n → ℚ} (hu : u ≠ 0) :
    duValAInterForm n u u < 0 := by
  let x : Fin n →₀ ℚ := Finsupp.equivFunOnFinite.symm u
  have hx : x ≠ 0 := fun h0 ↦ hu (funext fun i ↦ by simpa [x] using DFunLike.congr_fun h0 i)
  have hlt := (isNegDefOn_neg_cartanMatrixA n).finsuppBilin_self_neg (Set.subset_univ _) hx
  rwa [Matrix.finsuppBilin_equivFunOnFinite_symm_eq_dotProduct_mulVec, Matrix.neg_mulVec,
    dotProduct_neg, ← duValAInterForm_apply] at hlt

/-- Global nonpositivity `duValAInterForm n u u ≤ 0` of self-intersections on a type-$A_n$ chain. -/
theorem duValAInterForm_self_nonpos (n : ℕ) (u : Fin n → ℚ) : duValAInterForm n u u ≤ 0 := by
  rcases eq_or_ne u 0 with rfl | hu; exacts [by simp, (duValAInterForm_self_lt_zero hu).le]

@[simp, grind =] theorem duValAInterForm_self_eq_zero_iff (n : ℕ) (u : Fin n → ℚ) :
    duValAInterForm n u u = 0 ↔ u = 0 :=
  ⟨fun h0 ↦ by_contra fun hu ↦ (duValAInterForm_self_lt_zero hu).ne h0, fun h0 ↦ by simp [h0]⟩

end InterForm

/-! ### Section 2: Single-Step Mumford Pullbacks and Step-to-Step Orthogonality -/

section SingleStep

/-- Integral Mumford pullback `duValStepL' N j : Fin N → ℤ` of `-(C_j + C'_j)` ($N - 2 j \ge 2$) or
`-E_j` ($2 j + 1 = N$) from the $j$-th partial blowup of $A_N$. -/
def duValStepL' (N j : ℕ) : Fin N → ℤ := fun k ↦ if j ≤ k.val ∧ k.val ≤ N - 1 - j then -1 else 0

theorem duValStepL'_def (N j : ℕ) :
    duValStepL' N j = fun k ↦ if j ≤ k.val ∧ k.val ≤ N - 1 - j then -1 else 0 := rfl

@[simp, grind =] theorem duValStepL'_apply (N j : ℕ) (k : Fin N) :
    duValStepL' N j k = if j ≤ k.val ∧ k.val ≤ N - 1 - j then -1 else 0 := rfl

/-- Integral Mumford pullback `duValStepL N j : Fin N → ℤ` of `-(n_j - 1) C_j` ($n_j = N - 2 j$)
from the $j$-th partial blowup of $A_N$ (vanishing identically when $2 j + 1 = N$). -/
def duValStepL (N j : ℕ) : Fin N → ℤ :=
  fun k ↦ if j ≤ k.val ∧ k.val < N - 1 - j then -((N - 1 - j - k.val : ℕ) : ℤ) else 0

theorem duValStepL_def (N j : ℕ) : duValStepL N j =
    fun k ↦ if j ≤ k.val ∧ k.val < N - 1 - j then -((N - 1 - j - k.val : ℕ) : ℤ) else 0 := rfl

@[simp, grind =] theorem duValStepL_apply (N j : ℕ) (k : Fin N) : duValStepL N j k =
    if j ≤ k.val ∧ k.val < N - 1 - j then -((N - 1 - j - k.val : ℕ) : ℤ) else 0 := rfl

/-- On the final $A_1$ step (`2 * j + 1 = N`, $n_j = 1$), `duValStepL N j` vanishes identically. -/
theorem duValStepL_eq_zero_of_two_mul_add_one {N j : ℕ} (hj : 2 * j + 1 = N) :
    duValStepL N j = 0 := by ext k; rw [duValStepL_apply, Pi.zero_apply, ite_eq_right (by omega)]

private lemma duValAInterBasis_intCast (n : ℕ) (u : Fin n → ℤ) (i : Fin n) :
    duValAInterBasis n (Int.cast ∘ u) i = ((-2 * u i +
      (if 0 < i.val then u ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0) +
      (if h : i.val + 1 < n then u ⟨i.val + 1, h⟩ else 0) : ℤ) : ℚ) := by
  rw [duValAInterBasis_eq_neighbor_sum]; split_ifs <;> simp

private lemma basis_stepL' {N j : ℕ} (hj : 2 * j < N) (k : Fin N) :
    duValAInterBasis N (Int.cast ∘ duValStepL' N j) k =
      (if k.val = j then 1 else 0) + (if k.val = N - 1 - j then 1 else 0) -
        (if k.val + 1 = j then 1 else 0) - (if k.val = N - j then 1 else 0) := by
  have hk := k.isLt; rw [duValAInterBasis_intCast]
  suffices -2 * duValStepL' N j k +
      (if 0 < k.val then duValStepL' N j ⟨k.val - 1, by omega⟩ else 0) +
      (if h : k.val + 1 < N then duValStepL' N j ⟨k.val + 1, h⟩ else 0) =
      (if k.val = j then 1 else 0) + (if k.val = N - 1 - j then 1 else 0) -
        (if k.val + 1 = j then 1 else 0) - (if k.val = N - j then 1 else 0) by
    simpa [apply_ite (Int.cast : ℤ → ℚ)] using congrArg (Int.cast : ℤ → ℚ) this
  by_cases h0 : 0 < k.val <;> by_cases h1 : k.val + 1 < N <;>
    · simp only [h0, h1, ↓reduceIte, ↓reduceDIte, duValStepL'_apply]; omega

private lemma basis_stepL {N j : ℕ} (hj : 2 * j < N) (k : Fin N) :
    duValAInterBasis N (Int.cast ∘ duValStepL N j) k =
      (if k.val = j then ((N - 2 * j : ℕ) : ℚ) else 0) - (if k.val = N - 1 - j then 1 else 0) -
        (if k.val + 1 = j then ((N - 2 * j : ℕ) : ℚ) - 1 else 0) := by
  have hk := k.isLt; rw [duValAInterBasis_intCast]
  suffices -2 * duValStepL N j k +
      (if 0 < k.val then duValStepL N j ⟨k.val - 1, by omega⟩ else 0) +
      (if h : k.val + 1 < N then duValStepL N j ⟨k.val + 1, h⟩ else 0) =
      (if k.val = j then ((N - 2 * j : ℕ) : ℤ) else 0) - (if k.val = N - 1 - j then 1 else 0) -
        (if k.val + 1 = j then ((N - 2 * j : ℕ) : ℤ) - 1 else 0) by
    simpa [apply_ite (Int.cast : ℤ → ℚ)] using congrArg (Int.cast : ℤ → ℚ) this
  by_cases h0 : 0 < k.val <;> by_cases h1 : k.val + 1 < N <;>
    · simp only [h0, h1, ↓reduceIte, ↓reduceDIte, duValStepL_apply]; omega

/-- Interior vanishing (Mumford pullback property) of `duValStepL N j` on `j < k < N - 1 - j`. -/
theorem duValAInterBasis_duValStepL_of_interior {N j : ℕ} {k : Fin N} (hj : j < k.val)
    (hk : k.val < N - 1 - j) : duValAInterBasis N (Int.cast ∘ duValStepL N j) k = 0 := by
  rw [basis_stepL (by omega)]; split_ifs <;> first | (exfalso; omega) | ring

/-- Interior vanishing (Mumford pullback property) of `duValStepL' N j` on `j < k < N - 1 - j`. -/
theorem duValAInterBasis_duValStepL'_of_interior {N j : ℕ} {k : Fin N} (hj : j < k.val)
    (hk : k.val < N - 1 - j) : duValAInterBasis N (Int.cast ∘ duValStepL' N j) k = 0 := by
  rw [basis_stepL' (by omega)]; split_ifs <;> first | (exfalso; omega) | ring

/-- Left-boundary intersection `duValStepL N j · E_j = N - 2 j` when $N - 2 j \ge 2$. -/
theorem duValAInterBasis_duValStepL_left {N j : ℕ} (hj : 2 ≤ N - 2 * j) :
    duValAInterBasis N (Int.cast ∘ duValStepL N j) ⟨j, by omega⟩ = ((N - 2 * j : ℕ) : ℚ) := by
  rw [basis_stepL (by omega)]; dsimp only; split_ifs <;> first | (exfalso; omega) | ring

/-- Right-boundary intersection `duValStepL N j · E_{N - 1 - j} = -1` when $N - 2 j \ge 2$. -/
theorem duValAInterBasis_duValStepL_right {N j : ℕ} (hj : 2 ≤ N - 2 * j) :
    duValAInterBasis N (Int.cast ∘ duValStepL N j) ⟨N - 1 - j, by omega⟩ = -1 := by
  rw [basis_stepL (by omega)]; dsimp only; split_ifs <;> first | (exfalso; omega) | ring

/-- Left-boundary intersection `duValStepL' N j · E_j = 1` when $N - 2 j \ge 2$. -/
theorem duValAInterBasis_duValStepL'_left {N j : ℕ} (hj : 2 ≤ N - 2 * j) :
    duValAInterBasis N (Int.cast ∘ duValStepL' N j) ⟨j, by omega⟩ = 1 := by
  rw [basis_stepL' (by omega)]; dsimp only; split_ifs <;> first | (exfalso; omega) | ring

/-- Right-boundary intersection `duValStepL' N j · E_{N - 1 - j} = 1` when $N - 2 j \ge 2$. -/
theorem duValAInterBasis_duValStepL'_right {N j : ℕ} (hj : 2 ≤ N - 2 * j) :
    duValAInterBasis N (Int.cast ∘ duValStepL' N j) ⟨N - 1 - j, by omega⟩ = 1 := by
  rw [basis_stepL' (by omega)]; dsimp only; split_ifs <;> first | (exfalso; omega) | ring

/-- On the final $A_1$ blowup step (`2 * j + 1 = N`, $n_j = 1$), `duValStepL' N j · E_j = 2`. -/
theorem duValAInterBasis_duValStepL'_of_two_mul_add_one {N j : ℕ} (hj : 2 * j + 1 = N) :
    duValAInterBasis N (Int.cast ∘ duValStepL' N j) ⟨j, by omega⟩ = 2 := by
  rw [basis_stepL' (by omega)]; dsimp only; split_ifs <;> first | (exfalso; omega) | ring

private lemma duValAInterForm_eq_boundary_sum {N j : ℕ} (hj : 2 ≤ N - 2 * j) (u v : Fin N → ℚ)
    (hu : ∀ k : Fin N, j < k.val → k.val < N - 1 - j → duValAInterBasis N u k = 0)
    (hv : ∀ k : Fin N, k.val < j ∨ N - 1 - j < k.val → v k = 0) :
    duValAInterForm N u v = duValAInterBasis N u ⟨j, by omega⟩ * v ⟨j, by omega⟩ +
      duValAInterBasis N u ⟨N - 1 - j, by omega⟩ * v ⟨N - 1 - j, by omega⟩ := by
  let k₁ : Fin N := ⟨j, by omega⟩; let k₂ : Fin N := ⟨N - 1 - j, by omega⟩
  have hk12 : k₁ ≠ k₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega
  rw [duValAInterForm_eq_sum_left, ← Finset.sum_subset (Finset.subset_univ {k₁, k₂}),
    Finset.sum_pair hk12]; intro k _ hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, k₁, k₂] at hk
  by_cases hmem : j < k.val ∧ k.val < N - 1 - j
  · rw [hu k hmem.1 hmem.2, zero_mul]
  · rw [hv k (by omega), mul_zero]

private lemma stepL_not_mem {N j : ℕ} {k : Fin N} (hk : k.val < j ∨ N - 1 - j < k.val) :
    ((Int.cast ∘ duValStepL N j : Fin N → ℚ) k) = 0 := by
  rw [Function.comp_apply, duValStepL_apply, ite_eq_right (by omega), Int.cast_zero]

private lemma stepL'_not_mem {N j : ℕ} {k : Fin N} (hk : k.val < j ∨ N - 1 - j < k.val) :
    ((Int.cast ∘ duValStepL' N j : Fin N → ℚ) k) = 0 := by
  rw [Function.comp_apply, duValStepL'_apply, ite_eq_right (by omega), Int.cast_zero]

private lemma cast_zero_vec (N : ℕ) : (Int.cast ∘ (0 : Fin N → ℤ) : Fin N → ℚ) = 0 :=
  funext fun _ ↦ Int.cast_zero

/-- Self-intersection `duValStepL N j · duValStepL N j = -n_j (n_j - 1)` for `2 * j < N`. -/
theorem duValAInterForm_duValStepL_self {N j : ℕ} (hj : 2 * j < N) :
    duValAInterForm N (Int.cast ∘ duValStepL N j) (Int.cast ∘ duValStepL N j) =
      -(((N - 2 * j : ℕ) : ℚ) * (((N - 2 * j : ℕ) : ℚ) - 1)) := by
  by_cases hj2 : 2 ≤ N - 2 * j
  · rw [duValAInterForm_eq_boundary_sum hj2 _ _ (fun _ ↦ duValAInterBasis_duValStepL_of_interior)
      (fun _ ↦ stepL_not_mem), duValAInterBasis_duValStepL_left hj2,
      duValAInterBasis_duValStepL_right hj2]; simp only [Function.comp_apply, duValStepL_apply]
    rw [ite_eq_left ⟨le_refl j, by omega⟩, ite_eq_right (by omega),
      show N - 1 - j - j = N - 2 * j - 1 by omega]
    push_cast [Nat.cast_sub (by omega : 1 ≤ N - 2 * j)]; ring
  · rw [duValStepL_eq_zero_of_two_mul_add_one (by omega), cast_zero_vec, duValAInterForm_zero_left,
      show N - 2 * j = 1 by omega]; norm_num

/-- Exact single-step self-intersection `duValStepL' N j · duValStepL' N j = -2` for `2 * j < N`. -/
theorem duValAInterForm_duValStepL'_self {N j : ℕ} (hj : 2 * j < N) :
    duValAInterForm N (Int.cast ∘ duValStepL' N j) (Int.cast ∘ duValStepL' N j) = -2 := by
  by_cases hj2 : 2 ≤ N - 2 * j
  · rw [duValAInterForm_eq_boundary_sum hj2 _ _ (fun _ ↦ duValAInterBasis_duValStepL'_of_interior)
      (fun _ ↦ stepL'_not_mem), duValAInterBasis_duValStepL'_left hj2,
      duValAInterBasis_duValStepL'_right hj2]; simp only [Function.comp_apply, duValStepL'_apply]
    rw [ite_eq_left ⟨le_refl j, by omega⟩, ite_eq_left ⟨by omega, le_refl _⟩]; norm_num
  · rw [duValAInterForm_eq_sum_left, Finset.sum_eq_single ⟨j, by omega⟩]
    · rw [duValAInterBasis_duValStepL'_of_two_mul_add_one (by omega), Function.comp_apply,
        duValStepL'_apply]; dsimp only; rw [ite_eq_left ⟨le_refl j, by omega⟩]; norm_num
    · exact fun k _ hk ↦ by
        have : k.val ≠ j := fun hv ↦ hk (Fin.ext hv); rw [stepL'_not_mem (by omega), mul_zero]
    · exact fun hk₀ ↦ (hk₀ (Finset.mem_univ _)).elim

/-- Single-step cross-intersection `duValStepL N j · duValStepL' N j = -(n_j - 1)` (`2 * j < N`). -/
theorem duValAInterForm_duValStepL_duValStepL' {N j : ℕ} (hj : 2 * j < N) :
    duValAInterForm N (Int.cast ∘ duValStepL N j) (Int.cast ∘ duValStepL' N j) =
      -(((N - 2 * j : ℕ) : ℚ) - 1) := by
  by_cases hj2 : 2 ≤ N - 2 * j
  · rw [duValAInterForm_eq_boundary_sum hj2 _ _ (fun _ ↦ duValAInterBasis_duValStepL_of_interior)
      (fun _ ↦ stepL'_not_mem), duValAInterBasis_duValStepL_left hj2,
      duValAInterBasis_duValStepL_right hj2]; simp only [Function.comp_apply, duValStepL'_apply]
    rw [ite_eq_left ⟨le_refl j, by omega⟩, ite_eq_left ⟨by omega, le_refl _⟩]; push_cast; ring
  · rw [duValStepL_eq_zero_of_two_mul_add_one (by omega), cast_zero_vec, duValAInterForm_zero_left,
      show N - 2 * j = 1 by omega]; norm_num

/-- Symmetric single-step cross-intersection `duValStepL' N j · duValStepL N j = -(n_j - 1)`. -/
theorem duValAInterForm_duValStepL'_duValStepL {N j : ℕ} (hj : 2 * j < N) :
    duValAInterForm N (Int.cast ∘ duValStepL' N j) (Int.cast ∘ duValStepL N j) =
      -(((N - 2 * j : ℕ) : ℚ) - 1) := by
  rw [duValAInterForm_comm, duValAInterForm_duValStepL_duValStepL' hj]

private lemma duValAInterForm_eq_zero_of_step_lt {N j₁ j₂ : ℕ} (hj₁₂ : j₁ < j₂) (hj₂ : 2 * j₂ < N)
    {u v : Fin N → ℚ}
    (hu : ∀ k : Fin N, j₁ < k.val → k.val < N - 1 - j₁ → duValAInterBasis N u k = 0)
    (hv : ∀ k : Fin N, k.val < j₂ ∨ N - 1 - j₂ < k.val → v k = 0) :
    duValAInterForm N u v = 0 := by
  rw [duValAInterForm_eq_sum_left]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : j₂ ≤ k.val ∧ k.val ≤ N - 1 - j₂
  · rw [hu k (by omega) (by omega), zero_mul]
  · rw [hv k (by omega), mul_zero]

/-- Step-to-step orthogonality `duValStepL N j₁ · duValStepL N j₂ = 0` (`j₁ < j₂`, `2 * j₂ < N`). -/
theorem duValAInterForm_duValStepL_of_lt {N j₁ j₂ : ℕ} (hj₁₂ : j₁ < j₂) (hj₂ : 2 * j₂ < N) :
    duValAInterForm N (Int.cast ∘ duValStepL N j₁) (Int.cast ∘ duValStepL N j₂) = 0 :=
  duValAInterForm_eq_zero_of_step_lt hj₁₂ hj₂
    (fun _ ↦ duValAInterBasis_duValStepL_of_interior) (fun _ ↦ stepL_not_mem)

/-- Orthogonality `duValStepL N j₁ · duValStepL' N j₂ = 0` for `j₁ < j₂` and `2 * j₂ < N`. -/
theorem duValAInterForm_duValStepL_duValStepL'_of_lt {N j₁ j₂ : ℕ} (hj₁₂ : j₁ < j₂)
    (hj₂ : 2 * j₂ < N) :
    duValAInterForm N (Int.cast ∘ duValStepL N j₁) (Int.cast ∘ duValStepL' N j₂) = 0 :=
  duValAInterForm_eq_zero_of_step_lt hj₁₂ hj₂
    (fun _ ↦ duValAInterBasis_duValStepL_of_interior) (fun _ ↦ stepL'_not_mem)

/-- Orthogonality `duValStepL' N j₁ · duValStepL N j₂ = 0` for `j₁ < j₂` and `2 * j₂ < N`. -/
theorem duValAInterForm_duValStepL'_duValStepL_of_lt {N j₁ j₂ : ℕ} (hj₁₂ : j₁ < j₂)
    (hj₂ : 2 * j₂ < N) :
    duValAInterForm N (Int.cast ∘ duValStepL' N j₁) (Int.cast ∘ duValStepL N j₂) = 0 :=
  duValAInterForm_eq_zero_of_step_lt hj₁₂ hj₂
    (fun _ ↦ duValAInterBasis_duValStepL'_of_interior) (fun _ ↦ stepL_not_mem)

/-- Orthogonality `duValStepL' N j₁ · duValStepL' N j₂ = 0` for `j₁ < j₂` and `2 * j₂ < N`. -/
theorem duValAInterForm_duValStepL'_of_lt {N j₁ j₂ : ℕ} (hj₁₂ : j₁ < j₂) (hj₂ : 2 * j₂ < N) :
    duValAInterForm N (Int.cast ∘ duValStepL' N j₁) (Int.cast ∘ duValStepL' N j₂) = 0 :=
  duValAInterForm_eq_zero_of_step_lt hj₁₂ hj₂
    (fun _ ↦ duValAInterBasis_duValStepL'_of_interior) (fun _ ↦ stepL'_not_mem)

end SingleStep

/-! ### Section 3: Single-Step Orbifold Blowup Curves -/

section OrbifoldCurves

private lemma cast_sub_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : (n : ℚ) - 1 ≠ 0 := by
  have h2 : (2 : ℚ) ≤ (n : ℚ) := Nat.ofNat_le_cast.mpr hn; linarith

/-- Rational Mumford pullback `C₀ = -(1 / (n - 1)) • duValStepL n 0` of the first exceptional line
of the single-step origin blowup of $A_n$ (`2 ≤ n`; totalized to `0` at `n = 1`). -/
def duValBlowupCurve (n : ℕ) : Fin n → ℚ := (-((n : ℚ) - 1)⁻¹) • (Int.cast ∘ duValStepL n 0)

theorem duValBlowupCurve_def (n : ℕ) :
    duValBlowupCurve n = (-((n : ℚ) - 1)⁻¹) • (Int.cast ∘ duValStepL n 0) := rfl

@[simp, grind =] theorem duValBlowupCurve_apply (n : ℕ) (k : Fin n) :
    duValBlowupCurve n k = -((n : ℚ) - 1)⁻¹ * (duValStepL n 0 k : ℚ) := rfl

/-- Rational Mumford pullback `C'₀ = -duValStepL' n 0 - C₀` of the second exceptional line of the
single-step origin blowup of $A_n$ (`2 ≤ n`). -/
def duValBlowupCurve' (n : ℕ) : Fin n → ℚ := -(Int.cast ∘ duValStepL' n 0) - duValBlowupCurve n

theorem duValBlowupCurve'_def (n : ℕ) :
    duValBlowupCurve' n = -(Int.cast ∘ duValStepL' n 0) - duValBlowupCurve n := rfl

@[simp, grind =] theorem duValBlowupCurve'_apply (n : ℕ) (k : Fin n) :
    duValBlowupCurve' n k = -(duValStepL' n 0 k : ℚ) - duValBlowupCurve n k := rfl

/-- The sum `C₀ + C'₀` of the two orbifold blowup lines equals `-duValStepL' n 0`. -/
theorem duValBlowupCurve_add_duValBlowupCurve' (n : ℕ) :
    duValBlowupCurve n + duValBlowupCurve' n = -(Int.cast ∘ duValStepL' n 0) := add_sub_cancel _ _

/-- For `2 ≤ n`, clearing the orbifold index `(n - 1)` gives `(n - 1) • C₀ = -duValStepL n 0`. -/
theorem smul_duValBlowupCurve {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℚ) - 1) • duValBlowupCurve n = -(Int.cast ∘ duValStepL n 0) := by
  rw [duValBlowupCurve_def, smul_smul, mul_neg, mul_inv_cancel₀ (cast_sub_one_ne_zero hn),
    neg_one_smul]

/-- Exact orbifold self-intersection `C₀² = -n / (n - 1)` for `2 ≤ n`. -/
theorem duValAInterForm_duValBlowupCurve_self {n : ℕ} (hn : 2 ≤ n) :
    duValAInterForm n (duValBlowupCurve n) (duValBlowupCurve n) = -(n : ℚ) / ((n : ℚ) - 1) := by
  have hn1 := cast_sub_one_ne_zero hn
  rw [duValBlowupCurve_def, duValAInterForm_smul_left, duValAInterForm_smul_right,
    duValAInterForm_duValStepL_self (by omega : 2 * 0 < n), show n - 2 * 0 = n by omega]; field_simp

/-- Exact orbifold cross-intersection `C₀ · C'₀ = 1 / (n - 1)` for `2 ≤ n`. -/
theorem duValAInterForm_duValBlowupCurve_duValBlowupCurve' {n : ℕ} (hn : 2 ≤ n) :
    duValAInterForm n (duValBlowupCurve n) (duValBlowupCurve' n) = 1 / ((n : ℚ) - 1) := by
  have hn1 := cast_sub_one_ne_zero hn
  rw [duValBlowupCurve'_def, duValAInterForm_sub_right, duValAInterForm_neg_right,
    duValAInterForm_duValBlowupCurve_self hn, duValBlowupCurve_def, duValAInterForm_smul_left,
    duValAInterForm_duValStepL_duValStepL' (by omega : 2 * 0 < n), show n - 2 * 0 = n by omega]
  field_simp; ring

/-- Cartier self-intersection `(C₀ + C'₀)² = -2` of the full tangent-cone divisor for `2 ≤ n`. -/
theorem duValAInterForm_add_duValBlowupCurve_self {n : ℕ} (hn : 2 ≤ n) :
    duValAInterForm n (duValBlowupCurve n + duValBlowupCurve' n)
      (duValBlowupCurve n + duValBlowupCurve' n) = -2 := by
  rw [duValBlowupCurve_add_duValBlowupCurve', duValAInterForm_neg_left, duValAInterForm_neg_right,
    neg_neg, duValAInterForm_duValStepL'_self (by omega : 2 * 0 < n)]

/-- Exact orbifold self-intersection `(C'₀)² = -n / (n - 1)` for `2 ≤ n`. -/
theorem duValAInterForm_duValBlowupCurve'_self {n : ℕ} (hn : 2 ≤ n) :
    duValAInterForm n (duValBlowupCurve' n) (duValBlowupCurve' n) = -(n : ℚ) / ((n : ℚ) - 1) := by
  have hn1 := cast_sub_one_ne_zero hn
  have hsum := duValAInterForm_add_duValBlowupCurve_self hn
  rw [duValAInterForm_add_left, duValAInterForm_add_right, duValAInterForm_add_right,
    duValAInterForm_comm n (duValBlowupCurve' n) (duValBlowupCurve n),
    duValAInterForm_duValBlowupCurve_self hn,
    duValAInterForm_duValBlowupCurve_duValBlowupCurve' hn] at hsum
  have hlin : duValAInterForm n (duValBlowupCurve' n) (duValBlowupCurve' n) =
      -2 - (-(n : ℚ) / ((n : ℚ) - 1) + 2 * (1 / ((n : ℚ) - 1))) := by linarith
  rw [hlin]; field_simp; ring

/-- Cartier self-intersection `((n - 1) • C₀)² = -n * (n - 1)` for `2 ≤ n`. -/
theorem duValAInterForm_smul_duValBlowupCurve_self {n : ℕ} (hn : 2 ≤ n) :
    duValAInterForm n (((n : ℚ) - 1) • duValBlowupCurve n)
      (((n : ℚ) - 1) • duValBlowupCurve n) = -((n : ℚ) * ((n : ℚ) - 1)) := by
  rw [smul_duValBlowupCurve hn, duValAInterForm_neg_left, duValAInterForm_neg_right, neg_neg,
    duValAInterForm_duValStepL_self (by omega : 2 * 0 < n), show n - 2 * 0 = n by omega]

end OrbifoldCurves

/-! ### Section 4: Multi-Step Cartier Linear Combinations and Strict-Ampleness Criterion -/

section MultiStep

/-- Rational pullback to $A_N$ of an $s$-step Cartier combination
$\sum_{j < s} (a_j \mathcal{L}_j + b_j \mathcal{L}'_j)$ (`2 * s ≤ N + 1`). -/
def duValMultiStepDivisor (N s : ℕ) (a b : Fin s → ℚ) : Fin N → ℚ :=
  ∑ j : Fin s, (a j • (Int.cast ∘ duValStepL N j.val) + b j • (Int.cast ∘ duValStepL' N j.val))

theorem duValMultiStepDivisor_def (N s : ℕ) (a b : Fin s → ℚ) : duValMultiStepDivisor N s a b =
    ∑ j : Fin s,
      (a j • (Int.cast ∘ duValStepL N j.val) + b j • (Int.cast ∘ duValStepL' N j.val)) := rfl

@[simp, grind =] theorem duValMultiStepDivisor_apply (N s : ℕ) (a b : Fin s → ℚ) (k : Fin N) :
    duValMultiStepDivisor N s a b k =
      ∑ j : Fin s, (a j * (duValStepL N j.val k : ℚ) + b j * (duValStepL' N j.val k : ℚ)) := by
  simp [duValMultiStepDivisor_def]

@[simp, grind =] theorem duValMultiStepDivisor_zero_steps (N : ℕ) (a b : Fin 0 → ℚ) :
    duValMultiStepDivisor N 0 a b = 0 := by simp [duValMultiStepDivisor_def]

/-- Exact diagonalized self-intersection formula for an $s$-step Cartier linear combination on
$A_N$ (`2 * s ≤ N + 1`), with step-wise residual ranks $n_j = N - 2 j$. -/
theorem duValAInterForm_duValMultiStepDivisor_self {N s : ℕ} (hs : 2 * s ≤ N + 1)
    (a b : Fin s → ℚ) :
    duValAInterForm N (duValMultiStepDivisor N s a b) (duValMultiStepDivisor N s a b) =
      -∑ j : Fin s, (((N - 2 * j.val : ℕ) : ℚ) * (((N - 2 * j.val : ℕ) : ℚ) - 1) * a j ^ 2 +
        2 * (((N - 2 * j.val : ℕ) : ℚ) - 1) * a j * b j + 2 * b j ^ 2) := by
  have aux {m₁ m₂ : Fin s} (hlt : m₁.val < m₂.val) : duValAInterForm N
      (a m₁ • (Int.cast ∘ duValStepL N m₁.val) + b m₁ • (Int.cast ∘ duValStepL' N m₁.val))
      (a m₂ • (Int.cast ∘ duValStepL N m₂.val) + b m₂ • (Int.cast ∘ duValStepL' N m₂.val)) = 0 := by
    have hm₂ : 2 * m₂.val < N := by have := m₂.isLt; omega
    simp only [duValAInterForm_add_left, duValAInterForm_add_right, duValAInterForm_smul_left,
      duValAInterForm_smul_right, duValAInterForm_duValStepL_of_lt hlt hm₂,
      duValAInterForm_duValStepL_duValStepL'_of_lt hlt hm₂,
      duValAInterForm_duValStepL'_duValStepL_of_lt hlt hm₂,
      duValAInterForm_duValStepL'_of_lt hlt hm₂, mul_zero, add_zero]
  rw [duValMultiStepDivisor_def, duValAInterForm_sum_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [duValAInterForm_sum_right, Finset.sum_eq_single j]
  · have hj : 2 * j.val < N := by have := j.isLt; omega
    simp only [duValAInterForm_add_left, duValAInterForm_add_right, duValAInterForm_smul_left,
      duValAInterForm_smul_right, duValAInterForm_duValStepL_self hj,
      duValAInterForm_duValStepL'_self hj, duValAInterForm_duValStepL_duValStepL' hj,
      duValAInterForm_duValStepL'_duValStepL hj]; ring
  · intro j₂ _ hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne.symm) with hlt | hgt
    exacts [aux hlt, (duValAInterForm_comm _ _ _).trans (aux hgt)]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

private lemma multiStep_expand (N s : ℕ) (a b : Fin s → ℚ) (k : Fin N) :
    duValAInterBasis N (duValMultiStepDivisor N s a b) k =
      ∑ m : Fin s, (a m * duValAInterBasis N (Int.cast ∘ duValStepL N m.val) k +
        b m * duValAInterBasis N (Int.cast ∘ duValStepL' N m.val) k) := by
  rw [duValMultiStepDivisor_def, duValAInterBasis_sum]; exact Finset.sum_congr rfl fun m _ ↦ by
    rw [duValAInterBasis_add, duValAInterBasis_smul, duValAInterBasis_smul]

private lemma multiStep_of_last (N : ℕ) {s : ℕ} (a b : Fin s → ℚ) (j : Fin s)
    (hj : j.val + 1 = s) (k : Fin N) (hkj : j.val ≤ k.val) (hkN : k.val ≤ N - 1 - j.val) :
    duValAInterBasis N (duValMultiStepDivisor N s a b) k =
      a j * duValAInterBasis N (Int.cast ∘ duValStepL N j.val) k +
        b j * duValAInterBasis N (Int.cast ∘ duValStepL' N j.val) k := by
  rw [multiStep_expand, Finset.sum_eq_single j]
  · intro m _ hmj; have := m.isLt; have := Fin.val_ne_of_ne hmj
    rw [duValAInterBasis_duValStepL_of_interior (by omega) (by omega),
      duValAInterBasis_duValStepL'_of_interior (by omega) (by omega)]; ring
  · exact fun hmem ↦ (hmem (Finset.mem_univ j)).elim

/-- Innermost-step ($j = s - 1$, $n_j \ge 2$) left intersection `n_j * a j + b j`. -/
theorem duValAInterBasis_multiStep_last_left {N s : ℕ} (a b : Fin s → ℚ) (j : Fin s)
    (hj : j.val + 1 = s) (hn : 2 ≤ N - 2 * j.val) :
    duValAInterBasis N (duValMultiStepDivisor N s a b) ⟨j.val, by omega⟩ =
      ((N - 2 * j.val : ℕ) : ℚ) * a j + b j := by
  rw [multiStep_of_last N a b j hj ⟨j.val, by omega⟩ (le_refl _) (by dsimp only; omega),
    duValAInterBasis_duValStepL_left hn, duValAInterBasis_duValStepL'_left hn]; ring

/-- Innermost-step ($j = s - 1$, $n_j \ge 2$) right intersection `b j - a j`. -/
theorem duValAInterBasis_multiStep_last_right {N s : ℕ} (a b : Fin s → ℚ) (j : Fin s)
    (hj : j.val + 1 = s) (hn : 2 ≤ N - 2 * j.val) :
    duValAInterBasis N (duValMultiStepDivisor N s a b) ⟨N - 1 - j.val, by omega⟩ = b j - a j := by
  rw [multiStep_of_last N a b j hj ⟨N - 1 - j.val, by omega⟩ (by dsimp only; omega) (le_refl _),
    duValAInterBasis_duValStepL_right hn, duValAInterBasis_duValStepL'_right hn]; ring

/-- Innermost-step ($j = s - 1$, $n_j = 1$, i.e. `2 * j + 1 = N`) intersection `2 * b j`. -/
theorem duValAInterBasis_multiStep_last_of_two_mul_add_one {N s : ℕ} (a b : Fin s → ℚ)
    (j : Fin s) (hj : j.val + 1 = s) (hn : 2 * j.val + 1 = N) :
    duValAInterBasis N (duValMultiStepDivisor N s a b) ⟨j.val, by omega⟩ = 2 * b j := by
  rw [multiStep_of_last N a b j hj ⟨j.val, by omega⟩ (le_refl _) (by dsimp only; omega),
    duValStepL_eq_zero_of_two_mul_add_one hn, cast_zero_vec, duValAInterBasis_zero,
    duValAInterBasis_duValStepL'_of_two_mul_add_one hn]; ring

private lemma multiStep_of_earlier {N s : ℕ} (hs : 2 * s ≤ N + 1) (a b : Fin s → ℚ) (j : Fin s)
    (hj : j.val + 1 < s) (k : Fin N) (hk : k.val = j.val ∨ k.val = N - 1 - j.val) :
    duValAInterBasis N (duValMultiStepDivisor N s a b) k =
      (a j * duValAInterBasis N (Int.cast ∘ duValStepL N j.val) k +
        b j * duValAInterBasis N (Int.cast ∘ duValStepL' N j.val) k) +
      (a ⟨j.val + 1, hj⟩ * duValAInterBasis N (Int.cast ∘ duValStepL N (j.val + 1)) k +
        b ⟨j.val + 1, hj⟩ * duValAInterBasis N (Int.cast ∘ duValStepL' N (j.val + 1)) k) := by
  let j' : Fin s := ⟨j.val + 1, hj⟩
  have hjj' : j ≠ j' := fun h ↦ by have := congrArg Fin.val h; dsimp [j'] at this; omega
  rw [multiStep_expand, ← Finset.sum_subset (Finset.subset_univ {j, j'}), Finset.sum_pair hjj']
  intro m _ hm; have hm_lt := m.isLt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, j'] at hm
  rw [basis_stepL (by omega), basis_stepL' (by omega)]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Earlier-step (`j + 1 < s`) left intersection `(n_j * a j + b j) - ((n_{j+1} - 1) * a' + b')`. -/
theorem duValAInterBasis_multiStep_earlier_left {N s : ℕ} (hs : 2 * s ≤ N + 1) (a b : Fin s → ℚ)
    (j : Fin s) (hj : j.val + 1 < s) :
    duValAInterBasis N (duValMultiStepDivisor N s a b) ⟨j.val, by omega⟩ =
      (((N - 2 * j.val : ℕ) : ℚ) * a j + b j) -
        ((((N - 2 * (j.val + 1) : ℕ) : ℚ) - 1) * a ⟨j.val + 1, hj⟩ + b ⟨j.val + 1, hj⟩) := by
  rw [multiStep_of_earlier hs a b j hj ⟨j.val, by omega⟩ (Or.inl rfl),
    duValAInterBasis_duValStepL_left (by omega), duValAInterBasis_duValStepL'_left (by omega),
    basis_stepL (by omega), basis_stepL' (by omega)]; dsimp only
  split_ifs <;> first | (exfalso; omega) | ring

/-- Earlier-step (`j + 1 < s`) right strict-transform intersection `(b j - a j) - b (j + 1)`. -/
theorem duValAInterBasis_multiStep_earlier_right {N s : ℕ} (hs : 2 * s ≤ N + 1) (a b : Fin s → ℚ)
    (j : Fin s) (hj : j.val + 1 < s) :
    duValAInterBasis N (duValMultiStepDivisor N s a b) ⟨N - 1 - j.val, by omega⟩ =
      (b j - a j) - b ⟨j.val + 1, hj⟩ := by
  rw [multiStep_of_earlier hs a b j hj ⟨N - 1 - j.val, by omega⟩ (Or.inr rfl),
    duValAInterBasis_duValStepL_right (by omega), duValAInterBasis_duValStepL'_right (by omega),
    basis_stepL (by omega), basis_stepL' (by omega)]; dsimp only
  split_ifs <;> first | (exfalso; omega) | ring

/-- Vanishing of `duValMultiStepDivisor N s a b · E_k` on residual curves `s ≤ k < N - s`. -/
theorem duValAInterBasis_multiStep_residual {N s : ℕ} (a b : Fin s → ℚ) {k : Fin N}
    (hk₁ : s ≤ k.val) (hk₂ : k.val < N - s) :
    duValAInterBasis N (duValMultiStepDivisor N s a b) k = 0 := by
  rw [multiStep_expand]; refine Finset.sum_eq_zero fun m _ ↦ ?_; have hm := m.isLt
  rw [duValAInterBasis_duValStepL_of_interior (by omega) (by omega),
    duValAInterBasis_duValStepL'_of_interior (by omega) (by omega)]; ring

/-- Strict-ampleness criterion on extracted curves (`k < s` or `N - s ≤ k`, `2 * s ≤ N + 1`). -/
theorem duValMultiStepDivisor_strictAmple_iff {N s : ℕ} (hs : 2 * s ≤ N + 1) (a b : Fin s → ℚ) :
    (∀ k : Fin N, k.val < s ∨ N - s ≤ k.val →
      0 < duValAInterBasis N (duValMultiStepDivisor N s a b) k) ↔ ∀ j : Fin s,
        if hj : j.val + 1 < s then
          ((((N - 2 * (j.val + 1) : ℕ) : ℚ) - 1) * a ⟨j.val + 1, hj⟩ + b ⟨j.val + 1, hj⟩ <
            ((N - 2 * j.val : ℕ) : ℚ) * a j + b j) ∧ a j + b ⟨j.val + 1, hj⟩ < b j
        else if 2 ≤ N - 2 * j.val then 0 < ((N - 2 * j.val : ℕ) : ℚ) * a j + b j ∧ a j < b j
        else 0 < b j := by
  let D := duValMultiStepDivisor N s a b
  have hpair : (∀ k : Fin N, k.val < s ∨ N - s ≤ k.val → 0 < duValAInterBasis N D k) ↔
      ∀ j : Fin s, 0 < duValAInterBasis N D ⟨j.val, by have := j.isLt; omega⟩ ∧
        0 < duValAInterBasis N D ⟨N - 1 - j.val, by have := j.isLt; omega⟩ := by
    refine ⟨fun h j ↦ ⟨h _ (Or.inl j.isLt), h _ (Or.inr (by dsimp only; have := j.isLt; omega))⟩,
      fun h k hk ↦ ?_⟩
    have hkN := k.isLt; rcases hk with hleft | hright; · exact (h ⟨k.val, hleft⟩).1
    · rw [show k = ⟨N - 1 - (N - 1 - k.val), by omega⟩ from Fin.ext (by dsimp only; omega)]
      exact (h ⟨N - 1 - k.val, by omega⟩).2
  rw [hpair]; refine forall_congr' fun j ↦ ?_; have hj_lt := j.isLt; split_ifs with hj hn
  · rw [duValAInterBasis_multiStep_earlier_left hs a b j hj,
      duValAInterBasis_multiStep_earlier_right hs a b j hj]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · rw [duValAInterBasis_multiStep_last_left a b j (by omega) hn,
      duValAInterBasis_multiStep_last_right a b j (by omega) hn]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  · rw [show (⟨N - 1 - j.val, by omega⟩ : Fin N) = ⟨j.val, by omega⟩ from
      Fin.ext (by dsimp only; omega), and_self,
      duValAInterBasis_multiStep_last_of_two_mul_add_one a b j (by omega) (by omega)]
    constructor <;> intro h <;> linarith

/-- Specialization of `duValMultiStepDivisor_strictAmple_iff` when `2 * s ≤ N` ($n_j \ge 2$). -/
theorem duValMultiStepDivisor_strictAmple_iff_of_two_mul_le {N s : ℕ} (hs : 2 * s ≤ N)
    (a b : Fin s → ℚ) :
    (∀ k : Fin N, k.val < s ∨ N - s ≤ k.val →
      0 < duValAInterBasis N (duValMultiStepDivisor N s a b) k) ↔ ∀ j : Fin s,
        if hj : j.val + 1 < s then
          ((((N - 2 * (j.val + 1) : ℕ) : ℚ) - 1) * a ⟨j.val + 1, hj⟩ + b ⟨j.val + 1, hj⟩ <
            ((N - 2 * j.val : ℕ) : ℚ) * a j + b j) ∧ a j + b ⟨j.val + 1, hj⟩ < b j
        else 0 < ((N - 2 * j.val : ℕ) : ℚ) * a j + b j ∧ a j < b j := by
  rw [duValMultiStepDivisor_strictAmple_iff (by omega) a b]; refine forall_congr' fun j ↦ ?_
  by_cases hj : j.val + 1 < s; · rw [dite_eq_left hj, dite_eq_left hj]
  · rw [dite_eq_right hj, dite_eq_right hj, ite_eq_left (by have := j.isLt; omega)]

/-- Setting `(a j, b j) = (1, 3)` and `b (j + 1) = 3` on two consecutive blowup steps produces a
strictly negative intersection `-1 < 0` on `E_{N - 1 - j}`. -/
theorem duValAInterBasis_multiStep_right_eq_neg_one {N s : ℕ} (hs : 2 * s ≤ N + 1)
    {a b : Fin s → ℚ} (j : Fin s) (hj : j.val + 1 < s) (ha : a j = 1) (hb : b j = 3)
    (hb' : b ⟨j.val + 1, hj⟩ = 3) :
    duValAInterBasis N (duValMultiStepDivisor N s a b) ⟨N - 1 - j.val, by omega⟩ = -1 := by
  rw [duValAInterBasis_multiStep_earlier_right hs a b j hj, ha, hb, hb']; norm_num

/-- Two-step uniform `(a, b) = (1, 3)` counterexample for `4 ≤ N`: positive on `E_0`, `E_1`, and
`E_{N - 2}`, but `-1 < 0` on `E_{N - 1}`, failing strict ampleness on the extracted tree. -/
theorem not_strictAmple_duValMultiStepDivisor_one_three {N : ℕ} (hN : 4 ≤ N) :
    let D := duValMultiStepDivisor N 2 (fun _ ↦ 1) (fun _ ↦ 3)
    duValAInterBasis N D ⟨0, by omega⟩ = 3 ∧ 0 < duValAInterBasis N D ⟨1, by omega⟩ ∧
      duValAInterBasis N D ⟨N - 2, by omega⟩ = 2 ∧ duValAInterBasis N D ⟨N - 1, by omega⟩ = -1 ∧
      ¬ (∀ k : Fin N, k.val < 2 ∨ N - 2 ≤ k.val → 0 < duValAInterBasis N D k) := by
  dsimp only
  have hE0 := duValAInterBasis_multiStep_earlier_left (N := N) (s := 2) (by omega)
    (fun _ ↦ 1) (fun _ ↦ 3) ⟨0, by decide⟩ (by decide)
  have hE1 := duValAInterBasis_multiStep_last_left (N := N) (s := 2)
    (fun _ ↦ 1) (fun _ ↦ 3) ⟨1, by decide⟩ rfl (by omega)
  have hEN2 := duValAInterBasis_multiStep_last_right (N := N) (s := 2)
    (fun _ ↦ 1) (fun _ ↦ 3) ⟨1, by decide⟩ rfl (by omega)
  have hEN1 : duValAInterBasis N (duValMultiStepDivisor N 2 (fun _ ↦ 1) (fun _ ↦ 3))
      ⟨N - 1, by omega⟩ = -1 := duValAInterBasis_multiStep_right_eq_neg_one (N := N) (s := 2)
    (by omega) ⟨0, by decide⟩ (by decide) rfl rfl rfl
  dsimp only at hE0 hE1 hEN2; refine ⟨?_, by rw [hE1]; positivity, ?_, hEN1, fun hall ↦ ?_⟩
  · rw [hE0]; simp only [Nat.mul_zero, Nat.sub_zero]; push_cast [Nat.cast_sub (by omega : 2 ≤ N)]
    ring
  · rw [show (⟨N - 2, by omega⟩ : Fin N) = ⟨N - 1 - 1, by omega⟩ from
      Fin.ext (by dsimp only; omega), hEN2]; norm_num
  · linarith [hall ⟨N - 1, by omega⟩ (Or.inr (by dsimp only; omega))]

end MultiStep

/-! ### Section 5: Non-Vacuity and Positive/Negative Witnesses -/

section Witnesses

/-- Concrete non-vacuity and separation witnesses for iterated partial Du Val resolutions over `ℚ`:
on $A_4$ (`s = 2`), `a = ![1, 1]` and `b = ![4, 2]` satisfy `0 < D · E_k` (`D² = -82`); on $A_5$
(`s = 2`), they pair positively on `{0, 1, 3, 4}` and vanish on `E_2`; whereas `(1, 3)` on $A_4$
gives `-1 < 0` on `E_3`. -/
theorem exists_nontrivial_duValPartialResolution_witnesses :
    Nontrivial (Fin 4 → ℚ) ∧
    (let D4 := duValMultiStepDivisor 4 2 ![1, 1] ![4, 2]
     (∀ k : Fin 4, 0 < duValAInterBasis 4 D4 k) ∧ duValAInterForm 4 D4 D4 = -82) ∧
    (let D5 := duValMultiStepDivisor 5 2 ![1, 1] ![4, 2]
     (∀ k : Fin 5, k.val < 2 ∨ 3 ≤ k.val → 0 < duValAInterBasis 5 D5 k) ∧
       duValAInterBasis 5 D5 2 = 0) ∧
    (let D4_bad := duValMultiStepDivisor 4 2 (fun _ ↦ 1) (fun _ ↦ 3)
     duValAInterBasis 4 D4_bad 3 = -1 ∧ ¬ ∀ k : Fin 4, 0 < duValAInterBasis 4 D4_bad k) := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · dsimp only; have hamp : ∀ k : Fin 4, k.val < 2 ∨ 4 - 2 ≤ k.val →
        0 < duValAInterBasis 4 (duValMultiStepDivisor 4 2 ![1, 1] ![4, 2]) k := by
      rw [duValMultiStepDivisor_strictAmple_iff_of_two_mul_le (by decide)]
      intro j; fin_cases j <;> norm_num
    refine ⟨fun k ↦ hamp k (by have := k.isLt; omega), ?_⟩
    rw [duValAInterForm_duValMultiStepDivisor_self (by decide), Fin.sum_univ_two]; norm_num
  · dsimp only; have hamp : ∀ k : Fin 5, k.val < 2 ∨ 5 - 2 ≤ k.val →
        0 < duValAInterBasis 5 (duValMultiStepDivisor 5 2 ![1, 1] ![4, 2]) k := by
      rw [duValMultiStepDivisor_strictAmple_iff_of_two_mul_le (by decide)]
      intro j; fin_cases j <;> norm_num
    exact ⟨hamp, duValAInterBasis_multiStep_residual _ _ (k := 2) (by decide) (by decide)⟩
  · dsimp only; obtain ⟨-, -, -, h3, hnot⟩ :=
      not_strictAmple_duValMultiStepDivisor_one_three (N := 4) (by decide)
    exact ⟨h3, fun hall ↦ hnot fun k _ ↦ hall k⟩

end Witnesses

end AlgebraicGeometry
