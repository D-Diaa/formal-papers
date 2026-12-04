module

public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Gauge

/-!
# Sign-Atomic Polytopes, Extreme Points, and the Tensor Gauge Norm

This module develops sign-atomic rank-one sets, sign-atomic gauge polytopes, and the tensor gauge
norm on real multiway coordinate arrays `((k : Fin d) → Fin (n k)) → ℝ` inside
`namespace PaperLib.Matrix`.

## Main declarations

* `PaperLib.Matrix.IsSignFactorFamily`, `PaperLib.Matrix.signRankOneSet`: mode factor families
  with entries in `{-1, 1}` and scaled sign-atomic rank-one sets
  `{A | cpRank A = 1 ∧ ∀ I, A I = -lam ∨ A I = lam}`, together with positive dilation invariance,
  negation symmetry, finiteness, and outer-product characterization.
* `PaperLib.Matrix.signGaugePolytope`, `PaperLib.Matrix.outerProd_mem_signGaugePolytope_one`,
  `PaperLib.Matrix.extremePoints_signGaugePolytope`,
  `PaperLib.Matrix.exists_mem_signRankOneSet_frobeniusInner_le`: convex hull
  `C_lam = conv(S_lam)`, compactness, balancedness, unit-box outer-product inclusion,
  standard-basis and `ℓ₁`-ball inclusion, neighborhood-of-zero absorbency, exact extreme-point
  equality `ext(C_lam) = S_lam`, and linear-optimization attainment on `S_lam`.
* `PaperLib.Matrix.signGaugeNorm`, `PaperLib.Matrix.signGaugeNorm_eq_gauge`,
  `PaperLib.Matrix.signGaugeNorm_le_iff_mem_smul`, `PaperLib.Matrix.signGaugeNorm_outerProd`,
  `PaperLib.Matrix.HasBoundedCPFactors`, `PaperLib.Matrix.signGaugeNorm_le_cpRank_mul_norm`: the
  tensor gauge norm, identification with Mathlib's Minkowski `gauge`, continuity, closed-ball
  attainment, norm axioms, `‖·‖` vs `ℓ₁` sandwich bounds, exact rank-one identity, and
  bounded-factor CP-rank upper bound.
* `PaperLib.Matrix.hadamardSliceTensor222`, `PaperLib.Matrix.norm_hadamardSliceTensor222`,
  `PaperLib.Matrix.cpRank_hadamardSliceTensor222`,
  `PaperLib.Matrix.hasBoundedCPFactors_hadamardSliceTensor222`,
  `PaperLib.Matrix.signGaugeNorm_hadamardSliceTensor222`: explicit `2 × 2 × 2` Hadamard-slice
  tensor witnessing strict separation `1 = ‖H‖ < signGaugeNorm H = 2 = cpRank H * ‖H‖`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

open scoped Pointwise Topology

/-! ### 1. Sign factor families and sign-atomic rank-one sets -/

section SignRankOneSet

private lemma prod_eq_neg_one_or_one {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, f a = -1 ∨ f a = 1) :
    (∏ a ∈ s, f a) = -1 ∨ (∏ a ∈ s, f a) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inr Finset.prod_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases hf a (Finset.mem_insert_self a s) with ha1 | ha1 <;>
      rcases ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) with hs1 | hs1 <;>
      simp [ha1, hs1]

/-- A mode factor family `u : (k : Fin d) → Fin (n k) → ℝ` is a *sign factor family* if every
coordinate entry `u k i` belongs to `{-1, 1}`. -/
@[expose] def IsSignFactorFamily {d : ℕ} {n : Fin d → ℕ}
    (u : (k : Fin d) → Fin (n k) → ℝ) : Prop :=
  ∀ k i, u k i = -1 ∨ u k i = 1

/-- Definitional expansion of `PaperLib.Matrix.IsSignFactorFamily`. -/
theorem isSignFactorFamily_def {d : ℕ} {n : Fin d → ℕ} (u : (k : Fin d) → Fin (n k) → ℝ) :
    IsSignFactorFamily u ↔ ∀ k i, u k i = -1 ∨ u k i = 1 := Iff.rfl

/-- Simplification equivalence for `PaperLib.Matrix.IsSignFactorFamily`. -/
@[grind =] theorem isSignFactorFamily_iff {d : ℕ} {n : Fin d → ℕ}
    {u : (k : Fin d) → Fin (n k) → ℝ} :
    IsSignFactorFamily u ↔ ∀ k i, u k i = -1 ∨ u k i = 1 := Iff.rfl

/-- The all-ones mode factor family `1` is a sign factor family. -/
theorem isSignFactorFamily_one {d : ℕ} {n : Fin d → ℕ} :
    IsSignFactorFamily (1 : (k : Fin d) → Fin (n k) → ℝ) :=
  fun _ _ ↦ Or.inr rfl

/-- Negating every mode factor preserves `PaperLib.Matrix.IsSignFactorFamily`. -/
theorem IsSignFactorFamily.neg {d : ℕ} {n : Fin d → ℕ} {u : (k : Fin d) → Fin (n k) → ℝ}
    (hu : IsSignFactorFamily u) : IsSignFactorFamily (-u) := by
  intro k i; rcases hu k i with h | h <;> simp [h]

/-- The set of all sign factor families for fixed dimensions `(d, n)` is finite. -/
theorem finite_setOf_isSignFactorFamily (d : ℕ) (n : Fin d → ℕ) :
    {u : (k : Fin d) → Fin (n k) → ℝ | IsSignFactorFamily u}.Finite := by
  have hfin : (Set.univ.pi fun k : Fin d ↦
      Set.univ.pi fun _ : Fin (n k) ↦ ({(-1 : ℝ), 1} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ by simp
  exact hfin.subset fun u hu k _ i _ ↦ by simpa using hu k i

/-- The set of all sign factor families for fixed dimensions `(d, n)` is nonempty. -/
theorem nonempty_setOf_isSignFactorFamily (d : ℕ) (n : Fin d → ℕ) :
    {u : (k : Fin d) → Fin (n k) → ℝ | IsSignFactorFamily u}.Nonempty :=
  ⟨1, isSignFactorFamily_one⟩

/-- The *sign-atomic rank-one set* `S_lam` consisting of real coordinate tensors `A` of CP rank `1`
whose entries all belong to `{-lam, lam}`. -/
@[expose] def signRankOneSet (d : ℕ) (n : Fin d → ℕ) (lam : ℝ) :
    Set (((k : Fin d) → Fin (n k)) → ℝ) :=
  { A | cpRank A = 1 ∧ ∀ I, A I = -lam ∨ A I = lam }

/-- Definitional expansion of `PaperLib.Matrix.signRankOneSet`. -/
theorem signRankOneSet_def (d : ℕ) (n : Fin d → ℕ) (lam : ℝ) :
    signRankOneSet d n lam = { A | cpRank A = 1 ∧ ∀ I, A I = -lam ∨ A I = lam } := rfl

/-- Membership characterization for `PaperLib.Matrix.signRankOneSet`. -/
@[grind =] theorem mem_signRankOneSet_iff {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    {A : ((k : Fin d) → Fin (n k)) → ℝ} :
    A ∈ signRankOneSet d n lam ↔ cpRank A = 1 ∧ ∀ I, A I = -lam ∨ A I = lam := Iff.rfl

/-- Every sign-atomic rank-one set `PaperLib.Matrix.signRankOneSet d n lam` is finite. -/
theorem finite_signRankOneSet (d : ℕ) (n : Fin d → ℕ) (lam : ℝ) :
    (signRankOneSet d n lam).Finite := by
  have hfin : (Set.univ.pi fun _ : (k : Fin d) → Fin (n k) ↦ ({-lam, lam} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ ↦ by simp
  exact hfin.subset fun A hA I _ ↦ by simpa using hA.2 I

/-- Negating an element of `PaperLib.Matrix.signRankOneSet d n lam` stays in
`PaperLib.Matrix.signRankOneSet d n lam`. -/
theorem neg_mem_signRankOneSet {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    {A : ((k : Fin d) → Fin (n k)) → ℝ} (hA : A ∈ signRankOneSet d n lam) :
    -A ∈ signRankOneSet d n lam := by
  refine ⟨?_, fun I ↦ ?_⟩
  · have hsmul : (-A) = (-1 : ℝ) • A := by ext I; simp
    rw [hsmul, cpRank_smul_eq (by norm_num) A, hA.1]
  · rcases hA.2 I with h | h <;> simp [h]

/-- Pointwise negation symmetry `-(signRankOneSet d n lam) = signRankOneSet d n lam`. -/
@[simp, grind =] theorem neg_signRankOneSet (d : ℕ) (n : Fin d → ℕ) (lam : ℝ) :
    -(signRankOneSet d n lam) = signRankOneSet d n lam := by
  ext A
  exact ⟨fun h ↦ by simpa using neg_mem_signRankOneSet (Set.mem_neg.mp h),
    fun h ↦ Set.mem_neg.mpr (neg_mem_signRankOneSet h)⟩

/-- Nonzero dilation law `signRankOneSet d n lam = lam • signRankOneSet d n 1` for `lam ≠ 0`. -/
theorem signRankOneSet_eq_smul_of_ne_zero {d : ℕ} {n : Fin d → ℕ} {lam : ℝ} (hlam : lam ≠ 0) :
    signRankOneSet d n lam = lam • signRankOneSet d n 1 := by
  ext A
  constructor
  · intro hA
    refine ⟨lam⁻¹ • A, ⟨?_, fun I ↦ ?_⟩, smul_inv_smul₀ hlam A⟩
    · rw [cpRank_smul_eq (inv_ne_zero hlam) A, hA.1]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rcases hA.2 I with h | h
      · left; rw [h]; field_simp [hlam]
      · right; rw [h, inv_mul_cancel₀ hlam]
  · rintro ⟨B, hB, rfl⟩
    refine ⟨?_, fun I ↦ ?_⟩
    · rw [cpRank_smul_eq hlam B, hB.1]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rcases hB.2 I with h | h <;> simp [h]

/-- Positive dilation law `signRankOneSet d n lam = lam • signRankOneSet d n 1` for `0 < lam`. -/
theorem signRankOneSet_eq_smul {d : ℕ} {n : Fin d → ℕ} {lam : ℝ} (hlam : 0 < lam) :
    signRankOneSet d n lam = lam • signRankOneSet d n 1 :=
  signRankOneSet_eq_smul_of_ne_zero hlam.ne'

/-- Every tensor in `PaperLib.Matrix.signRankOneSet d n lam` with `0 ≤ lam` has supremum norm at
most `lam`. -/
theorem norm_le_of_mem_signRankOneSet {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    {A : ((k : Fin d) → Fin (n k)) → ℝ} (hA : A ∈ signRankOneSet d n lam) (hlam : 0 ≤ lam) :
    ‖A‖ ≤ lam := by
  rw [pi_norm_le_iff_of_nonneg hlam]
  intro I; rw [Real.norm_eq_abs]
  rcases hA.2 I with h | h <;> simp [h, abs_of_nonneg hlam]

/-- For positive order `0 < d`, positive mode dimensions `∀ k, 0 < n k`, and `0 < lam`, the
elements of `PaperLib.Matrix.signRankOneSet d n lam` are precisely the scaled outer products
`lam • Matrix.outerProd u` of sign factor families `u`. -/
theorem mem_signRankOneSet_iff_exists_isSignFactorFamily {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (hlam : 0 < lam)
    {A : ((k : Fin d) → Fin (n k)) → ℝ} :
    A ∈ signRankOneSet d n lam ↔
      ∃ u : (k : Fin d) → Fin (n k) → ℝ, IsSignFactorFamily u ∧ A = lam • outerProd u := by
  let I₀ : (k : Fin d) → Fin (n k) := fun k ↦ ⟨0, hn k⟩
  constructor
  · intro hA
    rw [signRankOneSet_eq_smul hlam] at hA
    rcases hA with ⟨B, hB, rfl⟩
    have hcp1 : IsCPDecomp B 1 := cpRank_le_iff.mp hB.1.le
    rcases (isCPDecomp_iff_unweighted hd).mp hcp1 with ⟨v, hv⟩
    let w : (k : Fin d) → Fin (n k) → ℝ := v 0
    have hBw : B = outerProd w := by simpa [w] using hv
    have hBI₀ : B I₀ = -1 ∨ B I₀ = 1 := hB.2 I₀
    have hBI₀_sq : B I₀ * B I₀ = 1 := by rcases hBI₀ with h | h <;> simp [h]
    have hw_ne : ∀ k : Fin d, w k (I₀ k) ≠ 0 := by
      have hprod : ∏ k : Fin d, w k (I₀ k) ≠ 0 := by
        rw [← outerProd_apply, ← hBw]
        rcases hBI₀ with h | h <;> simp [h]
      exact fun k ↦ Finset.prod_ne_zero_iff.mp hprod k (Finset.mem_univ k)
    let u' : (k : Fin d) → Fin (n k) → ℝ := fun k i ↦ w k i / w k (I₀ k)
    have hu'_eq : ∀ k i, u' k i = B (Function.update I₀ k i) * B I₀ := by
      intro k i
      have hupd : B (Function.update I₀ k i) = u' k i * B I₀ := by
        rw [hBw, outerProd_apply, outerProd_apply,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [Function.update_self, u']
        have herase :
            (∏ j ∈ Finset.univ.erase k, w j (Function.update I₀ k i j)) =
              ∏ j ∈ Finset.univ.erase k, w j (I₀ j) :=
          Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [herase]
        field_simp [hw_ne k]
      calc u' k i = u' k i * (B I₀ * B I₀) := by rw [hBI₀_sq, mul_one]
        _ = (u' k i * B I₀) * B I₀ := by ring
        _ = B (Function.update I₀ k i) * B I₀ := by rw [hupd]
    have hu'_sign : IsSignFactorFamily u' := by
      intro k i; rw [hu'_eq k i]
      rcases hB.2 (Function.update I₀ k i) with h1 | h1 <;>
        rcases hBI₀ with h2 | h2 <;> simp [h1, h2]
    have hB_eq : B = B I₀ • outerProd u' := by
      ext I
      simp only [Pi.smul_apply, smul_eq_mul, outerProd_apply, u', Finset.prod_div_distrib]
      have hnum : (∏ k : Fin d, w k (I k)) = B I := by rw [hBw, outerProd_apply]
      have hden : (∏ k : Fin d, w k (I₀ k)) = B I₀ := by rw [hBw, outerProd_apply]
      rw [hnum, hden]
      rcases hBI₀ with h0 | h0 <;> rw [h0] <;> ring
    let k₀ : Fin d := ⟨0, hd⟩
    let u : (k : Fin d) → Fin (n k) → ℝ := Function.update u' k₀ (B I₀ • u' k₀)
    refine ⟨u, ?_, ?_⟩
    · intro k i
      by_cases hk : k = k₀
      · subst hk
        simp only [u, Function.update_self, Pi.smul_apply, smul_eq_mul]
        rcases hBI₀ with h1 | h1 <;> rcases hu'_sign k₀ i with h2 | h2 <;> simp [h1, h2]
      · simp only [u, Function.update_of_ne hk]
        exact hu'_sign k i
    · congr 1
      rw [show outerProd u = B I₀ • outerProd u' by
        simpa only [u, Function.update_eq_self] using outerProd_update_smul u' k₀ (B I₀) (u' k₀)]
      exact hB_eq
  · rintro ⟨u, hu, rfl⟩
    have hsign_prod : ∀ I : (k : Fin d) → Fin (n k), outerProd u I = -1 ∨ outerProd u I = 1 :=
      fun I ↦ by
        rw [outerProd_apply]
        exact prod_eq_neg_one_or_one Finset.univ (fun k ↦ u k (I k)) fun k _ ↦ hu k (I k)
    have hne : outerProd u ≠ 0 := by
      intro hzero
      have h0 : outerProd u I₀ = 0 := congr_fun hzero I₀
      rcases hsign_prod I₀ with h | h <;> linarith
    refine ⟨?_, fun I ↦ ?_⟩
    · rw [cpRank_smul_eq hlam.ne', cpRank_outerProd_eq_one hne]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rcases hsign_prod I with h | h <;> rw [h] <;> simp

/-- Scaling `Matrix.outerProd u` of a sign factor family `u` by `lam > 0` lands in
`PaperLib.Matrix.signRankOneSet d n lam` when `0 < d` and `∀ k, 0 < n k`. -/
theorem smul_outerProd_mem_signRankOneSet {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (hlam : 0 < lam)
    {u : (k : Fin d) → Fin (n k) → ℝ} (hu : IsSignFactorFamily u) :
    lam • outerProd u ∈ signRankOneSet d n lam :=
  (mem_signRankOneSet_iff_exists_isSignFactorFamily hd hn hlam).mpr ⟨u, hu, rfl⟩

/-- The outer product `Matrix.outerProd u` of a sign factor family `u` belongs to
`PaperLib.Matrix.signRankOneSet d n 1` when `0 < d` and `∀ k, 0 < n k`. -/
theorem outerProd_mem_signRankOneSet_one {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k)
    {u : (k : Fin d) → Fin (n k) → ℝ} (hu : IsSignFactorFamily u) :
    outerProd u ∈ signRankOneSet d n 1 := by
  simpa using smul_outerProd_mem_signRankOneSet hd hn zero_lt_one hu

/-- For `0 < d`, `∀ k, 0 < n k`, and `0 < lam`, `PaperLib.Matrix.signRankOneSet d n lam` is
nonempty. -/
theorem nonempty_signRankOneSet {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (hlam : 0 < lam) :
    (signRankOneSet d n lam).Nonempty :=
  ⟨lam • outerProd 1, smul_outerProd_mem_signRankOneSet hd hn hlam isSignFactorFamily_one⟩

end SignRankOneSet

/-! ### 2. Sign-atomic gauge polytopes, absorbency, and extreme points -/

section SignGaugePolytope

/-- The *sign-atomic gauge polytope* `C_lam := convexHull ℝ (signRankOneSet d n lam)`. -/
@[expose] def signGaugePolytope (d : ℕ) (n : Fin d → ℕ) (lam : ℝ) :
    Set (((k : Fin d) → Fin (n k)) → ℝ) :=
  convexHull ℝ (signRankOneSet d n lam)

/-- Definitional expansion of `PaperLib.Matrix.signGaugePolytope`. -/
theorem signGaugePolytope_def (d : ℕ) (n : Fin d → ℕ) (lam : ℝ) :
    signGaugePolytope d n lam = convexHull ℝ (signRankOneSet d n lam) := rfl

/-- `PaperLib.Matrix.signRankOneSet d n lam` is contained in
`PaperLib.Matrix.signGaugePolytope d n lam`. -/
theorem subset_signGaugePolytope (d : ℕ) (n : Fin d → ℕ) (lam : ℝ) :
    signRankOneSet d n lam ⊆ signGaugePolytope d n lam :=
  subset_convexHull ℝ _

/-- `PaperLib.Matrix.signGaugePolytope d n lam` is convex over `ℝ`. -/
theorem convex_signGaugePolytope (d : ℕ) (n : Fin d → ℕ) (lam : ℝ) :
    Convex ℝ (signGaugePolytope d n lam) :=
  convex_convexHull ℝ _

/-- Nonzero dilation law `signGaugePolytope d n lam = lam • signGaugePolytope d n 1` for
`lam ≠ 0`. -/
theorem signGaugePolytope_eq_smul_of_ne_zero {d : ℕ} {n : Fin d → ℕ} {lam : ℝ} (hlam : lam ≠ 0) :
    signGaugePolytope d n lam = lam • signGaugePolytope d n 1 := by
  rw [signGaugePolytope_def, signRankOneSet_eq_smul_of_ne_zero hlam, convexHull_smul,
    ← signGaugePolytope_def]

/-- Positive dilation law `signGaugePolytope d n lam = lam • signGaugePolytope d n 1` for
`0 < lam`. -/
theorem signGaugePolytope_eq_smul {d : ℕ} {n : Fin d → ℕ} {lam : ℝ} (hlam : 0 < lam) :
    signGaugePolytope d n lam = lam • signGaugePolytope d n 1 :=
  signGaugePolytope_eq_smul_of_ne_zero hlam.ne'

/-- `PaperLib.Matrix.signGaugePolytope d n lam` is compact. -/
theorem isCompact_signGaugePolytope (d : ℕ) (n : Fin d → ℕ) (lam : ℝ) :
    IsCompact (signGaugePolytope d n lam) :=
  (finite_signRankOneSet d n lam).isCompact_convexHull ℝ

/-- `PaperLib.Matrix.signGaugePolytope d n lam` is closed. -/
theorem isClosed_signGaugePolytope (d : ℕ) (n : Fin d → ℕ) (lam : ℝ) :
    IsClosed (signGaugePolytope d n lam) :=
  (isCompact_signGaugePolytope d n lam).isClosed

/-- `PaperLib.Matrix.signGaugePolytope d n lam` is bounded in the norm bornology. -/
theorem isBounded_signGaugePolytope (d : ℕ) (n : Fin d → ℕ) (lam : ℝ) :
    Bornology.IsBounded (signGaugePolytope d n lam) :=
  (isCompact_signGaugePolytope d n lam).isBounded

/-- Pointwise negation symmetry `-(signGaugePolytope d n lam) = signGaugePolytope d n lam`. -/
@[simp, grind =] theorem neg_signGaugePolytope (d : ℕ) (n : Fin d → ℕ) (lam : ℝ) :
    -(signGaugePolytope d n lam) = signGaugePolytope d n lam := by
  rw [signGaugePolytope_def, ← convexHull_neg, neg_signRankOneSet, ← signGaugePolytope_def]

/-- Negating an element of `PaperLib.Matrix.signGaugePolytope d n lam` stays in
`PaperLib.Matrix.signGaugePolytope d n lam`. -/
theorem neg_mem_signGaugePolytope {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    {x : ((k : Fin d) → Fin (n k)) → ℝ} (hx : x ∈ signGaugePolytope d n lam) :
    -x ∈ signGaugePolytope d n lam := by
  rw [← neg_signGaugePolytope]
  exact Set.neg_mem_neg.mpr hx

/-- For `0 < d`, `∀ k, 0 < n k`, and `0 < lam`, `PaperLib.Matrix.signGaugePolytope d n lam` is
nonempty. -/
theorem nonempty_signGaugePolytope {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (hlam : 0 < lam) :
    (signGaugePolytope d n lam).Nonempty :=
  (nonempty_signRankOneSet hd hn hlam).mono (subset_signGaugePolytope d n lam)

/-- For `0 < d`, `∀ k, 0 < n k`, and `0 < lam`, the origin `0` belongs to
`PaperLib.Matrix.signGaugePolytope d n lam`. -/
theorem zero_mem_signGaugePolytope {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (hlam : 0 < lam) :
    (0 : ((k : Fin d) → Fin (n k)) → ℝ) ∈ signGaugePolytope d n lam := by
  obtain ⟨x, hx⟩ := nonempty_signGaugePolytope hd hn hlam
  have h0 : (0 : ((k : Fin d) → Fin (n k)) → ℝ) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) := by
    ext I
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  rw [h0]
  exact (convex_signGaugePolytope d n lam) hx (neg_mem_signGaugePolytope hx)
    (by norm_num) (by norm_num) (by norm_num)

/-- For `0 < d` and `∀ k, 0 < n k`, the origin `0` belongs to
`PaperLib.Matrix.signGaugePolytope d n 1`. -/
theorem zero_mem_signGaugePolytope_one {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) :
    (0 : ((k : Fin d) → Fin (n k)) → ℝ) ∈ signGaugePolytope d n 1 :=
  zero_mem_signGaugePolytope hd hn zero_lt_one

/-- For `0 < d` and `∀ k, 0 < n k`, `PaperLib.Matrix.signGaugePolytope d n 1` is balanced over
`ℝ`. -/
theorem balanced_signGaugePolytope_one {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) :
    Balanced ℝ (signGaugePolytope d n 1) := by
  intro a ha
  rw [Real.norm_eq_abs] at ha
  rintro _ ⟨x, hx, rfl⟩
  change a • x ∈ signGaugePolytope d n 1
  by_cases ha0 : 0 ≤ a
  · have ha1 : a ≤ 1 := by linarith [abs_of_nonneg ha0]
    exact (convex_signGaugePolytope d n 1).smul_mem_of_zero_mem
      (zero_mem_signGaugePolytope_one hd hn) hx ⟨ha0, ha1⟩
  · push Not at ha0
    have hna0 : 0 ≤ -a := by linarith
    have hna1 : -a ≤ 1 := by linarith [abs_of_neg ha0]
    have hrewrite : a • x = (-a) • (-x) := by simp
    rw [hrewrite]
    exact (convex_signGaugePolytope d n 1).smul_mem_of_zero_mem
      (zero_mem_signGaugePolytope_one hd hn) (neg_mem_signGaugePolytope hx) ⟨hna0, hna1⟩

/-- Every element of `PaperLib.Matrix.signGaugePolytope d n lam` with `0 ≤ lam` has supremum norm
at most `lam`. -/
theorem norm_le_of_mem_signGaugePolytope {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    {x : ((k : Fin d) → Fin (n k)) → ℝ} (hx : x ∈ signGaugePolytope d n lam) (hlam : 0 ≤ lam) :
    ‖x‖ ≤ lam := by
  have hsub : signGaugePolytope d n lam ⊆
      Metric.closedBall (0 : ((k : Fin d) → Fin (n k)) → ℝ) lam :=
    convexHull_min (fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_mem_signRankOneSet hs hlam)
      (convex_closedBall _ _)
  simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx

/-- Every coordinate entry of `x ∈ PaperLib.Matrix.signGaugePolytope d n lam` (`0 ≤ lam`) has
absolute value at most `lam`. -/
theorem abs_apply_le_of_mem_signGaugePolytope {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    {x : ((k : Fin d) → Fin (n k)) → ℝ} (hx : x ∈ signGaugePolytope d n lam) (hlam : 0 ≤ lam)
    (I : (k : Fin d) → Fin (n k)) :
    |x I| ≤ lam := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm x I).trans (norm_le_of_mem_signGaugePolytope hx hlam)

/-- Multilinear unit-box inclusion: for `0 < d` and `∀ k, 0 < n k`, if every factor coordinate
satisfies `|u k i| ≤ 1`, then `Matrix.outerProd u ∈ PaperLib.Matrix.signGaugePolytope d n 1`. -/
theorem outerProd_mem_signGaugePolytope_one {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k)
    {u : (k : Fin d) → Fin (n k) → ℝ} (hu : ∀ k i, |u k i| ≤ 1) :
    outerProd u ∈ signGaugePolytope d n 1 := by
  suffices haux : ∀ (S : Finset (Σ k : Fin d, Fin (n k)))
      (v : (k : Fin d) → Fin (n k) → ℝ),
      (∀ k i, |v k i| ≤ 1) →
      (∀ p : Σ k : Fin d, Fin (n k), p ∉ S → v p.1 p.2 = -1 ∨ v p.1 p.2 = 1) →
      outerProd v ∈ signGaugePolytope d n 1 by
    exact haux Finset.univ u hu fun p hp ↦ False.elim (hp (Finset.mem_univ p))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro v _ hv_sign
    exact subset_signGaugePolytope d n 1 <|
      outerProd_mem_signRankOneSet_one hd hn fun k i ↦ hv_sign ⟨k, i⟩ (Finset.notMem_empty _)
  | insert p S hp ih =>
    rcases p with ⟨k, i⟩
    intro v hv_bd hv_sign
    set t : ℝ := v k i
    obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp (hv_bd k i)
    let fm : Fin (n k) → ℝ := Function.update (v k) i (-1)
    let fp : Fin (n k) → ℝ := Function.update (v k) i 1
    let vm : (j : Fin d) → Fin (n j) → ℝ := Function.update v k fm
    let vp : (j : Fin d) → Fin (n j) → ℝ := Function.update v k fp
    have hvk : v k = ((1 - t) / 2) • fm + ((1 + t) / 2) • fp := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fm, fp]
      by_cases hj : j = i
      · subst hj; simp [t]; ring
      · simp [hj]; ring
    have hv_decomp :
        outerProd v = ((1 - t) / 2) • outerProd vm + ((1 + t) / 2) • outerProd vp := by
      conv_lhs => rw [← Function.update_eq_self k v, hvk]
      rw [outerProd_update_add, outerProd_update_smul, outerProd_update_smul]
    have hbd_step : ∀ c : ℝ, |c| ≤ 1 → ∀ k' i',
        |Function.update v k (Function.update (v k) i c) k' i'| ≤ 1 := by
      intro c hc k' i'
      by_cases hk' : k' = k
      · subst hk'
        simp only [Function.update_self]
        by_cases hi' : i' = i
        · subst hi'; simpa using hc
        · simp [hi', hv_bd k' i']
      · simp [hk', hv_bd k' i']
    have hsign_step : ∀ c : ℝ, (c = -1 ∨ c = 1) → ∀ q : Σ j : Fin d, Fin (n j), q ∉ S →
        Function.update v k (Function.update (v k) i c) q.1 q.2 = -1 ∨
          Function.update v k (Function.update (v k) i c) q.1 q.2 = 1 := by
      intro c hc q hqS
      by_cases hqp : q = ⟨k, i⟩
      · subst hqp; simpa using hc
      · have hq_ins : q ∉ insert (⟨k, i⟩ : Σ j : Fin d, Fin (n j)) S :=
          fun hmem ↦ (Finset.mem_insert.mp hmem).elim hqp hqS
        rcases q with ⟨k', i'⟩
        by_cases hk' : k' = k
        · subst hk'
          have hi' : i' ≠ i := fun h ↦ hqp (by subst h; rfl)
          simpa [hi'] using hv_sign ⟨k', i'⟩ hq_ins
        · simpa [hk'] using hv_sign ⟨k', i'⟩ hq_ins
    have hmem_m : outerProd vm ∈ signGaugePolytope d n 1 :=
      ih vm (hbd_step (-1) (by norm_num)) (hsign_step (-1) (Or.inl rfl))
    have hmem_p : outerProd vp ∈ signGaugePolytope d n 1 :=
      ih vp (hbd_step 1 (by norm_num)) (hsign_step 1 (Or.inr rfl))
    rw [hv_decomp]
    exact (convex_signGaugePolytope d n 1) hmem_m hmem_p (by linarith) (by linarith) (by ring)

/-- Every standard coordinate basis tensor `Pi.single I 1` belongs to
`PaperLib.Matrix.signGaugePolytope d n 1` when `0 < d` and `∀ k, 0 < n k`. -/
theorem single_one_mem_signGaugePolytope_one {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (I : (k : Fin d) → Fin (n k)) :
    Pi.single I (1 : ℝ) ∈ signGaugePolytope d n 1 := by
  rw [← outerProd_single_one I]
  refine outerProd_mem_signGaugePolytope_one hd hn fun k i ↦ ?_
  by_cases hi : i = I k <;> simp [hi]

/-- Every negated standard coordinate basis tensor `-Pi.single I 1` belongs to
`PaperLib.Matrix.signGaugePolytope d n 1` when `0 < d` and `∀ k, 0 < n k`. -/
theorem neg_single_one_mem_signGaugePolytope_one {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (I : (k : Fin d) → Fin (n k)) :
    -Pi.single I (1 : ℝ) ∈ signGaugePolytope d n 1 :=
  neg_mem_signGaugePolytope (single_one_mem_signGaugePolytope_one hd hn I)

/-- Every tensor `ψ` belongs to `(∑ I, |ψ I|) • PaperLib.Matrix.signGaugePolytope d n 1` when
`0 < d` and `∀ k, 0 < n k`. -/
theorem mem_sum_abs_smul_signGaugePolytope_one {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    ψ ∈ (∑ I, |ψ I|) • signGaugePolytope d n 1 := by
  set L : ℝ := ∑ I, |ψ I|
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun I _ ↦ abs_nonneg (ψ I)
  rcases hL_nonneg.eq_or_lt with hL0 | hL_pos
  · have hψ0 : ψ = 0 := by
      ext I
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun J _ ↦ abs_nonneg (ψ J)).mp hL0.symm
      exact abs_eq_zero.mp (hzero I (Finset.mem_univ I))
    rw [hψ0, ← hL0]
    exact ⟨0, zero_mem_signGaugePolytope_one hd hn, by simp⟩
  · let atom : ((k : Fin d) → Fin (n k)) → ((k : Fin d) → Fin (n k)) → ℝ :=
      fun I ↦ if 0 ≤ ψ I then Pi.single I 1 else -Pi.single I 1
    have hatom_mem : ∀ I, atom I ∈ signGaugePolytope d n 1 := fun I ↦ by
      dsimp only [atom]
      split_ifs
      · exact single_one_mem_signGaugePolytope_one hd hn I
      · exact neg_single_one_mem_signGaugePolytope_one hd hn I
    have hatom_smul : ∀ I, |ψ I| • atom I = ψ I • Pi.single I (1 : ℝ) := fun I ↦ by
      dsimp only [atom]
      split_ifs with hI
      · rw [abs_of_nonneg hI]
      · push Not at hI; rw [abs_of_neg hI, neg_smul_neg]
    have hsum_weights : ∑ I : (k : Fin d) → Fin (n k), |ψ I| / L = 1 := by
      rw [← Finset.sum_div]; exact div_self hL_pos.ne'
    have hcomb_mem :
        (∑ I : (k : Fin d) → Fin (n k), (|ψ I| / L) • atom I) ∈ signGaugePolytope d n 1 :=
      (convex_signGaugePolytope d n 1).sum_mem
        (fun I _ ↦ div_nonneg (abs_nonneg (ψ I)) hL_pos.le)
        hsum_weights (fun I _ ↦ hatom_mem I)
    refine ⟨∑ I, (|ψ I| / L) • atom I, hcomb_mem, ?_⟩
    change L • ∑ I, (|ψ I| / L) • atom I = ψ
    rw [Finset.smul_sum]
    calc ∑ I, L • ((|ψ I| / L) • atom I)
        = ∑ I, |ψ I| • atom I :=
          Finset.sum_congr rfl fun I _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hL_pos.ne']
      _ = ∑ I, ψ I • Pi.single I (1 : ℝ) := Finset.sum_congr rfl fun I _ ↦ hatom_smul I
      _ = ψ := by ext J; simp [Pi.single_apply]

/-- Closed unit `ℓ₁`-ball inclusion: if `∑ I, |ψ I| ≤ 1`, then
`ψ ∈ PaperLib.Matrix.signGaugePolytope d n 1` when `0 < d` and `∀ k, 0 < n k`. -/
theorem mem_signGaugePolytope_one_of_sum_abs_le_one {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k)
    {ψ : ((k : Fin d) → Fin (n k)) → ℝ} (hψ : ∑ I, |ψ I| ≤ 1) :
    ψ ∈ signGaugePolytope d n 1 := by
  obtain ⟨y, hy, hψ_eq⟩ := mem_sum_abs_smul_signGaugePolytope_one hd hn ψ
  dsimp only at hψ_eq
  have hnonneg : 0 ≤ ∑ I, |ψ I| := Finset.sum_nonneg fun I _ ↦ abs_nonneg (ψ I)
  rw [← hψ_eq]
  exact balanced_signGaugePolytope_one hd hn (∑ I, |ψ I|)
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hnonneg]) ⟨y, hy, rfl⟩

/-- For `0 < d` and `∀ k, 0 < n k`, `PaperLib.Matrix.signGaugePolytope d n 1` is a neighborhood of
`0`. -/
theorem signGaugePolytope_one_mem_nhds_zero {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) :
    signGaugePolytope d n 1 ∈ 𝓝 (0 : ((k : Fin d) → Fin (n k)) → ℝ) := by
  let N : ℕ := Fintype.card ((k : Fin d) → Fin (n k))
  have hN_pos : (0 : ℝ) < N := by
    have hpos : 0 < N := by
      dsimp only [N]
      rw [Fintype.card_pi]
      exact Finset.prod_pos fun k _ ↦ by simpa using hn k
    exact Nat.cast_pos.mpr hpos
  refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 (one_div_pos.mpr hN_pos)) ?_
  intro ψ hψ
  rw [Metric.mem_closedBall, dist_zero_right] at hψ
  refine mem_signGaugePolytope_one_of_sum_abs_le_one hd hn ?_
  calc ∑ I : (k : Fin d) → Fin (n k), |ψ I|
      ≤ ∑ _I : (k : Fin d) → Fin (n k), (1 / (N : ℝ)) :=
        Finset.sum_le_sum fun I _ ↦ by
          rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm ψ I).trans hψ
    _ = (N : ℝ) * (1 / (N : ℝ)) := by simp [N, nsmul_eq_mul]
    _ = 1 := mul_one_div_cancel hN_pos.ne'

/-- For `0 < d` and `∀ k, 0 < n k`, `PaperLib.Matrix.signGaugePolytope d n 1` is absorbent over
`ℝ`. -/
theorem absorbent_signGaugePolytope_one {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) :
    Absorbent ℝ (signGaugePolytope d n 1) :=
  absorbent_nhds_zero (signGaugePolytope_one_mem_nhds_zero hd hn)

/-- Self Frobenius inner product of any `s ∈ PaperLib.Matrix.signRankOneSet d n lam` equals
`(∏ k, n k : ℝ) * lam ^ 2`. -/
theorem frobeniusInner_self_of_mem_signRankOneSet {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    {s : ((k : Fin d) → Fin (n k)) → ℝ} (hs : s ∈ signRankOneSet d n lam) :
    frobeniusInner s s = (∏ k : Fin d, n k : ℝ) * lam ^ 2 := by
  rw [frobeniusInner_def]
  have hsq : ∀ I : (k : Fin d) → Fin (n k), s I * s I = lam ^ 2 := fun I ↦ by
    rcases hs.2 I with h | h <;> rw [h] <;> ring
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_prod]

/-- For `s ∈ PaperLib.Matrix.signRankOneSet d n lam` (`0 ≤ lam`) and any tensor `x` with
`‖x‖ ≤ lam`, `frobeniusInner s x ≤ (∏ k, n k : ℝ) * lam ^ 2`. -/
theorem frobeniusInner_le_of_mem_signRankOneSet {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    {s x : ((k : Fin d) → Fin (n k)) → ℝ}
    (hs : s ∈ signRankOneSet d n lam) (hlam : 0 ≤ lam) (hx : ‖x‖ ≤ lam) :
    frobeniusInner s x ≤ (∏ k : Fin d, n k : ℝ) * lam ^ 2 := by
  rw [← frobeniusInner_self_of_mem_signRankOneSet hs, frobeniusInner_def, frobeniusInner_def]
  refine Finset.sum_le_sum fun I _ ↦ ?_
  have hxI : |x I| ≤ lam := by
    rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm x I).trans hx
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hxI
  rcases hs.2 I with h | h <;> rw [h] <;> nlinarith

private lemma eq_of_mem_signRankOneSet_of_frobeniusInner_eq {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    {s x : ((k : Fin d) → Fin (n k)) → ℝ}
    (hs : s ∈ signRankOneSet d n lam) (hlam : 0 < lam) (hx : ‖x‖ ≤ lam)
    (heq : frobeniusInner s x = frobeniusInner s s) :
    x = s := by
  have hterm_nonneg : ∀ I : (k : Fin d) → Fin (n k), 0 ≤ s I * s I - s I * x I := fun I ↦ by
    have hxI : |x I| ≤ lam := by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm x I).trans hx
    obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hxI
    rcases hs.2 I with h | h <;> rw [h] <;> nlinarith
  have hsum_zero : ∑ I : (k : Fin d) → Fin (n k), (s I * s I - s I * x I) = 0 := by
    rw [Finset.sum_sub_distrib, ← frobeniusInner_def, ← frobeniusInner_def, heq, sub_self]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun I _ ↦ hterm_nonneg I).mp hsum_zero
  ext I
  have hI := sub_eq_zero.mp (hall I (Finset.mem_univ I))
  rcases hs.2 I with h | h <;> rw [h] at hI ⊢ <;> nlinarith

/-- For `0 < lam`, the extreme points of `PaperLib.Matrix.signGaugePolytope d n lam` over `ℝ` are
precisely `PaperLib.Matrix.signRankOneSet d n lam`. -/
theorem extremePoints_signGaugePolytope {d : ℕ} {n : Fin d → ℕ} {lam : ℝ} (hlam : 0 < lam) :
    (signGaugePolytope d n lam).extremePoints ℝ = signRankOneSet d n lam := by
  apply Set.Subset.antisymm
  · rw [signGaugePolytope_def]
    exact extremePoints_convexHull_subset
  · intro s hs
    rw [mem_extremePoints_iff_left]
    refine ⟨subset_signGaugePolytope d n lam hs, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have h₁_norm : ‖x₁‖ ≤ lam := norm_le_of_mem_signGaugePolytope hx₁ hlam.le
    have h₂_norm : ‖x₂‖ ≤ lam := norm_le_of_mem_signGaugePolytope hx₂ hlam.le
    have h₁_le : frobeniusInner s x₁ ≤ frobeniusInner s s := by
      rw [frobeniusInner_self_of_mem_signRankOneSet hs]
      exact frobeniusInner_le_of_mem_signRankOneSet hs hlam.le h₁_norm
    have h₂_le : frobeniusInner s x₂ ≤ frobeniusInner s s := by
      rw [frobeniusInner_self_of_mem_signRankOneSet hs]
      exact frobeniusInner_le_of_mem_signRankOneSet hs hlam.le h₂_norm
    have hcomb_inner :
        a * frobeniusInner s x₁ + b * frobeniusInner s x₂ = frobeniusInner s s := by
      calc a * frobeniusInner s x₁ + b * frobeniusInner s x₂
          = frobeniusInner s (a • x₁ + b • x₂) := by
            rw [frobeniusInner_add_right, frobeniusInner_smul_right, frobeniusInner_smul_right]
        _ = frobeniusInner s s := by rw [hcomb]
    have h₁_eq : frobeniusInner s x₁ = frobeniusInner s s := by
      by_contra hne
      have hlt : frobeniusInner s x₁ < frobeniusInner s s := lt_of_le_of_ne h₁_le hne
      have hstrict : a * frobeniusInner s x₁ + b * frobeniusInner s x₂ <
          a * frobeniusInner s s + b * frobeniusInner s s :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
          (mul_le_mul_of_nonneg_left h₂_le hb.le)
      have hrhs : a * frobeniusInner s s + b * frobeniusInner s s = frobeniusInner s s := by
        rw [← add_mul, hab, one_mul]
      linarith
    exact eq_of_mem_signRankOneSet_of_frobeniusInner_eq hs hlam h₁_norm h₁_eq

/-- Linear-program vertex attainment: for `0 < d`, `∀ k, 0 < n k`, `0 < lam`, and any cost tensor
`c`, the linear functional `x ↦ frobeniusInner c x` over `PaperLib.Matrix.signGaugePolytope d n lam`
attains its maximum at some vertex `s ∈ PaperLib.Matrix.signRankOneSet d n lam`. -/
theorem exists_mem_signRankOneSet_frobeniusInner_le {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (hlam : 0 < lam)
    (c : ((k : Fin d) → Fin (n k)) → ℝ) :
    ∃ s ∈ signRankOneSet d n lam,
      ∀ x ∈ signGaugePolytope d n lam, frobeniusInner c x ≤ frobeniusInner c s := by
  let F := (finite_signRankOneSet d n lam).toFinset
  have hF_ne : F.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := nonempty_signRankOneSet hd hn hlam
    exact ⟨s₀, (finite_signRankOneSet d n lam).mem_toFinset.mpr hs₀⟩
  obtain ⟨s, hsF, hs_max⟩ := Finset.exists_max_image F (fun s ↦ frobeniusInner c s) hF_ne
  have hs : s ∈ signRankOneSet d n lam := (finite_signRankOneSet d n lam).mem_toFinset.mp hsF
  refine ⟨s, hs, ?_⟩
  have hsub : signGaugePolytope d n lam ⊆ {x | frobeniusInner c x ≤ frobeniusInner c s} := by
    refine convexHull_min (fun y hy ↦ ?_) ?_
    · exact hs_max y ((finite_signRankOneSet d n lam).mem_toFinset.mpr hy)
    · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
      rw [frobeniusInner_add_right, frobeniusInner_smul_right, frobeniusInner_smul_right]
      calc a * frobeniusInner c x₁ + b * frobeniusInner c x₂
          ≤ a * frobeniusInner c s + b * frobeniusInner c s :=
            add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
        _ = (a + b) * frobeniusInner c s := by ring
        _ = frobeniusInner c s := by rw [hab, one_mul]
  exact fun x hx ↦ hsub hx

end SignGaugePolytope

/-! ### 3. Tensor gauge norm, Minkowski gauge bridge, and CP-rank bounds -/

section SignGaugeNorm

/-- The *tensor gauge norm* `‖ψ‖_± := sInf {lam : ℝ | 0 ≤ lam ∧ ψ ∈ lam • signGaugePolytope d n 1}`
on real multiway coordinate arrays. -/
@[expose] noncomputable def signGaugeNorm {d : ℕ} {n : Fin d → ℕ}
    (ψ : ((k : Fin d) → Fin (n k)) → ℝ) : ℝ :=
  sInf { lam : ℝ | 0 ≤ lam ∧ ψ ∈ lam • signGaugePolytope d n 1 }

/-- Definitional expansion of `PaperLib.Matrix.signGaugeNorm`. -/
theorem signGaugeNorm_def {d : ℕ} {n : Fin d → ℕ} (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    signGaugeNorm ψ = sInf { lam : ℝ | 0 ≤ lam ∧ ψ ∈ lam • signGaugePolytope d n 1 } := rfl

private lemma bddBelow_signGaugeSet {d : ℕ} {n : Fin d → ℕ}
    (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    BddBelow { lam : ℝ | 0 ≤ lam ∧ ψ ∈ lam • signGaugePolytope d n 1 } :=
  ⟨0, fun _ h ↦ h.1⟩

private lemma nonempty_signGaugeSet {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    { lam : ℝ | 0 ≤ lam ∧ ψ ∈ lam • signGaugePolytope d n 1 }.Nonempty :=
  ⟨∑ I, |ψ I|, Finset.sum_nonneg fun I _ ↦ abs_nonneg (ψ I),
    mem_sum_abs_smul_signGaugePolytope_one hd hn ψ⟩

/-- `PaperLib.Matrix.signGaugeNorm` is always nonnegative. -/
theorem signGaugeNorm_nonneg {d : ℕ} {n : Fin d → ℕ} (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    0 ≤ signGaugeNorm ψ :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- The tensor gauge norm of the zero tensor `0` is `0`. -/
@[simp, grind =] theorem signGaugeNorm_zero {d : ℕ} {n : Fin d → ℕ} :
    signGaugeNorm (0 : ((k : Fin d) → Fin (n k)) → ℝ) = 0 := by
  apply le_antisymm _ (signGaugeNorm_nonneg 0)
  by_cases hne : (signGaugePolytope d n 1).Nonempty
  · obtain ⟨y, hy⟩ := hne
    exact csInf_le (bddBelow_signGaugeSet 0) ⟨le_rfl, ⟨y, hy, zero_smul ℝ y⟩⟩
  · have hemp : signGaugePolytope d n 1 = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hset : {lam : ℝ | 0 ≤ lam ∧
        (0 : ((k : Fin d) → Fin (n k)) → ℝ) ∈ lam • signGaugePolytope d n 1} = ∅ := by
      ext lam; simp [hemp]
    rw [signGaugeNorm_def, hset, Real.sInf_empty]

/-- `PaperLib.Matrix.signGaugeNorm` is invariant under negation. -/
@[simp, grind =] theorem signGaugeNorm_neg {d : ℕ} {n : Fin d → ℕ}
    (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    signGaugeNorm (-ψ) = signGaugeNorm ψ := by
  rw [signGaugeNorm_def, signGaugeNorm_def]
  congr 1; ext lam
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨y, hy, hyψ⟩
    dsimp only at hyψ
    refine ⟨-y, neg_mem_signGaugePolytope hy, ?_⟩
    change lam • (-y) = ψ
    rw [smul_neg, hyψ, neg_neg]
  · rintro ⟨y, hy, hyψ⟩
    dsimp only at hyψ
    refine ⟨-y, neg_mem_signGaugePolytope hy, ?_⟩
    change lam • (-y) = -ψ
    rw [smul_neg, hyψ]

/-- `PaperLib.Matrix.signGaugeNorm ψ` coincides unconditionally with Mathlib's Minkowski functional
`gauge (signGaugePolytope d n 1) ψ`. -/
theorem signGaugeNorm_eq_gauge {d : ℕ} {n : Fin d → ℕ}
    (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    signGaugeNorm ψ = gauge (signGaugePolytope d n 1) ψ := by
  by_cases hψ : ψ = 0
  · subst hψ; simp
  · rw [signGaugeNorm_def, gauge_def]
    congr 1; ext r
    simp only [Set.mem_Ioi, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hr0, hmem⟩ ↦ ⟨?_, hmem⟩, fun ⟨hr_pos, hmem⟩ ↦ ⟨hr_pos.le, hmem⟩⟩
    rcases hr0.eq_or_lt with rfl | hr_pos
    · exfalso
      rcases hmem with ⟨y, _, hy⟩
      dsimp only at hy
      exact hψ (by simpa using hy.symm)
    · exact hr_pos

/-- For `0 < d` and `∀ k, 0 < n k`, `PaperLib.Matrix.signGaugeNorm` is continuous. -/
theorem continuous_signGaugeNorm {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) :
    Continuous (signGaugeNorm (d := d) (n := n)) := by
  have heq : signGaugeNorm (d := d) (n := n) = gauge (signGaugePolytope d n 1) :=
    funext signGaugeNorm_eq_gauge
  rw [heq]
  exact continuous_gauge (convex_signGaugePolytope d n 1)
    (signGaugePolytope_one_mem_nhds_zero hd hn)

/-- Attainment of the gauge infimum: for `0 < d` and `∀ k, 0 < n k`, every tensor `ψ` satisfies
`ψ ∈ signGaugeNorm ψ • signGaugePolytope d n 1`. -/
theorem mem_signGaugeNorm_smul_signGaugePolytope_one {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    ψ ∈ signGaugeNorm ψ • signGaugePolytope d n 1 := by
  set g : ℝ := signGaugeNorm ψ
  have hex : ∀ m : ℕ, ∃ r : ℝ, (g ≤ r ∧ r < g + 1 / ((m : ℝ) + 1)) ∧
      ∃ y ∈ signGaugePolytope d n 1, r • y = ψ := by
    intro m
    have hlt : g < g + 1 / ((m : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, ⟨hr0, y, hy, hry⟩, hrm⟩ :=
      exists_lt_of_csInf_lt (nonempty_signGaugeSet hd hn ψ) hlt
    exact ⟨r, ⟨csInf_le (bddBelow_signGaugeSet ψ) ⟨hr0, y, hy, hry⟩, hrm⟩, y, hy, hry⟩
  choose r hr hex_y using hex
  choose y hy hry using hex_y
  have hr_tendsto : Filter.Tendsto r Filter.atTop (𝓝 g) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun m ↦ (hr m).1) (fun m ↦ (hr m).2.le)
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨y₀, hy₀, φ, hφ_mono, hy_sub⟩ :=
    (isCompact_signGaugePolytope d n 1).tendsto_subseq hy
  have hsmul_tendsto :
      Filter.Tendsto (fun k ↦ (r (φ k)) • (y (φ k))) Filter.atTop (𝓝 (g • y₀)) :=
    (hr_tendsto.comp hφ_mono.tendsto_atTop).smul hy_sub
  have hconst_tendsto :
      Filter.Tendsto (fun k ↦ (r (φ k)) • (y (φ k))) Filter.atTop (𝓝 ψ) := by
    simpa only [hry] using (tendsto_const_nhds (x := ψ) (f := Filter.atTop))
  exact ⟨y₀, hy₀, tendsto_nhds_unique hsmul_tendsto hconst_tendsto⟩

/-- Closed-ball sublevel equivalence: for `0 < d`, `∀ k, 0 < n k`, and `0 ≤ lam`,
`signGaugeNorm ψ ≤ lam ↔ ψ ∈ lam • signGaugePolytope d n 1`. -/
theorem signGaugeNorm_le_iff_mem_smul {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (hlam : 0 ≤ lam)
    {ψ : ((k : Fin d) → Fin (n k)) → ℝ} :
    signGaugeNorm ψ ≤ lam ↔ ψ ∈ lam • signGaugePolytope d n 1 := by
  constructor
  · intro hle
    obtain ⟨y, hy, hψ⟩ := mem_signGaugeNorm_smul_signGaugePolytope_one hd hn ψ
    dsimp only at hψ
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · have hg0 : signGaugeNorm ψ = 0 := le_antisymm hle (signGaugeNorm_nonneg ψ)
      rw [hg0] at hψ
      exact ⟨y, hy, hψ⟩
    · have hratio_norm : ‖signGaugeNorm ψ / lam‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (signGaugeNorm_nonneg ψ) hlam_pos.le)]
        exact div_le_one_of_le₀ hle hlam_pos.le
      have hy' : (signGaugeNorm ψ / lam) • y ∈ signGaugePolytope d n 1 :=
        balanced_signGaugePolytope_one hd hn _ hratio_norm ⟨y, hy, rfl⟩
      refine ⟨(signGaugeNorm ψ / lam) • y, hy', ?_⟩
      change lam • ((signGaugeNorm ψ / lam) • y) = ψ
      rw [smul_smul, mul_div_cancel₀ _ hlam_pos.ne', hψ]
  · intro hmem
    exact csInf_le (bddBelow_signGaugeSet ψ) ⟨hlam, hmem⟩

/-- Positive-radius polytope sublevel equivalence: for `0 < d`, `∀ k, 0 < n k`, and `0 < lam`,
`signGaugeNorm ψ ≤ lam ↔ ψ ∈ signGaugePolytope d n lam`. -/
theorem signGaugeNorm_le_iff_mem {d : ℕ} {n : Fin d → ℕ} {lam : ℝ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (hlam : 0 < lam)
    {ψ : ((k : Fin d) → Fin (n k)) → ℝ} :
    signGaugeNorm ψ ≤ lam ↔ ψ ∈ signGaugePolytope d n lam := by
  rw [signGaugePolytope_eq_smul hlam, signGaugeNorm_le_iff_mem_smul hd hn hlam.le]

/-- Lower bound `‖ψ‖ ≤ signGaugeNorm ψ` by the coordinatewise supremum norm (`0 < d`,
`∀ k, 0 < n k`). -/
theorem norm_le_signGaugeNorm {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    ‖ψ‖ ≤ signGaugeNorm ψ := by
  obtain ⟨y, hy, hψ⟩ := mem_signGaugeNorm_smul_signGaugePolytope_one hd hn ψ
  dsimp only at hψ
  have hy_norm : ‖y‖ ≤ 1 := norm_le_of_mem_signGaugePolytope hy zero_le_one
  have hnorm_eq : ‖ψ‖ = signGaugeNorm ψ * ‖y‖ := by
    conv_lhs => rw [← hψ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (signGaugeNorm_nonneg ψ)]
  rw [hnorm_eq]
  exact mul_le_of_le_one_right (signGaugeNorm_nonneg ψ) hy_norm

/-- Upper bound `signGaugeNorm ψ ≤ ∑ I, |ψ I|` by the coordinatewise `ℓ₁`-norm (`0 < d`,
`∀ k, 0 < n k`). -/
theorem signGaugeNorm_le_sum_abs {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    signGaugeNorm ψ ≤ ∑ I, |ψ I| :=
  (signGaugeNorm_le_iff_mem_smul hd hn (Finset.sum_nonneg fun I _ ↦ abs_nonneg (ψ I))).mpr
    (mem_sum_abs_smul_signGaugePolytope_one hd hn ψ)

/-- Definiteness of `PaperLib.Matrix.signGaugeNorm`: for `0 < d` and `∀ k, 0 < n k`,
`signGaugeNorm ψ = 0 ↔ ψ = 0`. -/
theorem signGaugeNorm_eq_zero_iff {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) {ψ : ((k : Fin d) → Fin (n k)) → ℝ} :
    signGaugeNorm ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h0 ↦ norm_le_zero_iff.mp ?_, fun h ↦ h ▸ signGaugeNorm_zero⟩
  exact (norm_le_signGaugeNorm hd hn ψ).trans h0.le

/-- Strict positivity of `PaperLib.Matrix.signGaugeNorm` on nonzero tensors (`0 < d`,
`∀ k, 0 < n k`). -/
theorem signGaugeNorm_pos_iff {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) {ψ : ((k : Fin d) → Fin (n k)) → ℝ} :
    0 < signGaugeNorm ψ ↔ ψ ≠ 0 := by
  rw [(signGaugeNorm_nonneg ψ).lt_iff_ne', Ne, signGaugeNorm_eq_zero_iff hd hn]

/-- Absolute homogeneity `signGaugeNorm (a • ψ) = |a| * signGaugeNorm ψ` (`0 < d`,
`∀ k, 0 < n k`). -/
theorem signGaugeNorm_smul {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k) (a : ℝ) (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    signGaugeNorm (a • ψ) = |a| * signGaugeNorm ψ := by
  rw [signGaugeNorm_eq_gauge, signGaugeNorm_eq_gauge,
    gauge_smul (balanced_signGaugePolytope_one hd hn), Real.norm_eq_abs]

/-- Triangle inequality (subadditivity) for `PaperLib.Matrix.signGaugeNorm` (`0 < d`,
`∀ k, 0 < n k`). -/
theorem signGaugeNorm_add_le {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k)
    (ψ₁ ψ₂ : ((k : Fin d) → Fin (n k)) → ℝ) :
    signGaugeNorm (ψ₁ + ψ₂) ≤ signGaugeNorm ψ₁ + signGaugeNorm ψ₂ := by
  rw [signGaugeNorm_eq_gauge, signGaugeNorm_eq_gauge, signGaugeNorm_eq_gauge]
  exact gauge_add_le (convex_signGaugePolytope d n 1) (absorbent_signGaugePolytope_one hd hn) ψ₁ ψ₂

/-- Finite-sum triangle inequality for `PaperLib.Matrix.signGaugeNorm` (`0 < d`,
`∀ k, 0 < n k`). -/
theorem signGaugeNorm_sum_le {ι : Type*} {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k)
    (s : Finset ι) (f : ι → ((k : Fin d) → Fin (n k)) → ℝ) :
    signGaugeNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, signGaugeNorm (f i) :=
  Finset.le_sum_of_subadditive signGaugeNorm signGaugeNorm_zero.le
    (signGaugeNorm_add_le hd hn) s f

/-- When every mode has positive dimension `∀ k, 0 < n k`, the supremum norm of `Matrix.outerProd u`
factors across modes as `∏ k, ‖u k‖`. -/
theorem norm_outerProd {d : ℕ} {n : Fin d → ℕ} (hn : ∀ k, 0 < n k)
    (u : (k : Fin d) → Fin (n k) → ℝ) :
    ‖outerProd u‖ = ∏ k : Fin d, ‖u k‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (Finset.prod_nonneg fun k _ ↦ norm_nonneg (u k))]
    intro I
    rw [Real.norm_eq_abs, outerProd_apply, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun k _ ↦ abs_nonneg _) fun k _ ↦ by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (u k) (I k)
  · have hex : ∀ k : Fin d, ∃ i : Fin (n k), |u k i| = ‖u k‖ := fun k ↦ by
      have hne : (Finset.univ : Finset (Fin (n k))).Nonempty := ⟨⟨0, hn k⟩, Finset.mem_univ _⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |u k j|) hne
      refine ⟨i, le_antisymm ?_ ?_⟩
      · rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (u k) i
      · rw [pi_norm_le_iff_of_nonneg (abs_nonneg (u k i))]
        intro j; rw [Real.norm_eq_abs]; exact hi j (Finset.mem_univ j)
    choose i_max hi_max using hex
    calc ∏ k : Fin d, ‖u k‖
        = ∏ k : Fin d, |u k (i_max k)| := Finset.prod_congr rfl fun k _ ↦ (hi_max k).symm
      _ = |outerProd u i_max| := by rw [outerProd_apply, Finset.abs_prod]
      _ ≤ ‖outerProd u‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (outerProd u) i_max

/-- Exact rank-one identity: for `0 < d` and `∀ k, 0 < n k`, the tensor gauge norm of any rank-one
outer product `Matrix.outerProd u` equals its supremum norm `‖Matrix.outerProd u‖`. -/
theorem signGaugeNorm_outerProd {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k)
    (u : (k : Fin d) → Fin (n k) → ℝ) :
    signGaugeNorm (outerProd u) = ‖outerProd u‖ := by
  apply le_antisymm _ (norm_le_signGaugeNorm hd hn (outerProd u))
  by_cases hzero : ∃ k : Fin d, u k = 0
  · obtain ⟨k, hk⟩ := hzero
    have hout : outerProd u = 0 := by
      rw [← Function.update_eq_self k u, hk, outerProd_update_zero]
    simp [hout]
  · push Not at hzero
    have hpos : ∀ k : Fin d, 0 < ‖u k‖ := fun k ↦ norm_pos_iff.mpr (hzero k)
    let v : (k : Fin d) → Fin (n k) → ℝ := fun k i ↦ u k i / ‖u k‖
    have hv_bd : ∀ k i, |v k i| ≤ 1 := fun k i ↦ by
      dsimp only [v]
      rw [abs_div, abs_of_pos (hpos k)]
      refine div_le_one_of_le₀ ?_ (hpos k).le
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (u k) i
    have hv_mem : outerProd v ∈ signGaugePolytope d n 1 :=
      outerProd_mem_signGaugePolytope_one hd hn hv_bd
    have hscale : outerProd u = ‖outerProd u‖ • outerProd v := by
      ext I
      rw [Pi.smul_apply, smul_eq_mul, norm_outerProd hn, outerProd_apply, outerProd_apply,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ by
        dsimp only [v]; exact (mul_div_cancel₀ _ (hpos k).ne').symm
    exact (signGaugeNorm_le_iff_mem_smul hd hn (norm_nonneg _)).mpr
      ⟨outerProd v, hv_mem, hscale.symm⟩

/-- Exact weighted rank-one identity: `signGaugeNorm (c • outerProd u) = ‖c • outerProd u‖`
(`0 < d`, `∀ k, 0 < n k`). -/
theorem signGaugeNorm_smul_outerProd {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k)
    (c : ℝ) (u : (k : Fin d) → Fin (n k) → ℝ) :
    signGaugeNorm (c • outerProd u) = ‖c • outerProd u‖ := by
  rw [signGaugeNorm_smul hd hn, signGaugeNorm_outerProd hd hn, norm_smul, Real.norm_eq_abs]

/-- Bounded-factor CP regularity: `ψ` admits a minimal-length CP decomposition of length
`Matrix.cpRank ψ` in which every rank-one summand has supremum norm bounded by `‖ψ‖`. -/
@[expose] def HasBoundedCPFactors {d : ℕ} {n : Fin d → ℕ}
    (ψ : ((k : Fin d) → Fin (n k)) → ℝ) : Prop :=
  ∃ (c : Fin (cpRank ψ) → ℝ)
    (u : Fin (cpRank ψ) → (k : Fin d) → Fin (n k) → ℝ),
    ψ = ∑ r, c r • outerProd (u r) ∧
      ∀ r, ‖c r • outerProd (u r)‖ ≤ ‖ψ‖

/-- Definitional expansion of `PaperLib.Matrix.HasBoundedCPFactors`. -/
theorem hasBoundedCPFactors_def {d : ℕ} {n : Fin d → ℕ}
    (ψ : ((k : Fin d) → Fin (n k)) → ℝ) :
    HasBoundedCPFactors ψ ↔
      ∃ (c : Fin (cpRank ψ) → ℝ)
        (u : Fin (cpRank ψ) → (k : Fin d) → Fin (n k) → ℝ),
        ψ = ∑ r, c r • outerProd (u r) ∧
          ∀ r, ‖c r • outerProd (u r)‖ ≤ ‖ψ‖ := Iff.rfl

/-- Simplification equivalence for `PaperLib.Matrix.HasBoundedCPFactors`. -/
@[grind =] theorem hasBoundedCPFactors_iff {d : ℕ} {n : Fin d → ℕ}
    {ψ : ((k : Fin d) → Fin (n k)) → ℝ} :
    HasBoundedCPFactors ψ ↔
      ∃ (c : Fin (cpRank ψ) → ℝ)
        (u : Fin (cpRank ψ) → (k : Fin d) → Fin (n k) → ℝ),
        ψ = ∑ r, c r • outerProd (u r) ∧
          ∀ r, ‖c r • outerProd (u r)‖ ≤ ‖ψ‖ := Iff.rfl

/-- The zero tensor satisfies `PaperLib.Matrix.HasBoundedCPFactors`. -/
theorem hasBoundedCPFactors_zero {d : ℕ} {n : Fin d → ℕ} :
    HasBoundedCPFactors (0 : ((k : Fin d) → Fin (n k)) → ℝ) :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, by simp, fun _ ↦ by simp⟩

/-- Every rank-one outer product `Matrix.outerProd u` satisfies
`PaperLib.Matrix.HasBoundedCPFactors`. -/
theorem hasBoundedCPFactors_outerProd {d : ℕ} {n : Fin d → ℕ}
    (u : (k : Fin d) → Fin (n k) → ℝ) :
    HasBoundedCPFactors (outerProd u) := by
  by_cases hu : outerProd u = 0
  · rw [hu]; exact hasBoundedCPFactors_zero
  · have hr : cpRank (outerProd u) = 1 := cpRank_outerProd_eq_one hu
    refine ⟨fun _ ↦ 1, fun _ ↦ u, ?_, fun _ ↦ by simp⟩
    have hcard : Fintype.card (Fin (cpRank (outerProd u))) = 1 := by simp [hr]
    rw [Finset.sum_const, Finset.card_univ, hcard, one_smul, one_smul]

/-- Under `0 < d`, `∀ k, 0 < n k`, and `PaperLib.Matrix.HasBoundedCPFactors ψ`, the tensor gauge
norm is bounded above by `(Matrix.cpRank ψ : ℝ) * ‖ψ‖`. -/
theorem signGaugeNorm_le_cpRank_mul_norm {d : ℕ} {n : Fin d → ℕ}
    (hd : 0 < d) (hn : ∀ k, 0 < n k)
    {ψ : ((k : Fin d) → Fin (n k)) → ℝ} (hψ : HasBoundedCPFactors ψ) :
    signGaugeNorm ψ ≤ (cpRank ψ : ℝ) * ‖ψ‖ := by
  rcases hψ with ⟨c, u, hsum, hbd⟩
  calc signGaugeNorm ψ
      = signGaugeNorm (∑ r : Fin (cpRank ψ), c r • outerProd (u r)) := by rw [← hsum]
    _ ≤ ∑ r : Fin (cpRank ψ), signGaugeNorm (c r • outerProd (u r)) :=
        signGaugeNorm_sum_le hd hn Finset.univ _
    _ = ∑ r : Fin (cpRank ψ), ‖c r • outerProd (u r)‖ :=
        Finset.sum_congr rfl fun r _ ↦ signGaugeNorm_smul_outerProd hd hn (c r) (u r)
    _ ≤ ∑ _r : Fin (cpRank ψ), ‖ψ‖ := Finset.sum_le_sum fun r _ ↦ hbd r
    _ = (cpRank ψ : ℝ) * ‖ψ‖ := by simp [nsmul_eq_mul]

end SignGaugeNorm

/-! ### 4. Order-three `2 × 2 × 2` Hadamard-slice sharpness witness -/

section HadamardSliceWitness

/-- Explicit `2 × 2 × 2` Hadamard-slice tensor equal to `-1` when `(I 0 : ℕ) = 1 ∧ (I 1 : ℕ) = 1`
and `1` otherwise, witnessing `1 = ‖H‖ < signGaugeNorm H = 2 = cpRank H * ‖H‖`. -/
@[expose] def hadamardSliceTensor222 : ((k : Fin 3) → Fin (![2, 2, 2] k)) → ℝ :=
  fun I ↦ if (I 0 : ℕ) = 1 ∧ (I 1 : ℕ) = 1 then -1 else 1

/-- Definitional expansion of `PaperLib.Matrix.hadamardSliceTensor222`. -/
theorem hadamardSliceTensor222_def :
    hadamardSliceTensor222 = fun I : (k : Fin 3) → Fin (![2, 2, 2] k) ↦
      if (I 0 : ℕ) = 1 ∧ (I 1 : ℕ) = 1 then (-1 : ℝ) else 1 := rfl

/-- Coordinate evaluation of `PaperLib.Matrix.hadamardSliceTensor222` at a multi-index `I`. -/
@[simp, grind =] theorem hadamardSliceTensor222_apply
    (I : (k : Fin 3) → Fin (![2, 2, 2] k)) :
    hadamardSliceTensor222 I = if (I 0 : ℕ) = 1 ∧ (I 1 : ℕ) = 1 then -1 else 1 := rfl

private def modeIdx222 (k : Fin 3) (b : Fin 2) : Fin (![2, 2, 2] k) :=
  ⟨b.1, by have := b.isLt; fin_cases k <;> simpa using this⟩

private def mkIdx222 (a b c : Fin 2) : (k : Fin 3) → Fin (![2, 2, 2] k) :=
  fun k ↦ match k with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c

private def hadamardFactors222 : Fin 2 → (k : Fin 3) → Fin (![2, 2, 2] k) → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => fun a ↦ if (a : ℕ) = 0 then 1 else 0
  | ⟨0, _⟩, ⟨1, _⟩ => fun _ ↦ 1
  | ⟨0, _⟩, ⟨2, _⟩ => fun _ ↦ 1
  | ⟨1, _⟩, ⟨0, _⟩ => fun a ↦ if (a : ℕ) = 1 then 1 else 0
  | ⟨1, _⟩, ⟨1, _⟩ => fun b ↦ if (b : ℕ) = 1 then -1 else 1
  | ⟨1, _⟩, ⟨2, _⟩ => fun _ ↦ 1

private lemma val_eq_zero_or_one_222 {k : Fin 3} (a : Fin (![2, 2, 2] k)) :
    (a : ℕ) = 0 ∨ (a : ℕ) = 1 := by
  have hlt : (a : ℕ) < 2 := by have := a.isLt; fin_cases k <;> simpa using this
  omega

private lemma hadamardSliceTensor222_eq_sum_factors :
    hadamardSliceTensor222 = ∑ r : Fin 2, (1 : ℝ) • outerProd (hadamardFactors222 r) := by
  ext I
  rw [Finset.sum_apply, Fin.sum_univ_two]
  simp only [hadamardSliceTensor222_apply, one_smul, outerProd_apply, Fin.prod_univ_three,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hadamardFactors222]
  rcases val_eq_zero_or_one_222 (I 0) with h0 | h0 <;>
    rcases val_eq_zero_or_one_222 (I 1) with h1 | h1 <;>
    simp [h0, h1]

private lemma norm_hadamardFactors222_le_one (r : Fin 2) :
    ‖(1 : ℝ) • outerProd (hadamardFactors222 r)‖ ≤ 1 := by
  rw [one_smul, pi_norm_le_iff_of_nonneg zero_le_one]
  intro I
  rw [Real.norm_eq_abs, outerProd_apply, Fin.prod_univ_three]
  fin_cases r <;>
    rcases val_eq_zero_or_one_222 (I 0) with h0 | h0 <;>
    rcases val_eq_zero_or_one_222 (I 1) with h1 | h1 <;>
    simp [hadamardFactors222, h0, h1]

/-- `PaperLib.Matrix.hadamardSliceTensor222` has coordinatewise supremum norm `1`. -/
@[simp, grind =] theorem norm_hadamardSliceTensor222 :
    ‖hadamardSliceTensor222‖ = 1 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro I
    rw [Real.norm_eq_abs, hadamardSliceTensor222_apply]
    by_cases h : (I 0 : ℕ) = 1 ∧ (I 1 : ℕ) = 1 <;> simp [h]
  · have h0 : hadamardSliceTensor222 (mkIdx222 0 0 0) = 1 := by simp [mkIdx222]
    calc (1 : ℝ) = |hadamardSliceTensor222 (mkIdx222 0 0 0)| := by rw [h0]; norm_num
      _ ≤ ‖hadamardSliceTensor222‖ := by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm hadamardSliceTensor222 _

/-- `PaperLib.Matrix.hadamardSliceTensor222` has canonical polyadic rank `2`. -/
@[simp, grind =] theorem cpRank_hadamardSliceTensor222 :
    cpRank hadamardSliceTensor222 = 2 := by
  have hle : cpRank hadamardSliceTensor222 ≤ 2 :=
    cpRank_le_of_isCPDecomp ⟨fun _ ↦ 1, hadamardFactors222, hadamardSliceTensor222_eq_sum_factors⟩
  have hne0 : cpRank hadamardSliceTensor222 ≠ 0 := by
    rw [Ne, cpRank_eq_zero_iff]
    intro hzero
    have h0 : hadamardSliceTensor222 (mkIdx222 0 0 0) = 0 := congr_fun hzero (mkIdx222 0 0 0)
    simp [mkIdx222] at h0
  have hnot1 : ¬ cpRank hadamardSliceTensor222 ≤ 1 := by
    rw [cpRank_le_iff, isCPDecomp_iff_unweighted (by decide : 0 < 3)]
    rintro ⟨v, hv⟩
    let w := v 0
    have hw : hadamardSliceTensor222 = outerProd w := by simpa [w] using hv
    have hval : ∀ a b : Fin 2, outerProd w (mkIdx222 a b 0) =
        hadamardSliceTensor222 (mkIdx222 a b 0) := fun a b ↦ by rw [hw]
    have h00 := hval 0 0; have h01 := hval 0 1; have h10 := hval 1 0; have h11 := hval 1 1
    simp only [outerProd_apply, Fin.prod_univ_three, mkIdx222, hadamardSliceTensor222_apply,
      Fin.val_zero, Fin.val_one] at h00 h01 h10 h11
    have hid :
        (w 0 (mkIdx222 0 0 0 0) * w 1 (mkIdx222 0 0 0 1) * w 2 (mkIdx222 0 0 0 2)) *
          (w 0 (mkIdx222 1 1 0 0) * w 1 (mkIdx222 1 1 0 1) * w 2 (mkIdx222 1 1 0 2)) =
        (w 0 (mkIdx222 0 1 0 0) * w 1 (mkIdx222 0 1 0 1) * w 2 (mkIdx222 0 1 0 2)) *
          (w 0 (mkIdx222 1 0 0 0) * w 1 (mkIdx222 1 0 0 1) * w 2 (mkIdx222 1 0 0 2)) := by
      simp only [mkIdx222]; ring
    simp only [mkIdx222] at hid
    rw [h00, h11, h01, h10] at hid
    norm_num at hid
  omega

/-- `PaperLib.Matrix.hadamardSliceTensor222` satisfies `PaperLib.Matrix.HasBoundedCPFactors`. -/
theorem hasBoundedCPFactors_hadamardSliceTensor222 :
    HasBoundedCPFactors hadamardSliceTensor222 := by
  let e : Fin (cpRank hadamardSliceTensor222) ≃ Fin 2 :=
    finCongr cpRank_hadamardSliceTensor222
  refine ⟨fun _ ↦ 1, fun r ↦ hadamardFactors222 (e r), ?_, fun r ↦ ?_⟩
  · conv_lhs => rw [hadamardSliceTensor222_eq_sum_factors]
    exact (e.sum_comp (fun r ↦ (1 : ℝ) • outerProd (hadamardFactors222 r))).symm
  · rw [norm_hadamardSliceTensor222]
    exact norm_hadamardFactors222_le_one (e r)

private def dualFactors222 : Fin 2 → (k : Fin 3) → Fin (![2, 2, 2] k) → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => fun a ↦ if (a : ℕ) = 0 then 1 else 0
  | ⟨0, _⟩, ⟨1, _⟩ => fun _ ↦ 1
  | ⟨0, _⟩, ⟨2, _⟩ => fun c ↦ if (c : ℕ) = 0 then 1 else 0
  | ⟨1, _⟩, ⟨0, _⟩ => fun a ↦ if (a : ℕ) = 1 then 1 else 0
  | ⟨1, _⟩, ⟨1, _⟩ => fun b ↦ if (b : ℕ) = 1 then -1 else 1
  | ⟨1, _⟩, ⟨2, _⟩ => fun c ↦ if (c : ℕ) = 0 then 1 else 0

private lemma dotProduct_mode222 (k : Fin 3) (f g : Fin (![2, 2, 2] k) → ℝ) :
    f ⬝ᵥ g = f (modeIdx222 k 0) * g (modeIdx222 k 0) +
      f (modeIdx222 k 1) * g (modeIdx222 k 1) := by
  let e : Fin 2 ≃ Fin (![2, 2, 2] k) :=
    { toFun := modeIdx222 k
      invFun := fun a ↦ ⟨a.1, by have := a.isLt; fin_cases k <;> simpa using this⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simp only [dotProduct]
  rw [← e.sum_comp, Fin.sum_univ_two]
  rfl

/-- `PaperLib.Matrix.hadamardSliceTensor222` has tensor gauge norm `2`, achieving equality in
`signGaugeNorm H = cpRank H * ‖H‖` while strictly exceeding `‖H‖ = 1`. -/
@[simp, grind =] theorem signGaugeNorm_hadamardSliceTensor222 :
    signGaugeNorm hadamardSliceTensor222 = 2 := by
  have hd : 0 < 3 := by decide
  have hn : ∀ k : Fin 3, 0 < ![2, 2, 2] k := fun k ↦ by fin_cases k <;> decide
  apply le_antisymm
  · have hbd :=
      signGaugeNorm_le_cpRank_mul_norm hd hn hasBoundedCPFactors_hadamardSliceTensor222
    simpa [cpRank_hadamardSliceTensor222, norm_hadamardSliceTensor222] using hbd
  · let W : ((k : Fin 3) → Fin (![2, 2, 2] k)) → ℝ :=
      (1 / 2 : ℝ) • outerProd (dualFactors222 0) + (1 / 2 : ℝ) • outerProd (dualFactors222 1)
    have hWH : frobeniusInner W hadamardSliceTensor222 = 2 := by
      rw [hadamardSliceTensor222_eq_sum_factors, Fin.sum_univ_two]
      simp only [W, one_smul, frobeniusInner_add_left, frobeniusInner_add_right,
        frobeniusInner_smul_left, frobeniusInner_outerProd, Fin.prod_univ_three, dotProduct_mode222]
      dsimp only [dualFactors222, hadamardFactors222, modeIdx222]
      norm_num
    have hWs_le : ∀ s ∈ signRankOneSet 3 ![2, 2, 2] 1, frobeniusInner W s ≤ 1 := by
      intro s hs
      obtain ⟨u, hu, rfl⟩ :=
        (mem_signRankOneSet_iff_exists_isSignFactorFamily hd hn zero_lt_one).mp hs
      rw [one_smul]
      simp only [W, frobeniusInner_add_left, frobeniusInner_smul_left, frobeniusInner_outerProd,
        Fin.prod_univ_three, dotProduct_mode222]
      have hfactor :
          1 / 2 *
              ((dualFactors222 0 0 (modeIdx222 0 0) * u 0 (modeIdx222 0 0) +
                  dualFactors222 0 0 (modeIdx222 0 1) * u 0 (modeIdx222 0 1)) *
                (dualFactors222 0 1 (modeIdx222 1 0) * u 1 (modeIdx222 1 0) +
                  dualFactors222 0 1 (modeIdx222 1 1) * u 1 (modeIdx222 1 1)) *
                (dualFactors222 0 2 (modeIdx222 2 0) * u 2 (modeIdx222 2 0) +
                  dualFactors222 0 2 (modeIdx222 2 1) * u 2 (modeIdx222 2 1))) +
            1 / 2 *
              ((dualFactors222 1 0 (modeIdx222 0 0) * u 0 (modeIdx222 0 0) +
                  dualFactors222 1 0 (modeIdx222 0 1) * u 0 (modeIdx222 0 1)) *
                (dualFactors222 1 1 (modeIdx222 1 0) * u 1 (modeIdx222 1 0) +
                  dualFactors222 1 1 (modeIdx222 1 1) * u 1 (modeIdx222 1 1)) *
                (dualFactors222 1 2 (modeIdx222 2 0) * u 2 (modeIdx222 2 0) +
                  dualFactors222 1 2 (modeIdx222 2 1) * u 2 (modeIdx222 2 1))) =
            (1 / 2 : ℝ) * u 2 (modeIdx222 2 0) *
              (u 0 (modeIdx222 0 0) * (u 1 (modeIdx222 1 0) + u 1 (modeIdx222 1 1)) +
                u 0 (modeIdx222 0 1) * (u 1 (modeIdx222 1 0) - u 1 (modeIdx222 1 1))) := by
        dsimp only [dualFactors222, modeIdx222]
        norm_num
        ring
      rw [hfactor]
      set a₀ := u 0 (modeIdx222 0 0)
      set a₁ := u 0 (modeIdx222 0 1)
      set b₀ := u 1 (modeIdx222 1 0)
      set b₁ := u 1 (modeIdx222 1 1)
      set c₀ := u 2 (modeIdx222 2 0)
      have ha₀ : |a₀| = 1 := by rcases hu 0 (modeIdx222 0 0) with h | h <;> simp [a₀, h]
      have ha₁ : |a₁| = 1 := by rcases hu 0 (modeIdx222 0 1) with h | h <;> simp [a₁, h]
      have hc₀ : |c₀| = 1 := by rcases hu 2 (modeIdx222 2 0) with h | h <;> simp [c₀, h]
      have hprod_le : ∀ {x y : ℝ}, |x| = 1 → |y| = 1 → x * y ≤ 1 ∧ -(x * y) ≤ 1 := by
        intro x y hx hy
        have hxy : |x * y| ≤ 1 := by rw [abs_mul, hx, hy, mul_one]
        exact ⟨(abs_le.mp hxy).2, by linarith [(abs_le.mp hxy).1]⟩
      rcases hu 1 (modeIdx222 1 0) with hb₀ | hb₀ <;>
        rcases hu 1 (modeIdx222 1 1) with hb₁ | hb₁
      · rw [show b₀ = -1 from hb₀, show b₁ = -1 from hb₁]
        linarith [(hprod_le hc₀ ha₀).2]
      · rw [show b₀ = -1 from hb₀, show b₁ = 1 from hb₁]
        linarith [(hprod_le hc₀ ha₁).2]
      · rw [show b₀ = 1 from hb₀, show b₁ = -1 from hb₁]
        linarith [(hprod_le hc₀ ha₁).1]
      · rw [show b₀ = 1 from hb₀, show b₁ = 1 from hb₁]
        linarith [(hprod_le hc₀ ha₀).1]
    obtain ⟨s₀, hs₀, hs₀_max⟩ := exists_mem_signRankOneSet_frobeniusInner_le hd hn zero_lt_one W
    obtain ⟨y, hy, hHy⟩ := mem_signGaugeNorm_smul_signGaugePolytope_one hd hn hadamardSliceTensor222
    dsimp only at hHy
    have hy_le : frobeniusInner W y ≤ 1 := (hs₀_max y hy).trans (hWs_le s₀ hs₀)
    have hinner : frobeniusInner W hadamardSliceTensor222 =
        signGaugeNorm hadamardSliceTensor222 * frobeniusInner W y := by
      conv_lhs => rw [← hHy]
      rw [frobeniusInner_smul_right]
    nlinarith [signGaugeNorm_nonneg hadamardSliceTensor222]

end HadamardSliceWitness

end PaperLib.Matrix
