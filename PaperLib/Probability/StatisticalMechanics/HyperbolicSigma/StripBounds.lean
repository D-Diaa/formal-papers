module

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Probability.StatisticalMechanics.HyperbolicSigma.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Analytic, Matrix-Determinant, and Layered-Graph Strip Bounds for `H^{2|2}`

Pure analytic, linear-algebraic, and bounded-width layered-graph inequalities underpinning strip
localization and same-level walk moment bounds for the `H^{2|2}` hyperbolic sigma model:

1. **Elementary hyperbolic & exponential inequalities**: `half_sq_le_cosh_sub_one`,
   `mul_le_cosh_sub_one_add`, `cosh_le_exp_half_sq`, `log_cosh_le_half_sq`,
   `one_sub_inv_cosh_le_half_sq`, `half_add_cosh_shift`, `cosh_sub_cosh_shift_identity`.
2. **Rank-1 matrix determinant lemma & edge-halving bounds**: `det_add_smul_vecMulVec`,
   `smul_dotProduct_inv_mulVec_le_one`, `det_add_smul_vecMulVec_le_two_mul`,
   `halveEdgeWeight`, `halveEdgeSetWeight`, and single- and multi-edge halving determinant bounds
   for `horosphericalMatrix` (plus `Real.sqrt` companions).
3. **Same-level walk exponent factor**: `edgeAbsDiff`, `walkExpMomentFactor`, additive telescoping
   along any `SimpleGraph.Walk`, and multiplicative `Real.exp` bound along any trail (`w.IsTrail`).
4. **Bounded-width layered graphs & optimal Mermin–Wagner strip shift**: `IsBoundedWidthLayered`,
   `stripDecayRate`, `stripCoord`, `stripShift`, active-edge count `≤ |ℓ z - ℓ x| * W ^ 2`, and
   sharp `stripShift_exponent_bound` at `δ = 1 / (W ^ 2 * (1 + 2 * βMax))`.
5. **Non-vacuity witnesses** on the nontrivial graph `⊤ : SimpleGraph (Fin 2)`.

## Main declarations

- `PaperLib.ProbabilityTheory.half_sq_le_cosh_sub_one`,
  `PaperLib.ProbabilityTheory.mul_le_cosh_sub_one_add`,
  `PaperLib.ProbabilityTheory.cosh_le_exp_half_sq`,
  `PaperLib.ProbabilityTheory.log_cosh_le_half_sq`,
  `PaperLib.ProbabilityTheory.one_sub_inv_cosh_le_half_sq`,
  `PaperLib.ProbabilityTheory.half_add_cosh_shift`,
  `PaperLib.ProbabilityTheory.cosh_sub_cosh_shift_identity`
- `PaperLib.ProbabilityTheory.det_add_smul_vecMulVec`,
  `PaperLib.ProbabilityTheory.smul_dotProduct_inv_mulVec_le_one`,
  `PaperLib.ProbabilityTheory.det_add_smul_vecMulVec_le_two_mul`,
  `PaperLib.ProbabilityTheory.halveEdgeWeight`,
  `PaperLib.ProbabilityTheory.halveEdgeSetWeight`,
  `PaperLib.ProbabilityTheory.det_horosphericalMatrix_le_two_mul_halveEdgeWeight`,
  `PaperLib.ProbabilityTheory.sqrt_det_horosphericalMatrix_le_sqrt_two_mul_halveEdgeWeight`,
  `PaperLib.ProbabilityTheory.det_horosphericalMatrix_le_pow_two_mul_halveEdgeSetWeight`,
  `PaperLib.ProbabilityTheory.sqrt_det_horosphericalMatrix_le_pow_sqrt_two_mul_halveEdgeSetWeight`
- `PaperLib.ProbabilityTheory.edgeAbsDiff`,
  `PaperLib.ProbabilityTheory.walkExpMomentFactor`,
  `PaperLib.ProbabilityTheory.walk_telescoping_le_sum_cosh`,
  `PaperLib.ProbabilityTheory.walk_exp_telescoping_le_factor_pow`
- `PaperLib.ProbabilityTheory.IsBoundedWidthLayered`,
  `PaperLib.ProbabilityTheory.stripDecayRate`,
  `PaperLib.ProbabilityTheory.stripCoord`,
  `PaperLib.ProbabilityTheory.stripShift`,
  `PaperLib.ProbabilityTheory.card_activeStripEdges_le`,
  `PaperLib.ProbabilityTheory.stripShift_exponent_bound_of_nonneg`,
  `PaperLib.ProbabilityTheory.stripShift_exponent_bound`
- `PaperLib.ProbabilityTheory.isBoundedWidthLayered_top_finTwo`,
  `PaperLib.ProbabilityTheory.not_isBoundedWidthLayered_zero_finTwo`,
  `PaperLib.ProbabilityTheory.not_isBoundedWidthLayered_jump_finTwo`
-/

public section

open scoped Finset Matrix

namespace PaperLib.ProbabilityTheory

/-! ### 1. Elementary Hyperbolic & Exponential Inequalities -/

section HyperbolicInequalities

/-- Quadratic lower bound `x^2 / 2 ≤ cosh x - 1` from the nonnegative power series of `cosh`. -/
theorem half_sq_le_cosh_sub_one (x : ℝ) : x ^ 2 / 2 ≤ Real.cosh x - 1 := by
  have hsum := Real.hasSum_cosh x
  have hle := hsum.summable.sum_le_tsum ({0, 1} : Finset ℕ) fun n _ ↦ by
    rw [pow_mul]; positivity
  rw [← Real.cosh_eq_tsum x] at hle
  simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), mul_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, mul_one, Nat.factorial_two, Nat.cast_ofNat] at hle
  linarith

/-- Young-type linear-vs-hyperbolic bound:
`p * u ≤ lam * (cosh u - 1) + p ^ 2 / (2 * lam)` for `lam > 0`. -/
theorem mul_le_cosh_sub_one_add {lam : ℝ} (hlam : 0 < lam) (p u : ℝ) :
    p * u ≤ lam * (Real.cosh u - 1) + p ^ 2 / (2 * lam) := by
  have hcosh := mul_le_mul_of_nonneg_left (half_sq_le_cosh_sub_one u) hlam.le
  have h2 : 0 ≤ (lam * u - p) ^ 2 / (2 * lam) := by positivity
  have hid : lam * (u ^ 2 / 2) + p ^ 2 / (2 * lam) - p * u = (lam * u - p) ^ 2 / (2 * lam) := by
    field_simp [hlam.ne']; ring
  linarith

/-- Gaussian upper bound `cosh x ≤ exp (x ^ 2 / 2)`. -/
theorem cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) :=
  Real.cosh_le_exp_half_sq x

/-- Logarithmic Gaussian upper bound `log (cosh x) ≤ x ^ 2 / 2`. -/
theorem log_cosh_le_half_sq (x : ℝ) : Real.log (Real.cosh x) ≤ x ^ 2 / 2 :=
  (Real.log_le_iff_le_exp (Real.cosh_pos x)).mpr (cosh_le_exp_half_sq x)

/-- Reciprocal bound `1 - (cosh x)⁻¹ ≤ log (cosh x) ≤ x ^ 2 / 2`. -/
theorem one_sub_inv_cosh_le_half_sq (x : ℝ) : 1 - (Real.cosh x)⁻¹ ≤ x ^ 2 / 2 := by
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.cosh_pos x))
  rw [Real.log_inv] at hlog
  linarith [log_cosh_le_half_sq x]

/-- Product-to-sum identity `(cosh (u + δ) + cosh (u - δ)) / 2 = cosh u * cosh δ`. -/
theorem half_add_cosh_shift (u δ : ℝ) :
    (Real.cosh (u + δ) + Real.cosh (u - δ)) / 2 = Real.cosh u * Real.cosh δ := by
  rw [Real.cosh_add, Real.cosh_sub]; ring

/-- Shifted-difference identity relating `β' = β / cosh δ` to the average of `cosh (u ± δ) - 1`:
`((cosh (u + δ) - 1) + (cosh (u - δ) - 1)) / (2 * cosh δ) = (cosh u - 1) + (1 - (cosh δ)⁻¹)`. -/
theorem cosh_sub_cosh_shift_identity (u δ : ℝ) :
    ((Real.cosh (u + δ) - 1) + (Real.cosh (u - δ) - 1)) / (2 * Real.cosh δ) =
      (Real.cosh u - 1) + (1 - (Real.cosh δ)⁻¹) := by
  rw [Real.cosh_add, Real.cosh_sub]
  field_simp [(Real.cosh_pos δ).ne']; ring

end HyperbolicInequalities

/-! ### 2. Rank-1 Determinant Lemma & Edge-Halving Determinant Bounds -/

section EdgeHalvingWeights

variable {V : Type*} [DecidableEq V]

/-- Halve the symmetric edge weight `β` on a single unordered pair `e : Sym2 V`. -/
noncomputable def halveEdgeWeight (e : Sym2 V) (β : V → V → ℝ) (i j : V) : ℝ :=
  if s(i, j) = e then β i j / 2 else β i j

theorem halveEdgeWeight_def (e : Sym2 V) (β : V → V → ℝ) (i j : V) :
    halveEdgeWeight e β i j = if s(i, j) = e then β i j / 2 else β i j := by rfl

@[simp]
theorem halveEdgeWeight_apply_eq (e : Sym2 V) (β : V → V → ℝ) {i j : V} (h : s(i, j) = e) :
    halveEdgeWeight e β i j = β i j / 2 := by simp [halveEdgeWeight_def, h]

@[simp]
theorem halveEdgeWeight_apply_ne (e : Sym2 V) (β : V → V → ℝ) {i j : V} (h : s(i, j) ≠ e) :
    halveEdgeWeight e β i j = β i j := by simp [halveEdgeWeight_def, h]

theorem halveEdgeWeight_symm (e : Sym2 V) {β : V → V → ℝ} (hβ : ∀ i j, β i j = β j i) (i j : V) :
    halveEdgeWeight e β i j = halveEdgeWeight e β j i := by
  simp only [halveEdgeWeight_def, Sym2.eq_swap (a := i) (b := j), hβ i j]

theorem halveEdgeWeight_pos (e : Sym2 V) {G : SimpleGraph V} {β : V → V → ℝ}
    (hβ : ∀ i j, G.Adj i j → 0 < β i j) {i j : V} (hij : G.Adj i j) :
    0 < halveEdgeWeight e β i j := by
  rw [halveEdgeWeight_def]; split_ifs <;> linarith [hβ i j hij]

/-- Halve the symmetric edge weight `β` on every unordered pair in `S : Finset (Sym2 V)`. -/
noncomputable def halveEdgeSetWeight (S : Finset (Sym2 V)) (β : V → V → ℝ) (i j : V) : ℝ :=
  if s(i, j) ∈ S then β i j / 2 else β i j

theorem halveEdgeSetWeight_def (S : Finset (Sym2 V)) (β : V → V → ℝ) (i j : V) :
    halveEdgeSetWeight S β i j = if s(i, j) ∈ S then β i j / 2 else β i j := by rfl

@[simp]
theorem halveEdgeSetWeight_apply_mem {S : Finset (Sym2 V)} (β : V → V → ℝ) {i j : V}
    (h : s(i, j) ∈ S) : halveEdgeSetWeight S β i j = β i j / 2 := by
  simp [halveEdgeSetWeight_def, h]

@[simp]
theorem halveEdgeSetWeight_apply_notMem {S : Finset (Sym2 V)} (β : V → V → ℝ) {i j : V}
    (h : s(i, j) ∉ S) : halveEdgeSetWeight S β i j = β i j := by
  simp [halveEdgeSetWeight_def, h]

@[simp, grind =]
theorem halveEdgeSetWeight_empty (β : V → V → ℝ) : halveEdgeSetWeight ∅ β = β := by
  ext i j; simp

theorem halveEdgeSetWeight_insert {S : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ S)
    (β : V → V → ℝ) :
    halveEdgeSetWeight (insert e S) β = halveEdgeWeight e (halveEdgeSetWeight S β) := by
  ext i j
  simp only [halveEdgeSetWeight_def, halveEdgeWeight_def, Finset.mem_insert]
  by_cases h : s(i, j) = e
  · subst h; simp [he]
  · simp [h]

theorem halveEdgeSetWeight_symm (S : Finset (Sym2 V)) {β : V → V → ℝ}
    (hβ : ∀ i j, β i j = β j i) (i j : V) :
    halveEdgeSetWeight S β i j = halveEdgeSetWeight S β j i := by
  simp only [halveEdgeSetWeight_def, Sym2.eq_swap (a := i) (b := j), hβ i j]

theorem halveEdgeSetWeight_pos (S : Finset (Sym2 V)) {G : SimpleGraph V} {β : V → V → ℝ}
    (hβ : ∀ i j, G.Adj i j → 0 < β i j) {i j : V} (hij : G.Adj i j) :
    0 < halveEdgeSetWeight S β i j := by
  rw [halveEdgeSetWeight_def]; split_ifs <;> linarith [hβ i j hij]

private def zeroEdgeWeight (e : Sym2 V) (β : V → V → ℝ) (i j : V) : ℝ :=
  if s(i, j) = e then 0 else β i j

end EdgeHalvingWeights

section RankOneDeterminant

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Matrix determinant lemma** for symmetric rank-1 updates of an invertible real matrix:
`det (M + c • vecMulVec v v) = det M * (1 + c * v ⬝ᵥ (M⁻¹ *ᵥ v))`. -/
theorem det_add_smul_vecMulVec {M : Matrix V V ℝ} (hM : IsUnit M.det) (c : ℝ) (v : V → ℝ) :
    (M + c • Matrix.vecMulVec v v).det = M.det * (1 + c * dotProduct v (M⁻¹ *ᵥ v)) := by
  have hrank : c • Matrix.vecMulVec v v =
      Matrix.replicateCol Unit (c • v) * Matrix.replicateRow Unit v := by
    ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc]
  rw [hrank, Matrix.det_add_replicateCol_mul_replicateRow (ι := Unit) hM (c • v) v]
  congr 1; rw [Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    Finset.mul_sum, Finset.sum_mul]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Loewner-dominance scalar bound: if `M` is positive definite and `M - c • vecMulVec v v` is
positive semidefinite, then `c * v ⬝ᵥ (M⁻¹ *ᵥ v) ≤ 1` (valid for all `c : ℝ`). -/
theorem smul_dotProduct_inv_mulVec_le_one {M : Matrix V V ℝ} (hM : M.PosDef) (c : ℝ)
    (v : V → ℝ) (hsub : (M - c • Matrix.vecMulVec v v).PosSemidef) :
    c * dotProduct v (M⁻¹ *ᵥ v) ≤ 1 := by
  let x : V → ℝ := M⁻¹ *ᵥ v
  have hMx : M *ᵥ x = v := by
    change M *ᵥ (M⁻¹ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hvx_nn : 0 ≤ dotProduct v x := by
    simpa only [star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg v
  have hquad : 0 ≤ dotProduct x ((M - c • Matrix.vecMulVec v v) *ᵥ x) := by
    simpa only [star_trivial] using hsub.dotProduct_mulVec_nonneg x
  have hvec : (c • Matrix.vecMulVec v v) *ᵥ x = (c * dotProduct v x) • v := by
    ext i; rw [Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Matrix.sub_mulVec, hMx, hvec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x v] at hquad
  rcases hvx_nn.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; norm_num
  · have h1 : 0 ≤ 1 - c * dotProduct v x :=
      nonneg_of_mul_nonneg_right (by linarith : 0 ≤ dotProduct v x * (1 - c * dotProduct v x)) hpos
    linarith

/-- Rank-1 determinant doubling bound: if `M` is positive definite and `M - c • vecMulVec v v` is
positive semidefinite, then `det (M + c • vecMulVec v v) ≤ 2 * det M` (valid for all `c : ℝ`). -/
theorem det_add_smul_vecMulVec_le_two_mul {M : Matrix V V ℝ} (hM : M.PosDef) (c : ℝ)
    (v : V → ℝ) (hsub : (M - c • Matrix.vecMulVec v v).PosSemidef) :
    (M + c • Matrix.vecMulVec v v).det ≤ 2 * M.det := by
  rw [det_add_smul_vecMulVec hM.det_pos.ne'.isUnit c v]
  nlinarith [hM.det_pos, smul_dotProduct_inv_mulVec_le_one hM c v hsub]

private theorem horosphericalMatrix_sub_eq_vecMulVec (G : SimpleGraph V)
    {β₁ β₂ : V → V → ℝ} {u v : V} (huv : G.Adj u v) (c : ℝ)
    (hdiff : ∀ i j, β₁ i j - β₂ i j = if s(i, j) = s(u, v) then c else 0)
    (ε t : V → ℝ) :
    horosphericalMatrix G β₁ ε t - horosphericalMatrix G β₂ ε t =
      (c * Real.exp (t u + t v)) •
        Matrix.vecMulVec (Pi.single (M := fun _ : V ↦ ℝ) u 1 - Pi.single v 1)
          (Pi.single (M := fun _ : V ↦ ℝ) u 1 - Pi.single v 1) := by
  classical
  have hne_uv : u ≠ v := huv.ne
  ext i j
  simp only [Matrix.sub_apply, horosphericalMatrix_def, Matrix.add_apply, add_sub_add_right_eq_sub,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [unpinnedHorosphericalMatrix_apply_diag, unpinnedHorosphericalMatrix_apply_diag,
      ← Finset.sum_sub_distrib]
    have hterm : ∀ k : V,
        (if G.Adj k i then β₁ k i * Real.exp (t k + t i) else 0) -
          (if G.Adj k i then β₂ k i * Real.exp (t k + t i) else 0) =
          if s(k, i) = s(u, v) then c * Real.exp (t u + t v) else 0 := fun k ↦ by
      by_cases hsym : s(k, i) = s(u, v)
      · have hki : G.Adj k i := G.mem_edgeSet.mp (hsym ▸ G.mem_edgeSet.mpr huv)
        have hsum : t k + t i = t u + t v := by
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, add_comm]
        simp only [hki, ↓reduceIte, hsym, ← sub_mul, hdiff k i, hsum]
      · simp only [hsym, ↓reduceIte]
        split_ifs
        · rw [← sub_mul, hdiff k i, ite_eq_right hsym, zero_mul]
        · ring
    simp_rw [hterm]
    by_cases hiu : i = u
    · rw [hiu]
      have huniq : ∀ k : V, s(k, u) = s(u, v) ↔ k = v := fun k ↦ by
        rw [Sym2.eq_iff]; constructor
        · rintro (⟨_h1, h2⟩ | ⟨h1, _⟩)
          · exact absurd h2 hne_uv
          · exact h1
        · rintro rfl; exact Or.inr ⟨rfl, rfl⟩
      simp_rw [huniq]
      simp [hne_uv]
    · by_cases hiv : i = v
      · rw [hiv]
        have huniq : ∀ k : V, s(k, v) = s(u, v) ↔ k = u := fun k ↦ by
          rw [Sym2.eq_iff]; constructor
          · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
            · exact h1
            · exact absurd h2.symm hne_uv
          · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
        simp_rw [huniq]
        simp [hne_uv.symm]
      · have hnone : ∀ k : V, s(k, i) ≠ s(u, v) := fun k h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hiv h2
          · exact hiu h2
        simp [hnone, hiu, hiv]
  · rw [unpinnedHorosphericalMatrix_apply_of_ne G β₁ t hij,
      unpinnedHorosphericalMatrix_apply_of_ne G β₂ t hij]
    by_cases hsym : s(i, j) = s(u, v)
    · have hadj : G.Adj i j := G.mem_edgeSet.mp (hsym ▸ G.mem_edgeSet.mpr huv)
      simp only [hadj, ↓reduceIte]
      rw [show -(β₁ i j * Real.exp (t i + t j)) - -(β₂ i j * Real.exp (t i + t j)) =
          -((β₁ i j - β₂ i j) * Real.exp (t i + t j)) by ring, hdiff i j, ite_eq_left hsym]
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simp [hne_uv, hne_uv.symm]
      · rw [h1, h2]; simp [hne_uv, hne_uv.symm, add_comm (t v) (t u)]
    · have hsub0 : (if G.Adj i j then -(β₁ i j * Real.exp (t i + t j)) else 0) -
          (if G.Adj i j then -(β₂ i j * Real.exp (t i + t j)) else 0) = 0 := by
        split_ifs
        · rw [show -(β₁ i j * Real.exp (t i + t j)) - -(β₂ i j * Real.exp (t i + t j)) =
            -((β₁ i j - β₂ i j) * Real.exp (t i + t j)) by ring, hdiff i j, ite_eq_right hsym]
          ring
        · ring
      rw [hsub0]
      have hnot_uv : ¬(i = u ∧ j = v) := fun ⟨h1, h2⟩ ↦ hsym (by rw [h1, h2])
      have hnot_vu : ¬(i = v ∧ j = u) := fun ⟨h1, h2⟩ ↦ hsym (by rw [h1, h2]; exact Sym2.eq_swap)
      by_cases hiu : i = u
      · have hjv : j ≠ v := fun h ↦ hnot_uv ⟨hiu, h⟩
        have hju : j ≠ u := fun h ↦ hij (hiu.trans h.symm)
        simp [hiu, hne_uv, hjv, hju]
      · by_cases hiv : i = v
        · have hju : j ≠ u := fun h ↦ hnot_vu ⟨hiv, h⟩
          have hjv : j ≠ v := fun h ↦ hij (hiv.trans h.symm)
          simp [hiv, hne_uv.symm, hju, hjv]
        · simp [hiu, hiv]

/-- **Single-edge halving determinant bound**: halving the weight `β` on any single unordered pair
`e : Sym2 V` decreases `det (horosphericalMatrix G β ε t)` by at most a factor of `2`. -/
theorem det_horosphericalMatrix_le_two_mul_halveEdgeWeight (G : SimpleGraph V) (e : Sym2 V)
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβpos : ∀ i j, G.Adj i j → 0 < β i j) {ε : V → ℝ} (hε : IsComponentPinned G ε)
    (t : V → ℝ) :
    (horosphericalMatrix G β ε t).det ≤
      2 * (horosphericalMatrix G (halveEdgeWeight e β) ε t).det := by
  induction e using Sym2.ind with | _ u v =>
    by_cases huv : G.Adj u v
    · let β' := halveEdgeWeight s(u, v) β
      let β'' := zeroEdgeWeight s(u, v) β
      have hM : (horosphericalMatrix G β' ε t).PosDef := posDef_horosphericalMatrix G
        (halveEdgeWeight_symm s(u, v) hβsymm) (fun _ _ h ↦ halveEdgeWeight_pos s(u, v) hβpos h)
        hε t
      let w : ℝ := β u v / 2
      have hβeq : ∀ i j, s(i, j) = s(u, v) → β i j = β u v := fun i j h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, hβsymm]
      have hdiff1 : ∀ i j, β i j - β' i j = if s(i, j) = s(u, v) then w else 0 := fun i j ↦ by
        simp only [β', halveEdgeWeight_def]; split_ifs with h
        · rw [hβeq i j h]; dsimp only [w]; ring
        · ring
      have hdiff2 : ∀ i j, β' i j - β'' i j = if s(i, j) = s(u, v) then w else 0 := fun i j ↦ by
        simp only [β', β'', halveEdgeWeight_def, zeroEdgeWeight]; split_ifs with h
        · rw [hβeq i j h]; dsimp only [w]; ring
        · ring
      have hadd := horosphericalMatrix_sub_eq_vecMulVec G huv w hdiff1 ε t
      have hsub := horosphericalMatrix_sub_eq_vecMulVec G huv w hdiff2 ε t
      have hβ''symm : ∀ i j, β'' i j = β'' j i := fun i j ↦ by
        simp only [β'', zeroEdgeWeight, Sym2.eq_swap (a := i) (b := j), hβsymm i j]
      have hβ''nn : ∀ i j, G.Adj i j → 0 ≤ β'' i j := fun i j h ↦ by
        simp only [β'', zeroEdgeWeight]
        split_ifs
        · exact le_rfl
        · exact (hβpos i j h).le
      have hpsd : (horosphericalMatrix G β'' ε t).PosSemidef :=
        posSemidef_horosphericalMatrix G hβ''symm hβ''nn hε.1 t
      rw [show horosphericalMatrix G β ε t = horosphericalMatrix G β' ε t +
          (w * Real.exp (t u + t v)) •
            Matrix.vecMulVec (Pi.single (M := fun _ : V ↦ ℝ) u 1 - Pi.single v 1)
              (Pi.single (M := fun _ : V ↦ ℝ) u 1 - Pi.single v 1) by rw [← hadd, add_sub_cancel]]
      exact det_add_smul_vecMulVec_le_two_mul hM (w * Real.exp (t u + t v)) _
        ((show horosphericalMatrix G β' ε t - (w * Real.exp (t u + t v)) •
            Matrix.vecMulVec (Pi.single (M := fun _ : V ↦ ℝ) u 1 - Pi.single v 1)
              (Pi.single (M := fun _ : V ↦ ℝ) u 1 - Pi.single v 1) =
            horosphericalMatrix G β'' ε t by rw [← hsub, sub_sub_cancel]).symm ▸ hpsd)
    · have heq : horosphericalMatrix G (halveEdgeWeight s(u, v) β) ε t =
          horosphericalMatrix G β ε t := by
        classical
        ext i j
        have hnot : ∀ a b, G.Adj a b → s(a, b) ≠ s(u, v) := fun a b hab h ↦
          huv (G.mem_edgeSet.mp (h ▸ G.mem_edgeSet.mpr hab))
        simp only [horosphericalMatrix_def, Matrix.add_apply]; congr 1
        by_cases hij : i = j
        · subst hij
          rw [unpinnedHorosphericalMatrix_apply_diag, unpinnedHorosphericalMatrix_apply_diag]
          exact Finset.sum_congr rfl fun k _ ↦ by
            split_ifs with h
            · rw [halveEdgeWeight_apply_ne _ _ (hnot k i h)]
            · rfl
        · rw [unpinnedHorosphericalMatrix_apply_of_ne G _ t hij,
            unpinnedHorosphericalMatrix_apply_of_ne G _ t hij]
          split_ifs with h
          · rw [halveEdgeWeight_apply_ne _ _ (hnot i j h)]
          · rfl
      rw [heq]; linarith [det_pos_horosphericalMatrix G hβsymm hβpos hε t]

/-- Square-root form of the single-edge halving determinant bound:
`√(det A_β) ≤ √2 * √(det A_{β'})`. -/
theorem sqrt_det_horosphericalMatrix_le_sqrt_two_mul_halveEdgeWeight (G : SimpleGraph V)
    (e : Sym2 V) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβpos : ∀ i j, G.Adj i j → 0 < β i j) {ε : V → ℝ} (hε : IsComponentPinned G ε)
    (t : V → ℝ) :
    Real.sqrt (horosphericalMatrix G β ε t).det ≤
      Real.sqrt 2 * Real.sqrt (horosphericalMatrix G (halveEdgeWeight e β) ε t).det := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (det_horosphericalMatrix_le_two_mul_halveEdgeWeight G e hβsymm hβpos hε t)

/-- **Multi-edge halving determinant bound**: halving `β` on any finset `S` of edges decreases
`det (horosphericalMatrix G β ε t)` by at most `2 ^ S.card`. -/
theorem det_horosphericalMatrix_le_pow_two_mul_halveEdgeSetWeight (G : SimpleGraph V)
    (S : Finset (Sym2 V)) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβpos : ∀ i j, G.Adj i j → 0 < β i j) {ε : V → ℝ} (hε : IsComponentPinned G ε)
    (t : V → ℝ) :
    (horosphericalMatrix G β ε t).det ≤
      (2 : ℝ) ^ S.card * (horosphericalMatrix G (halveEdgeSetWeight S β) ε t).det := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [Finset.card_insert_of_notMem he, pow_succ', halveEdgeSetWeight_insert he]
    have hstep := det_horosphericalMatrix_le_two_mul_halveEdgeWeight G e
      (halveEdgeSetWeight_symm S hβsymm) (fun _ _ h ↦ halveEdgeSetWeight_pos S hβpos h) hε t
    calc (horosphericalMatrix G β ε t).det
        ≤ (2 : ℝ) ^ S.card * (horosphericalMatrix G (halveEdgeSetWeight S β) ε t).det := ih
      _ ≤ (2 : ℝ) ^ S.card *
            (2 * (horosphericalMatrix G (halveEdgeWeight e (halveEdgeSetWeight S β)) ε t).det) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 2 * (2 : ℝ) ^ S.card *
            (horosphericalMatrix G (halveEdgeWeight e (halveEdgeSetWeight S β)) ε t).det := by ring

/-- Square-root form of the multi-edge halving determinant bound:
`√(det A_β) ≤ √2 ^ S.card * √(det A_{β'})`. -/
theorem sqrt_det_horosphericalMatrix_le_pow_sqrt_two_mul_halveEdgeSetWeight (G : SimpleGraph V)
    (S : Finset (Sym2 V)) {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    (hβpos : ∀ i j, G.Adj i j → 0 < β i j) {ε : V → ℝ} (hε : IsComponentPinned G ε)
    (t : V → ℝ) :
    Real.sqrt (horosphericalMatrix G β ε t).det ≤
      Real.sqrt 2 ^ S.card *
        Real.sqrt (horosphericalMatrix G (halveEdgeSetWeight S β) ε t).det := by
  have hsq : ∀ n : ℕ, Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
  rw [← hsq S.card, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt
    (det_horosphericalMatrix_le_pow_two_mul_halveEdgeSetWeight G S hβsymm hβpos hε t)

end RankOneDeterminant

/-! ### 3. Same-Level Walk Exponent Factor and Walk Telescoping Bounds -/

section WalkExponentFactor

/-- Symmetric absolute difference `|f i - f j|` lifted to unordered pairs `e : Sym2 V`. -/
noncomputable def edgeAbsDiff {V : Type*} (f : V → ℝ) (e : Sym2 V) : ℝ :=
  SimpleGraph.sym2Weight (fun i j ↦ |f i - f j|) e

theorem edgeAbsDiff_def {V : Type*} (f : V → ℝ) (e : Sym2 V) :
    edgeAbsDiff f e = SimpleGraph.sym2Weight (fun i j ↦ |f i - f j|) e := by rfl

@[simp, grind =]
theorem edgeAbsDiff_mk {V : Type*} (f : V → ℝ) (i j : V) :
    edgeAbsDiff f s(i, j) = |f i - f j| :=
  SimpleGraph.sym2Weight_mk_of_symm (fun _ _ ↦ abs_sub_comm _ _) i j

theorem edgeAbsDiff_nonneg {V : Type*} (f : V → ℝ) (e : Sym2 V) : 0 ≤ edgeAbsDiff f e :=
  SimpleGraph.sym2Weight_nonneg (fun _ _ ↦ abs_nonneg _) e

/-- Single-step exponential moment factor `√2 * exp (p ^ 2 / βMin)` for same-level walk bounds. -/
noncomputable def walkExpMomentFactor (βMin p : ℝ) : ℝ :=
  Real.sqrt 2 * Real.exp (p ^ 2 / βMin)

theorem walkExpMomentFactor_def (βMin p : ℝ) :
    walkExpMomentFactor βMin p = Real.sqrt 2 * Real.exp (p ^ 2 / βMin) := by rfl

theorem walkExpMomentFactor_pos (βMin p : ℝ) : 0 < walkExpMomentFactor βMin p := by
  rw [walkExpMomentFactor_def]; positivity

/-- Additive telescoping inequality along any walk `w : G.Walk u v`: each step applies
`mul_le_cosh_sub_one_add` with effective half-edge weight `β_e / 2 ≥ βMin / 2`. -/
theorem walk_telescoping_le_sum_cosh {V : Type*} {G : SimpleGraph V}
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    {βMin : ℝ} (hβMin : 0 < βMin) (hβge : ∀ i j, G.Adj i j → βMin ≤ β i j)
    (p : ℝ) (t : V → ℝ) {u v : V} (w : G.Walk u v) :
    p * (t u - t v) ≤
      (w.edges.map fun e ↦ (SimpleGraph.sym2Weight β e / 2) *
        (Real.cosh (edgeAbsDiff t e) - 1)).sum +
      (w.length : ℝ) * (p ^ 2 / βMin) := by
  induction w with
  | nil => simp
  | @cons a b c hab tail ih =>
    have hβab : βMin ≤ β a b := hβge a b hab
    have hstep := mul_le_cosh_sub_one_add (by linarith : 0 < β a b / 2) p (t a - t b)
    have hdiv : p ^ 2 / (2 * (β a b / 2)) ≤ p ^ 2 / βMin := by
      rw [show 2 * (β a b / 2) = β a b by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg p) hβMin hβab
    have hhead : p * (t a - t b) ≤ (SimpleGraph.sym2Weight β s(a, b) / 2) *
        (Real.cosh (edgeAbsDiff t s(a, b)) - 1) + p ^ 2 / βMin := by
      rw [SimpleGraph.sym2Weight_mk_of_symm hβsymm, edgeAbsDiff_mk, Real.cosh_abs]; linarith
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
      SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Multiplicative exponential moment factor bound along any trail `w : G.Walk u v`. -/
theorem walk_exp_telescoping_le_factor_pow {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {β : V → V → ℝ} (hβsymm : ∀ i j, β i j = β j i)
    {βMin : ℝ} (hβMin : 0 < βMin) (hβge : ∀ i j, G.Adj i j → βMin ≤ β i j)
    (p : ℝ) (t : V → ℝ) {u v : V} (w : G.Walk u v) (hw : w.IsTrail) :
    Real.sqrt 2 ^ w.length * Real.exp (p * (t u - t v)) ≤
      walkExpMomentFactor βMin p ^ w.length *
        Real.exp (∑ e ∈ w.edges.toFinset,
          (SimpleGraph.sym2Weight β e / 2) * (Real.cosh (edgeAbsDiff t e) - 1)) := by
  have hadd := walk_telescoping_le_sum_cosh hβsymm hβMin hβge p t w
  rw [List.sum_toFinset _ hw.edges_nodup]
  rw [walkExpMomentFactor_def, mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

end WalkExponentFactor

/-! ### 4. Bounded-Width Layered Graphs & Optimal Mermin–Wagner Strip Shift -/

section LayeredStrip

/-- A finite simple graph `G` with integer layer assignment `ℓ : V → ℤ` is **bounded-width layered**
of width `W` if adjacent vertices differ by at most `1` in layer and each layer contains at most
`W` vertices. -/
def IsBoundedWidthLayered {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : V → ℤ) (W : ℕ) :
    Prop :=
  (∀ i j, G.Adj i j → |ℓ i - ℓ j| ≤ 1) ∧
    ∀ m : ℤ, (Finset.univ.filter fun v ↦ ℓ v = m).card ≤ W

@[grind =]
theorem isBoundedWidthLayered_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : V → ℤ)
    (W : ℕ) :
    IsBoundedWidthLayered G ℓ W ↔
      (∀ i j, G.Adj i j → |ℓ i - ℓ j| ≤ 1) ∧
        ∀ m : ℤ, (Finset.univ.filter fun v ↦ ℓ v = m).card ≤ W := Iff.rfl

/-- Exponential strip decay rate `1 / (4 * W ^ 2 * (1 + 2 * βMax))`. -/
noncomputable def stripDecayRate (W : ℕ) (βMax : ℝ) : ℝ :=
  1 / (4 * (W : ℝ) ^ 2 * (1 + 2 * βMax))

theorem stripDecayRate_def (W : ℕ) (βMax : ℝ) :
    stripDecayRate W βMax = 1 / (4 * (W : ℝ) ^ 2 * (1 + 2 * βMax)) := by rfl

theorem stripDecayRate_pos {W : ℕ} {βMax : ℝ} (hW : 0 < W) (hβ : 0 ≤ βMax) :
    0 < stripDecayRate W βMax := by
  rw [stripDecayRate_def]; have : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW; positivity

/-- Integer clamped layer coordinate between `0` (at `x`) and `|ℓ z - ℓ x|` (at `z`), oriented from
`ℓ x` toward `ℓ z` (identically `0` when `ℓ z = ℓ x`). -/
def stripCoord {V : Type*} (ℓ : V → ℤ) (x z v : V) : ℤ :=
  if ℓ x ≤ ℓ z then min (max (ℓ v - ℓ x) 0) (ℓ z - ℓ x)
  else min (max (ℓ x - ℓ v) 0) (ℓ x - ℓ z)

theorem stripCoord_def {V : Type*} (ℓ : V → ℤ) (x z v : V) :
    stripCoord ℓ x z v = if ℓ x ≤ ℓ z then min (max (ℓ v - ℓ x) 0) (ℓ z - ℓ x)
      else min (max (ℓ x - ℓ v) 0) (ℓ x - ℓ z) := by rfl

@[simp, grind =]
theorem stripCoord_self {V : Type*} (ℓ : V → ℤ) (x z : V) : stripCoord ℓ x z x = 0 := by
  rw [stripCoord_def]; split_ifs <;> omega

theorem stripCoord_target {V : Type*} (ℓ : V → ℤ) (x z : V) :
    stripCoord ℓ x z z = |ℓ z - ℓ x| := by
  rw [stripCoord_def]; split_ifs with h
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_neg (by omega)]; omega

theorem stripCoord_eq_zero_of_eq {V : Type*} (ℓ : V → ℤ) {x z : V} (h : ℓ z = ℓ x) (v : V) :
    stripCoord ℓ x z v = 0 := by
  rw [stripCoord_def]; split_ifs <;> omega

theorem stripCoord_nonneg {V : Type*} (ℓ : V → ℤ) (x z v : V) : 0 ≤ stripCoord ℓ x z v := by
  rw [stripCoord_def]; split_ifs <;> omega

theorem stripCoord_le {V : Type*} (ℓ : V → ℤ) (x z v : V) :
    stripCoord ℓ x z v ≤ |ℓ z - ℓ x| := by
  rw [stripCoord_def]; split_ifs with h
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_neg (by omega)]; omega

theorem abs_sub_stripCoord_le {V : Type*} (ℓ : V → ℤ) (x z : V) {i j : V}
    (hij : |ℓ i - ℓ j| ≤ 1) : |stripCoord ℓ x z i - stripCoord ℓ x z j| ≤ 1 := by
  rw [abs_le] at hij ⊢
  rw [stripCoord_def, stripCoord_def]; split_ifs <;> omega

/-- Scaled Mermin–Wagner strip shift function `v ↦ δ * stripCoord ℓ x z v`. -/
def stripShift {V : Type*} (ℓ : V → ℤ) (x z : V) (δ : ℝ) (v : V) : ℝ :=
  δ * (stripCoord ℓ x z v : ℝ)

theorem stripShift_def {V : Type*} (ℓ : V → ℤ) (x z : V) (δ : ℝ) (v : V) :
    stripShift ℓ x z δ v = δ * (stripCoord ℓ x z v : ℝ) := by rfl

@[simp, grind =]
theorem stripShift_self {V : Type*} (ℓ : V → ℤ) (x z : V) (δ : ℝ) :
    stripShift ℓ x z δ x = 0 := by
  rw [stripShift_def, stripCoord_self, Int.cast_zero, mul_zero]

theorem stripShift_target {V : Type*} (ℓ : V → ℤ) (x z : V) (δ : ℝ) :
    stripShift ℓ x z δ z = δ * |(ℓ z : ℝ) - (ℓ x : ℝ)| := by
  rw [stripShift_def, stripCoord_target, Int.cast_abs, Int.cast_sub]

theorem stripShift_eq_zero_of_eq {V : Type*} (ℓ : V → ℤ) {x z : V} (h : ℓ z = ℓ x)
    (δ : ℝ) (v : V) : stripShift ℓ x z δ v = 0 := by
  rw [stripShift_def, stripCoord_eq_zero_of_eq ℓ h v, Int.cast_zero, mul_zero]

theorem stripShift_eq_of_layer_eq {V : Type*} (ℓ : V → ℤ) (x z : V) (δ : ℝ) {i j : V}
    (h : ℓ i = ℓ j) : stripShift ℓ x z δ i = stripShift ℓ x z δ j := by
  simp only [stripShift_def, stripCoord_def, h]

theorem stripShift_eq_zero_of_outside_lo {V : Type*} (ℓ : V → ℤ) {x z : V} (hxz : ℓ x ≤ ℓ z)
    (δ : ℝ) {v : V} (hv : ℓ v ≤ ℓ x) : stripShift ℓ x z δ v = 0 := by
  have : stripCoord ℓ x z v = 0 := by rw [stripCoord_def, ite_eq_left hxz]; omega
  rw [stripShift_def, this, Int.cast_zero, mul_zero]

theorem stripShift_eq_target_of_outside_hi {V : Type*} (ℓ : V → ℤ) {x z : V} (hxz : ℓ x ≤ ℓ z)
    (δ : ℝ) {v : V} (hv : ℓ z ≤ ℓ v) : stripShift ℓ x z δ v = δ * |(ℓ z : ℝ) - (ℓ x : ℝ)| := by
  have : stripCoord ℓ x z v = |ℓ z - ℓ x| := by
    rw [stripCoord_def, ite_eq_left hxz, abs_of_nonneg (by omega)]; omega
  rw [stripShift_def, this, Int.cast_abs, Int.cast_sub]

theorem stripShift_eq_of_le_min {V : Type*} (ℓ : V → ℤ) (x z : V) (δ : ℝ) {i j : V}
    (hi : ℓ i ≤ min (ℓ x) (ℓ z)) (hj : ℓ j ≤ min (ℓ x) (ℓ z)) :
    stripShift ℓ x z δ i = stripShift ℓ x z δ j := by
  have : stripCoord ℓ x z i = stripCoord ℓ x z j := by
    rw [stripCoord_def, stripCoord_def]; split_ifs <;> omega
  rw [stripShift_def, stripShift_def, this]

theorem stripShift_eq_of_max_le {V : Type*} (ℓ : V → ℤ) (x z : V) (δ : ℝ) {i j : V}
    (hi : max (ℓ x) (ℓ z) ≤ ℓ i) (hj : max (ℓ x) (ℓ z) ≤ ℓ j) :
    stripShift ℓ x z δ i = stripShift ℓ x z δ j := by
  have : stripCoord ℓ x z i = stripCoord ℓ x z j := by
    rw [stripCoord_def, stripCoord_def]; split_ifs <;> omega
  rw [stripShift_def, stripShift_def, this]

/-- On any adjacent pair with `|ℓ i - ℓ j| ≤ 1`, `stripShift` changes by at most `|δ|`. -/
theorem abs_sub_stripShift_le {V : Type*} (ℓ : V → ℤ) (x z : V) (δ : ℝ) {i j : V}
    (hij : |ℓ i - ℓ j| ≤ 1) : |stripShift ℓ x z δ i - stripShift ℓ x z δ j| ≤ |δ| := by
  rw [stripShift_def, stripShift_def, ← mul_sub, abs_mul]
  have hcast : |(stripCoord ℓ x z i : ℝ) - (stripCoord ℓ x z j : ℝ)| =
      ((|stripCoord ℓ x z i - stripCoord ℓ x z j| : ℤ) : ℝ) := by
    rw [Int.cast_abs, Int.cast_sub]
  rw [hcast]
  have h1 : ((|stripCoord ℓ x z i - stripCoord ℓ x z j| : ℤ) : ℝ) ≤ 1 := by
    exact_mod_cast abs_sub_stripCoord_le ℓ x z hij
  calc |δ| * ((|stripCoord ℓ x z i - stripCoord ℓ x z j| : ℤ) : ℝ)
      ≤ |δ| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg δ)
    _ = |δ| := mul_one _

private theorem layer_of_stripCoord_step {V : Type*} (ℓ : V → ℤ) (x z u w : V)
    (huw : |ℓ u - ℓ w| ≤ 1) {k : ℕ}
    (hu : stripCoord ℓ x z u = (k : ℤ)) (hw : stripCoord ℓ x z w = (k : ℤ) + 1) :
    ℓ u = (if ℓ x ≤ ℓ z then ℓ x + (k : ℤ) else ℓ x - (k : ℤ)) ∧
      ℓ w = (if ℓ x ≤ ℓ z then ℓ x + ((k : ℤ) + 1) else ℓ x - ((k : ℤ) + 1)) := by
  rw [abs_le] at huw
  rw [stripCoord_def] at hu hw
  split_ifs at hu hw ⊢ <;> omega

/-- The active edges between layers of a bounded-width layered graph `G` are those edges on which
`stripCoord ℓ x z` changes; their count is at most `|ℓ z - ℓ x| * W ^ 2`. -/
theorem card_activeStripEdges_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {ℓ : V → ℤ} {W : ℕ}
    (hG : IsBoundedWidthLayered G ℓ W) (x z : V) :
    (G.edgeFinset.filter fun e ↦
      SimpleGraph.sym2Weight (fun i j ↦ |stripCoord ℓ x z i - stripCoord ℓ x z j|) e ≠ 0).card ≤
      (ℓ z - ℓ x).natAbs * W ^ 2 := by
  classical
  let L : ℕ := (ℓ z - ℓ x).natAbs
  let layer (m : ℤ) : Finset V := Finset.univ.filter fun v ↦ ℓ v = m
  let m0 (k : ℕ) : ℤ := if ℓ x ≤ ℓ z then ℓ x + (k : ℤ) else ℓ x - (k : ℤ)
  let m1 (k : ℕ) : ℤ := if ℓ x ≤ ℓ z then ℓ x + ((k : ℤ) + 1) else ℓ x - ((k : ℤ) + 1)
  let box (k : ℕ) : Finset (Sym2 V) := (layer (m0 k) ×ˢ layer (m1 k)).image fun p ↦ s(p.1, p.2)
  have hsub : (G.edgeFinset.filter fun e ↦
      SimpleGraph.sym2Weight (fun i j ↦ |stripCoord ℓ x z i - stripCoord ℓ x z j|) e ≠ 0) ⊆
      (Finset.range L).biUnion box := by
    intro e he
    rw [Finset.mem_filter] at he
    induction e using Sym2.ind with | _ i j =>
      have hadj : G.Adj i j := G.mem_edgeFinset.mp he.1
      have hne_abs : |stripCoord ℓ x z i - stripCoord ℓ x z j| ≠ 0 := by
        simpa only [SimpleGraph.sym2Weight_mk_of_symm (fun _ _ ↦ abs_sub_comm _ _)] using he.2
      have hne : stripCoord ℓ x z i ≠ stripCoord ℓ x z j :=
        fun h ↦ hne_abs (by rw [h, sub_self, abs_zero])
      have hstep := abs_le.mp (abs_sub_stripCoord_le ℓ x z (hG.1 i j hadj))
      have h0i := stripCoord_nonneg ℓ x z i
      have h0j := stripCoord_nonneg ℓ x z j
      have hLi : stripCoord ℓ x z i ≤ (L : ℤ) := by
        simpa only [L, Int.natCast_natAbs] using stripCoord_le ℓ x z i
      have hLj : stripCoord ℓ x z j ≤ (L : ℤ) := by
        simpa only [L, Int.natCast_natAbs] using stripCoord_le ℓ x z j
      rw [Finset.mem_biUnion]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let k : ℕ := (stripCoord ℓ x z i).toNat
        have hk_eq : (k : ℤ) = stripCoord ℓ x z i := Int.toNat_of_nonneg h0i
        have hk_lt : k < L := by omega
        have hj_eq : stripCoord ℓ x z j = (k : ℤ) + 1 := by omega
        obtain ⟨hiL, hjL⟩ := layer_of_stripCoord_step ℓ x z i j (hG.1 i j hadj) hk_eq.symm hj_eq
        refine ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiL⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjL⟩⟩
      · let k : ℕ := (stripCoord ℓ x z j).toNat
        have hk_eq : (k : ℤ) = stripCoord ℓ x z j := Int.toNat_of_nonneg h0j
        have hk_lt : k < L := by omega
        have hi_eq : stripCoord ℓ x z i = (k : ℤ) + 1 := by omega
        obtain ⟨hjL, hiL⟩ := layer_of_stripCoord_step ℓ x z j i (hG.1 j i hadj.symm)
          hk_eq.symm hi_eq
        refine ⟨k, Finset.mem_range.mpr hk_lt,
          Finset.mem_image.mpr ⟨(j, i), ?_, Sym2.eq_swap⟩⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjL⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiL⟩⟩
  calc (G.edgeFinset.filter _).card
      ≤ ((Finset.range L).biUnion box).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range L, (box k).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Finset.range L, W ^ 2 := Finset.sum_le_sum fun k _ ↦ calc
        (box k).card ≤ (layer (m0 k) ×ˢ layer (m1 k)).card := Finset.card_image_le
        _ = (layer (m0 k)).card * (layer (m1 k)).card := Finset.card_product _ _
        _ ≤ W * W := Nat.mul_le_mul (hG.2 (m0 k)) (hG.2 (m1 k))
        _ = W ^ 2 := (sq W).symm
    _ = L * W ^ 2 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- General Mermin–Wagner quadratic-in-`δ` strip exponent bound for any `δ ≥ 0` and `βMax ≥ 0`. -/
theorem stripShift_exponent_bound_of_nonneg {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {ℓ : V → ℤ} {W : ℕ}
    (hG : IsBoundedWidthLayered G ℓ W) {β : V → V → ℝ} {βMax : ℝ} (hβMax : 0 ≤ βMax)
    (hβ : ∀ i j, G.Adj i j → β i j ≤ βMax)
    (x z : V) {δ : ℝ} (hδ : 0 ≤ δ) :
    -(1 / 2 : ℝ) * stripShift ℓ x z δ z +
      (1 / 2 : ℝ) * ∑ e ∈ G.edgeFinset, Real.log (Real.cosh (edgeAbsDiff (stripShift ℓ x z δ) e)) +
      ∑ e ∈ G.edgeFinset, SimpleGraph.sym2Weight β e *
        (1 - (Real.cosh (edgeAbsDiff (stripShift ℓ x z δ) e))⁻¹) ≤
      (-(1 / 2 : ℝ) * δ + (1 / 4 : ℝ) * (W : ℝ) ^ 2 * (1 + 2 * βMax) * δ ^ 2) *
        |(ℓ z : ℝ) - (ℓ x : ℝ)| := by
  classical
  set a := stripShift ℓ x z δ
  let active := G.edgeFinset.filter fun e ↦
    SimpleGraph.sym2Weight (fun i j ↦ |stripCoord ℓ x z i - stripCoord ℓ x z j|) e ≠ 0
  have hzero_edge : ∀ e ∈ G.edgeFinset, e ∉ active → edgeAbsDiff a e = 0 := fun e he hna ↦ by
    have h0 : SimpleGraph.sym2Weight (fun i j ↦ |stripCoord ℓ x z i - stripCoord ℓ x z j|) e = 0 :=
      not_not.mp fun h ↦ hna (Finset.mem_filter.mpr ⟨he, h⟩)
    induction e using Sym2.ind with | _ i j =>
      rw [SimpleGraph.sym2Weight_mk_of_symm (fun _ _ ↦ abs_sub_comm _ _)] at h0
      rw [edgeAbsDiff_mk]
      simp [a, stripShift_def, sub_eq_zero.mp (abs_eq_zero.mp h0)]
  have hdiff_le : ∀ e ∈ G.edgeFinset, edgeAbsDiff a e ≤ δ := fun e he ↦ by
    induction e using Sym2.ind with | _ i j =>
      rw [edgeAbsDiff_mk]
      have h := abs_sub_stripShift_le ℓ x z δ (hG.1 i j (G.mem_edgeFinset.mp he))
      rwa [abs_of_nonneg hδ] at h
  have hsum1 : ∑ e ∈ G.edgeFinset, Real.log (Real.cosh (edgeAbsDiff a e)) ≤
      (active.card : ℝ) * (δ ^ 2 / 2) := by
    rw [← Finset.sum_subset (Finset.filter_subset _ _) fun e he hna ↦ by
      rw [hzero_edge e he hna, Real.cosh_zero, Real.log_one]]
    calc ∑ e ∈ active, Real.log (Real.cosh (edgeAbsDiff a e))
        ≤ ∑ _ ∈ active, (δ ^ 2 / 2) := Finset.sum_le_sum fun e he ↦ by
          have hle := hdiff_le e (Finset.mem_filter.mp he).1
          have hnn := edgeAbsDiff_nonneg a e
          calc Real.log (Real.cosh (edgeAbsDiff a e))
              ≤ (edgeAbsDiff a e) ^ 2 / 2 := log_cosh_le_half_sq _
            _ ≤ δ ^ 2 / 2 := by nlinarith
      _ = (active.card : ℝ) * (δ ^ 2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ e ∈ G.edgeFinset, SimpleGraph.sym2Weight β e *
        (1 - (Real.cosh (edgeAbsDiff a e))⁻¹) ≤ (active.card : ℝ) * (βMax * (δ ^ 2 / 2)) := by
    rw [← Finset.sum_subset (Finset.filter_subset _ _) fun e he hna ↦ by
      rw [hzero_edge e he hna, Real.cosh_zero, inv_one, sub_self, mul_zero]]
    calc ∑ e ∈ active, SimpleGraph.sym2Weight β e * (1 - (Real.cosh (edgeAbsDiff a e))⁻¹)
        ≤ ∑ _ ∈ active, (βMax * (δ ^ 2 / 2)) := Finset.sum_le_sum fun e he ↦ by
          have heG := (Finset.mem_filter.mp he).1
          have hadj : G.Adj e.out.1 e.out.2 :=
            G.mem_edgeSet.mp (by rw [Sym2.mk_fst_out_snd_out]; exact G.mem_edgeFinset.mp heG)
          have hcosh1 : 1 ≤ Real.cosh (edgeAbsDiff a e) := by
            linarith [half_sq_le_cosh_sub_one (edgeAbsDiff a e), sq_nonneg (edgeAbsDiff a e)]
          have hinv_nn : 0 ≤ 1 - (Real.cosh (edgeAbsDiff a e))⁻¹ := by
            linarith [inv_le_one_of_one_le₀ hcosh1]
          have hle := hdiff_le e heG; have hnn := edgeAbsDiff_nonneg a e
          exact mul_le_mul (hβ e.out.1 e.out.2 hadj)
            ((one_sub_inv_cosh_le_half_sq _).trans (by nlinarith)) hinv_nn hβMax
      _ = (active.card : ℝ) * (βMax * (δ ^ 2 / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (active.card : ℝ) ≤ |(ℓ z : ℝ) - (ℓ x : ℝ)| * (W : ℝ) ^ 2 := by
    have hcast : ((ℓ z - ℓ x).natAbs : ℝ) = |(ℓ z : ℝ) - (ℓ x : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
    calc (active.card : ℝ) ≤ (((ℓ z - ℓ x).natAbs * W ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast card_activeStripEdges_le hG x z
      _ = ((ℓ z - ℓ x).natAbs : ℝ) * (W : ℝ) ^ 2 := by push_cast; rfl
      _ = |(ℓ z : ℝ) - (ℓ x : ℝ)| * (W : ℝ) ^ 2 := by rw [hcast]
  have hmul := mul_le_mul_of_nonneg_right hcard
    (by positivity : 0 ≤ (1 / 4 : ℝ) * (1 + 2 * βMax) * δ ^ 2)
  have haz : a z = δ * |(ℓ z : ℝ) - (ℓ x : ℝ)| := stripShift_target ℓ x z δ
  linarith

/-- **Sharp Mermin–Wagner strip exponent bound**: with optimal step size
`δ = 1 / (W ^ 2 * (1 + 2 * βMax))`, the shifted horospherical exponent is bounded above by
`-stripDecayRate W βMax * |ℓ z - ℓ x|`. -/
theorem stripShift_exponent_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {ℓ : V → ℤ} {W : ℕ}
    (hG : IsBoundedWidthLayered G ℓ W) (hW : 0 < W)
    {β : V → V → ℝ} {βMax : ℝ} (hβMax : 0 ≤ βMax)
    (hβ : ∀ i j, G.Adj i j → β i j ≤ βMax) (x z : V) :
    let δ : ℝ := 1 / ((W : ℝ) ^ 2 * (1 + 2 * βMax));
    -(1 / 2 : ℝ) * stripShift ℓ x z δ z +
      (1 / 2 : ℝ) * ∑ e ∈ G.edgeFinset, Real.log (Real.cosh (edgeAbsDiff (stripShift ℓ x z δ) e)) +
      ∑ e ∈ G.edgeFinset, SimpleGraph.sym2Weight β e *
        (1 - (Real.cosh (edgeAbsDiff (stripShift ℓ x z δ) e))⁻¹) ≤
      -stripDecayRate W βMax * |(ℓ z : ℝ) - (ℓ x : ℝ)| := by
  intro δ
  have hW' : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hC : 0 < (W : ℝ) ^ 2 * (1 + 2 * βMax) := by positivity
  have h := stripShift_exponent_bound_of_nonneg hG hβMax hβ x z (by positivity : 0 ≤ δ)
  have hopt : -(1 / 2 : ℝ) * δ + (1 / 4 : ℝ) * (W : ℝ) ^ 2 * (1 + 2 * βMax) * δ ^ 2 =
      -stripDecayRate W βMax := by
    rw [stripDecayRate_def]; dsimp only [δ]
    field_simp [hC.ne', hW'.ne', (show (1 : ℝ) + 2 * βMax ≠ 0 by positivity)]; ring
  rwa [hopt] at h

end LayeredStrip

/-! ### 5. Non-Vacuity Witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness: `⊤ : SimpleGraph (Fin 2)` with layer `i ↦ (i : ℤ)` is bounded-width layered
of width `1`. -/
theorem isBoundedWidthLayered_top_finTwo :
    IsBoundedWidthLayered (⊤ : SimpleGraph (Fin 2)) (fun i ↦ (i : ℤ)) 1 := by
  refine ⟨fun i j _ ↦ by fin_cases i <;> fin_cases j <;> decide, fun m ↦ ?_⟩
  by_cases h0 : (0 : ℤ) = m
  · subst h0; rw [show (Finset.univ.filter fun v : Fin 2 ↦ (v : ℤ) = 0) = {0} by decide]; simp
  · by_cases h1 : (1 : ℤ) = m
    · subst h1; rw [show (Finset.univ.filter fun v : Fin 2 ↦ (v : ℤ) = 1) = {1} by decide]; simp
    · rw [show (Finset.univ.filter fun v : Fin 2 ↦ (v : ℤ) = m) = ∅ by
        ext v; fin_cases v <;> simp [h0, h1]]; simp

/-- Negative witness: `⊤ : SimpleGraph (Fin 2)` with layer `i ↦ (i : ℤ)` cannot have width `0`. -/
theorem not_isBoundedWidthLayered_zero_finTwo :
    ¬ IsBoundedWidthLayered (⊤ : SimpleGraph (Fin 2)) (fun i ↦ (i : ℤ)) 0 := by
  intro h; have h0 := h.2 0
  rw [show (Finset.univ.filter fun v : Fin 2 ↦ (v : ℤ) = 0) = {0} by decide,
    Finset.card_singleton] at h0; omega

/-- Negative witness: `⊤ : SimpleGraph (Fin 2)` with layer `i ↦ 2 * (i : ℤ)` fails the
adjacent-layer jump bound `|ℓ i - ℓ j| ≤ 1`. -/
theorem not_isBoundedWidthLayered_jump_finTwo :
    ¬ IsBoundedWidthLayered (⊤ : SimpleGraph (Fin 2)) (fun i ↦ 2 * (i : ℤ)) 1 := fun h ↦ by
  have := h.1 0 1 (by decide); norm_num at this

/-- Concrete value and positivity witness for `stripDecayRate` (`W = 1`, `βMax = 1`). -/
private theorem witness_stripDecayRate_finTwo :
    stripDecayRate 1 1 = 1 / 12 ∧ 0 < stripDecayRate 1 1 := by
  rw [stripDecayRate_def]; constructor <;> norm_num

/-- Concrete witness of `stripShift_exponent_bound` on `⊤ : SimpleGraph (Fin 2)` (`W = 1`,
`βMax = 1`, `x = 0`, `z = 1`), giving the bound `-1 / 12`. -/
private theorem witness_stripShift_exponent_bound_finTwo :
    let δ : ℝ := 1 / ((1 : ℝ) ^ 2 * (1 + 2 * (1 : ℝ)));
    let a := stripShift (fun i : Fin 2 ↦ (i : ℤ)) 0 1 δ;
    -(1 / 2 : ℝ) * a 1 +
      (1 / 2 : ℝ) * ∑ e ∈ (⊤ : SimpleGraph (Fin 2)).edgeFinset,
        Real.log (Real.cosh (edgeAbsDiff a e)) +
      ∑ e ∈ (⊤ : SimpleGraph (Fin 2)).edgeFinset,
        SimpleGraph.sym2Weight (fun _ _ : Fin 2 ↦ (1 : ℝ)) e *
          (1 - (Real.cosh (edgeAbsDiff a e))⁻¹) ≤ -1 / 12 := by
  intro δ _a
  have h := stripShift_exponent_bound isBoundedWidthLayered_top_finTwo (by decide : 0 < 1)
    (β := fun _ _ ↦ (1 : ℝ)) (βMax := 1) (by norm_num) (fun _ _ _ ↦ le_rfl) 0 1
  simp only [Nat.cast_one] at h
  have hrhs : -stripDecayRate 1 1 * |(((1 : Fin 2) : ℤ) : ℝ) - (((0 : Fin 2) : ℤ) : ℝ)| =
      -1 / 12 := by
    rw [witness_stripDecayRate_finTwo.1]; norm_num
  rw [hrhs] at h
  exact h

/-- Concrete witness of the single-edge halving determinant bound on `⊤ : SimpleGraph (Fin 2)` with
unit weights `β = 1`, pinning `ε = 1`, and `t = 0`. -/
private theorem witness_det_halveEdgeWeight_top_finTwo :
    (horosphericalMatrix (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ 1) (fun _ ↦ 1) 0).det ≤
      2 * (horosphericalMatrix (⊤ : SimpleGraph (Fin 2))
        (halveEdgeWeight s((0 : Fin 2), 1) (fun _ _ ↦ 1)) (fun _ ↦ 1) 0).det :=
  det_horosphericalMatrix_le_two_mul_halveEdgeWeight (⊤ : SimpleGraph (Fin 2)) s(0, 1)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ by norm_num)
    (isComponentPinned_of_connected (SimpleGraph.connected_top) (fun _ ↦ by norm_num)
      ⟨0, by norm_num⟩) 0

end Witnesses

end PaperLib.ProbabilityTheory
