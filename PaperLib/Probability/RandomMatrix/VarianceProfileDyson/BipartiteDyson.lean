module

public import PaperLib.Probability.RandomMatrix.VarianceProfileDyson.DysonFixedPoint

/-!
# Vector Dyson Identities, Cone Uniqueness, Conjugation Symmetry, and Asymptotics

Derives the analytic, symmetry, and asymptotic properties of the canonical bipartite Dyson
solution `(dysonRightEntry γ z, dysonLeftEntry γ z)` constructed in `DysonFixedPoint`:

* Vector Dyson reciprocal equations `ProbabilityTheory.dysonRightEntry_inv_eq` and
  `ProbabilityTheory.dysonLeftEntry_inv_eq` across `ℂ \ [0, ∞)` (`TauCeti.extNonnegReals`).
* Upper-half-plane Herglotz cone invariance (`0 < Im(T_j)`, `0 ≤ Im(z T_j)`, `0 < Im(T̃_i)`,
  `0 ≤ Im(z T̃_i)`) and `ℂ₊` cone uniqueness `eq_dysonEntry_of_isBipartiteDysonSol_im_pos`.
* Global conjugation symmetry `dysonRightEntry_conj`, `dysonLeftEntry_conj`, matrix adjoint
  symmetries, and `ℂ₋` conjugate-cone uniqueness.
* Negative-axis `(-∞, 0)` reality, strict positivity `0 < T_p^{(j)}(-λ) ≤ λ⁻¹`, uniqueness among
  positive real solutions, and high-regularization asymptotics `λ T_p^{(j)}(-λ) → 1`,
  `λ T̃_n^{(i)}(-λ) → 1` as `λ → +∞`.

## Main declarations

* `ProbabilityTheory.dysonRightEntry_inv_eq`, `ProbabilityTheory.dysonLeftEntry_inv_eq`.
* `ProbabilityTheory.im_dysonRightEntry_pos_and_mul_nonneg`,
  `ProbabilityTheory.im_dysonRightEntry_pos`, `ProbabilityTheory.im_mul_dysonRightEntry_nonneg`,
  `ProbabilityTheory.im_dysonLeftEntry_pos`, `ProbabilityTheory.im_mul_dysonLeftEntry_nonneg`,
  `ProbabilityTheory.eq_dysonEntry_of_isBipartiteDysonSol_im_pos`.
* `ProbabilityTheory.dysonRightEntry_conj`, `ProbabilityTheory.dysonLeftEntry_conj`,
  `ProbabilityTheory.dysonRightSol_conjTranspose`, `ProbabilityTheory.dysonLeftSol_conjTranspose`,
  `ProbabilityTheory.im_dysonRightEntry_neg_of_im_neg`,
  `ProbabilityTheory.eq_dysonEntry_of_isBipartiteDysonSol_im_neg`.
* `ProbabilityTheory.dysonRightEntry_neg_ofReal_props`,
  `ProbabilityTheory.dysonRightEntry_neg_ofReal_im`,
  `ProbabilityTheory.dysonLeftEntry_neg_ofReal_im`,
  `ProbabilityTheory.dysonRightEntry_neg_ofReal_re_pos`,
  `ProbabilityTheory.dysonLeftEntry_neg_ofReal_re_pos`,
  `ProbabilityTheory.dysonRightEntry_neg_ofReal_re_le_inv`,
  `ProbabilityTheory.dysonLeftEntry_neg_ofReal_re_le_inv`,
  `ProbabilityTheory.eq_dysonEntry_of_isBipartiteDysonSol_neg_ofReal_pos`,
  `ProbabilityTheory.tendsto_mul_dysonRightEntry_neg_atTop`,
  `ProbabilityTheory.tendsto_mul_dysonLeftEntry_neg_atTop`.
-/

public section
noncomputable section

open Complex Filter Set Topology
open scoped ComplexConjugate ComplexOrder Matrix NNReal

namespace ProbabilityTheory

section Helpers

private def maxVarSqNN {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : ℝ≥0 :=
  Finset.univ.sup fun ij : Fin n × Fin p ↦ ⟨(γ ij.1 ij.2) ^ 2, sq_nonneg _⟩

private def maxVarSq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (maxVarSqNN γ : ℝ)

private lemma maxVarSq_nonneg {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ maxVarSq γ :=
  (maxVarSqNN γ).coe_nonneg

private lemma sq_le_maxVarSq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) (j : Fin p) :
    (γ i j) ^ 2 ≤ maxVarSq γ :=
  Finset.le_sup (f := fun ij : Fin n × Fin p ↦ (⟨(γ ij.1 ij.2) ^ 2, sq_nonneg _⟩ : ℝ≥0))
    (Finset.mem_univ (i, j))

private lemma zeta_mul_one_add_sum {m : ℕ} (n : ℕ) (w : Fin m → ℝ) {z ζ : ℂ}
    (hsq : ζ * ζ = z) (v : Fin m → ℂ) :
    z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin m, (w k : ℂ) * v k) =
      ζ * (ζ + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin m, (w k : ℂ) * (ζ * v k)) := by
  rw [← hsq]
  simp only [mul_add, mul_one, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma neg_inv_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < (-(w⁻¹)).im := by
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hw (Complex.normSq_pos.mpr fun h0 ↦ by simp [h0] at hw)

private lemma extNonnegReals_ne_zero {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) : z ≠ 0 :=
  fun h0 ↦ by simp [h0] at hz

private lemma conj_mem_extNonnegReals_iff {z : ℂ} :
    conj z ∈ TauCeti.extNonnegReals ↔ z ∈ TauCeti.extNonnegReals := by
  simp [TauCeti.mem_extNonnegReals_iff]

end Helpers

/-! ### Vector Dyson reciprocal identities -/

section VectorDyson

/-- Vector Dyson reciprocal identity for `T_p^{(j)}(z)` on `TauCeti.extNonnegReals`. -/
theorem dysonRightEntry_inv_eq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (j : Fin p) :
    (dysonRightEntry γ z j)⁻¹ =
      -z + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) *
        (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) *
          dysonRightEntry γ z k)⁻¹ := by
  have hz_ne : z ≠ 0 := extNonnegReals_ne_zero hz
  rw [dysonRightEntry_eq γ hz j, inv_neg, inv_inv]
  have hterm : ∀ i : Fin n, (-z) * dysonLeftEntry γ z i =
      (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) *
        dysonRightEntry γ z k)⁻¹ := by
    intro i
    rw [dysonLeftEntry_eq γ hz i, neg_mul_neg, mul_inv_rev, mul_comm _ z⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hz_ne, one_mul]
  calc -(z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * dysonLeftEntry γ z i))
      = -z + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) *
          ((-z) * dysonLeftEntry γ z i) := by
        simp only [mul_add, mul_one, Finset.mul_sum, neg_add_rev, ← Finset.sum_neg_distrib]
        rw [add_comm]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = _ := by simp_rw [hterm]

/-- Vector Dyson reciprocal identity for `T̃_n^{(i)}(z)` on `TauCeti.extNonnegReals`. -/
theorem dysonLeftEntry_inv_eq {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z ∈ TauCeti.extNonnegReals) (i : Fin n) :
    (dysonLeftEntry γ z i)⁻¹ =
      -z + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) *
        (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ l : Fin n, (((γ l j) ^ 2 : ℝ) : ℂ) *
          dysonLeftEntry γ z l)⁻¹ := by
  have hz_ne : z ≠ 0 := extNonnegReals_ne_zero hz
  rw [dysonLeftEntry_eq γ hz i, inv_neg, inv_inv]
  have hterm : ∀ j : Fin p, (-z) * dysonRightEntry γ z j =
      (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ l : Fin n, (((γ l j) ^ 2 : ℝ) : ℂ) *
        dysonLeftEntry γ z l)⁻¹ := by
    intro j
    rw [dysonRightEntry_eq γ hz j, neg_mul_neg, mul_inv_rev, mul_comm _ z⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hz_ne, one_mul]
  calc -(z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * dysonRightEntry γ z j))
      = -z + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) *
          ((-z) * dysonRightEntry γ z j) := by
        simp only [mul_add, mul_one, Finset.mul_sum, neg_add_rev, ← Finset.sum_neg_distrib]
        rw [add_comm]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by simp_rw [hterm]

end VectorDyson

/-! ### Upper-half-plane Herglotz cone positivity and uniqueness -/

section UpperHalfPlaneCone

private lemma cone_step_im_sq {m : ℕ} (n : ℕ) (w : Fin m → ℝ) {z : ℂ} (hz : 0 < z.im)
    (T : Fin m → ℂ) (hT : ∀ k, 0 ≤ (T k).im ∧ 0 ≤ (z * T k).im) :
    let val : ℂ :=
      -(z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * T k))⁻¹
    0 < val.im ∧ 0 ≤ (z * val).im := by
  intro val
  set D : ℂ := 1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * T k
  have hD_im : 0 ≤ D.im := by
    dsimp [D]
    simp only [zero_add, Complex.im_ofReal_mul, Complex.im_sum]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by
      exact mul_nonneg (sq_nonneg _) (hT k).1)
  have hzD_pos : 0 < (z * D).im := by
    have hmul : z * D =
        z + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * (z * T k) := by
      dsimp [D]; simp only [mul_add, mul_one, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul, Complex.add_im, Complex.im_ofReal_mul, Complex.im_sum]
    have hsum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ k : Fin m, (((w k ^ 2 : ℝ) : ℂ) * (z * T k)).im :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by
        rw [Complex.im_ofReal_mul]; exact mul_nonneg (sq_nonneg _) (hT k).2)
    linarith
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hzval_eq : z * val = -D⁻¹ := by
    dsimp [val]; change z * -(z * D)⁻¹ = -D⁻¹
    rw [mul_neg, mul_inv_rev, mul_comm D⁻¹ z⁻¹, ← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]
  refine ⟨neg_inv_im_pos hzD_pos, ?_⟩
  rw [hzval_eq, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_nonneg hD_im (Complex.normSq_nonneg _)

/-- On `ℂ₊`, `dysonRightEntry` and `dysonLeftEntry` map into the upper half-plane cone
`0 < Im(T_j)`, `0 ≤ Im(z * T_j)`, `0 < Im(T̃_i)`, `0 ≤ Im(z * T̃_i)`. -/
theorem im_dysonRightEntry_pos_and_mul_nonneg {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : 0 < z.im) :
    (∀ j : Fin p, 0 < (dysonRightEntry γ z j).im ∧ 0 ≤ (z * dysonRightEntry γ z j).im) ∧
      (∀ i : Fin n, 0 < (dysonLeftEntry γ z i).im ∧ 0 ≤ (z * dysonLeftEntry γ z i).im) := by
  have hzcut := TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne'
  have hζ_ne : dysonZeta z ≠ 0 := dysonZeta_ne_zero hzcut
  have hsq : dysonZeta z * dysonZeta z = z := by rw [← sq, dysonZeta_sq]
  let Ccone : Set (Fin p → ℂ) := {T | ∀ j : Fin p, 0 ≤ (T j).im ∧ 0 ≤ (z * T j).im}
  have hC_closed : IsClosed Ccone := by
    have heq : Ccone = ⋂ j : Fin p,
        ({T : Fin p → ℂ | 0 ≤ (T j).im} ∩ {T : Fin p → ℂ | 0 ≤ (z * T j).im}) := by
      ext T; simp [Ccone]
    rw [heq]
    refine isClosed_iInter fun j ↦ IsClosed.inter
      (isClosed_le continuous_const (Complex.continuous_im.comp (continuous_apply j)))
      (isClosed_le continuous_const
        (Complex.continuous_im.comp (continuous_const.mul (continuous_apply j))))
  let Gtilde : (Fin p → ℂ) → Fin n → ℂ := fun T i ↦
    -(z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * T j))⁻¹
  let F : (Fin p → ℂ) → Fin p → ℂ := fun T j ↦
    -(z * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * Gtilde T i))⁻¹
  have hG_step : ∀ T ∈ Ccone, ∀ i : Fin n, 0 < (Gtilde T i).im ∧ 0 ≤ (z * Gtilde T i).im :=
    fun T hT i ↦ cone_step_im_sq n (γ i) hz T hT
  have hF_maps : MapsTo F Ccone Ccone := fun T hT j ↦ by
    have hstep := cone_step_im_sq n (fun i ↦ γ i j) hz (Gtilde T)
      (fun i ↦ ⟨(hG_step T hT i).1.le, (hG_step T hT i).2⟩)
    exact ⟨hstep.1.le, hstep.2⟩
  let T₀ : Fin p → ℂ := fun _ ↦ -(z⁻¹)
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hT₀_mem : T₀ ∈ Ccone := fun j ↦ by
    refine ⟨?_, ?_⟩
    · change 0 ≤ (-(z⁻¹)).im
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_nonneg hz.le (Complex.normSq_nonneg _)
    · change 0 ≤ (z * -(z⁻¹)).im
      rw [mul_neg, mul_inv_cancel₀ hz_ne]; simp
  have hiter_mem : ∀ m : ℕ, F^[m] T₀ ∈ Ccone := fun m ↦ by
    induction m with
    | zero => exact hT₀_mem
    | succ m ih => rw [Function.iterate_succ_apply']; exact hF_maps ih
  have hiter_eq : ∀ m : ℕ, ∀ j : Fin p, dysonZeta z * (F^[m] T₀) j = dysonPicard γ m z j := by
    intro m; induction m with
    | zero =>
      intro j
      dsimp [F, T₀]
      rw [dysonPicard_zero, mul_neg, neg_inj]
      calc dysonZeta z * z⁻¹ = dysonZeta z * (dysonZeta z * dysonZeta z)⁻¹ := by nth_rw 2 [← hsq]
        _ = (dysonZeta z)⁻¹ := by
          rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hζ_ne, one_mul]
    | succ m ih =>
      intro j; rw [Function.iterate_succ_apply', dysonPicard_succ]
      have hG_eq : ∀ i : Fin n, dysonZeta z * Gtilde (F^[m] T₀) i =
          -(dysonZeta z + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) *
            dysonPicard γ m z k)⁻¹ := by
        intro i
        have hprod := zeta_mul_one_add_sum n (fun k ↦ (γ i k) ^ 2) hsq (F^[m] T₀)
        simp_rw [ih] at hprod
        dsimp [Gtilde]
        rw [hprod, mul_neg, mul_inv_rev, mul_comm _ (dysonZeta z)⁻¹, ← mul_assoc,
          mul_inv_cancel₀ hζ_ne, one_mul]
      have hprod := zeta_mul_one_add_sum n (fun i ↦ (γ i j) ^ 2) hsq (Gtilde (F^[m] T₀))
      simp_rw [hG_eq] at hprod
      dsimp [F]
      rw [hprod, mul_neg, mul_inv_rev, mul_comm _ (dysonZeta z)⁻¹, ← mul_assoc,
        mul_inv_cancel₀ hζ_ne, one_mul]
  have htend_T : Tendsto (fun m : ℕ ↦ F^[m] T₀) atTop (𝓝 (dysonRightEntry γ z)) := by
    rw [tendsto_pi_nhds]; intro j
    have htend_j := ((tendsto_dysonPicard γ hzcut j).const_mul (dysonZeta z)⁻¹).congr'
      (Eventually.of_forall fun m ↦ by
        rw [← hiter_eq m j, ← mul_assoc, inv_mul_cancel₀ hζ_ne, one_mul])
    simpa [← mul_assoc, inv_mul_cancel₀ hζ_ne, one_mul] using htend_j
  have hT_cone : dysonRightEntry γ z ∈ Ccone :=
    hC_closed.mem_of_tendsto htend_T (Eventually.of_forall hiter_mem)
  have hleft_step :
      ∀ i : Fin n, 0 < (dysonLeftEntry γ z i).im ∧ 0 ≤ (z * dysonLeftEntry γ z i).im :=
    fun i ↦ by
      have hi := hG_step (dysonRightEntry γ z) hT_cone i
      rwa [show Gtilde (dysonRightEntry γ z) i = dysonLeftEntry γ z i from
        (dysonLeftEntry_eq γ hzcut i).symm] at hi
  refine ⟨fun j ↦ ⟨?_, (hT_cone j).2⟩, hleft_step⟩
  have hj := cone_step_im_sq n (fun i ↦ γ i j) hz (dysonLeftEntry γ z)
    (fun i ↦ ⟨(hleft_step i).1.le, (hleft_step i).2⟩)
  dsimp only at hj
  rw [← dysonRightEntry_eq γ hzcut j] at hj
  exact hj.1

/-- On `ℂ₊`, `0 < Im(dysonRightEntry γ z j)`. -/
theorem im_dysonRightEntry_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : 0 < z.im) (j : Fin p) : 0 < (dysonRightEntry γ z j).im :=
  ((im_dysonRightEntry_pos_and_mul_nonneg γ hz).1 j).1

/-- On `ℂ₊`, `0 ≤ Im(z * dysonRightEntry γ z j)`. -/
theorem im_mul_dysonRightEntry_nonneg {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : 0 < z.im) (j : Fin p) : 0 ≤ (z * dysonRightEntry γ z j).im :=
  ((im_dysonRightEntry_pos_and_mul_nonneg γ hz).1 j).2

/-- On `ℂ₊`, `0 < Im(dysonLeftEntry γ z i)`. -/
theorem im_dysonLeftEntry_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : 0 < z.im) (i : Fin n) : 0 < (dysonLeftEntry γ z i).im :=
  ((im_dysonRightEntry_pos_and_mul_nonneg γ hz).2 i).1

/-- On `ℂ₊`, `0 ≤ Im(z * dysonLeftEntry γ z i)`. -/
theorem im_mul_dysonLeftEntry_nonneg {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : 0 < z.im) (i : Fin n) : 0 ≤ (z * dysonLeftEntry γ z i).im :=
  ((im_dysonRightEntry_pos_and_mul_nonneg γ hz).2 i).2

/-- Cone uniqueness on `ℂ₊`: if `(T, T̃)` solves `IsBipartiteDysonSol γ z` with
`0 < Im(T j)` and `0 ≤ Im(z * T j)` for all `j`, then
`(T, T̃) = (dysonRightEntry γ z, dysonLeftEntry γ z)`. -/
theorem eq_dysonEntry_of_isBipartiteDysonSol_im_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : 0 < z.im) {T : Fin p → ℂ} {Ttilde : Fin n → ℂ}
    (hsol : IsBipartiteDysonSol γ z T Ttilde)
    (hTim : ∀ j : Fin p, 0 < (T j).im) (hzTim : ∀ j : Fin p, 0 ≤ (z * T j).im) :
    T = dysonRightEntry γ z ∧ Ttilde = dysonLeftEntry γ z := by
  have hzcut := TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne'
  refine eq_dysonEntry_of_isBipartiteDysonSol_zeta γ hzcut hsol fun j ↦ ?_
  have hre : 0 < (dysonZeta z).re := dysonZeta_re_pos_of_im_pos hz
  have hbridge := dysonZeta_cone_identity z (T j)
  have hnorm_pos : 0 < ‖dysonZeta z‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (dysonZeta_ne_zero hzcut))
  have hrhs : 0 < ‖dysonZeta z‖ ^ 2 * (T j).im + (z * T j).im := by
    have h1 := mul_pos hnorm_pos (hTim j)
    linarith [hzTim j]
  nlinarith

end UpperHalfPlaneCone

/-! ### Conjugation symmetry and lower-half-plane cone -/

section ConjugationSymmetry

private lemma isBipartiteDysonSol_conj {n p : ℕ} {γ : Matrix (Fin n) (Fin p) ℝ} {z : ℂ}
    {T : Fin p → ℂ} {Ttilde : Fin n → ℂ} (hsol : IsBipartiteDysonSol γ z T Ttilde) :
    IsBipartiteDysonSol γ (conj z) (fun j ↦ conj (T j)) (fun i ↦ conj (Ttilde i)) := by
  rw [isBipartiteDysonSol_iff] at hsol ⊢
  refine ⟨fun k ↦ ?_, fun i ↦ ?_⟩
  · have hk := hsol.1 k
    refine ⟨?_, ?_⟩
    · intro h
      apply hk.1
      have h' := congrArg conj h
      simpa [map_mul, map_add, map_one, map_sum, Complex.conj_ofReal] using h'
    · have heq := congrArg conj hk.2
      simpa [map_neg, map_inv₀, map_mul, map_add, map_one, map_sum, Complex.conj_ofReal] using heq
  · have hi := hsol.2 i
    refine ⟨?_, ?_⟩
    · intro h
      apply hi.1
      have h' := congrArg conj h
      simpa [map_mul, map_add, map_one, map_sum, Complex.conj_ofReal] using h'
    · have heq := congrArg conj hi.2
      simpa [map_neg, map_inv₀, map_mul, map_add, map_one, map_sum, Complex.conj_ofReal] using heq

/-- Global conjugation symmetry `dysonRightEntry γ (conj z) j = conj (dysonRightEntry γ z j)`. -/
@[simp] theorem dysonRightEntry_conj {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (z : ℂ) (j : Fin p) :
    dysonRightEntry γ (conj z) j = conj (dysonRightEntry γ z j) := by
  by_cases hz : z ∈ TauCeti.extNonnegReals
  · have hzc : conj z ∈ TauCeti.extNonnegReals := conj_mem_extNonnegReals_iff.mpr hz
    have hsol_c := isBipartiteDysonSol_conj (isBipartiteDysonSol_dysonEntry γ hz)
    have hzeta_c : ∀ k : Fin p, 0 < (dysonZeta (conj z) * conj (dysonRightEntry γ z k)).im := by
      intro k
      have heq : dysonZeta (conj z) * conj (dysonRightEntry γ z k) =
          -(conj (dysonZeta z * dysonRightEntry γ z k)) := by
        rw [dysonZeta_conj hz, map_mul, neg_mul]
      rw [heq, Complex.neg_im, Complex.conj_im, neg_neg]
      exact im_dysonZeta_mul_dysonRightEntry_pos γ hz k
    exact (congrFun (eq_dysonEntry_of_isBipartiteDysonSol_zeta γ hzc hsol_c hzeta_c).1 j).symm
  · have hzc : conj z ∉ TauCeti.extNonnegReals := fun h ↦
      hz (conj_mem_extNonnegReals_iff.mp h)
    simp [hz, hzc]

/-- Global conjugation symmetry `dysonLeftEntry γ (conj z) i = conj (dysonLeftEntry γ z i)`. -/
@[simp] theorem dysonLeftEntry_conj {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (z : ℂ) (i : Fin n) :
    dysonLeftEntry γ (conj z) i = conj (dysonLeftEntry γ z i) := by
  by_cases hz : z ∈ TauCeti.extNonnegReals
  · have hzc : conj z ∈ TauCeti.extNonnegReals := conj_mem_extNonnegReals_iff.mpr hz
    have hsol_c := isBipartiteDysonSol_conj (isBipartiteDysonSol_dysonEntry γ hz)
    have hzeta_c : ∀ k : Fin p, 0 < (dysonZeta (conj z) * conj (dysonRightEntry γ z k)).im := by
      intro k
      have heq : dysonZeta (conj z) * conj (dysonRightEntry γ z k) =
          -(conj (dysonZeta z * dysonRightEntry γ z k)) := by
        rw [dysonZeta_conj hz, map_mul, neg_mul]
      rw [heq, Complex.neg_im, Complex.conj_im, neg_neg]
      exact im_dysonZeta_mul_dysonRightEntry_pos γ hz k
    exact (congrFun (eq_dysonEntry_of_isBipartiteDysonSol_zeta γ hzc hsol_c hzeta_c).2 i).symm
  · have hzc : conj z ∉ TauCeti.extNonnegReals := fun h ↦
      hz (conj_mem_extNonnegReals_iff.mp h)
    simp [hz, hzc]

/-- Conjugate transpose of `dysonRightSol γ z` is `dysonRightSol γ (conj z)`. -/
@[simp] theorem dysonRightSol_conjTranspose {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (z : ℂ) :
    (dysonRightSol γ z)ᴴ = dysonRightSol γ (conj z) := by
  ext j k
  by_cases hjk : j = k
  · subst hjk; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, Ne.symm hjk, hjk]

/-- Conjugate transpose of `dysonLeftSol γ z` is `dysonLeftSol γ (conj z)`. -/
@[simp] theorem dysonLeftSol_conjTranspose {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (z : ℂ) :
    (dysonLeftSol γ z)ᴴ = dysonLeftSol γ (conj z) := by
  ext i k
  by_cases hik : i = k
  · subst hik; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, Ne.symm hik, hik]

/-- On `ℂ₋`, `Im(dysonRightEntry γ z j) < 0` and `Im(z * dysonRightEntry γ z j) ≤ 0`. -/
theorem im_dysonRightEntry_neg_of_im_neg {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z.im < 0) (j : Fin p) :
    (dysonRightEntry γ z j).im < 0 ∧ (z * dysonRightEntry γ z j).im ≤ 0 := by
  have hzc : 0 < (conj z).im := by simpa using neg_pos.mpr hz
  have h := (im_dysonRightEntry_pos_and_mul_nonneg γ hzc).1 j
  rw [← Complex.conj_conj z, dysonRightEntry_conj]
  refine ⟨by simpa using h.1, ?_⟩
  rw [← map_mul, Complex.conj_im]
  exact neg_nonpos.mpr h.2

/-- On `ℂ₋`, `Im(dysonLeftEntry γ z i) < 0` and `Im(z * dysonLeftEntry γ z i) ≤ 0`. -/
theorem im_dysonLeftEntry_neg_of_im_neg {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) {z : ℂ}
    (hz : z.im < 0) (i : Fin n) :
    (dysonLeftEntry γ z i).im < 0 ∧ (z * dysonLeftEntry γ z i).im ≤ 0 := by
  have hzc : 0 < (conj z).im := by simpa using neg_pos.mpr hz
  have h := (im_dysonRightEntry_pos_and_mul_nonneg γ hzc).2 i
  rw [← Complex.conj_conj z, dysonLeftEntry_conj]
  refine ⟨by simpa using h.1, ?_⟩
  rw [← map_mul, Complex.conj_im]
  exact neg_nonpos.mpr h.2

/-- Conjugate-cone uniqueness on `ℂ₋`. -/
theorem eq_dysonEntry_of_isBipartiteDysonSol_im_neg {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {z : ℂ} (hz : z.im < 0) {T : Fin p → ℂ} {Ttilde : Fin n → ℂ}
    (hsol : IsBipartiteDysonSol γ z T Ttilde)
    (hTim : ∀ j : Fin p, (T j).im < 0) (hzTim : ∀ j : Fin p, (z * T j).im ≤ 0) :
    T = dysonRightEntry γ z ∧ Ttilde = dysonLeftEntry γ z := by
  have hzc : 0 < (conj z).im := by simpa using neg_pos.mpr hz
  have hsolc := isBipartiteDysonSol_conj hsol
  have hTc : ∀ j : Fin p, 0 < (conj (T j)).im := fun j ↦ by simpa using neg_pos.mpr (hTim j)
  have hzTc : ∀ j : Fin p, 0 ≤ (conj z * conj (T j)).im := fun j ↦ by
    rw [← map_mul, Complex.conj_im]; exact neg_nonneg.mpr (hzTim j)
  obtain ⟨h1, h2⟩ := eq_dysonEntry_of_isBipartiteDysonSol_im_pos γ hzc hsolc hTc hzTc
  refine ⟨funext fun j ↦ ?_, funext fun i ↦ ?_⟩
  · have hj := congrArg conj (congrFun h1 j)
    simpa using hj
  · have hi := congrArg conj (congrFun h2 i)
    simpa using hi

end ConjugationSymmetry

/-! ### Negative real axis positivity and `λ → +∞` asymptotics -/

section NegativeRealAxis

private lemma ray_step_re_zero_im_pos {m : ℕ} (n : ℕ) (w : Fin m → ℝ) {r : ℝ} (hr : 0 < r)
    (u : Fin m → ℂ) (hu : ∀ k, (u k).re = 0 ∧ 0 ≤ (u k).im) :
    let val : ℂ := -(I * (r : ℂ) + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * u k)⁻¹
    val.re = 0 ∧ 0 < val.im := by
  intro val
  set den : ℂ := I * (r : ℂ) + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * u k
  have hden_re : den.re = 0 := by
    have hsum0 : ∑ k : Fin m, (((w k ^ 2 : ℝ) : ℂ) * u k).re = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [Complex.re_ofReal_mul, (hu k).1, mul_zero]
    have hIr : (I * (r : ℂ)).re = 0 := by simp
    have hsum_re : ((((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * u k).re = 0 := by
      rw [Complex.re_ofReal_mul, Complex.re_sum, hsum0, mul_zero]
    change (I * (r : ℂ) + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * u k).re = 0
    rw [Complex.add_re, hIr, hsum_re, zero_add]
  have hden_im : 0 < den.im := by
    have hsum_nn :
        0 ≤ ((((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * u k).im := by
      rw [Complex.im_ofReal_mul, Complex.im_sum]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by
        rw [Complex.im_ofReal_mul]; exact mul_nonneg (sq_nonneg _) (hu k).2)
    have hIr : (I * (r : ℂ)).im = r := by simp
    change 0 < (I * (r : ℂ) +
      (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * u k).im
    rw [Complex.add_im, hIr]
    linarith
  refine ⟨?_, neg_inv_im_pos hden_im⟩
  change (-(den⁻¹)).re = 0
  rw [Complex.neg_re, Complex.inv_re, hden_re, zero_div, neg_zero]

/-- Negative-axis reality and strict positivity: for `lam > 0`, `dysonRightEntry γ (-lam) j` and
`dysonLeftEntry γ (-lam) i` are real and satisfy `0 < Re ≤ lam⁻¹`. -/
theorem dysonRightEntry_neg_ofReal_props {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (∀ j : Fin p, (dysonRightEntry γ (-(lam : ℂ)) j).im = 0 ∧
      0 < (dysonRightEntry γ (-(lam : ℂ)) j).re ∧
      (dysonRightEntry γ (-(lam : ℂ)) j).re ≤ lam⁻¹) ∧
    (∀ i : Fin n, (dysonLeftEntry γ (-(lam : ℂ)) i).im = 0 ∧
      0 < (dysonLeftEntry γ (-(lam : ℂ)) i).re ∧
      (dysonLeftEntry γ (-(lam : ℂ)) i).re ≤ lam⁻¹) := by
  have hzcut : (-(lam : ℂ)) ∈ TauCeti.extNonnegReals := by
    simpa only [Complex.ofReal_neg] using
      TauCeti.ofReal_mem_extNonnegReals_of_neg (neg_lt_zero.mpr hlam)
  have hζ_val : dysonZeta (-(lam : ℂ)) = I * (Real.sqrt lam : ℂ) := dysonZeta_neg_ofReal hlam.le
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hpic_ray : ∀ m : ℕ, ∀ j : Fin p,
      (dysonPicard γ m (-(lam : ℂ)) j).re = 0 ∧ 0 ≤ (dysonPicard γ m (-(lam : ℂ)) j).im := by
    intro m; induction m with
    | zero =>
      intro j; rw [dysonPicard_zero, hζ_val]
      have hval : -(I * (Real.sqrt lam : ℂ))⁻¹ = I * ((Real.sqrt lam)⁻¹ : ℂ) := by
        rw [mul_inv, Complex.inv_I]; ring
      rw [hval]; simp [hsqrt_pos.le]
    | succ m ih =>
      intro j; rw [dysonPicard_succ, hζ_val]
      have h1 : ∀ i : Fin n, (-(I * (Real.sqrt lam : ℂ) + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) * dysonPicard γ m (-(lam : ℂ)) k)⁻¹).re = 0 ∧
          0 < (-(I * (Real.sqrt lam : ℂ) + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) * dysonPicard γ m (-(lam : ℂ)) k)⁻¹).im :=
        fun i ↦ ray_step_re_zero_im_pos n (γ i) hsqrt_pos _ ih
      have h2 := ray_step_re_zero_im_pos n (fun i ↦ γ i j) hsqrt_pos _
        (fun i ↦ ⟨(h1 i).1, (h1 i).2.le⟩)
      exact ⟨h2.1, h2.2.le⟩
  let RayC : Set ℂ := {w | w.re = 0}
  have hRayC_closed : IsClosed RayC := isClosed_eq Complex.continuous_re continuous_const
  have hright_props : ∀ j : Fin p,
      (dysonRightEntry γ (-(lam : ℂ)) j).im = 0 ∧ 0 < (dysonRightEntry γ (-(lam : ℂ)) j).re := by
    intro j
    have hre0 : (dysonZeta (-(lam : ℂ)) * dysonRightEntry γ (-(lam : ℂ)) j).re = 0 :=
      hRayC_closed.mem_of_tendsto (tendsto_dysonPicard γ hzcut j)
        (Eventually.of_forall fun m ↦ (hpic_ray m j).1)
    have him0 : (dysonRightEntry γ (-(lam : ℂ)) j).im = 0 := by
      simp only [hζ_val, mul_assoc, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im] at hre0
      nlinarith [hsqrt_pos]
    have hpos_im := im_dysonZeta_mul_dysonRightEntry_pos γ hzcut j
    simp only [hζ_val, mul_assoc, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, him0] at hpos_im
    refine ⟨him0, ?_⟩; nlinarith [hsqrt_pos]
  have hleft_props : ∀ i : Fin n,
      (dysonLeftEntry γ (-(lam : ℂ)) i).im = 0 ∧
        0 < (dysonLeftEntry γ (-(lam : ℂ)) i).re ∧
        (dysonLeftEntry γ (-(lam : ℂ)) i).re ≤ lam⁻¹ := by
    intro i
    have heq := dysonLeftEntry_eq γ hzcut i
    set t : Fin p → ℝ := fun j ↦ (dysonRightEntry γ (-(lam : ℂ)) j).re
    have hsub : ∀ j : Fin p, dysonRightEntry γ (-(lam : ℂ)) j = ((t j : ℝ) : ℂ) :=
      fun j ↦ Complex.ext rfl (hright_props j).1
    have hsum_eq : ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * dysonRightEntry γ (-(lam : ℂ)) j =
        ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * ((t j : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hsub j]
    rw [hsum_eq] at heq
    have hcast : -((-(lam : ℂ)) * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * ((t j : ℝ) : ℂ)))⁻¹ =
        (((lam * (1 + (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 * t j))⁻¹ : ℝ) : ℂ) := by
      rw [neg_mul, inv_neg, neg_neg]
      push_cast; rfl
    rw [hcast] at heq
    have hsum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 * t j :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (sq_nonneg _) (hright_props j).2.le)
    refine ⟨by rw [heq, Complex.ofReal_im], ?_, ?_⟩
    · rw [heq, Complex.ofReal_re]; positivity
    · rw [heq, Complex.ofReal_re]
      exact (inv_le_inv₀ (by nlinarith) hlam).mpr (by nlinarith)
  refine ⟨fun j ↦ ?_, hleft_props⟩
  have heq := dysonRightEntry_eq γ hzcut j
  set ttilde : Fin n → ℝ := fun i ↦ (dysonLeftEntry γ (-(lam : ℂ)) i).re
  have hsub : ∀ i : Fin n, dysonLeftEntry γ (-(lam : ℂ)) i = ((ttilde i : ℝ) : ℂ) :=
    fun i ↦ Complex.ext rfl (hleft_props i).1
  have hsum_eq : ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * dysonLeftEntry γ (-(lam : ℂ)) i =
      ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * ((ttilde i : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hsub i]
  rw [hsum_eq] at heq
  have hcast : -((-(lam : ℂ)) * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * ((ttilde i : ℝ) : ℂ)))⁻¹ =
      (((lam * (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 * ttilde i))⁻¹ : ℝ) : ℂ) := by
    rw [neg_mul, inv_neg, neg_neg]
    push_cast; rfl
  rw [hcast] at heq
  have hsum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 * ttilde i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sq_nonneg _) (hleft_props i).2.1.le)
  refine ⟨(hright_props j).1, (hright_props j).2, ?_⟩
  rw [heq, Complex.ofReal_re]
  exact (inv_le_inv₀ (by nlinarith) hlam).mpr (by nlinarith)

/-- On `(-∞, 0)`, `dysonRightEntry γ (-lam) j` is purely real: `Im = 0`. -/
@[simp] theorem dysonRightEntry_neg_ofReal_im {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (j : Fin p) :
    (dysonRightEntry γ (-(lam : ℂ)) j).im = 0 :=
  ((dysonRightEntry_neg_ofReal_props γ hlam).1 j).1

/-- On `(-∞, 0)`, `dysonLeftEntry γ (-lam) i` is purely real: `Im = 0`. -/
@[simp] theorem dysonLeftEntry_neg_ofReal_im {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (i : Fin n) :
    (dysonLeftEntry γ (-(lam : ℂ)) i).im = 0 :=
  ((dysonRightEntry_neg_ofReal_props γ hlam).2 i).1

/-- On `(-∞, 0)`, `dysonRightEntry γ (-lam) j` equals the coercion of its real part. -/
theorem dysonRightEntry_neg_ofReal_eq_ofReal_re {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (j : Fin p) :
    dysonRightEntry γ (-(lam : ℂ)) j = (((dysonRightEntry γ (-(lam : ℂ)) j).re : ℝ) : ℂ) :=
  Complex.ext rfl (dysonRightEntry_neg_ofReal_im γ hlam j)

/-- On `(-∞, 0)`, `dysonLeftEntry γ (-lam) i` equals the coercion of its real part. -/
theorem dysonLeftEntry_neg_ofReal_eq_ofReal_re {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (i : Fin n) :
    dysonLeftEntry γ (-(lam : ℂ)) i = (((dysonLeftEntry γ (-(lam : ℂ)) i).re : ℝ) : ℂ) :=
  Complex.ext rfl (dysonLeftEntry_neg_ofReal_im γ hlam i)

/-- On `(-∞, 0)`, `0 < (dysonRightEntry γ (-lam) j).re`. -/
theorem dysonRightEntry_neg_ofReal_re_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (j : Fin p) :
    0 < (dysonRightEntry γ (-(lam : ℂ)) j).re :=
  ((dysonRightEntry_neg_ofReal_props γ hlam).1 j).2.1

/-- On `(-∞, 0)`, `0 < (dysonLeftEntry γ (-lam) i).re`. -/
theorem dysonLeftEntry_neg_ofReal_re_pos {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (i : Fin n) :
    0 < (dysonLeftEntry γ (-(lam : ℂ)) i).re :=
  ((dysonRightEntry_neg_ofReal_props γ hlam).2 i).2.1

/-- On `(-∞, 0)`, `(dysonRightEntry γ (-lam) j).re ≤ lam⁻¹`. -/
theorem dysonRightEntry_neg_ofReal_re_le_inv {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (j : Fin p) :
    (dysonRightEntry γ (-(lam : ℂ)) j).re ≤ lam⁻¹ :=
  ((dysonRightEntry_neg_ofReal_props γ hlam).1 j).2.2

/-- On `(-∞, 0)`, `(dysonLeftEntry γ (-lam) i).re ≤ lam⁻¹`. -/
theorem dysonLeftEntry_neg_ofReal_re_le_inv {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (i : Fin n) :
    (dysonLeftEntry γ (-(lam : ℂ)) i).re ≤ lam⁻¹ :=
  ((dysonRightEntry_neg_ofReal_props γ hlam).2 i).2.2

/-- Uniqueness on the negative real axis `(-∞, 0)` among positive real solutions. -/
theorem eq_dysonEntry_of_isBipartiteDysonSol_neg_ofReal_pos {n p : ℕ}
    (γ : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) {t : Fin p → ℝ}
    {ttilde : Fin n → ℝ} (ht : ∀ j, 0 < t j)
    (hsol : IsBipartiteDysonSol γ (-(lam : ℂ)) (fun j ↦ (t j : ℂ)) (fun i ↦ (ttilde i : ℂ))) :
    (fun j ↦ (t j : ℂ)) = dysonRightEntry γ (-(lam : ℂ)) ∧
      (fun i ↦ (ttilde i : ℂ)) = dysonLeftEntry γ (-(lam : ℂ)) := by
  have hzcut : (-(lam : ℂ)) ∈ TauCeti.extNonnegReals := by
    simpa only [Complex.ofReal_neg] using
      TauCeti.ofReal_mem_extNonnegReals_of_neg (neg_lt_zero.mpr hlam)
  refine eq_dysonEntry_of_isBipartiteDysonSol_zeta γ hzcut hsol fun j ↦ ?_
  rw [dysonZeta_neg_ofReal hlam.le]
  simp only [mul_assoc, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_add, one_mul]
  exact mul_pos (Real.sqrt_pos.mpr hlam) (ht j)

/-- High-regularization asymptotics: `lam * (dysonRightEntry γ (-lam) j).re → 1` as `lam → +∞`. -/
theorem tendsto_mul_dysonRightEntry_neg_atTop {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) :
    Tendsto (fun lam : ℝ ↦ lam * (dysonRightEntry γ (-(lam : ℂ)) j).re) atTop (𝓝 1) := by
  have h1 : ∀ᶠ lam : ℝ in atTop,
      (1 + maxVarSq γ / lam)⁻¹ ≤ lam * (dysonRightEntry γ (-(lam : ℂ)) j).re ∧
      lam * (dysonRightEntry γ (-(lam : ℂ)) j).re ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hzcut : (-(lam : ℂ)) ∈ TauCeti.extNonnegReals := by
      simpa only [Complex.ofReal_neg] using
        TauCeti.ofReal_mem_extNonnegReals_of_neg (neg_lt_zero.mpr hlam)
    have hc := dysonRightEntry_eq γ hzcut j
    set ttilde : Fin n → ℝ := fun i ↦ (dysonLeftEntry γ (-(lam : ℂ)) i).re
    have hsum_eq : ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * dysonLeftEntry γ (-(lam : ℂ)) i =
        ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * ((ttilde i : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [dysonLeftEntry_neg_ofReal_eq_ofReal_re γ hlam i]
    rw [hsum_eq] at hc
    have hcast : -((-(lam : ℂ)) * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * ((ttilde i : ℝ) : ℂ)))⁻¹ =
        (((lam * (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 * ttilde i))⁻¹ : ℝ) : ℂ) := by
      rw [neg_mul, inv_neg, neg_neg]
      push_cast; rfl
    rw [hcast] at hc
    have hinv_eq : (dysonRightEntry γ (-(lam : ℂ)) j).re =
        (lam * (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 * ttilde i))⁻¹ :=
      congrArg Complex.re hc
    have hsum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 * ttilde i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (sq_nonneg _) (dysonLeftEntry_neg_ofReal_re_pos γ hlam i).le)
    have hsum_le : (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 * ttilde i ≤ maxVarSq γ / lam := by
      have hsum : ∑ i : Fin n, (γ i j) ^ 2 * ttilde i ≤ ∑ _i : Fin n, maxVarSq γ * lam⁻¹ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul (sq_le_maxVarSq γ i j)
          (dysonLeftEntry_neg_ofReal_re_le_inv γ hlam i)
          (dysonLeftEntry_neg_ofReal_re_pos γ hlam i).le (maxVarSq_nonneg γ)
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
      by_cases hn : n = 0
      · subst hn; simp [div_nonneg (maxVarSq_nonneg γ) hlam.le]
      · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 * ttilde i
            ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (maxVarSq γ * lam⁻¹)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = maxVarSq γ / lam := by rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul, div_eq_mul_inv]
    have hmul_eq : lam * (dysonRightEntry γ (-(lam : ℂ)) j).re =
        (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 * ttilde i)⁻¹ := by
      rw [hinv_eq, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hlam.ne', mul_one]
    rw [hmul_eq]
    exact ⟨inv_anti₀ (by linarith) (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
    (h1.mono fun _ h ↦ h.1) (h1.mono fun _ h ↦ h.2)
  simpa using ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).inv₀
    (by norm_num : (1 + (0 : ℝ)) ≠ 0))

/-- High-regularization asymptotics for `dysonLeftEntry` as `lam → +∞`. -/
theorem tendsto_mul_dysonLeftEntry_neg_atTop {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) :
    Tendsto (fun lam : ℝ ↦ lam * (dysonLeftEntry γ (-(lam : ℂ)) i).re) atTop (𝓝 1) := by
  have h1 : ∀ᶠ lam : ℝ in atTop,
      (1 + (p : ℝ) / (n : ℝ) * maxVarSq γ / lam)⁻¹ ≤
        lam * (dysonLeftEntry γ (-(lam : ℂ)) i).re ∧
      lam * (dysonLeftEntry γ (-(lam : ℂ)) i).re ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hzcut : (-(lam : ℂ)) ∈ TauCeti.extNonnegReals := by
      simpa only [Complex.ofReal_neg] using
        TauCeti.ofReal_mem_extNonnegReals_of_neg (neg_lt_zero.mpr hlam)
    have hc := dysonLeftEntry_eq γ hzcut i
    set t : Fin p → ℝ := fun j ↦ (dysonRightEntry γ (-(lam : ℂ)) j).re
    have hsum_eq : ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * dysonRightEntry γ (-(lam : ℂ)) j =
        ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * ((t j : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [dysonRightEntry_neg_ofReal_eq_ofReal_re γ hlam j]
    rw [hsum_eq] at hc
    have hcast : -((-(lam : ℂ)) * (1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * ((t j : ℝ) : ℂ)))⁻¹ =
        (((lam * (1 + (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 * t j))⁻¹ : ℝ) : ℂ) := by
      rw [neg_mul, inv_neg, neg_neg]
      push_cast; rfl
    rw [hcast] at hc
    have hinv_eq : (dysonLeftEntry γ (-(lam : ℂ)) i).re =
        (lam * (1 + (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 * t j))⁻¹ :=
      congrArg Complex.re hc
    have hsum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 * t j :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (sq_nonneg _) (dysonRightEntry_neg_ofReal_re_pos γ hlam j).le)
    have hsum_le : (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 * t j ≤
        (p : ℝ) / (n : ℝ) * maxVarSq γ / lam := by
      have hsum : ∑ j : Fin p, (γ i j) ^ 2 * t j ≤ ∑ _j : Fin p, maxVarSq γ * lam⁻¹ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul (sq_le_maxVarSq γ i j)
          (dysonRightEntry_neg_ofReal_re_le_inv γ hlam j)
          (dysonRightEntry_neg_ofReal_re_pos γ hlam j).le (maxVarSq_nonneg γ)
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
      calc (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 * t j
          ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (maxVarSq γ * lam⁻¹)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (p : ℝ) / (n : ℝ) * maxVarSq γ / lam := by ring
    have hmul_eq : lam * (dysonLeftEntry γ (-(lam : ℂ)) i).re =
        (1 + (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 * t j)⁻¹ := by
      rw [hinv_eq, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hlam.ne', mul_one]
    rw [hmul_eq]
    exact ⟨inv_anti₀ (by linarith) (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
    (h1.mono fun _ h ↦ h.1) (h1.mono fun _ h ↦ h.2)
  simpa using ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).inv₀
    (by norm_num : (1 + (0 : ℝ)) ≠ 0))

end NegativeRealAxis

end ProbabilityTheory
