module

public import PaperLib.Probability.ParabolicSPDE.GramSchmidtL2
import Mathlib.Logic.Equiv.Nat
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Cylindrical Martingale Representation via Stochastic Gram–Schmidt

This module proves the general cylindrical martingale representation theorem
`ProbabilityTheory.exists_cylindricalMartingaleRepresentation` (Da Prato–Zabczyk Theorem 8.2 /
Konno–Shiga representation) on an enlarged null-augmented product filtered probability space:

1. **Two-channel `ℓ²(ℕ)` packing (`packTwo`)** and predictable `ℓ²` clipping
   (`exists_clipped_predictable_l2`).
2. **Inductive stochastic Gram–Schmidt orthogonalization** (`exists_gramSchmidtMartingales`)
   producing pairwise orthogonal continuous $L^2$ martingales `N n` with bracket density
   `1_{gsNormSq n > 0}` and universal covariation density `⟨u_n, y⟩`.
3. **Horizon Brownian synthesis** (`exists_orthonormalBrownianOnHorizon`) combining
   `∑' n, ∫ u_n(j) dN_n` with the orthogonal complement integral `∑' l, ∫ Q_{j, l} dWf_l`,
   yielding orthogonal bracket-density-`1` martingales `B₀ j` extended past `T` via
   `exists_cylindricalBrownian_extend_past_horizon`.
4. **Representation of closure martingales** (`exists_cylindricalMartingaleRepresentation`):
   splitting `B` into independent cylindrical Brownian motions `(β, w)` represents every test
   martingale `X` whose density `(Ψ₁, Ψ₂)` lies in the pointwise `ℓ²`-closure of the countable
   basis `{Φ n}` as `X_t ∘ π = I₁_t + I₂_t`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

private lemma martingale_frozen {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P) (T : ℝ≥0) :
    Martingale (fun t ω ↦ X (min t T) ω) ℱ P := by
  refine ⟨fun t ↦ (hX.stronglyAdapted (min t T)).mono (ℱ.mono (min_le_left t T)),
    fun s t hst ↦ ?_⟩
  dsimp only
  by_cases hsT : s ≤ T
  · rw [min_eq_left hsT]
    exact hX.condExp_ae_eq (le_min hst hsT)
  · have hTs : T ≤ s := le_of_not_ge hsT
    rw [min_eq_right hTs, min_eq_right (hTs.trans hst)]
    exact (condExp_of_stronglyMeasurable (ℱ.le s)
      ((hX.stronglyAdapted T).mono (ℱ.mono hTs)) (hX.integrable T)).eventuallyEq

/-! ### 1. Two-channel `ℓ²` packing and predictable clipping -/

section PackAndClip

/-- Packs two `ℕ`-indexed real sequences `(a, b)` into a single `ℕ`-indexed sequence using the
canonical bijection `Equiv.natSumNatEquivNat : ℕ ⊕ ℕ ≃ ℕ`. -/
def packTwo (a b : ℕ → ℝ) (j : ℕ) : ℝ :=
  Sum.elim a b (Equiv.natSumNatEquivNat.symm j)

/-- Even-index coordinate extraction from `packTwo`. -/
@[simp] theorem packTwo_two_mul (a b : ℕ → ℝ) (k : ℕ) :
    packTwo a b (2 * k) = a k := by
  rw [show 2 * k = Equiv.natSumNatEquivNat (Sum.inl k) by simp]; simp [packTwo]

/-- Odd-index coordinate extraction from `packTwo`. -/
@[simp] theorem packTwo_two_mul_add_one (a b : ℕ → ℝ) (k : ℕ) :
    packTwo a b (2 * k + 1) = b k := by
  rw [show 2 * k + 1 = Equiv.natSumNatEquivNat (Sum.inr k) by simp]; simp [packTwo]

/-- Pointwise subtraction commutes with `packTwo`. -/
theorem packTwo_sub (a b c d : ℕ → ℝ) (j : ℕ) :
    packTwo a b j - packTwo c d j =
      packTwo (fun k ↦ a k - c k) (fun k ↦ b k - d k) j := by
  dsimp only [packTwo]
  cases Equiv.natSumNatEquivNat.symm j <;> rfl

/-- Summability and value of `∑' j, packTwo a b j ^ 2`. -/
theorem packTwo_summable_sq {a b : ℕ → ℝ} (ha : Summable fun k ↦ a k ^ 2)
    (hb : Summable fun k ↦ b k ^ 2) :
    (Summable fun j ↦ packTwo a b j ^ 2) ∧
      ∑' j, packTwo a b j ^ 2 = (∑' k, a k ^ 2) + (∑' k, b k ^ 2) := by
  let e := Equiv.natSumNatEquivNat
  have heq : (fun x : ℕ ⊕ ℕ ↦ packTwo a b (e x) ^ 2) = fun x ↦ (Sum.elim a b x) ^ 2 := by
    ext x; dsimp only [packTwo]; rw [e.symm_apply_apply x]
  have hsum_sum : Summable fun x : ℕ ⊕ ℕ ↦ (Sum.elim a b x) ^ 2 :=
    Summable.sum _ ha hb
  have hsum : Summable fun j : ℕ ↦ packTwo a b j ^ 2 :=
    (Equiv.summable_iff e).mp (by rw [show (fun j ↦ packTwo a b j ^ 2) ∘ e =
      fun x ↦ Sum.elim a b x ^ 2 from heq]; exact hsum_sum)
  have hval : ∑' j, packTwo a b j ^ 2 = (∑' k, a k ^ 2) + (∑' k, b k ^ 2) := by
    rw [← Equiv.tsum_eq e, heq, Summable.tsum_sum ha hb]
    simp only [Sum.elim_inl, Sum.elim_inr]
  exact ⟨hsum, hval⟩

/-- Inner product identity for `packTwo`. -/
theorem packTwo_tsum_mul {a b c d : ℕ → ℝ} (ha : Summable fun k ↦ a k ^ 2)
    (hb : Summable fun k ↦ b k ^ 2) (hc : Summable fun k ↦ c k ^ 2)
    (hd : Summable fun k ↦ d k ^ 2) :
    ∑' j, packTwo a b j * packTwo c d j =
      (∑' k, a k * c k) + (∑' k, b k * d k) := by
  let e := Equiv.natSumNatEquivNat
  rw [← Equiv.tsum_eq e]
  have heq : (fun x : ℕ ⊕ ℕ ↦ packTwo a b (e x) * packTwo c d (e x)) =
      fun x ↦ Sum.elim a b x * Sum.elim c d x := by
    ext x; dsimp only [packTwo]; rw [e.symm_apply_apply x]
  rw [heq, Summable.tsum_sum (summable_mul_of_sq ha hc) (summable_mul_of_sq hb hd)]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- Strong predictability of every coordinate of `packTwo`. -/
theorem packTwo_isStronglyPredictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {a b : ℝ≥0 → Ω → ℕ → ℝ}
    (ha : ∀ k, IsStronglyPredictable ℱ (fun s ω ↦ a s ω k))
    (hb : ∀ k, IsStronglyPredictable ℱ (fun s ω ↦ b s ω k)) (j : ℕ) :
    IsStronglyPredictable ℱ (fun s ω ↦ packTwo (a s ω) (b s ω) j) := by
  dsimp only [packTwo]
  cases Equiv.natSumNatEquivNat.symm j with
  | inl k => exact ha k
  | inr k => exact hb k

/-- Clips a strongly predictable `ℓ²`-integrable coefficient sequence `f` off its predictable
non-square-summable null set to produce an everywhere square-summable strongly predictable
modification agreeing `(timeMeasure T × P)`-a.e. with `f`. -/
theorem exists_clipped_predictable_l2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {f : ℝ≥0 → Ω → ℕ → ℝ}
    (hf_sp : ∀ k, IsStronglyPredictable ℱ (fun s ω ↦ f s ω k))
    (hf_0 : ∀ s ω k, T < s → f s ω k = 0)
    (hf_int : ∀ k, Integrable (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 k ^ 2) ((timeMeasure T).prod P))
    (hf_sum : Summable fun k ↦ ∫ p : ℝ≥0 × Ω, f p.1 p.2 k ^ 2 ∂((timeMeasure T).prod P)) :
    ∃ g : ℝ≥0 → Ω → ℕ → ℝ,
      (∀ k, IsStronglyPredictable ℱ (fun s ω ↦ g s ω k)) ∧
      (∀ s ω k, T < s → g s ω k = 0) ∧
      (∀ s ω, Summable fun k ↦ g s ω k ^ 2) ∧
      (∀ k, Integrable (fun p : ℝ≥0 × Ω ↦ g p.1 p.2 k ^ 2) ((timeMeasure T).prod P)) ∧
      (Summable fun k ↦ ∫ p : ℝ≥0 × Ω, g p.1 p.2 k ^ 2 ∂((timeMeasure T).prod P)) ∧
      Integrable (fun p : ℝ≥0 × Ω ↦ ∑' k, g p.1 p.2 k ^ 2) ((timeMeasure T).prod P) ∧
      (∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), ∀ k, g p.1 p.2 k = f p.1 p.2 k) := by
  let S : Set (ℝ≥0 × Ω) := {p | ∑' k : ℕ, ENNReal.ofReal (f p.1 p.2 k ^ 2) < ⊤}
  have hS_meas : MeasurableSet[ℱ.predictable] S := by
    have hterm (k : ℕ) :
        Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (f p.1 p.2 k ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp ((hf_sp k).measurable.pow_const 2)
    have htsum : Measurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ ∑' k : ℕ, ENNReal.ofReal (f p.1 p.2 k ^ 2)) := by
      simp_rw [ENNReal.tsum_eq_iSup_nat]
      exact Measurable.iSup fun N ↦ Finset.measurable_sum (range N) fun k _ ↦ hterm k
    exact measurableSet_lt htsum measurable_const
  obtain ⟨htsum_int, hsum_ae, _⟩ :=
    integrable_tsum_nonneg_of_summable_integral hf_int (fun _ _ ↦ sq_nonneg _) hf_sum
  have hS_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p ∈ S := by
    filter_upwards [hsum_ae] with p hp
    change ∑' k : ℕ, ENNReal.ofReal (f p.1 p.2 k ^ 2) < ⊤
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hp]
    exact ENNReal.ofReal_lt_top
  let g : ℝ≥0 → Ω → ℕ → ℝ := fun s ω k ↦ if (s, ω) ∈ S then f s ω k else 0
  have hg_sp (k : ℕ) : IsStronglyPredictable ℱ (fun s ω ↦ g s ω k) :=
    StronglyMeasurable.ite hS_meas (hf_sp k) stronglyMeasurable_const
  have hg_0 (s : ℝ≥0) (ω : Ω) (k : ℕ) (hs : T < s) : g s ω k = 0 := by
    dsimp only [g]; split_ifs <;> simp [hf_0 s ω k hs]
  have hg_sq (s : ℝ≥0) (ω : Ω) : Summable fun k ↦ g s ω k ^ 2 := by
    by_cases hmem : (s, ω) ∈ S
    · have hne : ∑' k : ℕ, ENNReal.ofReal (f s ω k ^ 2) ≠ ⊤ := hmem.ne
      have hbd (N : ℕ) : ∑ k ∈ range N, f s ω k ^ 2 ≤
          (∑' k : ℕ, ENNReal.ofReal (f s ω k ^ 2)).toReal := by
        have hle : ∑ k ∈ range N, ENNReal.ofReal (f s ω k ^ 2) ≤
            ∑' k : ℕ, ENNReal.ofReal (f s ω k ^ 2) :=
          sum_le_tsum (range N)
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hle
        exact (ENNReal.ofReal_le_iff_le_toReal hne).mp hle
      have hf_s := summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hbd
      simpa only [g, hmem, ↓reduceIte] using hf_s
    · simp [g, hmem]
  have hg_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), ∀ k, g p.1 p.2 k = f p.1 p.2 k :=
    hS_ae.mono fun p hp k ↦ by simp [g, hp]
  have hg_int (k : ℕ) : Integrable (fun p : ℝ≥0 × Ω ↦ g p.1 p.2 k ^ 2) ((timeMeasure T).prod P) :=
    (hf_int k).congr (hg_ae.mono fun p hp ↦ by dsimp only; rw [hp k])
  have hg_sum : Summable fun k ↦ ∫ p : ℝ≥0 × Ω, g p.1 p.2 k ^ 2 ∂((timeMeasure T).prod P) := by
    refine hf_sum.congr fun k ↦ ?_
    exact integral_congr_ae (hg_ae.mono fun p hp ↦ by dsimp only; rw [hp k])
  have hg_tot_int :
      Integrable (fun p : ℝ≥0 × Ω ↦ ∑' k, g p.1 p.2 k ^ 2) ((timeMeasure T).prod P) :=
    htsum_int.congr (hg_ae.mono fun p hp ↦ tsum_congr fun k ↦ by rw [hp k])
  exact ⟨g, hg_sp, hg_0, hg_sq, hg_int, hg_sum, hg_tot_int, hg_ae⟩

end PackAndClip

/-! ### 2. Inductive stochastic Gram–Schmidt orthogonalization -/

section StochasticGramSchmidt

private lemma hasCovariationDensity_finset_sum {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    (s : Finset ι) {M : ι → ℝ≥0 → Ω → ℝ} {K : ℝ≥0 → Ω → ℝ} {c : ι → ℝ≥0 → Ω → ℝ}
    (hcov : ∀ i ∈ s, HasCovariationDensity ℱ P T (M i) K (c i)) :
    HasCovariationDensity ℱ P T (fun t ω ↦ ∑ i ∈ s, M i t ω) K
      (fun r ω ↦ ∑ i ∈ s, c i r ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨stronglyMeasurable_const, fun _ _ _ ↦ by simp, integrable_zero _ _ _, ?_⟩
    have h0 : (fun t ω ↦ (∑ i ∈ (∅ : Finset ι), M i t ω) * K t ω -
        ∫ r in Set.Ioc 0 t, (∑ i ∈ (∅ : Finset ι), c i r ω) ∂nnvolume) =
        (0 : ℝ≥0 → Ω → ℝ) := by
      ext t ω; simp
    rw [h0]
    exact martingale_zero ℝ ℱ P
  | insert a s ha ih =>
    have h1 := hcov a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hcov i (Finset.mem_insert_of_mem hi)
    have hadd := h1.add_left h2
    have hM_eq : (fun t ω ↦ ∑ i ∈ insert a s, M i t ω) =
        fun t ω ↦ M a t ω + ∑ i ∈ s, M i t ω := by
      ext t ω; exact Finset.sum_insert ha
    have hc_eq : (fun r ω ↦ ∑ i ∈ insert a s, c i r ω) =
        fun r ω ↦ c a r ω + ∑ i ∈ s, c i r ω := by
      ext r ω; exact Finset.sum_insert ha
    rw [hM_eq, hc_eq]
    exact hadd

private lemma exists_gramSchmidtMartingales {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ₀ : Filtration ℝ≥0 mΩ₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {T : ℝ≥0}
    {Φ' : ℕ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℕ → ℝ}
    {M' : ℕ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ}
    (hΦ'_sp : ∀ n k, IsStronglyPredictable (nullFiltration ℱ₀ P₀) (fun s ω ↦ Φ' n s ω k))
    (hΦ'_0 : ∀ n s ω k, T < s → Φ' n s ω k = 0)
    (hΦ'_sq : ∀ n s ω, Summable fun k ↦ Φ' n s ω k ^ 2)
    (hΦ'_int : ∀ n, Integrable (fun p : ℝ≥0 × NullMeasurableSpace Ω₀ P₀ ↦
      ∑' k, Φ' n p.1 p.2 k ^ 2) ((timeMeasure T).prod (nullMeasure P₀)))
    (hM'_bd : ∀ n, HasBracketDensity (nullFiltration ℱ₀ P₀) (nullMeasure P₀) T (M' n)
      (fun s ω ↦ ∑' k, Φ' n s ω k ^ 2))
    (hM'_cov : ∀ m n, HasCovariationDensity (nullFiltration ℱ₀ P₀) (nullMeasure P₀) T
      (M' m) (M' n) (fun s ω ↦ ∑' k, Φ' m s ω k * Φ' n s ω k)) :
    let ℱ := nullFiltration ℱ₀ P₀
    let P := nullMeasure P₀
    ∃ N : ℕ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ,
      (∀ n, HasBracketDensity ℱ P T (N n)
        (fun s ω ↦ if 0 < gsNormSq (fun m ↦ Φ' m s ω) n then 1 else 0)) ∧
      (∀ m n, m ≠ n → Martingale (fun t ω ↦ N m t ω * N n t ω) ℱ P) ∧
      ∀ (n : ℕ) (K : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ)
        (y : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℕ → ℝ),
        Martingale K ℱ P → (∀ t, MemLp (K t) 2 P) →
        (∀ k, IsStronglyPredictable ℱ (fun s ω ↦ y s ω k)) →
        (∀ s ω k, T < s → y s ω k = 0) →
        (∀ s ω, Summable fun k ↦ y s ω k ^ 2) →
        Integrable (fun p : ℝ≥0 × NullMeasurableSpace Ω₀ P₀ ↦ ∑' k, y p.1 p.2 k ^ 2)
          ((timeMeasure T).prod P) →
        (∀ m, HasCovariationDensity ℱ P T (M' m) K
          (fun s ω ↦ ∑' k, Φ' m s ω k * y s ω k)) →
        HasCovariationDensity ℱ P T (N n) K
          (fun s ω ↦ ∑' k, gsOrtho (fun m ↦ Φ' m s ω) n k * y s ω k) := by
  intro ℱ P
  let Ω' := NullMeasurableSpace Ω₀ P₀
  let u : ℕ → ℝ≥0 → Ω' → ℕ → ℝ := fun n s ω k ↦ gsOrtho (fun m ↦ Φ' m s ω) n k
  let v : ℕ → ℝ≥0 → Ω' → ℕ → ℝ := fun n s ω k ↦ gsVec (fun m ↦ Φ' m s ω) n k
  let d : ℕ → ℝ≥0 → Ω' → ℝ := fun n s ω ↦ gsNormSq (fun m ↦ Φ' m s ω) n
  let sc : ℕ → ℝ≥0 → Ω' → ℝ := fun n s ω ↦ gsScale (fun m ↦ Φ' m s ω) n
  let indPos : ℕ → ℝ≥0 → Ω' → ℝ := fun n s ω ↦ if 0 < d n s ω then 1 else 0
  let UnivCov (n : ℕ) (Y : ℝ≥0 → Ω' → ℝ) : Prop :=
    ∀ (K : ℝ≥0 → Ω' → ℝ) (y : ℝ≥0 → Ω' → ℕ → ℝ),
      Martingale K ℱ P → (∀ t, MemLp (K t) 2 P) →
      (∀ k, IsStronglyPredictable ℱ (fun s ω ↦ y s ω k)) →
      (∀ s ω k, T < s → y s ω k = 0) →
      (∀ s ω, Summable fun k ↦ y s ω k ^ 2) →
      Integrable (fun p : ℝ≥0 × Ω' ↦ ∑' k, y p.1 p.2 k ^ 2) ((timeMeasure T).prod P) →
      (∀ m, HasCovariationDensity ℱ P T (M' m) K
        (fun s ω ↦ ∑' k, Φ' m s ω k * y s ω k)) →
      HasCovariationDensity ℱ P T Y K (fun s ω ↦ ∑' k, u n s ω k * y s ω k)
  have hall_sp := gsOrtho_isStronglyPredictable_all hΦ'_sp hΦ'_sq
  have hu_sq (n : ℕ) (s : ℝ≥0) (ω : Ω') : Summable fun k ↦ u n s ω k ^ 2 :=
    gsOrtho_summable_sq (fun m ↦ hΦ'_sq m s ω) n
  have hv_sq (n : ℕ) (s : ℝ≥0) (ω : Ω') : Summable fun k ↦ v n s ω k ^ 2 :=
    gsVec_summable_sq (fun m ↦ hΦ'_sq m s ω) n
  have hu_norm_sq (n : ℕ) (s : ℝ≥0) (ω : Ω') : ∑' k, u n s ω k ^ 2 = indPos n s ω := by
    have h := gsOrtho_orthonormal (fun m ↦ hΦ'_sq m s ω) n n
    simpa only [sq, true_and] using h
  have hv_0 (n : ℕ) (s : ℝ≥0) (ω : Ω') (k : ℕ) (hs : T < s) : v n s ω k = 0 :=
    (gsOrtho_zero_all (fun m j ↦ hΦ'_0 m s ω j hs) n).1 k
  have hd_0 (n : ℕ) (s : ℝ≥0) (ω : Ω') (hs : T < s) : d n s ω = 0 :=
    (gsOrtho_zero_all (fun m j ↦ hΦ'_0 m s ω j hs) n).2.1
  have hsc_0 (n : ℕ) (s : ℝ≥0) (ω : Ω') (hs : T < s) : sc n s ω = 0 :=
    (gsOrtho_zero_all (fun m j ↦ hΦ'_0 m s ω j hs) n).2.2.1
  have hu_0 (n : ℕ) (s : ℝ≥0) (ω : Ω') (k : ℕ) (hs : T < s) : u n s ω k = 0 :=
    (gsOrtho_zero_all (fun m j ↦ hΦ'_0 m s ω j hs) n).2.2.2 k
  have hindPos_sp (n : ℕ) : IsStronglyPredictable ℱ (indPos n) := by
    have hset : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω' | 0 < d n p.1 p.2} :=
      measurableSet_lt measurable_const (hall_sp n).2.1.measurable
    exact StronglyMeasurable.ite hset stronglyMeasurable_const stronglyMeasurable_const
  have hindPos_0 (n : ℕ) (s : ℝ≥0) (ω : Ω') (hs : T < s) : indPos n s ω = 0 := by
    simp [indPos, hd_0 n s ω hs]
  have hindPos_nn (n : ℕ) (s : ℝ≥0) (ω : Ω') : 0 ≤ indPos n s ω := by
    dsimp only [indPos]; split_ifs <;> norm_num
  have hindPos_int (n : ℕ) :
      Integrable (Function.uncurry (indPos n)) ((timeMeasure T).prod P) := by
    refine Integrable.of_bound ((hindPos_sp n).mono ℱ.predictable_le_prod).aestronglyMeasurable
      1 (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    dsimp only [Function.uncurry_apply_pair, indPos]
    split_ifs <;> norm_num
  have hd_int (n : ℕ) : Integrable (Function.uncurry (d n)) ((timeMeasure T).prod P) := by
    refine (hΦ'_int n).mono' ((hall_sp n).2.1.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    dsimp only [Function.uncurry_apply_pair, d]
    rw [Real.norm_of_nonneg (gsNormSq_nonneg _ _)]
    exact gsNormSq_le (fun m ↦ hΦ'_sq m s ω) n
  have hbuild : ∀ n : ℕ, ∃ prev : Fin n → ℝ≥0 → Ω' → ℝ,
      ∀ m : Fin n, HasBracketDensity ℱ P T (prev m) (indPos m.1) ∧ UnivCov m.1 (prev m) := by
    intro n
    induction n with
    | zero => exact ⟨Fin.elim0, fun m ↦ m.elim0⟩
    | succ n ih =>
      rcases ih with ⟨prev, hprev⟩
      let α : Fin n → ℝ≥0 → Ω' → ℝ := fun m s ω ↦ ∑' k, Φ' n s ω k * u m.1 s ω k
      have hα_sp (m : Fin n) : IsStronglyPredictable ℱ (α m) :=
        isStronglyPredictable_tsum_mul_of_sq (hΦ'_sp n) (hall_sp m.1).2.2.2
          (hΦ'_sq n) (hu_sq m.1)
      have hα_0 (m : Fin n) (s : ℝ≥0) (ω : Ω') (hs : T < s) : α m s ω = 0 := by
        simp [α, hΦ'_0 n s ω _ hs]
      have hα_int (m : Fin n) : Integrable (fun p : ℝ≥0 × Ω' ↦
          α m p.1 p.2 ^ 2 * indPos m.1 p.1 p.2) ((timeMeasure T).prod P) := by
        have hsm : StronglyMeasurable (fun p : ℝ≥0 × Ω' ↦ α m p.1 p.2 ^ 2 * indPos m.1 p.1 p.2) :=
          (((hα_sp m).pow 2).mul (hindPos_sp m.1)).mono ℱ.predictable_le_prod
        refine (hΦ'_int n).mono' hsm.aestronglyMeasurable (.of_forall fun ⟨s, ω⟩ ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hindPos_nn m.1 s ω))]
        have hcs : α m s ω ^ 2 ≤ (∑' k, Φ' n s ω k ^ 2) * (∑' k, u m.1 s ω k ^ 2) :=
          tsum_mul_sq_le (hΦ'_sq n s ω) (hu_sq m.1 s ω)
        rw [hu_norm_sq m.1 s ω] at hcs
        have hi1 : indPos m.1 s ω ≤ 1 := by dsimp only [indPos]; split_ifs <;> norm_num
        calc α m s ω ^ 2 * indPos m.1 s ω
            ≤ α m s ω ^ 2 * 1 := mul_le_mul_of_nonneg_left hi1 (sq_nonneg _)
          _ = α m s ω ^ 2 := mul_one _
          _ ≤ (∑' k, Φ' n s ω k ^ 2) * indPos m.1 s ω := hcs
          _ ≤ (∑' k, Φ' n s ω k ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hi1 (tsum_nonneg fun _ ↦ sq_nonneg _)
          _ = ∑' k, Φ' n s ω k ^ 2 := mul_one _
      have hJ_step (m : Fin n) :=
        exists_martingaleIntegral (hprev m).1 (hα_sp m) (hα_0 m) (hα_int m)
      choose J hJ_mart _ hJ_cont hJ_0 hJ_mem hJ_froz _ hJ_cov using hJ_step
      let W : ℝ≥0 → Ω' → ℝ := fun t ω ↦ M' n t ω - ∑ m : Fin n, J m t ω
      have hW_mart : Martingale W ℱ P :=
        (hM'_bd n).1.sub (martingale_finset_sum Finset.univ fun m _ ↦ hJ_mart m)
      have hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := by
        have hall : ∀ᵐ ω ∂P, ∀ m : Fin n, Continuous (fun t ↦ J m t ω) :=
          ae_all_iff.mpr hJ_cont
        filter_upwards [(hM'_bd n).2.2.1, hall] with ω h1 h2
        exact h1.sub (continuous_finsetSum Finset.univ fun m _ ↦ h2 m)
      have hW_0 : W 0 =ᵐ[P] 0 := by
        have hall : ∀ᵐ ω ∂P, ∀ m : Fin n, J m 0 ω = 0 := ae_all_iff.mpr hJ_0
        filter_upwards [hall] with ω hω
        simp [W, (hM'_bd n).2.1 ω, hω]
      have hW_mem (t : ℝ≥0) : MemLp (W t) 2 P :=
        ((hM'_bd n).2.2.2.1 t).sub (memLp_finsetSum Finset.univ fun m _ ↦ hJ_mem m t)
      have hW_froz (t : ℝ≥0) : W t =ᵐ[P] W (min t T) := by
        have hall : ∀ᵐ ω ∂P, ∀ m : Fin n, J m t ω = J m (min t T) ω :=
          ae_all_iff.mpr fun m ↦ hJ_froz m t
        filter_upwards [hall] with ω hω
        dsimp only [W]
        rw [congrFun ((hM'_bd n).2.2.2.2.1 t) ω]
        congr 1; exact Finset.sum_congr rfl fun m _ ↦ hω m
      have hW_cov : ∀ (K : ℝ≥0 → Ω' → ℝ) (y : ℝ≥0 → Ω' → ℕ → ℝ),
          Martingale K ℱ P → (∀ t, MemLp (K t) 2 P) →
          (∀ k, IsStronglyPredictable ℱ (fun s ω ↦ y s ω k)) →
          (∀ s ω k, T < s → y s ω k = 0) →
          (∀ s ω, Summable fun k ↦ y s ω k ^ 2) →
          Integrable (fun p : ℝ≥0 × Ω' ↦ ∑' k, y p.1 p.2 k ^ 2) ((timeMeasure T).prod P) →
          (∀ m, HasCovariationDensity ℱ P T (M' m) K
            (fun s ω ↦ ∑' k, Φ' m s ω k * y s ω k)) →
          HasCovariationDensity ℱ P T W K (fun s ω ↦ ∑' k, v n s ω k * y s ω k) := by
        intro K y hK hK₂ hy_sp hy_0 hy_sq hy_int hMK
        have hJK (m : Fin n) : HasCovariationDensity ℱ P T (J m) K
            (fun s ω ↦ α m s ω * ∑' k, u m.1 s ω k * y s ω k) := by
          refine hJ_cov m K _ (fun s ω ↦ ∑' k, y s ω k ^ 2) hK hK₂
            ((hprev m).2 K y hK hK₂ hy_sp hy_0 hy_sq hy_int hMK)
            (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) hy_int fun s ω ↦ ?_
          rw [← hu_norm_sq m.1 s ω]
          exact tsum_mul_sq_le (hu_sq m.1 s ω) (hy_sq s ω)
        have hsum_cov := hasCovariationDensity_finset_sum (Finset.univ : Finset (Fin n))
          fun m _ ↦ hJK m
        have hsub := (hMK n).sub_left hsum_cov
        have heq_dens : (fun s ω ↦ (∑' k, Φ' n s ω k * y s ω k) -
              ∑ m : Fin n, α m s ω * ∑' k, u m.1 s ω k * y s ω k) =
            fun s ω ↦ ∑' k, v n s ω k * y s ω k := by
          ext s ω
          have hterm (m : Fin n) : Summable fun k ↦ (α m s ω * u m.1 s ω k) * y s ω k := by
            have h := (summable_mul_of_sq (hu_sq m.1 s ω) (hy_sq s ω)).mul_left (α m s ω)
            refine h.congr fun k ↦ ?_; ring
          have hsum_k : Summable fun k ↦ (∑ m : Fin n, α m s ω * u m.1 s ω k) * y s ω k := by
            have h := summable_sum (s := (Finset.univ : Finset (Fin n))) fun m _ ↦ hterm m
            refine h.congr fun k ↦ ?_; rw [Finset.sum_mul]
          have hv_split : (fun k ↦ v n s ω k * y s ω k) =
              fun k ↦ Φ' n s ω k * y s ω k -
                (∑ m : Fin n, α m s ω * u m.1 s ω k) * y s ω k := by
            ext k; dsimp only [v, α]; rw [gsVec_def]; ring
          rw [hv_split, Summable.tsum_sub (summable_mul_of_sq (hΦ'_sq n s ω) (hy_sq s ω)) hsum_k]
          congr 1
          have h1 : (fun k ↦ (∑ m : Fin n, α m s ω * u m.1 s ω k) * y s ω k) =
              fun k ↦ ∑ m : Fin n, (α m s ω * u m.1 s ω k) * y s ω k := by
            ext k; rw [Finset.sum_mul]
          rw [h1, Summable.tsum_finsetSum fun m _ ↦ hterm m]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have h2 : (fun k ↦ (α m s ω * u m.1 s ω k) * y s ω k) =
              fun k ↦ α m s ω * (u m.1 s ω k * y s ω k) := by ext k; ring
          rw [h2, tsum_mul_left]
        rwa [heq_dens] at hsub
      have hM_W (m : ℕ) : HasCovariationDensity ℱ P T (M' m) W
          (fun s ω ↦ ∑' k, Φ' m s ω k * v n s ω k) := by
        have h := (hW_cov (M' m) (Φ' m) (hM'_bd m).1 (hM'_bd m).2.2.2.1 (hΦ'_sp m) (hΦ'_0 m)
          (hΦ'_sq m) (hΦ'_int m) fun k ↦ hM'_cov k m).symm
        have hcomm : (fun s ω ↦ ∑' k, v n s ω k * Φ' m s ω k) =
            fun s ω ↦ ∑' k, Φ' m s ω k * v n s ω k := by
          ext s ω; exact tsum_congr fun k ↦ mul_comm _ _
        rwa [hcomm] at h
      have hW_self : HasCovariationDensity ℱ P T W W (d n) := by
        have h := hW_cov W (v n) hW_mart hW_mem (hall_sp n).1 (hv_0 n) (hv_sq n) (hd_int n) hM_W
        have hsq : (fun s ω ↦ ∑' k, v n s ω k * v n s ω k) = d n := by
          ext s ω; exact tsum_congr fun k ↦ (sq _).symm
        rwa [hsq] at h
      have hW_sq : Martingale
          (fun t ω ↦ W t ω ^ 2 - ∫ r in Set.Ioc 0 t, d n r ω ∂nnvolume) ℱ P := by
        simpa only [sq] using hW_self.2.2.2
      obtain ⟨W', hW'_bd, _, _, hW'_ae⟩ := cleanBracketMartingale hW_mart hW_cont hW_0 hW_mem
        hW_froz (hall_sp n).2.1 (fun s ω ↦ gsNormSq_nonneg _ _) (hd_0 n) (hd_int n) hW_sq
      have hW'_bd' : HasBracketDensity ℱ P T W' (d n) := hW'_bd
      have hsc_sq_d (s : ℝ≥0) (ω : Ω') : sc n s ω ^ 2 * d n s ω = indPos n s ω := by
        dsimp only [sc, indPos, d]; rw [gsScale_def]
        split_ifs with hpos
        · rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
        · simp
      have hsc_int : Integrable (fun p : ℝ≥0 × Ω' ↦ sc n p.1 p.2 ^ 2 * d n p.1 p.2)
          ((timeMeasure T).prod P) := by
        have heq : (fun p : ℝ≥0 × Ω' ↦ sc n p.1 p.2 ^ 2 * d n p.1 p.2) =
            Function.uncurry (indPos n) := by ext ⟨s, ω⟩; exact hsc_sq_d s ω
        rw [heq]; exact hindPos_int n
      obtain ⟨N₀, hN₀_mart, _, hN₀_cont, hN₀_0, hN₀_mem, hN₀_froz, hN₀_sq, hN₀_cov⟩ :=
        exists_martingaleIntegral hW'_bd' (hall_sp n).2.2.1 (hsc_0 n) hsc_int
      have hN₀_sq' : Martingale
          (fun t ω ↦ N₀ t ω ^ 2 - ∫ r in Set.Ioc 0 t, indPos n r ω ∂nnvolume) ℱ P := by
        have heq : (fun t ω ↦ N₀ t ω ^ 2 - ∫ r in Set.Ioc 0 t, indPos n r ω ∂nnvolume) =
            fun t ω ↦ N₀ t ω ^ 2 - ∫ r in Set.Ioc 0 t, sc n r ω ^ 2 * d n r ω ∂nnvolume := by
          ext t ω; congr 1
          exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ (hsc_sq_d r ω).symm
        rwa [heq]
      obtain ⟨Nn, hNn_bd, _, _, hNn_ae⟩ := cleanBracketMartingale hN₀_mart hN₀_cont hN₀_0
        hN₀_mem hN₀_froz (hindPos_sp n) (hindPos_nn n) (hindPos_0 n) (hindPos_int n) hN₀_sq'
      have hNn_univ : UnivCov n Nn := by
        intro K y hK hK₂ hy_sp hy_0 hy_sq hy_int hMK
        have hW'_K : HasCovariationDensity ℱ P T W' K
            (fun s ω ↦ ∑' k, v n s ω k * y s ω k) :=
          (hW_cov K y hK hK₂ hy_sp hy_0 hy_sq hy_int hMK).congr_ae hW'_bd.1.stronglyAdapted
            hK.stronglyAdapted (fun t ↦ (hW'_ae t).symm) (fun _ ↦ EventuallyEq.rfl)
            (isStronglyPredictable_tsum_mul_of_sq (hall_sp n).1 hy_sp (hv_sq n) hy_sq)
            (fun s ω hs ↦ by simp [hv_0 n s ω _ hs]) EventuallyEq.rfl
        have hN₀_K := hN₀_cov K _ (fun s ω ↦ ∑' k, y s ω k ^ 2) hK hK₂ hW'_K
          (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) hy_int
          (fun s ω ↦ tsum_mul_sq_le (hv_sq n s ω) (hy_sq s ω))
        have hsc_eq : (fun s ω ↦ sc n s ω * ∑' k, v n s ω k * y s ω k) =
            fun s ω ↦ ∑' k, u n s ω k * y s ω k := by
          ext s ω
          rw [← tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          dsimp only [u, sc, v]; rw [gsOrtho_eq]; ring
        rw [hsc_eq] at hN₀_K
        exact hN₀_K.congr_ae hNn_bd.1.stronglyAdapted hK.stronglyAdapted
          (fun t ↦ (hNn_ae t).symm) (fun _ ↦ EventuallyEq.rfl)
          (isStronglyPredictable_tsum_mul_of_sq (hall_sp n).2.2.2 hy_sp (hu_sq n) hy_sq)
          (fun s ω hs ↦ by simp [hu_0 n s ω _ hs]) EventuallyEq.rfl
      refine ⟨Fin.snoc prev Nn, fun m ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) m
      · simpa only [Fin.snoc_last, Fin.val_last] using ⟨hNn_bd, hNn_univ⟩
      · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hprev j
  choose prev hprev using hbuild
  let N : ℕ → ℝ≥0 → Ω' → ℝ := fun n ↦ prev (n + 1) ⟨n, Nat.lt_succ_self n⟩
  have hN_bd (n : ℕ) : HasBracketDensity ℱ P T (N n) (indPos n) :=
    (hprev (n + 1) ⟨n, Nat.lt_succ_self n⟩).1
  have hN_univ (n : ℕ) : UnivCov n (N n) :=
    (hprev (n + 1) ⟨n, Nat.lt_succ_self n⟩).2
  have hN_orth (m n : ℕ) (hmn : m ≠ n) : Martingale (fun t ω ↦ N m t ω * N n t ω) ℱ P := by
    have hM_Nm (k : ℕ) : HasCovariationDensity ℱ P T (M' k) (N m)
        (fun s ω ↦ ∑' j, Φ' k s ω j * u m s ω j) := by
      have h := (hN_univ m (M' k) (Φ' k) (hM'_bd k).1 (hM'_bd k).2.2.2.1 (hΦ'_sp k) (hΦ'_0 k)
        (hΦ'_sq k) (hΦ'_int k) fun l ↦ hM'_cov l k).symm
      have hcomm : (fun s ω ↦ ∑' j, u m s ω j * Φ' k s ω j) =
          fun s ω ↦ ∑' j, Φ' k s ω j * u m s ω j := by
        ext s ω; exact tsum_congr fun j ↦ mul_comm _ _
      rwa [hcomm] at h
    have hu_eq : (fun p : ℝ≥0 × Ω' ↦ ∑' k, u m p.1 p.2 k ^ 2) = Function.uncurry (indPos m) := by
      ext ⟨s, ω⟩; exact hu_norm_sq m s ω
    have hu_int : Integrable (fun p : ℝ≥0 × Ω' ↦ ∑' k, u m p.1 p.2 k ^ 2)
        ((timeMeasure T).prod P) := by
      rw [hu_eq]; exact hindPos_int m
    have hcov := hN_univ n (N m) (u m) (hN_bd m).1 (hN_bd m).2.2.2.1 (hall_sp m).2.2.2 (hu_0 m)
      (hu_sq m) hu_int hM_Nm
    have hzero : (fun s ω ↦ ∑' k, u n s ω k * u m s ω k) = fun _ _ ↦ 0 := by
      ext s ω
      rw [gsOrtho_orthonormal (fun l ↦ hΦ'_sq l s ω) n m]
      simp [Ne.symm hmn]
    rw [hzero] at hcov
    have hcomm : (fun t ω ↦ N m t ω * N n t ω) =
        fun t ω ↦ N n t ω * N m t ω - ∫ r in Set.Ioc 0 t, (0 : ℝ) ∂nnvolume := by
      ext t ω; simp [mul_comm]
    rw [hcomm]; exact hcov.2.2.2
  exact ⟨N, hN_bd, hN_orth, hN_univ⟩

end StochasticGramSchmidt

/-! ### 3. Horizon cylindrical Brownian synthesis and single-martingale representation -/

section BrownianSynthesis

private lemma exists_orthonormalBrownianOnHorizon {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ₀ : Filtration ℝ≥0 mΩ₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {T : ℝ≥0}
    {Φ' : ℕ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℕ → ℝ}
    {M' W Wf : ℕ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ}
    (hΦ'_sp : ∀ n k, IsStronglyPredictable (nullFiltration ℱ₀ P₀) (fun s ω ↦ Φ' n s ω k))
    (hΦ'_0 : ∀ n s ω k, T < s → Φ' n s ω k = 0)
    (hΦ'_sq : ∀ n s ω, Summable fun k ↦ Φ' n s ω k ^ 2)
    (hΦ'_int : ∀ n, Integrable (fun p : ℝ≥0 × NullMeasurableSpace Ω₀ P₀ ↦
      ∑' k, Φ' n p.1 p.2 k ^ 2) ((timeMeasure T).prod (nullMeasure P₀)))
    (hM'_bd : ∀ n, HasBracketDensity (nullFiltration ℱ₀ P₀) (nullMeasure P₀) T (M' n)
      (fun s ω ↦ ∑' k, Φ' n s ω k ^ 2))
    (hM'_cov : ∀ m n, HasCovariationDensity (nullFiltration ℱ₀ P₀) (nullMeasure P₀) T
      (M' m) (M' n) (fun s ω ↦ ∑' k, Φ' m s ω k * Φ' n s ω k))
    (hW : IsCylindricalPreBrownian (nullFiltration ℱ₀ P₀) W (nullMeasure P₀))
    (hW_cont : ∀ l, ∀ᵐ ω ∂(nullMeasure P₀), Continuous (fun t ↦ W l t ω))
    (hWf_bd : ∀ l, HasBracketDensity (nullFiltration ℱ₀ P₀) (nullMeasure P₀) T (Wf l)
      (fun s _ ↦ if s ≤ T then 1 else 0))
    (hWf_ae : ∀ l t, Wf l t =ᵐ[nullMeasure P₀] W l (min t T))
    (hWf_orth : ∀ j l, j ≠ l → Martingale (fun t ω ↦ Wf j t ω * Wf l t ω)
      (nullFiltration ℱ₀ P₀) (nullMeasure P₀))
    (hM'_Wf : ∀ m l, Martingale (fun t ω ↦ M' m t ω * Wf l t ω)
      (nullFiltration ℱ₀ P₀) (nullMeasure P₀)) :
    let ℱ := nullFiltration ℱ₀ P₀
    let P := nullMeasure P₀
    ∃ B₀ : ℕ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ,
      (∀ j, HasBracketDensity ℱ P T (B₀ j) (fun s _ ↦ if s ≤ T then 1 else 0)) ∧
      (∀ j k, j ≠ k → Martingale (fun t ω ↦ B₀ j t ω * B₀ k t ω) ℱ P) ∧
      ∀ (K : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ)
        (y : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℕ → ℝ),
        Martingale K ℱ P → (∀ t, MemLp (K t) 2 P) →
        (∀ k, IsStronglyPredictable ℱ (fun s ω ↦ y s ω k)) →
        (∀ s ω k, T < s → y s ω k = 0) →
        (∀ s ω, Summable fun k ↦ y s ω k ^ 2) →
        Integrable (fun p : ℝ≥0 × NullMeasurableSpace Ω₀ P₀ ↦ ∑' k, y p.1 p.2 k ^ 2)
          ((timeMeasure T).prod P) →
        (∀ m, HasCovariationDensity ℱ P T (M' m) K
          (fun s ω ↦ ∑' k, Φ' m s ω k * y s ω k)) →
        (∀ l, Martingale (fun t ω ↦ K t ω * Wf l t ω) ℱ P) →
        (∀ᵐ p : ℝ≥0 × NullMeasurableSpace Ω₀ P₀ ∂((timeMeasure T).prod P), ∀ j,
          HasSum (fun m ↦ (∑' l, y p.1 p.2 l * gsOrtho (fun r ↦ Φ' r p.1 p.2) m l) *
            gsOrtho (fun r ↦ Φ' r p.1 p.2) m j) (y p.1 p.2 j)) →
        ∀ j, HasCovariationDensity ℱ P T (B₀ j) K (fun s ω ↦ y s ω j) := by
  intro ℱ P
  let Ω' := NullMeasurableSpace Ω₀ P₀
  let μ := (timeMeasure T).prod P
  let q1 : ℝ≥0 → Ω' → ℝ := fun s _ ↦ if s ≤ T then 1 else 0
  let u : ℕ → ℝ≥0 → Ω' → ℕ → ℝ := fun n s ω k ↦ gsOrtho (fun m ↦ Φ' m s ω) n k
  let indPos : ℕ → ℝ≥0 → Ω' → ℝ := fun n s ω ↦
    if 0 < gsNormSq (fun m ↦ Φ' m s ω) n then 1 else 0
  let QT : ℕ → ℕ → ℝ≥0 → Ω' → ℝ := fun j l s ω ↦
    if s ≤ T then gsComp (fun m ↦ Φ' m s ω) j l else 0
  obtain ⟨N, hN_bd, hN_orth, hN_univ⟩ :=
    exists_gramSchmidtMartingales hΦ'_sp hΦ'_0 hΦ'_sq hΦ'_int hM'_bd hM'_cov
  have hu_sp (n k : ℕ) : IsStronglyPredictable ℱ (fun s ω ↦ u n s ω k) :=
    gsOrtho_isStronglyPredictable hΦ'_sp hΦ'_sq n k
  have hu_0 (n : ℕ) (s : ℝ≥0) (ω : Ω') (k : ℕ) (hs : T < s) : u n s ω k = 0 :=
    (gsOrtho_zero_all (fun m j ↦ hΦ'_0 m s ω j hs) n).2.2.2 k
  have hu_sq (n : ℕ) (s : ℝ≥0) (ω : Ω') : Summable fun k ↦ u n s ω k ^ 2 :=
    gsOrtho_summable_sq (fun m ↦ hΦ'_sq m s ω) n
  have hu_coord (j : ℕ) (s : ℝ≥0) (ω : Ω') :
      (Summable fun m ↦ u m s ω j ^ 2) ∧ ∑' m, u m s ω j ^ 2 ≤ 1 :=
    gsOrtho_coord_summable_sq (fun m ↦ hΦ'_sq m s ω) j
  have hq1_sp : IsStronglyPredictable ℱ q1 := (hWf_bd 0).2.2.2.2.2.1
  have hq1_nn : ∀ s ω, 0 ≤ q1 s ω := (hWf_bd 0).2.2.2.2.2.2.1
  have hq1_0 : ∀ s ω, T < s → q1 s ω = 0 := (hWf_bd 0).2.2.2.2.2.2.2.1
  have hq1_int : Integrable (Function.uncurry q1) μ := (hWf_bd 0).2.2.2.2.2.2.2.2.1
  have hN_Wf (n l : ℕ) : Martingale (fun t ω ↦ N n t ω * Wf l t ω) ℱ P := by
    have h0_int : Integrable (fun _ : ℝ≥0 × Ω' ↦ ∑' (_ : ℕ), (0 : ℝ) ^ 2) μ := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero]
      exact integrable_zero (ℝ≥0 × Ω') ℝ μ
    have h0_cov (m : ℕ) : HasCovariationDensity ℱ P T (M' m) (Wf l)
        (fun s ω ↦ ∑' k, Φ' m s ω k * (0 : ℝ)) := by
      simp only [mul_zero, tsum_zero]
      exact hasCovariationDensity_zero_of_martingale_mul (T := T) (hM'_Wf m l)
    have h := hN_univ n (Wf l) (fun _ _ _ ↦ 0) (hWf_bd l).1 (hWf_bd l).2.2.2.1
      (fun _ ↦ stronglyMeasurable_const) (fun _ _ _ _ ↦ rfl)
      (fun _ _ ↦ by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact summable_zero)
      h0_int h0_cov
    simpa only [mul_zero, tsum_zero, integral_zero, sub_zero] using h.2.2.2
  -- Part A: Construct S₁' j = ∑' m, ∫ u m · · j dN_m
  have hU_step (j m : ℕ) : ∃ U : ℝ≥0 → Ω' → ℝ,
      HasBracketDensity ℱ P T U (fun s ω ↦ u m s ω j ^ 2) ∧
      ∀ (K c q' : ℝ≥0 → Ω' → ℝ),
        Martingale K ℱ P → (∀ t, MemLp (K t) 2 P) →
        HasCovariationDensity ℱ P T (N m) K c →
        (∀ s ω, 0 ≤ q' s ω) → Integrable (Function.uncurry q') μ →
        (∀ s ω, c s ω ^ 2 ≤ indPos m s ω * q' s ω) →
        HasCovariationDensity ℱ P T U K (fun s ω ↦ u m s ω j * c s ω) := by
    have hmul_eq (s : ℝ≥0) (ω : Ω') : u m s ω j ^ 2 * indPos m s ω = u m s ω j ^ 2 := by
      dsimp only [indPos, u]
      split_ifs with hpos
      · exact mul_one _
      · rw [gsOrtho_eq_zero_of_not_pos (fun r ↦ Φ' r s ω) hpos j]; simp
    have hu_sq_int : Integrable (fun p : ℝ≥0 × Ω' ↦ u m p.1 p.2 j ^ 2) μ := by
      refine Integrable.of_bound
        (((hu_sp m j).pow 2).mono ℱ.predictable_le_prod).aestronglyMeasurable 1
        (.of_forall fun ⟨s, ω⟩ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact ((hu_coord j s ω).1.le_tsum m fun _ _ ↦ sq_nonneg _).trans (hu_coord j s ω).2
    have hHq_int : Integrable (fun p : ℝ≥0 × Ω' ↦ u m p.1 p.2 j ^ 2 * indPos m p.1 p.2) μ := by
      simpa only [hmul_eq] using hu_sq_int
    obtain ⟨U₀, hU₀_mart, _, hU₀_cont, hU₀_0, hU₀_mem, hU₀_froz, hU₀_sq, hU₀_cov⟩ :=
      exists_martingaleIntegral (hN_bd m) (hu_sp m j) (fun s ω hs ↦ hu_0 m s ω j hs) hHq_int
    have hU₀_sq' : Martingale
        (fun t ω ↦ U₀ t ω ^ 2 - ∫ r in Set.Ioc 0 t, u m r ω j ^ 2 ∂nnvolume) ℱ P := by
      have heq : (fun t ω ↦ U₀ t ω ^ 2 - ∫ r in Set.Ioc 0 t, u m r ω j ^ 2 ∂nnvolume) =
          fun t ω ↦ U₀ t ω ^ 2 - ∫ r in Set.Ioc 0 t, u m r ω j ^ 2 * indPos m r ω ∂nnvolume := by
        ext t ω; congr 1
        exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ (hmul_eq r ω).symm
      rw [heq]; exact hU₀_sq
    have hu_sq_sp : IsStronglyPredictable ℱ (fun s ω ↦ u m s ω j ^ 2) := (hu_sp m j).pow 2
    obtain ⟨U, hU_bd, _, _, hU_ae⟩ := cleanBracketMartingale hU₀_mart hU₀_cont hU₀_0 hU₀_mem
      hU₀_froz hu_sq_sp (fun _ _ ↦ sq_nonneg _)
      (fun s ω hs ↦ by rw [hu_0 m s ω j hs, zero_pow two_ne_zero]) hu_sq_int hU₀_sq'
    refine ⟨U, hU_bd, fun K c q' hK hK₂ hcov hq'_nn hq'_int hcs ↦ ?_⟩
    exact (hU₀_cov K c q' hK hK₂ hcov hq'_nn hq'_int hcs).congr_ae hU_bd.1.stronglyAdapted
      hK.stronglyAdapted (fun t ↦ (hU_ae t).symm) (fun _ ↦ EventuallyEq.rfl)
      ((hu_sp m j).mul hcov.1) (fun s ω hs ↦ by rw [hu_0 m s ω j hs, zero_mul]) EventuallyEq.rfl
  choose U hU_bd hU_cov using hU_step
  have hS₁_step (j : ℕ) : ∃ S₁' : ℝ≥0 → Ω' → ℝ,
      HasBracketDensity ℱ P T S₁' (fun s ω ↦ ∑' m, u m s ω j ^ 2) ∧
      ∀ (K : ℝ≥0 → Ω' → ℝ) (c : ℕ → ℝ≥0 → Ω' → ℝ) (c_tot : ℝ≥0 → Ω' → ℝ),
        Martingale K ℱ P → (∀ t, MemLp (K t) 2 P) →
        (∀ m, HasCovariationDensity ℱ P T (U j m) K (c m)) →
        Summable (fun m ↦ ∫ p, |c m p.1 p.2| ∂μ) →
        IsStronglyPredictable ℱ c_tot → (∀ s ω, T < s → c_tot s ω = 0) →
        (∀ᵐ p ∂μ, HasSum (fun m ↦ c m p.1 p.2) (c_tot p.1 p.2)) →
        HasCovariationDensity ℱ P T S₁' K c_tot := by
    have hU_orth (m n : ℕ) (hmn : m ≠ n) : Martingale (fun t ω ↦ U j m t ω * U j n t ω) ℱ P := by
      have hNm_Un : HasCovariationDensity ℱ P T (N m) (U j n) (fun _ _ ↦ 0) := by
        have hcov0 : HasCovariationDensity ℱ P T (N n) (N m) (fun _ _ ↦ 0) :=
          hasCovariationDensity_zero_of_martingale_mul (hN_orth n m hmn.symm)
        have h := (hU_cov j n (N m) (fun _ _ ↦ 0) (indPos m) (hN_bd m).1 (hN_bd m).2.2.2.1 hcov0
          (hN_bd m).2.2.2.2.2.2.1 (hN_bd m).2.2.2.2.2.2.2.2.1 fun s ω ↦ by
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            exact mul_nonneg ((hN_bd n).2.2.2.2.2.2.1 s ω) ((hN_bd m).2.2.2.2.2.2.1 s ω)).symm
        simpa only [mul_zero] using h
      have hcov := hU_cov j m (U j n) (fun _ _ ↦ 0) (fun s ω ↦ u n s ω j ^ 2)
        (hU_bd j n).1 (hU_bd j n).2.2.2.1 hNm_Un (fun _ _ ↦ sq_nonneg _)
        (hU_bd j n).2.2.2.2.2.2.2.2.1 fun s ω ↦ by
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          exact mul_nonneg ((hN_bd m).2.2.2.2.2.2.1 s ω) (sq_nonneg _)
      simpa only [mul_zero, integral_zero, sub_zero] using hcov.2.2.2
    have hsum_j : Summable (fun m ↦ ∫ p, u m p.1 p.2 j ^ 2 ∂μ) := by
      have hint_m (m : ℕ) : Integrable (fun p : ℝ≥0 × Ω' ↦ u m p.1 p.2 j ^ 2) μ :=
        (hU_bd j m).2.2.2.2.2.2.2.2.1
      refine summable_of_sum_range_le (c := ∫ _ : ℝ≥0 × Ω', (1 : ℝ) ∂μ)
        (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun M ↦ ?_
      rw [← integral_finsetSum (range M) fun m _ ↦ hint_m m]
      exact integral_mono (integrable_finsetSum (range M) fun m _ ↦ hint_m m)
        (integrable_const (1 : ℝ)) fun ⟨s, ω⟩ ↦
          ((hu_coord j s ω).1.sum_le_tsum (range M) fun _ _ ↦ sq_nonneg _).trans (hu_coord j s ω).2
    obtain ⟨S₁, hS₁_mart, _, hS₁_cont, hS₁_0, hS₁_mem, hS₁_froz, hq_sp, hq_int, hS₁_sq, hS₁_cov⟩ :=
      exists_orthogonalMartingaleSeries (hU_bd j) hU_orth hsum_j
    obtain ⟨S₁', hS₁'_bd, _, _, hS₁'_ae⟩ := cleanBracketMartingale hS₁_mart hS₁_cont hS₁_0
      hS₁_mem hS₁_froz hq_sp (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      (fun s ω hs ↦ by simp [fun m ↦ hu_0 m s ω j hs]) hq_int hS₁_sq
    refine ⟨S₁', hS₁'_bd, fun K c c_tot hK hK₂ hcov hcsum hctot_sp hctot_0 hctot_sum ↦ ?_⟩
    exact (hS₁_cov K c c_tot hK hK₂ hcov hcsum hctot_sp hctot_0 hctot_sum).congr_ae
      hS₁'_bd.1.stronglyAdapted hK.stronglyAdapted (fun t ↦ (hS₁'_ae t).symm)
      (fun _ ↦ EventuallyEq.rfl) hctot_sp hctot_0 EventuallyEq.rfl
  choose S₁' hS₁'_bd hS₁'_cov using hS₁_step
  have hS₁'_N (k m : ℕ) : HasCovariationDensity ℱ P T (N m) (S₁' k) (fun s ω ↦ u m s ω k) := by
    have hU_N (n : ℕ) : HasCovariationDensity ℱ P T (U k n) (N m)
        (fun s ω ↦ if n = m then u m s ω k else 0) := by
      by_cases hnm : n = m
      · subst hnm
        have h := hU_cov k n (N n) (indPos n) (indPos n) (hN_bd n).1 (hN_bd n).2.2.2.1
          (hN_bd n).hasCovariationDensity_self (hN_bd n).2.2.2.2.2.2.1
          (hN_bd n).2.2.2.2.2.2.2.2.1 fun s ω ↦ by rw [sq]
        have heq : (fun s ω ↦ u n s ω k * indPos n s ω) =
            fun s ω ↦ if n = n then u n s ω k else 0 := by
          ext s ω; simp only [↓reduceIte]; dsimp only [indPos, u]; split_ifs with hpos
          · exact mul_one _
          · simp [gsOrtho_eq_zero_of_not_pos (fun r ↦ Φ' r s ω) hpos k]
        rwa [heq] at h
      · have hcov0 : HasCovariationDensity ℱ P T (N n) (N m) (fun _ _ ↦ 0) :=
          hasCovariationDensity_zero_of_martingale_mul (hN_orth n m hnm)
        have h := hU_cov k n (N m) (fun _ _ ↦ 0) (indPos m) (hN_bd m).1 (hN_bd m).2.2.2.1 hcov0
          (hN_bd m).2.2.2.2.2.2.1 (hN_bd m).2.2.2.2.2.2.2.2.1 fun s ω ↦ by
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            exact mul_nonneg ((hN_bd n).2.2.2.2.2.2.1 s ω) ((hN_bd m).2.2.2.2.2.2.1 s ω)
        have heq : (fun s ω ↦ u n s ω k * (0 : ℝ)) = fun s ω ↦ if n = m then u m s ω k else 0 := by
          ext s ω; simp [hnm]
        rwa [heq] at h
    have hsum_abs : Summable (fun n ↦ ∫ p, |(if n = m then u m p.1 p.2 k else 0)| ∂μ) := by
      refine summable_of_ne_finset_zero (s := {m}) fun n hn ↦ ?_
      simp [Finset.notMem_singleton.mp hn]
    refine (hS₁'_cov k (N m) _ (fun s ω ↦ u m s ω k) (hN_bd m).1 (hN_bd m).2.2.2.1 hU_N hsum_abs
      (hu_sp m k) (fun s ω hs ↦ hu_0 m s ω k hs) (.of_forall fun p ↦ ?_)).symm
    exact (hasSum_ite_eq m (u m p.1 p.2 k)).congr_fun fun n ↦ by
      by_cases hnm : n = m <;> simp [hnm]
  have hS₁'_S₁' (j k : ℕ) : HasCovariationDensity ℱ P T (S₁' j) (S₁' k)
      (fun s ω ↦ ∑' m, u m s ω j * u m s ω k) := by
    have hU_S₁ (m : ℕ) : HasCovariationDensity ℱ P T (U j m) (S₁' k)
        (fun s ω ↦ u m s ω j * u m s ω k) := by
      refine hU_cov j m (S₁' k) (fun s ω ↦ u m s ω k) (fun s ω ↦ 1) (hS₁'_bd k).1
        (hS₁'_bd k).2.2.2.1 (hS₁'_N k m) (fun _ _ ↦ zero_le_one) (integrable_const 1)
        fun s ω ↦ ?_
      rw [mul_one]
      dsimp only [indPos]
      split_ifs with hpos
      · exact ((hu_coord k s ω).1.le_tsum m fun _ _ ↦ sq_nonneg _).trans (hu_coord k s ω).2
      · dsimp only [u]; rw [gsOrtho_eq_zero_of_not_pos (fun r ↦ Φ' r s ω) hpos k]; simp
    have hsum_abs : Summable (fun m ↦ ∫ p, |u m p.1 p.2 j * u m p.1 p.2 k| ∂μ) := by
      have hint_m (m : ℕ) : Integrable (fun p : ℝ≥0 × Ω' ↦ |u m p.1 p.2 j * u m p.1 p.2 k|) μ :=
        (hU_S₁ m).2.2.1.norm
      refine summable_of_sum_range_le (c := ∫ _ : ℝ≥0 × Ω', (1 : ℝ) ∂μ)
        (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun M ↦ ?_
      rw [← integral_finsetSum (range M) fun m _ ↦ hint_m m]
      refine integral_mono (integrable_finsetSum (range M) fun m _ ↦ hint_m m)
        (integrable_const (1 : ℝ)) fun ⟨s, ω⟩ ↦ ?_
      have hcs := tsum_abs_mul_le_sqrt (hu_coord j s ω).1 (hu_coord k s ω).1
      have h1 : Real.sqrt (∑' m, u m s ω j ^ 2) ≤ 1 :=
        (Real.sqrt_le_sqrt (hu_coord j s ω).2).trans_eq Real.sqrt_one
      have h2 : Real.sqrt (∑' m, u m s ω k ^ 2) ≤ 1 :=
        (Real.sqrt_le_sqrt (hu_coord k s ω).2).trans_eq Real.sqrt_one
      have hprod : Real.sqrt (∑' m, u m s ω j ^ 2) * Real.sqrt (∑' m, u m s ω k ^ 2) ≤ 1 :=
        (mul_le_mul h1 h2 (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact ((summable_abs_mul_of_sq (hu_coord j s ω).1 (hu_coord k s ω).1).sum_le_tsum
        (range M) fun _ _ ↦ abs_nonneg _).trans (hcs.trans hprod)
    exact hS₁'_cov j (S₁' k) _ _ (hS₁'_bd k).1 (hS₁'_bd k).2.2.2.1 hU_S₁ hsum_abs
      (isStronglyPredictable_tsum_mul_of_sq (fun m ↦ hu_sp m j) (fun m ↦ hu_sp m k)
        (fun s ω ↦ (hu_coord j s ω).1) (fun s ω ↦ (hu_coord k s ω).1))
      (fun s ω hs ↦ by simp [fun m ↦ hu_0 m s ω j hs])
      (.of_forall fun p ↦ (summable_mul_of_sq (hu_coord j p.1 p.2).1
        (hu_coord k p.1 p.2).1).hasSum)
  have hS₁'_Wf (j l : ℕ) : Martingale (fun t ω ↦ S₁' j t ω * Wf l t ω) ℱ P := by
    have hU_Wf (m : ℕ) : HasCovariationDensity ℱ P T (U j m) (Wf l) (fun _ _ ↦ 0) := by
      have h := hU_cov j m (Wf l) (fun _ _ ↦ 0) q1 (hWf_bd l).1 (hWf_bd l).2.2.2.1
        (hasCovariationDensity_zero_of_martingale_mul (hN_Wf m l)) hq1_nn hq1_int fun s ω ↦ by
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          exact mul_nonneg ((hN_bd m).2.2.2.2.2.2.1 s ω) (hq1_nn s ω)
      simpa only [mul_zero] using h
    have h := hS₁'_cov j (Wf l) (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) (hWf_bd l).1 (hWf_bd l).2.2.2.1
      hU_Wf (by simp) stronglyMeasurable_const (fun _ _ _ ↦ rfl) (.of_forall fun _ ↦ hasSum_zero)
    simpa only [integral_zero, sub_zero] using h.2.2.2
  -- Part B: Construct S₂ j = ∑' l, ∫ QT j l dW_l via cylindrical Wiener integration
  have hQT_sp (j l : ℕ) : IsStronglyPredictable ℱ (QT j l) := by
    have heq : QT j l = fun s ω ↦ q1 s ω * gsComp (fun m ↦ Φ' m s ω) j l := by
      ext s ω; dsimp only [QT, q1]; split_ifs <;> simp
    rw [heq]; exact hq1_sp.mul (gsComp_isStronglyPredictable hΦ'_sp hΦ'_sq j l)
  have hQT_0 (j l : ℕ) (s : ℝ≥0) (ω : Ω') (hs : T < s) : QT j l s ω = 0 := by
    simp [QT, not_le.mpr hs]
  have hQT_sq (j : ℕ) (s : ℝ≥0) (ω : Ω') :
      (Summable fun l ↦ QT j l s ω ^ 2) ∧ ∑' l, QT j l s ω ^ 2 ≤ 1 := by
    by_cases hs : s ≤ T
    · simpa only [QT, hs, ↓reduceIte] using gsComp_summable_sq (fun m ↦ hΦ'_sq m s ω) j
    · simp [QT, hs]
  have hQT_int (j l : ℕ) : Integrable (fun p : ℝ≥0 × Ω' ↦ QT j l p.1 p.2 ^ 2) μ := by
    refine Integrable.of_bound
      (((hQT_sp j l).pow 2).mono ℱ.predictable_le_prod).aestronglyMeasurable 1
      (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ((hQT_sq j s ω).1.le_tsum l fun _ _ ↦ sq_nonneg _).trans (hQT_sq j s ω).2
  have hQT_sum (j : ℕ) : Summable (fun l ↦ ∫ p : ℝ≥0 × Ω', QT j l p.1 p.2 ^ 2 ∂μ) := by
    refine summable_of_sum_range_le (c := ∫ _ : ℝ≥0 × Ω', (1 : ℝ) ∂μ)
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun M ↦ ?_
    rw [← integral_finsetSum (range M) fun l _ ↦ hQT_int j l]
    exact integral_mono (integrable_finsetSum (range M) fun l _ ↦ hQT_int j l)
      (integrable_const (1 : ℝ)) fun ⟨s, ω⟩ ↦
        ((hQT_sq j s ω).1.sum_le_tsum (range M) fun _ _ ↦ sq_nonneg _).trans (hQT_sq j s ω).2
  have hS₂_step (j : ℕ) := exists_isCylindricalWienerIntegral_of_predictable hW hW_cont
    (Φ := fun s ω l ↦ QT j l s ω) (fun l ↦ hQT_sp j l) (fun l s ω hs ↦ hQT_0 j l s ω hs)
    (hQT_int j) (hQT_sum j)
  choose S₂ _ hS₂_bd _ hS₂_cov using hS₂_step
  have hS₂_Wf_zero (j : ℕ) {K : ℝ≥0 → Ω' → ℝ} (hK : Martingale K ℱ P)
      (hK₂ : ∀ t, MemLp (K t) 2 P)
      (hK_Wf : ∀ l, Martingale (fun t ω ↦ K t ω * Wf l t ω) ℱ P) :
      HasCovariationDensity ℱ P T (S₂ j) K (fun _ _ ↦ 0) := by
    have hW_K (l : ℕ) :
        HasCovariationDensity ℱ P T (fun t ω ↦ W l (min t T) ω) K (fun _ _ ↦ 0) := by
      have h0 := (hasCovariationDensity_zero_of_martingale_mul (T := T) (hK_Wf l)).symm
      exact h0.congr_ae
        (fun t ↦ (hW.stronglyAdapted l (min t T)).mono (ℱ.mono (min_le_left t T)))
        hK.stronglyAdapted (hWf_ae l) (fun _ ↦ EventuallyEq.rfl) stronglyMeasurable_const
        (fun _ _ _ ↦ rfl) EventuallyEq.rfl
    exact hS₂_cov j K (fun _ _ _ ↦ 0) q1 (fun _ _ ↦ 0) hK hK₂ hW_K hq1_nn hq1_int
      (fun _ s ω ↦ by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact mul_nonneg (hq1_nn s ω) (hq1_nn s ω))
      (by simp) stronglyMeasurable_const (fun _ _ _ ↦ rfl)
      (.of_forall fun _ ↦ by simpa only [mul_zero] using hasSum_zero)
  have hS₂_S₁ (j k : ℕ) : HasCovariationDensity ℱ P T (S₂ j) (S₁' k) (fun _ _ ↦ 0) :=
    hS₂_Wf_zero j (hS₁'_bd k).1 (hS₁'_bd k).2.2.2.1 (hS₁'_Wf k)
  have hW_S₂ (k l : ℕ) :
      HasCovariationDensity ℱ P T (fun t ω ↦ W l (min t T) ω) (S₂ k) (QT k l) := by
    have hcov_m (m : ℕ) : HasCovariationDensity ℱ P T (fun t ω ↦ W m (min t T) ω) (Wf l)
        (fun s ω ↦ if m = l then q1 s ω else 0) := by
      by_cases hml : m = l
      · subst hml
        have h := (hWf_bd m).hasCovariationDensity_self.congr_ae
          (fun t ↦ (hW.stronglyAdapted m (min t T)).mono (ℱ.mono (min_le_left t T)))
          (hWf_bd m).1.stronglyAdapted (hWf_ae m) (fun _ ↦ EventuallyEq.rfl)
          hq1_sp hq1_0 EventuallyEq.rfl
        simpa only [↓reduceIte] using h
      · have h0_sp : IsStronglyPredictable ℱ (fun _ _ ↦ (0 : ℝ)) := stronglyMeasurable_const
        have h := (hasCovariationDensity_zero_of_martingale_mul (T := T)
            (hWf_orth m l hml)).congr_ae
          (fun t ↦ (hW.stronglyAdapted m (min t T)).mono (ℱ.mono (min_le_left t T)))
          (hWf_bd l).1.stronglyAdapted (hWf_ae m) (fun _ ↦ EventuallyEq.rfl)
          h0_sp (fun _ _ _ ↦ rfl) EventuallyEq.rfl
        simpa only [hml, ↓reduceIte] using h
    have hsum_abs : Summable (fun m ↦ ∫ p,
        |QT k m p.1 p.2 * (if m = l then q1 p.1 p.2 else 0)| ∂μ) := by
      refine summable_of_ne_finset_zero (s := {l}) fun m hm ↦ ?_
      simp [Finset.notMem_singleton.mp hm]
    have hS₂_Wf := hS₂_cov k (Wf l) (fun m s ω ↦ if m = l then q1 s ω else 0) q1 (QT k l)
      (hWf_bd l).1 (hWf_bd l).2.2.2.1 hcov_m hq1_nn hq1_int
      (fun m s ω ↦ by dsimp only [q1]; split_ifs <;> norm_num) hsum_abs
      (hQT_sp k l) (hQT_0 k l) (.of_forall fun p ↦ by
        refine (hasSum_ite_eq l (QT k l p.1 p.2)).congr_fun fun m ↦ ?_
        by_cases hml : m = l
        · subst hml; by_cases hs : p.1 ≤ T <;> simp [q1, QT, hs]
        · simp [hml])
    exact hS₂_Wf.symm.congr_ae
      (fun t ↦ (hW.stronglyAdapted l (min t T)).mono (ℱ.mono (min_le_left t T)))
      (hS₂_bd k).1.stronglyAdapted (hWf_ae l) (fun _ ↦ EventuallyEq.rfl)
      (hQT_sp k l) (hQT_0 k l) EventuallyEq.rfl
  have hS₂_S₂ (j k : ℕ) : HasCovariationDensity ℱ P T (S₂ j) (S₂ k)
      (fun s ω ↦ ∑' l, QT j l s ω * QT k l s ω) := by
    have hsum_abs : Summable (fun l ↦ ∫ p, |QT j l p.1 p.2 * QT k l p.1 p.2| ∂μ) := by
      refine summable_of_sum_range_le (c := ∫ _ : ℝ≥0 × Ω', (1 : ℝ) ∂μ)
        (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun M ↦ ?_
      have hint_l (l : ℕ) :
          Integrable (fun p : ℝ≥0 × Ω' ↦ |QT j l p.1 p.2 * QT k l p.1 p.2|) μ := by
        have hsm : StronglyMeasurable (fun p : ℝ≥0 × Ω' ↦ |QT j l p.1 p.2 * QT k l p.1 p.2|) :=
          (((hQT_sp j l).mul (hQT_sp k l)).norm).mono ℱ.predictable_le_prod
        refine (((hQT_int j l).add (hQT_int k l)).div_const 2).mono' hsm.aestronglyMeasurable
          (.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|QT j l p.1 p.2| - |QT k l p.1 p.2|), sq_abs (QT j l p.1 p.2),
          sq_abs (QT k l p.1 p.2), abs_mul (QT j l p.1 p.2) (QT k l p.1 p.2)]
      rw [← integral_finsetSum (range M) fun l _ ↦ hint_l l]
      refine integral_mono (integrable_finsetSum (range M) fun l _ ↦ hint_l l)
        (integrable_const (1 : ℝ)) fun ⟨s, ω⟩ ↦ ?_
      have hcs := tsum_abs_mul_le_sqrt (hQT_sq j s ω).1 (hQT_sq k s ω).1
      have h1 : Real.sqrt (∑' l, QT j l s ω ^ 2) ≤ 1 :=
        (Real.sqrt_le_sqrt (hQT_sq j s ω).2).trans_eq Real.sqrt_one
      have h2 : Real.sqrt (∑' l, QT k l s ω ^ 2) ≤ 1 :=
        (Real.sqrt_le_sqrt (hQT_sq k s ω).2).trans_eq Real.sqrt_one
      have hprod : Real.sqrt (∑' l, QT j l s ω ^ 2) * Real.sqrt (∑' l, QT k l s ω ^ 2) ≤ 1 :=
        (mul_le_mul h1 h2 (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact ((summable_abs_mul_of_sq (hQT_sq j s ω).1 (hQT_sq k s ω).1).sum_le_tsum
        (range M) fun _ _ ↦ abs_nonneg _).trans (hcs.trans hprod)
    exact hS₂_cov j (S₂ k) (QT k) q1 (fun s ω ↦ ∑' l, QT j l s ω * QT k l s ω)
      (hS₂_bd k).1 (hS₂_bd k).2.2.2.1 (hW_S₂ k) hq1_nn hq1_int
      (fun l s ω ↦ by
        dsimp only [q1]
        split_ifs with hs
        · rw [mul_one]
          exact ((hQT_sq k s ω).1.le_tsum l fun _ _ ↦ sq_nonneg _).trans (hQT_sq k s ω).2
        · rw [hQT_0 k l s ω (lt_of_not_ge hs)]; norm_num)
      hsum_abs
      (isStronglyPredictable_tsum_mul_of_sq (hQT_sp j) (hQT_sp k)
        (fun s ω ↦ (hQT_sq j s ω).1) (fun s ω ↦ (hQT_sq k s ω).1))
      (fun s ω hs ↦ by simp [fun l ↦ hQT_0 j l s ω hs])
      (.of_forall fun p ↦ (summable_mul_of_sq (hQT_sq j p.1 p.2).1
        (hQT_sq k p.1 p.2).1).hasSum)
  -- Part C: Combine B₀_raw j = S₁' j + S₂ j and clean to B₀ j
  let B₀_raw : ℕ → ℝ≥0 → Ω' → ℝ := fun j t ω ↦ S₁' j t ω + S₂ j t ω
  have hB₀_raw_cov (j k : ℕ) : HasCovariationDensity ℱ P T (B₀_raw j) (B₀_raw k)
      (fun s ω ↦ if j = k then q1 s ω else 0) := by
    have h1 := (hS₁'_S₁' j k).add_left (hS₂_S₁ j k)
    have h2 := (hS₂_S₁ k j).symm.add_left (hS₂_S₂ j k)
    have h3 := (h1.symm.add_left h2.symm).symm
    have hdens : (fun s ω ↦ ((∑' m, u m s ω j * u m s ω k) + 0) +
          (0 + ∑' l, QT j l s ω * QT k l s ω)) =
        fun s ω ↦ if j = k then q1 s ω else 0 := by
      ext s ω
      rw [add_zero, zero_add]
      by_cases hs : s ≤ T
      · simp only [QT, q1, hs, ↓reduceIte]
        exact gsOrtho_parseval_comp (fun m ↦ hΦ'_sq m s ω) j k
      · simp [q1, hs, fun m ↦ hu_0 m s ω j (lt_of_not_ge hs),
          fun l ↦ hQT_0 j l s ω (lt_of_not_ge hs)]
    rwa [hdens] at h3
  have hB₀_clean (j : ℕ) := by
    have hsq : Martingale (fun t ω ↦ B₀_raw j t ω ^ 2 - ∫ r in Set.Ioc 0 t, q1 r ω ∂nnvolume)
        ℱ P := by simpa only [↓reduceIte, ← sq] using (hB₀_raw_cov j j).2.2.2
    exact cleanBracketMartingale
      ((hS₁'_bd j).1.add (hS₂_bd j).1)
      ((hS₁'_bd j).2.2.1.and (hS₂_bd j).2.2.1 |>.mono fun ω ⟨h1, h2⟩ ↦ h1.add h2)
      (.of_forall fun ω ↦ by simp [(hS₁'_bd j).2.1 ω, (hS₂_bd j).2.1 ω])
      (fun t ↦ ((hS₁'_bd j).2.2.2.1 t).add ((hS₂_bd j).2.2.2.1 t))
      (fun t ↦ .of_forall fun ω ↦ by
        change S₁' j t ω + S₂ j t ω = S₁' j (min t T) ω + S₂ j (min t T) ω
        rw [congrFun ((hS₁'_bd j).2.2.2.2.1 t) ω, congrFun ((hS₂_bd j).2.2.2.2.1 t) ω])
      hq1_sp hq1_nn hq1_0 hq1_int hsq
  choose B₀ hB₀_bd _ _ hB₀_ae using hB₀_clean
  have hB₀_orth (j k : ℕ) (hjk : j ≠ k) : Martingale (fun t ω ↦ B₀ j t ω * B₀ k t ω) ℱ P := by
    have h0_sp : IsStronglyPredictable ℱ (fun _ _ ↦ (0 : ℝ)) := stronglyMeasurable_const
    have h := (hB₀_raw_cov j k).congr_ae (hB₀_bd j).1.stronglyAdapted (hB₀_bd k).1.stronglyAdapted
      (fun t ↦ (hB₀_ae j t).symm) (fun t ↦ (hB₀_ae k t).symm)
      h0_sp (fun _ _ _ ↦ rfl) (.of_forall fun _ ↦ by simp [hjk])
    simpa only [integral_zero, sub_zero] using h.2.2.2
  refine ⟨B₀, hB₀_bd, hB₀_orth, ?_⟩
  intro K y hK hK₂ hy_sp hy_0 hy_sq hy_int hMK hK_Wf hreprod j
  have hU_K (m : ℕ) : HasCovariationDensity ℱ P T (U j m) K
      (fun s ω ↦ u m s ω j * ∑' l, u m s ω l * y s ω l) := by
    refine hU_cov j m K _ (fun s ω ↦ ∑' l, y s ω l ^ 2) hK hK₂
      (hN_univ m K y hK hK₂ hy_sp hy_0 hy_sq hy_int hMK)
      (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) hy_int fun s ω ↦ ?_
    have hcs := tsum_mul_sq_le (hu_sq m s ω) (hy_sq s ω)
    have hnorm : ∑' l, u m s ω l ^ 2 = indPos m s ω := by
      simpa only [sq, true_and] using gsOrtho_orthonormal (fun r ↦ hΦ'_sq r s ω) m m
    rwa [hnorm] at hcs
  have hsum_abs : Summable (fun m ↦ ∫ p,
      |u m p.1 p.2 j * ∑' l, u m p.1 p.2 l * y p.1 p.2 l| ∂μ) := by
    have hint_m (m : ℕ) : Integrable (fun p : ℝ≥0 × Ω' ↦
        |u m p.1 p.2 j * ∑' l, u m p.1 p.2 l * y p.1 p.2 l|) μ := (hU_K m).2.2.1.norm
    have hdom : Integrable (fun p : ℝ≥0 × Ω' ↦ (1 + ∑' l, y p.1 p.2 l ^ 2) / 2) μ :=
      ((integrable_const (1 : ℝ)).add hy_int).div_const 2
    refine summable_of_sum_range_le (c := ∫ p, (1 + ∑' l, y p.1 p.2 l ^ 2) / 2 ∂μ)
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun M ↦ ?_
    rw [← integral_finsetSum (range M) fun m _ ↦ hint_m m]
    refine integral_mono (integrable_finsetSum (range M) fun m _ ↦ hint_m m) hdom fun ⟨s, ω⟩ ↦ ?_
    have hbessel := gsOrtho_bessel_summable (fun r ↦ hΦ'_sq r s ω) (hy_sq s ω)
    have hcomm_b : Summable fun m ↦ (∑' l, u m s ω l * y s ω l) ^ 2 :=
      hbessel.1.congr fun m ↦ by congr 1; exact tsum_congr fun l ↦ mul_comm _ _
    have hle_b : ∑' m, (∑' l, u m s ω l * y s ω l) ^ 2 ≤ ∑' l, y s ω l ^ 2 := by
      have heq : (∑' m, (∑' l, u m s ω l * y s ω l) ^ 2) =
          ∑' m, (∑' l, y s ω l * u m s ω l) ^ 2 :=
        tsum_congr fun m ↦ by congr 1; exact tsum_congr fun l ↦ mul_comm _ _
      rw [heq]; exact hbessel.2
    have hcs := tsum_abs_mul_le_sqrt (hu_coord j s ω).1 hcomm_b
    have h1 : Real.sqrt (∑' m, u m s ω j ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (hu_coord j s ω).2).trans_eq Real.sqrt_one
    have h2 : Real.sqrt (∑' m, (∑' l, u m s ω l * y s ω l) ^ 2) ≤
        Real.sqrt (∑' l, y s ω l ^ 2) := Real.sqrt_le_sqrt hle_b
    have hfin := (summable_abs_mul_of_sq (hu_coord j s ω).1 hcomm_b).sum_le_tsum
      (range M) fun _ _ ↦ abs_nonneg _
    have hsqrt_le : Real.sqrt (∑' l, y s ω l ^ 2) ≤ (1 + ∑' l, y s ω l ^ 2) / 2 := by
      have hy_nn : 0 ≤ ∑' l, y s ω l ^ 2 := tsum_nonneg fun l ↦ sq_nonneg _
      nlinarith [sq_nonneg (Real.sqrt (∑' l, y s ω l ^ 2) - 1), Real.sq_sqrt hy_nn]
    have hprod_le : Real.sqrt (∑' m, u m s ω j ^ 2) *
        Real.sqrt (∑' m, (∑' l, u m s ω l * y s ω l) ^ 2) ≤ Real.sqrt (∑' l, y s ω l ^ 2) :=
      (mul_le_mul h1 h2 (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (hfin.trans hcs).trans (hprod_le.trans hsqrt_le)
  have hS₁'_K : HasCovariationDensity ℱ P T (S₁' j) K (fun s ω ↦ y s ω j) := by
    refine hS₁'_cov j K _ (fun s ω ↦ y s ω j) hK hK₂ hU_K hsum_abs (hy_sp j)
      (fun s ω hs ↦ hy_0 s ω j hs) ?_
    filter_upwards [hreprod] with p hp
    refine (hp j).congr_fun fun m ↦ ?_
    rw [mul_comm]; congr 1; exact tsum_congr fun l ↦ mul_comm _ _
  have hS₂_K : HasCovariationDensity ℱ P T (S₂ j) K (fun _ _ ↦ 0) :=
    hS₂_Wf_zero j hK hK₂ hK_Wf
  have hraw := hS₁'_K.add_left hS₂_K
  exact hraw.congr_ae (hB₀_bd j).1.stronglyAdapted hK.stronglyAdapted
    (fun t ↦ (hB₀_ae j t).symm) (fun _ ↦ EventuallyEq.rfl)
    (hy_sp j) (fun s ω hs ↦ hy_0 s ω j hs) (.of_forall fun _ ↦ by simp)

private lemma represent_single_martingale {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ₀ : Filtration ℝ≥0 mΩ₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {T : ℝ≥0}
    {B B₀ : ℕ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ}
    (hB : IsCylindricalPreBrownian (nullFiltration ℱ₀ P₀) B (nullMeasure P₀))
    (hB_cont : ∀ j ω, Continuous (fun t ↦ B j t ω))
    (hB_agree : ∀ j, ∀ᵐ ω ∂(nullMeasure P₀), ∀ t ≤ T, B j t ω = B₀ j t ω)
    (hB₀_froz : ∀ j t, B₀ j t = B₀ j (min t T))
    {Xc : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ}
    {y : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℕ → ℝ}
    (hy_sp : ∀ j, IsStronglyPredictable (nullFiltration ℱ₀ P₀) (fun s ω ↦ y s ω j))
    (hy_0 : ∀ s ω j, T < s → y s ω j = 0)
    (hy_sq : ∀ s ω, Summable fun j ↦ y s ω j ^ 2)
    (hy_int : Integrable (fun p : ℝ≥0 × NullMeasurableSpace Ω₀ P₀ ↦ ∑' j, y p.1 p.2 j ^ 2)
      ((timeMeasure T).prod (nullMeasure P₀)))
    (hXc_bd : HasBracketDensity (nullFiltration ℱ₀ P₀) (nullMeasure P₀) T Xc
      (fun s ω ↦ ∑' j, y s ω j ^ 2))
    (hB₀_Xc : ∀ j, HasCovariationDensity (nullFiltration ℱ₀ P₀) (nullMeasure P₀) T
      (B₀ j) Xc (fun s ω ↦ y s ω j)) :
    let ℱ := nullFiltration ℱ₀ P₀
    let P := nullMeasure P₀
    let e := Equiv.natSumNatEquivNat
    let β : ℕ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ := fun k ↦ B (e (Sum.inl k))
    let w : ℕ → ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ := fun k ↦ B (e (Sum.inr k))
    let y₁ : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℕ → ℝ := fun s ω k ↦ y s ω (e (Sum.inl k))
    let y₂ : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℕ → ℝ := fun s ω k ↦ y s ω (e (Sum.inr k))
    ∃ I₁ I₂ : ℝ≥0 → NullMeasurableSpace Ω₀ P₀ → ℝ,
      IsCylindricalWienerIntegral ℱ P T β y₁ I₁ ∧
      IsCylindricalWienerIntegral ℱ P T w y₂ I₂ ∧
      ∀ t : ℝ≥0, Xc t =ᵐ[P] fun ω ↦ I₁ t ω + I₂ t ω := by
  intro ℱ P e β w y₁ y₂
  let Ω' := NullMeasurableSpace Ω₀ P₀
  let μ := (timeMeasure T).prod P
  have hβ : IsCylindricalPreBrownian ℱ β P :=
    hB.comp_injective (e.injective.comp Sum.inl_injective)
  have hw : IsCylindricalPreBrownian ℱ w P :=
    hB.comp_injective (e.injective.comp Sum.inr_injective)
  have hy_k_int (j : ℕ) : Integrable (fun p : ℝ≥0 × Ω' ↦ y p.1 p.2 j ^ 2) μ := by
    refine hy_int.mono' (((hy_sp j).pow 2).mono ℱ.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hy_sq s ω).le_tsum j fun _ _ ↦ sq_nonneg _
  have hy_split (s : ℝ≥0) (ω : Ω') :
      (Summable fun k ↦ y₁ s ω k ^ 2) ∧ (Summable fun k ↦ y₂ s ω k ^ 2) ∧
        (∑' k, y₁ s ω k ^ 2) + (∑' k, y₂ s ω k ^ 2) = ∑' j, y s ω j ^ 2 := by
    have hsum_sum : Summable fun x : ℕ ⊕ ℕ ↦ y s ω (e x) ^ 2 :=
      (Equiv.summable_iff e).mpr (hy_sq s ω)
    have h1 : Summable fun k ↦ y₁ s ω k ^ 2 := hsum_sum.comp_injective Sum.inl_injective
    have h2 : Summable fun k ↦ y₂ s ω k ^ 2 := hsum_sum.comp_injective Sum.inr_injective
    refine ⟨h1, h2, ?_⟩
    rw [← Equiv.tsum_eq e (fun j ↦ y s ω j ^ 2)]
    exact (Summable.tsum_sum (f := fun x : ℕ ⊕ ℕ ↦ y s ω (e x) ^ 2) h1 h2).symm
  have hy₁_sum : Summable fun k ↦ ∫ p : ℝ≥0 × Ω', y₁ p.1 p.2 k ^ 2 ∂μ := by
    refine summable_of_sum_range_le (c := ∫ p : ℝ≥0 × Ω', ∑' j, y p.1 p.2 j ^ 2 ∂μ)
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun M ↦ ?_
    rw [← integral_finsetSum (range M) fun k _ ↦ hy_k_int (e (Sum.inl k))]
    refine integral_mono (integrable_finsetSum (range M) fun k _ ↦ hy_k_int (e (Sum.inl k)))
      hy_int fun ⟨s, ω⟩ ↦ ?_
    have h1 := ((hy_split s ω).1.sum_le_tsum (range M) fun _ _ ↦ sq_nonneg _)
    have h2 : 0 ≤ ∑' k, y₂ s ω k ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    linarith [(hy_split s ω).2.2]
  have hy₂_sum : Summable fun k ↦ ∫ p : ℝ≥0 × Ω', y₂ p.1 p.2 k ^ 2 ∂μ := by
    refine summable_of_sum_range_le (c := ∫ p : ℝ≥0 × Ω', ∑' j, y p.1 p.2 j ^ 2 ∂μ)
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun M ↦ ?_
    rw [← integral_finsetSum (range M) fun k _ ↦ hy_k_int (e (Sum.inr k))]
    refine integral_mono (integrable_finsetSum (range M) fun k _ ↦ hy_k_int (e (Sum.inr k)))
      hy_int fun ⟨s, ω⟩ ↦ ?_
    have h2 := ((hy_split s ω).2.1.sum_le_tsum (range M) fun _ _ ↦ sq_nonneg _)
    have h1 : 0 ≤ ∑' k, y₁ s ω k ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    linarith [(hy_split s ω).2.2]
  obtain ⟨I₁, hI₁_w, hI₁_bd, _, hI₁_cov⟩ :=
    exists_isCylindricalWienerIntegral_of_predictable hβ (fun k ↦ .of_forall (hB_cont _))
      (fun k ↦ hy_sp _) (fun k s ω hs ↦ hy_0 s ω _ hs) (fun k ↦ hy_k_int _) hy₁_sum
  obtain ⟨I₂, hI₂_w, hI₂_bd, _, hI₂_cov⟩ :=
    exists_isCylindricalWienerIntegral_of_predictable hw (fun k ↦ .of_forall (hB_cont _))
      (fun k ↦ hy_sp _) (fun k s ω hs ↦ hy_0 s ω _ hs) (fun k ↦ hy_k_int _) hy₂_sum
  have hB_ae_B₀ (j : ℕ) (t : ℝ≥0) : B₀ j t =ᵐ[P] fun ω ↦ B j (min t T) ω := by
    filter_upwards [hB_agree j] with ω hω
    rw [congrFun (hB₀_froz j t) ω, hω (min t T) (min_le_right t T)]
  have hB_Xc (j : ℕ) :
      HasCovariationDensity ℱ P T (fun t ω ↦ B j (min t T) ω) Xc (fun s ω ↦ y s ω j) :=
    (hB₀_Xc j).congr_ae
      (fun t ↦ (hB.stronglyAdapted j (min t T)).mono (ℱ.mono (min_le_left t T)))
      hXc_bd.1.stronglyAdapted (hB_ae_B₀ j) (fun _ ↦ EventuallyEq.rfl)
      (hy_sp j) (fun s ω hs ↦ hy_0 s ω j hs) EventuallyEq.rfl
  have hI₁_Xc : HasCovariationDensity ℱ P T I₁ Xc (fun s ω ↦ ∑' k, y₁ s ω k ^ 2) := by
    refine hI₁_cov Xc (fun k s ω ↦ y₁ s ω k) (fun s ω ↦ ∑' j, y s ω j ^ 2)
      (fun s ω ↦ ∑' k, y₁ s ω k ^ 2) hXc_bd.1 hXc_bd.2.2.2.1 (fun k ↦ hB_Xc _)
      (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) hy_int (fun k s ω ↦ ?_)
      (hy₁_sum.congr fun k ↦ integral_congr_ae (.of_forall fun p ↦ by
        dsimp only [y₁]; rw [← sq, abs_of_nonneg (sq_nonneg _)]))
      (hI₁_bd.2.2.2.2.2.1) (hI₁_bd.2.2.2.2.2.2.2.1)
      (.of_forall fun ⟨s, ω⟩ ↦ by
        simpa only [y₁, ← sq] using (hy_split s ω).1.hasSum)
    by_cases hs : s ≤ T
    · simp only [hs, ↓reduceIte, one_mul]
      exact (hy_sq s ω).le_tsum (e (Sum.inl k)) fun _ _ ↦ sq_nonneg _
    · simp [y₁, hy_0 s ω _ (lt_of_not_ge hs)]
  have hI₂_Xc : HasCovariationDensity ℱ P T I₂ Xc (fun s ω ↦ ∑' k, y₂ s ω k ^ 2) := by
    refine hI₂_cov Xc (fun k s ω ↦ y₂ s ω k) (fun s ω ↦ ∑' j, y s ω j ^ 2)
      (fun s ω ↦ ∑' k, y₂ s ω k ^ 2) hXc_bd.1 hXc_bd.2.2.2.1 (fun k ↦ hB_Xc _)
      (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) hy_int (fun k s ω ↦ ?_)
      (hy₂_sum.congr fun k ↦ integral_congr_ae (.of_forall fun p ↦ by
        dsimp only [y₂]; rw [← sq, abs_of_nonneg (sq_nonneg _)]))
      (hI₂_bd.2.2.2.2.2.1) (hI₂_bd.2.2.2.2.2.2.2.1)
      (.of_forall fun ⟨s, ω⟩ ↦ by
        simpa only [y₂, ← sq] using (hy_split s ω).2.1.hasSum)
    by_cases hs : s ≤ T
    · simp only [hs, ↓reduceIte, one_mul]
      exact (hy_sq s ω).le_tsum (e (Sum.inr k)) fun _ _ ↦ sq_nonneg _
    · simp [y₂, hy_0 s ω _ (lt_of_not_ge hs)]
  have hw_I₁ (l : ℕ) :
      HasCovariationDensity ℱ P T (fun t ω ↦ w l (min t T) ω) I₁ (fun _ _ ↦ 0) := by
    have hwl_mart : Martingale (fun t ω ↦ w l (min t T) ω) ℱ P :=
      martingale_frozen (hw.isFilteredPreBrownianReal l).martingale T
    have hwl_L2 (t : ℝ≥0) : MemLp (fun ω ↦ w l (min t T) ω) 2 P :=
      (hw.isFilteredPreBrownianReal l).toIsPreBrownianReal.memLp_eval (p := 2) _ (by norm_num)
    have hβ_w (k : ℕ) :
        HasCovariationDensity ℱ P T (fun t ω ↦ β k (min t T) ω) (fun t ω ↦ w l (min t T) ω)
          (fun _ _ ↦ 0) := by
      have hne : e (Sum.inl k) ≠ e (Sum.inr l) := fun h ↦ Sum.inl_ne_inr (e.injective h)
      obtain ⟨Bf, _, _, hBf_ae, hBf_orth⟩ :=
        exists_frozenCylindricalBrownian (T := T) hB (fun j ↦ .of_forall (hB_cont j))
      have hmul : Martingale (fun t ω ↦ β k (min t T) ω * w l (min t T) ω) ℱ P := by
        refine (hBf_orth (e (Sum.inl k)) (e (Sum.inr l)) hne).congr
          (fun t ↦ ((hB.stronglyAdapted _ (min t T)).mono (ℱ.mono (min_le_left t T))).mul
            ((hB.stronglyAdapted _ (min t T)).mono (ℱ.mono (min_le_left t T)))) fun t ↦ ?_
        filter_upwards [hBf_ae (e (Sum.inl k)) t, hBf_ae (e (Sum.inr l)) t] with ω h1 h2
        exact congrArg₂ (· * ·) h1 h2
      exact hasCovariationDensity_zero_of_martingale_mul hmul
    refine (hI₁_cov (fun t ω ↦ w l (min t T) ω) (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      hwl_mart hwl_L2 hβ_w (fun _ _ ↦ le_rfl) (integrable_zero _ _ _) (fun _ _ _ ↦ by simp)
      (by simp) stronglyMeasurable_const (fun _ _ _ ↦ rfl)
      (.of_forall fun _ ↦ by simpa only [mul_zero] using hasSum_zero)).symm
  have hI₂_I₁ : HasCovariationDensity ℱ P T I₂ I₁ (fun _ _ ↦ 0) :=
    hI₂_cov I₁ (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) hI₁_bd.1 hI₁_bd.2.2.2.1 hw_I₁
      (fun _ _ ↦ le_rfl) (integrable_zero _ _ _) (fun _ _ _ ↦ by simp) (by simp)
      stronglyMeasurable_const (fun _ _ _ ↦ rfl)
      (.of_forall fun _ ↦ by simpa only [mul_zero] using hasSum_zero)
  refine ⟨I₁, I₂, hI₁_w, hI₂_w, fun t ↦ ?_⟩
  have hsq_zero : ∫ ω, (Xc t ω - (I₁ t ω + I₂ t ω)) ^ 2 ∂P = 0 := by
    have hX2 : Integrable (fun ω ↦ Xc t ω ^ 2) P := (hXc_bd.2.2.2.1 t).integrable_sq
    have h12 : Integrable (fun ω ↦ I₁ t ω ^ 2) P := (hI₁_bd.2.2.2.1 t).integrable_sq
    have h22 : Integrable (fun ω ↦ I₂ t ω ^ 2) P := (hI₂_bd.2.2.2.1 t).integrable_sq
    have h21 : Integrable (fun ω ↦ I₂ t ω * I₁ t ω) P :=
      (hI₂_bd.2.2.2.1 t).integrable_mul (hI₁_bd.2.2.2.1 t)
    have h1X : Integrable (fun ω ↦ I₁ t ω * Xc t ω) P :=
      (hI₁_bd.2.2.2.1 t).integrable_mul (hXc_bd.2.2.2.1 t)
    have h2X : Integrable (fun ω ↦ I₂ t ω * Xc t ω) P :=
      (hI₂_bd.2.2.2.1 t).integrable_mul (hXc_bd.2.2.2.1 t)
    have h21_2 : Integrable (fun ω ↦ 2 * (I₂ t ω * I₁ t ω)) P := h21.const_mul 2
    have h1X_2 : Integrable (fun ω ↦ 2 * (I₁ t ω * Xc t ω)) P := h1X.const_mul 2
    have h2X_2 : Integrable (fun ω ↦ 2 * (I₂ t ω * Xc t ω)) P := h2X.const_mul 2
    have ha1 : Integrable (fun ω ↦ Xc t ω ^ 2 + I₁ t ω ^ 2) P := hX2.add h12
    have ha2 : Integrable (fun ω ↦ (Xc t ω ^ 2 + I₁ t ω ^ 2) + I₂ t ω ^ 2) P := ha1.add h22
    have ha3 : Integrable (fun ω ↦ ((Xc t ω ^ 2 + I₁ t ω ^ 2) + I₂ t ω ^ 2) +
        2 * (I₂ t ω * I₁ t ω)) P := ha2.add h21_2
    have ha4 : Integrable (fun ω ↦ (((Xc t ω ^ 2 + I₁ t ω ^ 2) + I₂ t ω ^ 2) +
        2 * (I₂ t ω * I₁ t ω)) - 2 * (I₁ t ω * Xc t ω)) P := ha3.sub h1X_2
    have hexp : (fun ω ↦ (Xc t ω - (I₁ t ω + I₂ t ω)) ^ 2) =
        fun ω ↦ (((((Xc t ω ^ 2 + I₁ t ω ^ 2) + I₂ t ω ^ 2) + 2 * (I₂ t ω * I₁ t ω)) -
          2 * (I₁ t ω * Xc t ω)) - 2 * (I₂ t ω * Xc t ω)) := by ext ω; ring
    rw [hexp, integral_sub ha4 h2X_2, integral_sub ha3 h1X_2, integral_add ha2 h21_2,
      integral_add ha1 h22, integral_add hX2 h12, integral_const_mul, integral_const_mul,
      integral_const_mul,
      hXc_bd.integral_sq_eq t, hI₁_bd.integral_sq_eq t, hI₂_bd.integral_sq_eq t,
      hI₂_I₁.integral_mul_eq hI₂_bd.2.2.2.1 hI₁_bd.2.2.2.1 (.of_forall hI₂_bd.2.1) t,
      hI₁_Xc.integral_mul_eq hI₁_bd.2.2.2.1 hXc_bd.2.2.2.1 (.of_forall hI₁_bd.2.1) t,
      hI₂_Xc.integral_mul_eq hI₂_bd.2.2.2.1 hXc_bd.2.2.2.1 (.of_forall hI₂_bd.2.1) t]
    have hadd_int : ∫ ω, (∫ r in Set.Ioc 0 t, (∑' j, y r ω j ^ 2) ∂nnvolume) ∂P =
        (∫ ω, (∫ r in Set.Ioc 0 t, (∑' k, y₁ r ω k ^ 2) ∂nnvolume) ∂P) +
        (∫ ω, (∫ r in Set.Ioc 0 t, (∑' k, y₂ r ω k ^ 2) ∂nnvolume) ∂P) := by
      have hi1 := integrable_Ioc_of_integrable_prod hI₁_bd.2.2.2.2.2.2.2.1
        hI₁_bd.2.2.2.2.2.2.2.2.1 t
      have hi2 := integrable_Ioc_of_integrable_prod hI₂_bd.2.2.2.2.2.2.2.1
        hI₂_bd.2.2.2.2.2.2.2.2.1 t
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [(hI₁_bd.2.2.2.2.2.2.2.2.1.swap).prod_right_ae,
        (hI₂_bd.2.2.2.2.2.2.2.2.1.swap).prod_right_ae] with ω h1 h2
      rw [timeMeasure_eq_nnvolume_restrict] at h1 h2
      have hres : nnvolume.restrict (Set.Ioc 0 (min t T)) ≤ nnvolume.restrict (Set.Ioc 0 T) :=
        Measure.restrict_mono (Set.Ioc_subset_Ioc_right (min_le_right t T)) le_rfl
      have h1' : IntegrableOn (fun r ↦ ∑' k, y₁ r ω k ^ 2) (Set.Ioc 0 (min t T)) nnvolume :=
        h1.mono_measure hres
      have h2' : IntegrableOn (fun r ↦ ∑' k, y₂ r ω k ^ 2) (Set.Ioc 0 (min t T)) nnvolume :=
        h2.mono_measure hres
      rw [integral_Ioc_eq_of_eq_zero_gt hXc_bd.2.2.2.2.2.2.2.1 t ω,
        integral_Ioc_eq_of_eq_zero_gt hI₁_bd.2.2.2.2.2.2.2.1 t ω,
        integral_Ioc_eq_of_eq_zero_gt hI₂_bd.2.2.2.2.2.2.2.1 t ω,
        ← integral_add h1' h2']
      exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ((hy_split r ω).2.2).symm
    rw [hadd_int]
    simp only [integral_zero]
    ring
  have hmem_diff : MemLp (fun ω ↦ Xc t ω - (I₁ t ω + I₂ t ω)) 2 P :=
    (hXc_bd.2.2.2.1 t).sub ((hI₁_bd.2.2.2.1 t).add (hI₂_bd.2.2.2.1 t))
  have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    hmem_diff.integrable_sq).mp hsq_zero
  exact hae_sq.mono fun ω hω ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

end BrownianSynthesis

/-! ### 4. Main cylindrical martingale representation theorem -/

section MainRepresentation

private lemma martingale_comp_fst_nullProd {Ω Ω_W : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ_W : MeasurableSpace Ω_W] {ℱ : Filtration ℝ≥0 mΩ} {ℱ_W : Filtration ℝ≥0 mΩ_W}
    {P : Measure Ω} {P_W : Measure Ω_W} [IsProbabilityMeasure P] [IsProbabilityMeasure P_W]
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P) :
    Martingale
      (fun t (p : NullMeasurableSpace (Ω × Ω_W) (P.prod P_W)) ↦ X t (fromNullMeasurable p).1)
      (nullProdFiltration ℱ ℱ_W P P_W) (nullProdMeasure P P_W) := by
  let π : NullMeasurableSpace (Ω × Ω_W) (P.prod P_W) → Ω := fun p ↦ (fromNullMeasurable p).1
  have hmp : MeasurePreserving π (nullProdMeasure P P_W) P :=
    measurePreserving_fst_prod_completion P P_W
  have hcomap : ∀ t, (ℱ t).comap π ≤ nullProdFiltration ℱ ℱ_W P P_W t :=
    comap_fst_le_nullProdFiltration ℱ ℱ_W P P_W
  refine ⟨fun t ↦ ((hX.stronglyAdapted t).comp_measurable (comap_measurable π)).mono (hcomap t),
    fun s t hst ↦ ?_⟩
  exact (condExp_comp_fst_prod_nullAugment ℱ ℱ_W P P_W (hX.integrable t)).trans
    (hmp.quasiMeasurePreserving.ae_eq_comp (hX.condExp_ae_eq hst))

/-- **General Cylindrical Martingale Representation Theorem** (Da Prato–Zabczyk / Konno–Shiga):
given a countable family of continuous $L^2$ `ℱ`-martingales `M n` on `(Ω, ℱ, P)` (frozen at `T`)
whose pairwise covariation densities are given by two-channel strongly predictable `ℓ²`-integrable
coefficients `(Φ₁ n, Φ₂ n)`, there exists a nontrivial null-augmented product filtered extension
`(Ω', ℱ', P', π)` carrying mutually independent pathwise-continuous cylindrical Brownian motions
`(β, w)` that simultaneously represent every continuous $L^2$ martingale `X` whose two-channel
covariation density `(Ψ₁, Ψ₂)` lies in the pointwise `ℓ²`-closure of `{(Φ₁ n, Φ₂ n)}`. -/
theorem exists_cylindricalMartingaleRepresentation
    {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0}
    {M : ℕ → ℝ≥0 → Ω → ℝ} {Φ₁ Φ₂ : ℕ → ℝ≥0 → Ω → ℕ → ℝ}
    (hM_mart : ∀ n, Martingale (M n) ℱ P)
    (hM_cont : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t ↦ M n t ω))
    (hM_0 : ∀ n, M n 0 =ᵐ[P] 0)
    (hM_mem : ∀ n t, MemLp (M n t) 2 P)
    (hM_froz : ∀ n t, M n t =ᵐ[P] M n (min t T))
    (hΦ₁_sp : ∀ n k, IsStronglyPredictable ℱ (fun s ω ↦ Φ₁ n s ω k))
    (hΦ₂_sp : ∀ n k, IsStronglyPredictable ℱ (fun s ω ↦ Φ₂ n s ω k))
    (hΦ₁_0 : ∀ n s ω k, T < s → Φ₁ n s ω k = 0)
    (hΦ₂_0 : ∀ n s ω k, T < s → Φ₂ n s ω k = 0)
    (hΦ₁_sq : ∀ n s ω, Summable fun k ↦ Φ₁ n s ω k ^ 2)
    (hΦ₂_sq : ∀ n s ω, Summable fun k ↦ Φ₂ n s ω k ^ 2)
    (hΦ₁_int : ∀ n, Integrable (fun p : ℝ≥0 × Ω ↦ ∑' k, Φ₁ n p.1 p.2 k ^ 2)
      ((timeMeasure T).prod P))
    (hΦ₂_int : ∀ n, Integrable (fun p : ℝ≥0 × Ω ↦ ∑' k, Φ₂ n p.1 p.2 k ^ 2)
      ((timeMeasure T).prod P))
    (hM_cov : ∀ m n, Martingale (fun t ω ↦ M m t ω * M n t ω -
      ∫ r in Set.Ioc 0 t,
        ((∑' k, Φ₁ m r ω k * Φ₁ n r ω k) + (∑' k, Φ₂ m r ω k * Φ₂ n r ω k)) ∂nnvolume) ℱ P) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (ℱ' : Filtration ℝ≥0 mΩ') (P' : @Measure Ω' mΩ')
      (π : Ω' → Ω) (β w : ℕ → ℝ≥0 → Ω' → ℝ),
      Nontrivial Ω' ∧ @IsProbabilityMeasure Ω' mΩ' P' ∧ MeasurePreserving π P' P ∧
      (∀ t : ℝ≥0, (ℱ t).comap π ≤ ℱ' t) ∧
      @IsCylindricalPreBrownian Ω' (ℕ ⊕ ℕ) mΩ' ℱ' (Sum.elim β w) P' ∧
      (∀ k ω', Continuous (fun t ↦ β k t ω') ∧ Continuous (fun t ↦ w k t ω')) ∧
      ∀ (X : ℝ≥0 → Ω → ℝ) (Ψ₁ Ψ₂ : ℝ≥0 → Ω → ℕ → ℝ),
        Martingale X ℱ P → (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) → (X 0 =ᵐ[P] 0) →
        (∀ t, MemLp (X t) 2 P) → (∀ t, X t =ᵐ[P] X (min t T)) →
        (∀ k, IsStronglyPredictable ℱ (fun s ω ↦ Ψ₁ s ω k)) →
        (∀ k, IsStronglyPredictable ℱ (fun s ω ↦ Ψ₂ s ω k)) →
        (∀ s ω k, T < s → Ψ₁ s ω k = 0) →
        (∀ s ω k, T < s → Ψ₂ s ω k = 0) →
        (∀ s ω, Summable fun k ↦ Ψ₁ s ω k ^ 2) →
        (∀ s ω, Summable fun k ↦ Ψ₂ s ω k ^ 2) →
        Integrable (fun p : ℝ≥0 × Ω ↦ ∑' k, Ψ₁ p.1 p.2 k ^ 2) ((timeMeasure T).prod P) →
        Integrable (fun p : ℝ≥0 × Ω ↦ ∑' k, Ψ₂ p.1 p.2 k ^ 2) ((timeMeasure T).prod P) →
        Martingale (fun t ω ↦ X t ω ^ 2 -
          ∫ r in Set.Ioc 0 t,
            ((∑' k, Ψ₁ r ω k ^ 2) + (∑' k, Ψ₂ r ω k ^ 2)) ∂nnvolume) ℱ P →
        (∀ m, Martingale (fun t ω ↦ M m t ω * X t ω -
          ∫ r in Set.Ioc 0 t,
            ((∑' k, Φ₁ m r ω k * Ψ₁ r ω k) + (∑' k, Φ₂ m r ω k * Ψ₂ r ω k)) ∂nnvolume) ℱ P) →
        (∃ seq : ℕ → ℕ, ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
          Tendsto (fun r ↦ (∑' k, (Ψ₁ p.1 p.2 k - Φ₁ (seq r) p.1 p.2 k) ^ 2) +
            (∑' k, (Ψ₂ p.1 p.2 k - Φ₂ (seq r) p.1 p.2 k) ^ 2)) atTop (𝓝 0)) →
        ∃ I₁ I₂ : ℝ≥0 → Ω' → ℝ,
          @IsCylindricalWienerIntegral Ω' mΩ' ℱ' P' T β (fun s ω' k ↦ Ψ₁ s (π ω') k) I₁ ∧
          @IsCylindricalWienerIntegral Ω' mΩ' ℱ' P' T w (fun s ω' k ↦ Ψ₂ s (π ω') k) I₂ ∧
          ∀ t : ℝ≥0, (fun ω' ↦ X t (π ω')) =ᵐ[P'] fun ω' ↦ I₁ t ω' + I₂ t ω' := by
  obtain ⟨Ω_W, mΩ_W, P_W, ℱ_W, Baux, hW_nontriv, hP_W, hBaux, hBaux_cont⟩ :=
    exists_isCylindricalPreBrownian_nat
  let Ω' : Type := NullMeasurableSpace (Ω × Ω_W) (P.prod P_W)
  let ℱ' : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω') := nullProdFiltration ℱ ℱ_W P P_W
  let P' : Measure Ω' := nullProdMeasure P P_W
  let π : Ω' → Ω := fun p ↦ (fromNullMeasurable p).1
  let e := Equiv.natSumNatEquivNat
  have hΩ'_nontriv : Nontrivial Ω' := by
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
    obtain ⟨w₁, w₂, hne⟩ := exists_pair_ne Ω_W
    exact ⟨⟨(ω₀, w₁), (ω₀, w₂), fun h ↦ hne (congrArg Prod.snd h)⟩⟩
  have hmp : MeasurePreserving π P' P := measurePreserving_fst_prod_completion P P_W
  have hmp_prod : MeasurePreserving (Prod.map id π) ((timeMeasure T).prod P')
      ((timeMeasure T).prod P) := (MeasurePreserving.id (timeMeasure T)).prod hmp
  have hcomap : ∀ t, (ℱ t).comap π ≤ ℱ' t := comap_fst_le_nullProdFiltration ℱ ℱ_W P P_W
  let W : ℕ → ℝ≥0 → Ω' → ℝ := fun k t p ↦ Baux k t (fromNullMeasurable p).2
  have hW : IsCylindricalPreBrownian ℱ' W P' :=
    isCylindricalPreBrownian_prod_snd_nullAugment ℱ ℱ_W P P_W hBaux
  have hW_cont (k : ℕ) : ∀ᵐ p ∂P', Continuous (fun t ↦ W k t p) :=
    .of_forall fun p ↦ hBaux_cont k (fromNullMeasurable p).2
  obtain ⟨Wf, hWf_bd, _, hWf_ae, hWf_orth⟩ :=
    exists_frozenCylindricalBrownian (T := T) hW hW_cont
  -- Lift packed coefficients Φ'
  let Φ' : ℕ → ℝ≥0 → Ω' → ℕ → ℝ := fun n s p j ↦ packTwo (Φ₁ n s (π p)) (Φ₂ n s (π p)) j
  have hΦ'_sp (n j : ℕ) : IsStronglyPredictable ℱ' (fun s p ↦ Φ' n s p j) :=
    IsStronglyPredictable.comp_filtration hcomap
      (packTwo_isStronglyPredictable (hΦ₁_sp n) (hΦ₂_sp n) j)
  have hΦ'_0 (n : ℕ) (s : ℝ≥0) (p : Ω') (j : ℕ) (hs : T < s) : Φ' n s p j = 0 := by
    dsimp only [Φ', packTwo]; cases e.symm j <;> simp [hΦ₁_0 n s (π p) _ hs, hΦ₂_0 n s (π p) _ hs]
  have hΦ'_sq (n : ℕ) (s : ℝ≥0) (p : Ω') : Summable fun j ↦ Φ' n s p j ^ 2 :=
    (packTwo_summable_sq (hΦ₁_sq n s (π p)) (hΦ₂_sq n s (π p))).1
  have hΦ'_norm (n : ℕ) (s : ℝ≥0) (p : Ω') :
      ∑' j, Φ' n s p j ^ 2 = (∑' k, Φ₁ n s (π p) k ^ 2) + (∑' k, Φ₂ n s (π p) k ^ 2) :=
    (packTwo_summable_sq (hΦ₁_sq n s (π p)) (hΦ₂_sq n s (π p))).2
  have hΦ'_int (n : ℕ) : Integrable (fun q : ℝ≥0 × Ω' ↦ ∑' j, Φ' n q.1 q.2 j ^ 2)
      ((timeMeasure T).prod P') := by
    simp_rw [hΦ'_norm n]
    exact (hmp_prod.integrable_comp_of_integrable (hΦ₁_int n)).add
      (hmp_prod.integrable_comp_of_integrable (hΦ₂_int n))
  -- Lift and clean M n to M' n
  have hM'_step (n : ℕ) := by
    let Mlift : ℝ≥0 → Ω' → ℝ := fun t p ↦ M n t (π p)
    have hMlift_mart : Martingale Mlift ℱ' P' := martingale_comp_fst_nullProd (hM_mart n)
    have hMlift_cont : ∀ᵐ p ∂P', Continuous (fun t ↦ Mlift t p) :=
      hmp.quasiMeasurePreserving.ae (hM_cont n)
    have hMlift_0 : Mlift 0 =ᵐ[P'] 0 := hmp.quasiMeasurePreserving.ae_eq_comp (hM_0 n)
    have hMlift_mem (t : ℝ≥0) : MemLp (Mlift t) 2 P' :=
      (hM_mem n t).comp_measurePreserving hmp
    have hMlift_froz (t : ℝ≥0) : Mlift t =ᵐ[P'] Mlift (min t T) :=
      hmp.quasiMeasurePreserving.ae_eq_comp (hM_froz n t)
    have hMlift_sq : Martingale
        (fun t p ↦ Mlift t p ^ 2 - ∫ r in Set.Ioc 0 t, (∑' j, Φ' n r p j ^ 2) ∂nnvolume) ℱ' P' := by
      have h := martingale_comp_fst_nullProd (ℱ_W := ℱ_W) (P_W := P_W) (hM_cov n n)
      have heq : (fun t (p : Ω') ↦ Mlift t p ^ 2 -
            ∫ r in Set.Ioc 0 t, (∑' j, Φ' n r p j ^ 2) ∂nnvolume) =
          fun t p ↦ M n t (π p) * M n t (π p) -
            ∫ r in Set.Ioc 0 t,
              ((∑' k, Φ₁ n r (π p) k * Φ₁ n r (π p) k) +
                (∑' k, Φ₂ n r (π p) k * Φ₂ n r (π p) k)) ∂nnvolume := by
        ext t p
        dsimp only [Mlift]
        rw [sq]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
        rw [hΦ'_norm n r p]
        simp only [sq]
      rwa [heq]
    have hΦ'_sq_sp (j : ℕ) : IsStronglyPredictable ℱ' (fun s p ↦ Φ' n s p j ^ 2) :=
      (hΦ'_sp n j).pow 2
    exact cleanBracketMartingale hMlift_mart hMlift_cont hMlift_0 hMlift_mem hMlift_froz
      (isStronglyPredictable_tsum_nonneg hΦ'_sq_sp fun _ _ _ ↦ sq_nonneg _)
      (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      (fun s p hs ↦ by simp [hΦ'_0 n s p _ hs]) (hΦ'_int n) hMlift_sq
  choose M' hM'_bd _ _ hM'_ae using hM'_step
  have hM'_cov (m n : ℕ) : HasCovariationDensity ℱ' P' T (M' m) (M' n)
      (fun s p ↦ ∑' j, Φ' m s p j * Φ' n s p j) := by
    have hc_sp : IsStronglyPredictable ℱ' (fun s p ↦ ∑' j, Φ' m s p j * Φ' n s p j) :=
      isStronglyPredictable_tsum_mul_of_sq (hΦ'_sp m) (hΦ'_sp n) (hΦ'_sq m) (hΦ'_sq n)
    have hc_int : Integrable (fun q : ℝ≥0 × Ω' ↦ ∑' j, Φ' m q.1 q.2 j * Φ' n q.1 q.2 j)
        ((timeMeasure T).prod P') := by
      refine (((hΦ'_int m).add (hΦ'_int n)).div_const 2).mono'
        (hc_sp.mono ℱ'.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨s, p⟩ ↦ ?_)
      rw [Real.norm_eq_abs]
      have hcs := tsum_abs_mul_le_sqrt (hΦ'_sq m s p) (hΦ'_sq n s p)
      have habs : |∑' j, Φ' m s p j * Φ' n s p j| ≤ ∑' j, |Φ' m s p j * Φ' n s p j| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun j ↦ Φ' m s p j * Φ' n s p j)
            (by simpa only [Real.norm_eq_abs] using
              summable_abs_mul_of_sq (hΦ'_sq m s p) (hΦ'_sq n s p))
      have hnn1 : 0 ≤ ∑' j, Φ' m s p j ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
      have hnn2 : 0 ≤ ∑' j, Φ' n s p j ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (Real.sqrt (∑' j, Φ' m s p j ^ 2) - Real.sqrt (∑' j, Φ' n s p j ^ 2)),
        Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
    have hraw : Martingale (fun t p ↦ M m t (π p) * M n t (π p) -
        ∫ r in Set.Ioc 0 t, (∑' j, Φ' m r p j * Φ' n r p j) ∂nnvolume) ℱ' P' := by
      have h := martingale_comp_fst_nullProd (ℱ_W := ℱ_W) (P_W := P_W) (hM_cov m n)
      have heq : (fun t p ↦ M m t (π p) * M n t (π p) -
            ∫ r in Set.Ioc 0 t, (∑' j, Φ' m r p j * Φ' n r p j) ∂nnvolume) =
          fun t p ↦ M m t (π p) * M n t (π p) - ∫ r in Set.Ioc 0 t,
            ((∑' k, Φ₁ m r (π p) k * Φ₁ n r (π p) k) +
              (∑' k, Φ₂ m r (π p) k * Φ₂ n r (π p) k)) ∂nnvolume := by
        ext t p; congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
        exact packTwo_tsum_mul (hΦ₁_sq m r (π p)) (hΦ₂_sq m r (π p))
          (hΦ₁_sq n r (π p)) (hΦ₂_sq n r (π p))
      rwa [heq]
    have hraw_cov : HasCovariationDensity ℱ' P' T (fun t p ↦ M m t (π p)) (fun t p ↦ M n t (π p))
        (fun s p ↦ ∑' j, Φ' m s p j * Φ' n s p j) :=
      ⟨hc_sp, fun s p hs ↦ by simp [fun j ↦ hΦ'_0 m s p j hs], hc_int, hraw⟩
    exact hraw_cov.congr_ae (hM'_bd m).1.stronglyAdapted (hM'_bd n).1.stronglyAdapted
      (fun t ↦ (hM'_ae m t).symm) (fun t ↦ (hM'_ae n t).symm)
      hc_sp (fun s p hs ↦ by simp [fun j ↦ hΦ'_0 m s p j hs]) EventuallyEq.rfl
  have hM'_Wf (m l : ℕ) : Martingale (fun t p ↦ M' m t p * Wf l t p) ℱ' P' := by
    have hWf_base : Martingale (fun t ω₂ ↦ Baux l (min t T) ω₂) ℱ_W P_W :=
      martingale_frozen (hBaux.isFilteredPreBrownianReal l).martingale T
    have hWf_L2 (t : ℝ≥0) : MemLp (fun ω₂ ↦ Baux l (min t T) ω₂) 2 P_W :=
      (hBaux.isFilteredPreBrownianReal l).toIsPreBrownianReal.memLp_eval (p := 2) _ (by norm_num)
    have hprod := martingale_mul_prod_fst_snd (hM_mart m) hWf_base (hM_mem m) hWf_L2
    refine hprod.congr
      (fun t ↦ ((hM'_bd m).1.stronglyAdapted t).mul ((hWf_bd l).1.stronglyAdapted t)) fun t ↦ ?_
    filter_upwards [hM'_ae m t, hWf_ae l t] with p h1 h2
    rw [h1, h2]
  obtain ⟨B₀, hB₀_bd, hB₀_orth, hB₀_cov⟩ :=
    exists_orthonormalBrownianOnHorizon hΦ'_sp hΦ'_0 hΦ'_sq hΦ'_int hM'_bd hM'_cov
      hW hW_cont hWf_bd hWf_ae hWf_orth hM'_Wf
  obtain ⟨B, hB, hB_cont, _, hB_agree⟩ :=
    exists_cylindricalBrownian_extend_past_horizon hB₀_bd hB₀_orth hW hW_cont
  let β : ℕ → ℝ≥0 → Ω' → ℝ := fun k ↦ B (e (Sum.inl k))
  let w : ℕ → ℝ≥0 → Ω' → ℝ := fun k ↦ B (e (Sum.inr k))
  have hβw_cbm : IsCylindricalPreBrownian ℱ' (Sum.elim β w) P' := by
    have heq : Sum.elim β w = fun x ↦ B (e x) := by ext x t p; cases x <;> rfl
    rw [heq]; exact hB.comp_equiv e
  refine ⟨Ω', inferInstance, ℱ', P', π, β, w, hΩ'_nontriv, inferInstance, hmp, hcomap,
    hβw_cbm, fun k p ↦ ⟨hB_cont _ p, hB_cont _ p⟩, ?_⟩
  intro X Ψ₁ Ψ₂ hX_mart hX_cont hX_0 hX_mem hX_froz hΨ₁_sp hΨ₂_sp hΨ₁_0 hΨ₂_0 hΨ₁_sq hΨ₂_sq
    hΨ₁_int hΨ₂_int hX_sq hMX_cov happrox
  let y : ℝ≥0 → Ω' → ℕ → ℝ := fun s p j ↦ packTwo (Ψ₁ s (π p)) (Ψ₂ s (π p)) j
  have hy_sp (j : ℕ) : IsStronglyPredictable ℱ' (fun s p ↦ y s p j) :=
    IsStronglyPredictable.comp_filtration hcomap (packTwo_isStronglyPredictable hΨ₁_sp hΨ₂_sp j)
  have hy_0 (s : ℝ≥0) (p : Ω') (j : ℕ) (hs : T < s) : y s p j = 0 := by
    dsimp only [y, packTwo]; cases e.symm j <;> simp [hΨ₁_0 s (π p) _ hs, hΨ₂_0 s (π p) _ hs]
  have hy_sq (s : ℝ≥0) (p : Ω') : Summable fun j ↦ y s p j ^ 2 :=
    (packTwo_summable_sq (hΨ₁_sq s (π p)) (hΨ₂_sq s (π p))).1
  have hy_norm (s : ℝ≥0) (p : Ω') :
      ∑' j, y s p j ^ 2 = (∑' k, Ψ₁ s (π p) k ^ 2) + (∑' k, Ψ₂ s (π p) k ^ 2) :=
    (packTwo_summable_sq (hΨ₁_sq s (π p)) (hΨ₂_sq s (π p))).2
  have hy_int : Integrable (fun q : ℝ≥0 × Ω' ↦ ∑' j, y q.1 q.2 j ^ 2)
      ((timeMeasure T).prod P') := by
    simp_rw [hy_norm]
    exact (hmp_prod.integrable_comp_of_integrable hΨ₁_int).add
      (hmp_prod.integrable_comp_of_integrable hΨ₂_int)
  let Xlift : ℝ≥0 → Ω' → ℝ := fun t p ↦ X t (π p)
  have hXlift_sq : Martingale
      (fun t p ↦ Xlift t p ^ 2 - ∫ r in Set.Ioc 0 t, (∑' j, y r p j ^ 2) ∂nnvolume) ℱ' P' := by
    have h := martingale_comp_fst_nullProd (ℱ_W := ℱ_W) (P_W := P_W) hX_sq
    have heq : (fun t (p : Ω') ↦ Xlift t p ^ 2 -
          ∫ r in Set.Ioc 0 t, (∑' j, y r p j ^ 2) ∂nnvolume) =
        fun t p ↦ X t (π p) ^ 2 - ∫ r in Set.Ioc 0 t,
          ((∑' k, Ψ₁ r (π p) k ^ 2) + (∑' k, Ψ₂ r (π p) k ^ 2)) ∂nnvolume := by
      ext t p; dsimp only [Xlift]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ hy_norm r p
    rwa [heq]
  have hy_sq_sp (j : ℕ) : IsStronglyPredictable ℱ' (fun s p ↦ y s p j ^ 2) := (hy_sp j).pow 2
  obtain ⟨Xc, hXc_bd, _, _, hXc_ae⟩ := cleanBracketMartingale
    (martingale_comp_fst_nullProd hX_mart) (hmp.quasiMeasurePreserving.ae hX_cont)
    (hmp.quasiMeasurePreserving.ae_eq_comp hX_0) (fun t ↦ (hX_mem t).comp_measurePreserving hmp)
    (fun t ↦ hmp.quasiMeasurePreserving.ae_eq_comp (hX_froz t))
    (isStronglyPredictable_tsum_nonneg hy_sq_sp fun _ _ _ ↦ sq_nonneg _)
    (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
    (fun s p hs ↦ by simp [hy_0 s p _ hs]) hy_int hXlift_sq
  have hM'_Xc (m : ℕ) : HasCovariationDensity ℱ' P' T (M' m) Xc
      (fun s p ↦ ∑' j, Φ' m s p j * y s p j) := by
    have hc_sp : IsStronglyPredictable ℱ' (fun s p ↦ ∑' j, Φ' m s p j * y s p j) :=
      isStronglyPredictable_tsum_mul_of_sq (hΦ'_sp m) hy_sp (hΦ'_sq m) hy_sq
    have hc_int : Integrable (fun q : ℝ≥0 × Ω' ↦ ∑' j, Φ' m q.1 q.2 j * y q.1 q.2 j)
        ((timeMeasure T).prod P') := by
      refine (((hΦ'_int m).add hy_int).div_const 2).mono'
        (hc_sp.mono ℱ'.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨s, p⟩ ↦ ?_)
      rw [Real.norm_eq_abs]
      have hcs := tsum_abs_mul_le_sqrt (hΦ'_sq m s p) (hy_sq s p)
      have habs : |∑' j, Φ' m s p j * y s p j| ≤ ∑' j, |Φ' m s p j * y s p j| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun j ↦ Φ' m s p j * y s p j)
            (by simpa only [Real.norm_eq_abs] using
              summable_abs_mul_of_sq (hΦ'_sq m s p) (hy_sq s p))
      have hnn1 : 0 ≤ ∑' j, Φ' m s p j ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
      have hnn2 : 0 ≤ ∑' j, y s p j ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (Real.sqrt (∑' j, Φ' m s p j ^ 2) - Real.sqrt (∑' j, y s p j ^ 2)),
        Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
    have hraw : Martingale (fun t p ↦ M m t (π p) * X t (π p) -
        ∫ r in Set.Ioc 0 t, (∑' j, Φ' m r p j * y r p j) ∂nnvolume) ℱ' P' := by
      have h := martingale_comp_fst_nullProd (ℱ_W := ℱ_W) (P_W := P_W) (hMX_cov m)
      have heq : (fun t p ↦ M m t (π p) * X t (π p) -
            ∫ r in Set.Ioc 0 t, (∑' j, Φ' m r p j * y r p j) ∂nnvolume) =
          fun t p ↦ M m t (π p) * X t (π p) - ∫ r in Set.Ioc 0 t,
            ((∑' k, Φ₁ m r (π p) k * Ψ₁ r (π p) k) +
              (∑' k, Φ₂ m r (π p) k * Ψ₂ r (π p) k)) ∂nnvolume := by
        ext t p; congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
        exact packTwo_tsum_mul (hΦ₁_sq m r (π p)) (hΦ₂_sq m r (π p))
          (hΨ₁_sq r (π p)) (hΨ₂_sq r (π p))
      rwa [heq]
    have hraw_cov : HasCovariationDensity ℱ' P' T (fun t p ↦ M m t (π p)) Xlift
        (fun s p ↦ ∑' j, Φ' m s p j * y s p j) :=
      ⟨hc_sp, fun s p hs ↦ by simp [fun j ↦ hΦ'_0 m s p j hs], hc_int, hraw⟩
    exact hraw_cov.congr_ae (hM'_bd m).1.stronglyAdapted hXc_bd.1.stronglyAdapted
      (fun t ↦ (hM'_ae m t).symm) (fun t ↦ (hXc_ae t).symm)
      hc_sp (fun s p hs ↦ by simp [fun j ↦ hΦ'_0 m s p j hs]) EventuallyEq.rfl
  have hXc_Wf (l : ℕ) : Martingale (fun t p ↦ Xc t p * Wf l t p) ℱ' P' := by
    have hWf_base : Martingale (fun t ω₂ ↦ Baux l (min t T) ω₂) ℱ_W P_W :=
      martingale_frozen (hBaux.isFilteredPreBrownianReal l).martingale T
    have hWf_L2 (t : ℝ≥0) : MemLp (fun ω₂ ↦ Baux l (min t T) ω₂) 2 P_W :=
      (hBaux.isFilteredPreBrownianReal l).toIsPreBrownianReal.memLp_eval (p := 2) _ (by norm_num)
    have hprod := martingale_mul_prod_fst_snd hX_mart hWf_base hX_mem hWf_L2
    refine hprod.congr (fun t ↦ (hXc_bd.1.stronglyAdapted t).mul ((hWf_bd l).1.stronglyAdapted t))
      fun t ↦ ?_
    filter_upwards [hXc_ae t, hWf_ae l t] with p h1 h2
    rw [h1, h2]
  have hreprod : ∀ᵐ q : ℝ≥0 × Ω' ∂((timeMeasure T).prod P'), ∀ j,
      HasSum (fun m ↦ (∑' l, y q.1 q.2 l * gsOrtho (fun r ↦ Φ' r q.1 q.2) m l) *
        gsOrtho (fun r ↦ Φ' r q.1 q.2) m j) (y q.1 q.2 j) := by
    obtain ⟨seq, hseq⟩ := happrox
    have hseq' := hmp_prod.quasiMeasurePreserving.ae hseq
    filter_upwards [hseq'] with ⟨s, p⟩ hsp
    dsimp only [Prod.map_apply, id_eq] at hsp
    have hsp' : Tendsto (fun r ↦ ∑' j, (y s p j - Φ' (seq r) s p j) ^ 2) atTop (𝓝 0) := by
      have heq (r : ℕ) : ∑' j, (y s p j - Φ' (seq r) s p j) ^ 2 =
          (∑' k, (Ψ₁ s (π p) k - Φ₁ (seq r) s (π p) k) ^ 2) +
            (∑' k, (Ψ₂ s (π p) k - Φ₂ (seq r) s (π p) k) ^ 2) := by
        dsimp only [y, Φ']
        simp_rw [packTwo_sub]
        exact (packTwo_summable_sq
          (summable_sub_sq (hΨ₁_sq s (π p)) (hΦ₁_sq (seq r) s (π p)))
          (summable_sub_sq (hΨ₂_sq s (π p)) (hΦ₂_sq (seq r) s (π p)))).2
      simpa only [heq] using hsp
    exact (gsOrtho_closure_reproduce (fun m ↦ hΦ'_sq m s p) (hy_sq s p) hsp').2
  have hB₀_Xc (j : ℕ) : HasCovariationDensity ℱ' P' T (B₀ j) Xc (fun s p ↦ y s p j) :=
    hB₀_cov Xc y hXc_bd.1 hXc_bd.2.2.2.1 hy_sp hy_0 hy_sq hy_int hM'_Xc hXc_Wf hreprod j
  obtain ⟨I₁, I₂, hI₁, hI₂, hrep⟩ := represent_single_martingale hB hB_cont hB_agree
    (fun j ↦ (hB₀_bd j).2.2.2.2.1) hy_sp hy_0 hy_sq hy_int hXc_bd hB₀_Xc
  have hy₁_eq : (fun s p k ↦ y s p (e (Sum.inl k))) = fun s p k ↦ Ψ₁ s (π p) k := by
    ext s p k; simp [y, e, packTwo]
  have hy₂_eq : (fun s p k ↦ y s p (e (Sum.inr k))) = fun s p k ↦ Ψ₂ s (π p) k := by
    ext s p k; simp [y, e, packTwo]
  rw [hy₁_eq] at hI₁
  rw [hy₂_eq] at hI₂
  exact ⟨I₁, I₂, hI₁, hI₂, fun t ↦ (hXc_ae t).symm.trans (hrep t)⟩

end MainRepresentation

end ProbabilityTheory
