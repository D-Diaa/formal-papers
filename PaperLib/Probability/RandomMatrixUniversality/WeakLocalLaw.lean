module

public import PaperLib.Probability.RandomMatrixUniversality.SpectralLattice

/-!
# Weak Local Semicircle Law on the Spectral Lattice

High-probability fluctuation and linear-form bounds on the finite spectral lattice `gridPt`,
base-line stability at `η = max η₀ 4`, vertical continuity induction via
`vertical_grid_continuity_dichotomy`, and the weak local semicircle law (`weak_local_law_on_grid`)
giving uniform bounds `Λ_d, Λ_o ≤ weakScale N δ₁ z` on the entire lattice.
-/

@[expose] public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Weak local semicircle law on the spectral lattice -/

section WeakLocalLaw

/-- Weak local semicircle law error scale
`Φ_weak(N, δ₁, z) = N^(5 δ₁) * (localScale N z + (N * z.im)^(-1/4))`. -/
def weakScale (N : ℕ) (δ₁ : ℝ) (z : ℂ) : ℝ :=
  (N : ℝ) ^ (5 * δ₁) * (localScale N z + ((N : ℝ) * z.im)⁻¹ ^ ((1 : ℝ) / 4))

/-- Definitional expansion of `ProbabilityTheory.weakScale`. -/
theorem weakScale_def (N : ℕ) (δ₁ : ℝ) (z : ℂ) :
    weakScale N δ₁ z =
      (N : ℝ) ^ (5 * δ₁) * (localScale N z + ((N : ℝ) * z.im)⁻¹ ^ ((1 : ℝ) / 4)) := rfl

private lemma weak_rowCol_fluct_prob {N : ℕ} [NeZero N] {c₁ c₂ c₃ ϑ B : ℝ}
    {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    (hW : WignerProdHyp N c₁ c₂ c₃ ϑ B μ) {p : ℕ} (hp : 1 ≤ p) {δ₁ : ℝ}
    {z : ℂ} (hz : 0 < z.im) (i : Fin N) :
    (Measure.pi μ).real {x |
        (∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
          (minorResEntry (hermOfUpper x) z (insert i ∅) k k).im) ≤ (N : ℝ) * 3 ∧
        (N : ℝ) ^ δ₁ * Real.sqrt ((N : ℝ)⁻¹ + 3 / ((N : ℝ) * z.im)) <
          ‖rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x‖} ≤
      fluctMomentConst p (momentBound ϑ B (2 * p)) * (N : ℝ) ^ (-(2 * (p : ℝ) * δ₁)) := by
  have hN1 : 1 ≤ N := NeZero.one_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set A := (N : ℝ)⁻¹ + 3 / ((N : ℝ) * z.im)
  have hApos : 0 < A := by positivity
  set t := (N : ℝ) ^ δ₁ * Real.sqrt A
  have htpos : 0 < t := mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.sqrt_pos.mpr hApos)
  have hbd := measureReal_gt_rowCol_fluct_invDiag_le (μ := μ) hp
    (momentBound_nonneg hW.hϑ hW.hB (2 * p)) hN1 hW.hmean
    (fun q ↦ hW.hlp q (4 * p))
    (fun q ↦ by
      have h := hW.hmom q (2 * p)
      rwa [show 2 * (2 * p) = 4 * p by omega] at h)
    hz (T := ∅) (Finset.notMem_empty i) (A_bd := 3) (t := t) (by norm_num) htpos
  refine hbd.trans_eq ?_
  have htpow : t ^ (2 * p) = (N : ℝ) ^ (2 * (p : ℝ) * δ₁) * A ^ p := by
    rw [show t = (N : ℝ) ^ δ₁ * Real.sqrt A from rfl, mul_pow,
      ← Real.rpow_natCast ((N : ℝ) ^ δ₁), ← Real.rpow_mul hNpos.le,
      pow_mul, Real.sq_sqrt hApos.le]
    congr 2; push_cast; ring
  rw [htpow, mul_div_mul_right _ _ (pow_pos hApos p).ne', div_eq_mul_inv,
    ← Real.rpow_neg hNpos.le]

private lemma weak_rowCol_linear_prob {N : ℕ} [NeZero N] {c₁ c₂ c₃ ϑ B : ℝ}
    {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    (hW : WignerProdHyp N c₁ c₂ c₃ ϑ B μ) {p : ℕ} (hp : 1 ≤ p) {δ₁ : ℝ}
    {z : ℂ} (hz : 0 < z.im) {i j : Fin N} (hij : i ≠ j) :
    (Measure.pi μ).real {x |
        (minorResEntry (hermOfUpper x) z (insert i (∅ : Finset (Fin N))) j j).im ≤ 3 ∧
        (N : ℝ) ^ δ₁ * Real.sqrt (3 / ((N : ℝ) * z.im)) <
          ‖∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
            hermOfUpper x i k * minorResEntry (hermOfUpper x) z (insert i ∅) k j‖} ≤
      ((2 * p : ℝ) ^ (2 * p) * (1 + momentBound ϑ B p) ^ (2 * p)) *
        (N : ℝ) ^ (-(2 * (p : ℝ) * δ₁)) := by
  have hN1 : 1 ≤ N := NeZero.one_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set A := 3 / ((N : ℝ) * z.im)
  have hApos : 0 < A := by positivity
  set t := (N : ℝ) ^ δ₁ * Real.sqrt A
  have htpos : 0 < t := mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.sqrt_pos.mpr hApos)
  have hj : j ∉ insert i (∅ : Finset (Fin N)) := by simp [hij.symm]
  have hbd := measureReal_gt_rowCol_linear_le (μ := μ) hp
    (momentBound_nonneg hW.hϑ hW.hB p) hN1 hW.hmean
    (fun q ↦ hW.hlp q (2 * p)) (fun q ↦ hW.hmom q p)
    hz (T := ∅) hj (A_bd := 3) (t := t) (by norm_num) htpos
  refine hbd.trans_eq ?_
  have htpow : t ^ (2 * p) = (N : ℝ) ^ (2 * (p : ℝ) * δ₁) * A ^ p := by
    rw [show t = (N : ℝ) ^ δ₁ * Real.sqrt A from rfl, mul_pow,
      ← Real.rpow_natCast ((N : ℝ) ^ δ₁), ← Real.rpow_mul hNpos.le,
      pow_mul, Real.sq_sqrt hApos.le]
    congr 2; push_cast; ring
  rw [htpow, mul_div_mul_right _ _ (pow_pos hApos p).ne', div_eq_mul_inv,
    ← Real.rpow_neg hNpos.le]

private lemma measureReal_iUnion_le_card_mul {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {ν : Measure α} [IsFiniteMeasure ν] {E : ι → Set α} {c : ℝ}
    (h : ∀ i, ν.real (E i) ≤ c) :
    ν.real (⋃ i, E i) ≤ (Fintype.card ι : ℝ) * c := by
  refine (measureReal_iUnion_le_sum E).trans ?_
  calc ∑ i : ι, ν.real (E i) ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ ↦ h i
    _ = (Fintype.card ι : ℝ) * c := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma weak_bad_event_prob {N : ℕ} [NeZero N] {c₁ c₂ c₃ ϑ B E₀ η₀ ε δ₁ D_out : ℝ}
    {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    (hW : WignerProdHyp N c₁ c₂ c₃ ϑ B μ) (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {p : ℕ} (hp : 1 ≤ p) (hp_exp : D_out + 12 ≤ 2 * (p : ℝ) * δ₁) :
    let B_fl (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)) (i : Fin N) :
        Set (UpperIdx N → ℂ) :=
      {x | (∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
            (minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b) (insert i ∅) k k).im) ≤
              (N : ℝ) * 3 ∧
        (N : ℝ) ^ δ₁ * Real.sqrt ((N : ℝ)⁻¹ + 3 / ((N : ℝ) * gridEta N ε η₀ b)) <
          ‖rowColFluct μ i (fun y ↦
            (minorResEntry (hermOfUpper y) (gridPt N ε E₀ η₀ a b) ∅ i i)⁻¹) x‖}
    let B_ln (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)) (ij : Fin N × Fin N) :
        Set (UpperIdx N → ℂ) :=
      if ij.1 = ij.2 then ∅ else
      {x | (minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b)
              (insert ij.1 (∅ : Finset (Fin N))) ij.2 ij.2).im ≤ 3 ∧
        (N : ℝ) ^ δ₁ * Real.sqrt (3 / ((N : ℝ) * gridEta N ε η₀ b)) <
          ‖∑ k ∈ Finset.univ.filter (· ∉ insert ij.1 (∅ : Finset (Fin N))),
            hermOfUpper x ij.1 k *
              minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b) (insert ij.1 ∅) k ij.2‖}
    (Measure.pi μ).real
      ((⋃ q : (Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) × Fin N,
          B_fl q.1.1 q.1.2 q.2) ∪
       (⋃ q : (Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) × (Fin N × Fin N),
          B_ln q.1.1 q.1.2 q.2)) ≤
      max 1 (((2 * E₀ + 3) * (max η₀ 4 + 3)) *
        (fluctMomentConst p (momentBound ϑ B (2 * p)) +
          (2 * p : ℝ) ^ (2 * p) * (1 + momentBound ϑ B p) ^ (2 * p))) *
        (N : ℝ) ^ (-D_out) := by
  intro B_fl B_ln
  have hN1 : 1 ≤ N := NeZero.one_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_cast1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  set C_fl : ℝ := fluctMomentConst p (momentBound ϑ B (2 * p))
  set C_ln : ℝ := (2 * p : ℝ) ^ (2 * p) * (1 + momentBound ϑ B p) ^ (2 * p)
  set C_grid : ℝ := (2 * E₀ + 3) * (max η₀ 4 + 3)
  have hCfl_nn : 0 ≤ C_fl := fluctMomentConst_nonneg p (momentBound_nonneg hW.hϑ hW.hB (2 * p))
  have hCln_nn : 0 ≤ C_ln := by have := momentBound_nonneg hW.hϑ hW.hB p; positivity
  have hCgrid_nn : 0 ≤ C_grid := by have := le_max_right η₀ 4; positivity
  have hfl_u : (Measure.pi μ).real
      (⋃ q : (Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) × Fin N,
        B_fl q.1.1 q.1.2 q.2) ≤
      C_grid * C_fl * (N : ℝ) ^ (11 - 2 * (p : ℝ) * δ₁) := by
    have h1 := measureReal_iUnion_le_card_mul (ν := Measure.pi μ)
      (E := fun q : (Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) × Fin N ↦
        B_fl q.1.1 q.1.2 q.2)
      (c := C_fl * (N : ℝ) ^ (-(2 * (p : ℝ) * δ₁))) fun q ↦ by
        have h := weak_rowCol_fluct_prob hW hp (δ₁ := δ₁) (z := gridPt N ε E₀ η₀ q.1.1 q.1.2)
          (by rw [gridPt_im]; exact gridEta_pos hN1 hε q.1.2) q.2
        rw [gridPt_im] at h
        exact h
    have hcard : (Fintype.card ((Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) × Fin N) : ℝ) =
        ((gridKE N E₀ + 1 : ℕ) : ℝ) * ((gridKEta N η₀ + 1 : ℕ) : ℝ) * (N : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [hcard] at h1
    calc _ ≤ (((gridKE N E₀ + 1 : ℕ) : ℝ) * ((gridKEta N η₀ + 1 : ℕ) : ℝ) * (N : ℝ)) *
              (C_fl * (N : ℝ) ^ (-(2 * (p : ℝ) * δ₁))) := h1
      _ ≤ (C_grid * (N : ℝ) ^ 10 * (N : ℝ)) * (C_fl * (N : ℝ) ^ (-(2 * (p : ℝ) * δ₁))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (card_grid_le hN1 hE₀) hNpos.le
      _ = C_grid * C_fl * (N : ℝ) ^ (11 - 2 * (p : ℝ) * δ₁) := by
          have hN11 : (N : ℝ) ^ (11 : ℝ) = (N : ℝ) ^ 10 * (N : ℝ) := by
            rw [show (11 : ℝ) = (11 : ℕ) by norm_num, Real.rpow_natCast]; ring
          rw [sub_eq_add_neg, Real.rpow_add hNpos, hN11]; ring
  have hln_u : (Measure.pi μ).real
      (⋃ q : (Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) × (Fin N × Fin N),
        B_ln q.1.1 q.1.2 q.2) ≤
      C_grid * C_ln * (N : ℝ) ^ (12 - 2 * (p : ℝ) * δ₁) := by
    have h1 := measureReal_iUnion_le_card_mul (ν := Measure.pi μ)
      (E := fun q : (Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) × (Fin N × Fin N) ↦
        B_ln q.1.1 q.1.2 q.2)
      (c := C_ln * (N : ℝ) ^ (-(2 * (p : ℝ) * δ₁))) fun q ↦ by
        dsimp only [B_ln]
        split_ifs with heq
        · simp only [measureReal_empty]; positivity
        · have h := weak_rowCol_linear_prob hW hp (δ₁ := δ₁) (z := gridPt N ε E₀ η₀ q.1.1 q.1.2)
            (by rw [gridPt_im]; exact gridEta_pos hN1 hε q.1.2) heq
          rw [gridPt_im] at h
          exact h
    have hcard : (Fintype.card
        ((Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) × (Fin N × Fin N)) : ℝ) =
        ((gridKE N E₀ + 1 : ℕ) : ℝ) * ((gridKEta N η₀ + 1 : ℕ) : ℝ) * ((N : ℝ) * (N : ℝ)) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [hcard] at h1
    calc _ ≤ (((gridKE N E₀ + 1 : ℕ) : ℝ) * ((gridKEta N η₀ + 1 : ℕ) : ℝ) *
              ((N : ℝ) * (N : ℝ))) * (C_ln * (N : ℝ) ^ (-(2 * (p : ℝ) * δ₁))) := h1
      _ ≤ (C_grid * (N : ℝ) ^ 10 * ((N : ℝ) * (N : ℝ))) *
            (C_ln * (N : ℝ) ^ (-(2 * (p : ℝ) * δ₁))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (card_grid_le hN1 hE₀) (by positivity)
      _ = C_grid * C_ln * (N : ℝ) ^ (12 - 2 * (p : ℝ) * δ₁) := by
          have hN12 : (N : ℝ) ^ (12 : ℝ) = (N : ℝ) ^ 10 * ((N : ℝ) * (N : ℝ)) := by
            rw [show (12 : ℝ) = (12 : ℕ) by norm_num, Real.rpow_natCast]; ring
          rw [sub_eq_add_neg, Real.rpow_add hNpos, hN12]; ring
  have hrpow11 : (N : ℝ) ^ (11 - 2 * (p : ℝ) * δ₁) ≤ (N : ℝ) ^ (-D_out) :=
    Real.rpow_le_rpow_of_exponent_le hN_cast1 (by linarith)
  have hrpow12 : (N : ℝ) ^ (12 - 2 * (p : ℝ) * δ₁) ≤ (N : ℝ) ^ (-D_out) :=
    Real.rpow_le_rpow_of_exponent_le hN_cast1 (by linarith)
  refine (measureReal_union_le _ _).trans ?_
  calc _ ≤ C_grid * C_fl * (N : ℝ) ^ (-D_out) + C_grid * C_ln * (N : ℝ) ^ (-D_out) :=
        add_le_add (hfl_u.trans (mul_le_mul_of_nonneg_left hrpow11 (by positivity)))
          (hln_u.trans (mul_le_mul_of_nonneg_left hrpow12 (by positivity)))
    _ = (C_grid * (C_fl + C_ln)) * (N : ℝ) ^ (-D_out) := by ring
    _ ≤ max 1 (C_grid * (C_fl + C_ln)) * (N : ℝ) ^ (-D_out) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hNpos.le _)

private lemma weak_diag_base_le {N : ℕ} [NeZero N] {c₁ c₂ c₃ ϑ B E₀ η₀ ε δ₁ : ℝ}
    {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    (hW : WignerProdHyp N c₁ c₂ c₃ ϑ B μ) (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ₁ : 0 < δ₁) {x : UpperIdx N → ℂ} (a : Fin (gridKE N E₀ + 1))
    (hfl0 : ∀ i : Fin N,
      (∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
        (minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a 0) (insert i ∅) k k).im) ≤
          (N : ℝ) * 3 →
      ‖rowColFluct μ i (fun y ↦
        (minorResEntry (hermOfUpper y) (gridPt N ε E₀ η₀ a 0) ∅ i i)⁻¹) x‖ ≤
        (N : ℝ) ^ δ₁ * Real.sqrt ((N : ℝ)⁻¹ + 3 / ((N : ℝ) * gridEta N ε η₀ 0)))
    (hc₃N : c₃ / N ≤ 1) (hN_ge_η : max η₀ 4 ≤ (N : ℝ))
    (hN_dec : ((Real.sqrt (max η₀ 4 + 3) + 2 * c₂ + c₃) /
      min ((1 + E₀ + max η₀ 4)⁻¹ / 4)
        (min c₁ (1 / 2) * (1 + E₀ + max η₀ 4)⁻¹ ^ 2 / 96)) ≤ (N : ℝ) ^ (ε / 4 - δ₁)) :
    let z0 := gridPt N ε E₀ η₀ a 0
    let δ₀ := min ((1 + E₀ + max η₀ 4)⁻¹ / 4) (min c₁ (1 / 2) * (1 + E₀ + max η₀ 4)⁻¹ ^ 2 / 96)
    (∀ i : Fin N, ‖(hermOfUpper x - z0 • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) z0‖ ≤ δ₀) ∧
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (hermOfUpper x - z0 • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) z0‖ ≤
        ‖semicircleStabilityDenom 0 1 z0‖ / 2 := by
  intro z0 δ₀
  have hN1 : 1 ≤ N := NeZero.one_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_cast1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  set η₁ : ℝ := max η₀ 4
  have hη₁_ge4 : 4 ≤ η₁ := le_max_right η₀ 4
  have hη₁_pos : 0 < η₁ := by linarith
  set c_m : ℝ := (1 + E₀ + η₁)⁻¹
  have hcm_pos : 0 < c_m := inv_pos.mpr (by linarith)
  have hcm_lt1 : c_m < 1 := by rw [inv_lt_one_iff₀]; right; linarith
  have hδ₀_pos : 0 < δ₀ := by
    have : 0 < min c₁ (1 / 2) := lt_min hW.hc₁ (by norm_num)
    exact lt_min (by positivity) (by positivity)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hW.hc₁ hW.hc₁₂
  set C_Υ : ℝ := Real.sqrt (η₁ + 3) + 2 * c₂
  have hCΥ_pos : 0 < C_Υ := by positivity
  set S : Fin N → Fin N → ℝ := fun i j ↦ ∫ w : ℂ, ‖w‖ ^ 2 ∂μ (upperPair i j)
  have hSnn : ∀ i j, 0 ≤ S i j := fun i j ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hz0 : 4 ≤ z0.im := by rw [gridPt_im, gridEta_zero]; exact hη₁_ge4
  have hz0_pos : 0 < z0.im := by linarith
  have hsf := gridEta_scale_facts hN1 hε (η₀ := η₀) (δ₁ := δ₁) 0
  have hNδ1 : 1 ≤ (N : ℝ) ^ δ₁ := Real.one_le_rpow hN_cast1 hδ₁.le
  have hsum0 (i : Fin N) :
      ∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
        (minorResEntry (hermOfUpper x) z0 (insert i ∅) k k).im ≤ (N : ℝ) * 3 := by
    calc _ ≤ ∑ _k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))), (3 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ by
            have h1 := norm_minorResEntry_le (isHermitian_hermOfUpper x) hz0_pos (insert i ∅) k k
            have h2 : (minorResEntry (hermOfUpper x) z0 (insert i ∅) k k).im ≤ z0.im⁻¹ :=
              ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans h1
            have h3 : z0.im⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ hz0_pos (by norm_num)]; linarith
            linarith
      _ ≤ ∑ _k : Fin N, (3 : ℝ) := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by norm_num
      _ = (N : ℝ) * 3 := by simp
  have hΥ0 (i : Fin N) :
      let G := (hermOfUpper x - z0 • 1)⁻¹
      ‖rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z0 ∅ i i)⁻¹) x +
          (S i i : ℂ) * G i i +
          ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * (G k i * G i k / G i i)‖ ≤
        C_Υ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * gridEta N ε η₀ 0)⁻¹) := by
    intro G
    have hQ : ‖rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z0 ∅ i i)⁻¹) x‖ ≤
        Real.sqrt (η₁ + 3) * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * gridEta N ε η₀ 0)⁻¹) := by
      have h1 := hfl0 i (hsum0 i)
      have hrad : (N : ℝ)⁻¹ + 3 / ((N : ℝ) * gridEta N ε η₀ 0) =
          (η₁ + 3) * ((N : ℝ) * gridEta N ε η₀ 0)⁻¹ := by
        rw [gridEta_zero]; dsimp only [η₁]; field_simp [hNpos.ne', hη₁_pos.ne']
      calc _ ≤ (N : ℝ) ^ δ₁ * Real.sqrt ((N : ℝ)⁻¹ + 3 / ((N : ℝ) * gridEta N ε η₀ 0)) := h1
        _ = (N : ℝ) ^ δ₁ * Real.sqrt ((η₁ + 3) * ((N : ℝ) * gridEta N ε η₀ 0)⁻¹) := by rw [hrad]
        _ = _ := by rw [Real.sqrt_mul (by positivity)]; ring
    have hrem := norm_schur_rem_weak_le (isHermitian_hermOfUpper x) hz0_pos hN1 hc₂_pos.le
      hSnn hW.hShi i
    rw [gridPt_im] at hrem
    have hrem2 : 2 * c₂ / ((N : ℝ) * gridEta N ε η₀ 0) ≤
        2 * c₂ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * gridEta N ε η₀ 0)⁻¹) := by
      rw [div_eq_mul_inv]
      calc 2 * c₂ * ((N : ℝ) * gridEta N ε η₀ 0)⁻¹
          ≤ 2 * c₂ * Real.sqrt (((N : ℝ) * gridEta N ε η₀ 0)⁻¹) :=
            mul_le_mul_of_nonneg_left hsf.2.2.1 (by positivity)
        _ ≤ 2 * c₂ * ((N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * gridEta N ε η₀ 0)⁻¹)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.sqrt_nonneg _) hNδ1)
              (by positivity)
        _ = _ := by ring
    rw [add_assoc]
    have heq : C_Υ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * gridEta N ε η₀ 0)⁻¹) =
        Real.sqrt (η₁ + 3) * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * gridEta N ε η₀ 0)⁻¹) +
          2 * c₂ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * gridEta N ε η₀ 0)⁻¹) := by
      dsimp only [C_Υ]; ring
    exact (norm_add_le _ _).trans (by linarith)
  have hG0_le (i : Fin N) : ‖(hermOfUpper x - z0 • 1)⁻¹ i i‖ ≤ z0.im⁻¹ := by
    have h := norm_minorResEntry_le (isHermitian_hermOfUpper x) hz0_pos (T := ∅) i i
    rwa [minorResEntry_empty] at h
  have hG0_ne (i : Fin N) : (hermOfUpper x - z0 • 1)⁻¹ i i ≠ 0 := by
    have h := minorResEntry_self_ne_zero (isHermitian_hermOfUpper x) hz0_pos.ne' (T := ∅)
      (Finset.notMem_empty i)
    rwa [minorResEntry_empty] at h
  have hlarge := norm_sub_semicircle_le_of_large_im hz0 hW.hc₃ hc₃N hSnn hW.hSrow hG0_le hG0_ne
    hΥ0 (fun i ↦ inv_diag_eq_schur_fluct hW.hmean (fun q ↦ hW.hlp q 2) hz0_pos i x)
  have hpt (i : Fin N) :
      ‖(hermOfUpper x - z0 • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z0‖ ≤ δ₀ := by
    refine (hlarge i).trans ?_
    have hzsq : (16 : ℝ) ≤ z0.im ^ 2 := by nlinarith
    have hzcu : (64 : ℝ) ≤ z0.im ^ 3 := by nlinarith
    have h1 : 2 / z0.im ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hNη0 : (N : ℝ)⁻¹ ≤ ((N : ℝ) * gridEta N ε η₀ 0)⁻¹ ^ ((1 : ℝ) / 4) := by
      rw [gridEta_zero]
      have hle : (N : ℝ)⁻¹ ^ (4 : ℕ) ≤ ((N : ℝ) * η₁)⁻¹ := by
        rw [inv_pow, inv_le_inv₀ (pow_pos hNpos 4) (mul_pos hNpos hη₁_pos)]
        have hN4 : (N : ℝ) ^ 4 = (N : ℝ) * (N : ℝ) * (N : ℝ) ^ 2 := by ring
        have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN_cast1
        nlinarith
      calc (N : ℝ)⁻¹ = ((N : ℝ)⁻¹ ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hNpos.le)]; norm_num
        _ ≤ ((N : ℝ) * η₁)⁻¹ ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) hle (by norm_num)
    have h2 : 2 * c₃ / z0.im ^ 3 / N ≤
        c₃ * ((N : ℝ) ^ δ₁ * ((N : ℝ) * gridEta N ε η₀ 0)⁻¹ ^ ((1 : ℝ) / 4)) := by
      have hle1 : 2 * c₃ / z0.im ^ 3 / N ≤ c₃ * (N : ℝ)⁻¹ := by
        have : 2 / z0.im ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        rw [show 2 * c₃ / z0.im ^ 3 / N = (2 / z0.im ^ 3) * (c₃ * (N : ℝ)⁻¹) by ring]
        exact mul_le_of_le_one_left (by have := hW.hc₃; positivity) this
      have hq_nn : 0 ≤ ((N : ℝ) * gridEta N ε η₀ 0)⁻¹ ^ ((1 : ℝ) / 4) :=
        Real.rpow_nonneg (inv_nonneg.mpr (mul_pos hNpos (gridEta_pos hN1 hε 0)).le) _
      exact hle1.trans (mul_le_mul_of_nonneg_left
        (hNη0.trans (le_mul_of_one_le_left hq_nn hNδ1)) hW.hc₃)
    have ht1 : 2 / z0.im ^ 2 *
        (C_Υ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * gridEta N ε η₀ 0)⁻¹)) ≤
        C_Υ * ((N : ℝ) ^ δ₁ * ((N : ℝ) * gridEta N ε η₀ 0)⁻¹ ^ ((1 : ℝ) / 4)) := by
      calc _ ≤ 1 * (C_Υ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * gridEta N ε η₀ 0)⁻¹)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ C_Υ * ((N : ℝ) ^ δ₁ * ((N : ℝ) * gridEta N ε η₀ 0)⁻¹ ^ ((1 : ℝ) / 4)) := by
            rw [one_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsf.2.2.2.1 (Real.rpow_nonneg hNpos.le _)) hCΥ_pos.le
    have hdec1 : ((C_Υ + c₃) / δ₀) *
        ((N : ℝ) ^ δ₁ * ((N : ℝ) * gridEta N ε η₀ 0)⁻¹ ^ ((1 : ℝ) / 4)) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hsf.2.2.2.2 (by have := hW.hc₃; positivity)).trans ?_
      rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
      exact hN_dec
    rw [div_mul_eq_mul_div, div_le_one hδ₀_pos] at hdec1
    linarith
  refine ⟨hpt, ?_⟩
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmN0 : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (hermOfUpper x - z0 • 1)⁻¹ i i -
      resolventTransform (semicircleReal 0 1) z0‖ ≤ δ₀ := by
    have heq : (N : ℂ)⁻¹ * ∑ i : Fin N, (hermOfUpper x - z0 • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) z0 =
        (N : ℂ)⁻¹ * ∑ i : Fin N, ((hermOfUpper x - z0 • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z0) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
    rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, _‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, δ₀ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (inv_nonneg.mpr hNpos.le)
      _ = δ₀ := by simp [hNpos.ne']
  have hden : 4 ≤ ‖semicircleStabilityDenom 0 1 z0‖ := by
    have him : (semicircleStabilityDenom 0 1 z0).im =
        2 * (resolventTransform (semicircleReal 0 1) z0).im + z0.im := by
      simp [semicircleStabilityDenom_def]
    have hm_pos := im_resolventTransform_pos (μ := semicircleReal 0 1)
      (IsProbabilityMeasure.ne_zero _) hz0_pos
    have h4 : 4 ≤ (semicircleStabilityDenom 0 1 z0).im := by rw [him]; linarith
    exact h4.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hδ₀_cm : δ₀ ≤ c_m / 4 := min_le_left _ _
  linarith

private lemma weak_diag_schur_step {N : ℕ} [NeZero N] {c₁ c₂ c₃ ϑ B E₀ η₀ ε δ₁ : ℝ}
    {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    (hW : WignerProdHyp N c₁ c₂ c₃ ϑ B μ) (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ₁ : 0 < δ₁) (hδ₁_le : 64 * δ₁ ≤ ε) {x : UpperIdx N → ℂ}
    (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1))
    (hfl_b : ∀ i : Fin N,
      (∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
        (minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b) (insert i ∅) k k).im) ≤
          (N : ℝ) * 3 →
      ‖rowColFluct μ i (fun y ↦
        (minorResEntry (hermOfUpper y) (gridPt N ε E₀ η₀ a b) ∅ i i)⁻¹) x‖ ≤
        (N : ℝ) ^ δ₁ * Real.sqrt ((N : ℝ)⁻¹ + 3 / ((N : ℝ) * gridEta N ε η₀ b)))
    (hN_schur : (2 * min c₁ (1 / 2) + 2 * c₃) / (N : ℝ) ≤ min c₁ (1 / 2) / 4)
    (hΛb : ∀ i : Fin N,
      ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖ ≤
      min ((1 + E₀ + max η₀ 4)⁻¹ / 4) (min c₁ (1 / 2) * (1 + E₀ + max η₀ 4)⁻¹ ^ 2 / 96)) :
    let η₁ := max η₀ 4
    let c_m := (1 + E₀ + η₁)⁻¹
    let α := min c₁ (1 / 2)
    let C_Υ := Real.sqrt (η₁ + 3) + 2 * c₂
    let C_u := (4 / α) * C_Υ + (8 * c₃ / α) * η₁
    let C_rw := 2 * C_Υ + (4 / c_m ^ 2) * C_u ^ 2 + 4 * c₃ * η₁
    let z := gridPt N ε E₀ η₀ a b
    let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (hermOfUpper x - z • 1)⁻¹ i i
    (∀ i : Fin N, ‖(hermOfUpper x - z • 1)⁻¹ i i - mN‖ ≤
        C_u * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * gridEta N ε η₀ b)⁻¹)) ∧
      ‖semicircleResidual 0 1 z mN‖ ≤
        C_rw * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * gridEta N ε η₀ b)⁻¹) := by
  intro η₁ c_m α C_Υ C_u C_rw z mN
  have hN1 : 1 ≤ N := NeZero.one_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_cast1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hη₁_pos : 0 < η₁ := by linarith [le_max_right η₀ 4]
  have hcm_pos : 0 < c_m := inv_pos.mpr (by linarith)
  have hα_pos : 0 < α := lt_min hW.hc₁ (by norm_num)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hW.hc₁ hW.hc₁₂
  have hNδ1 : 1 ≤ (N : ℝ) ^ δ₁ := Real.one_le_rpow hN_cast1 hδ₁.le
  set η : ℝ := gridEta N ε η₀ b
  have hηp : 0 < η := gridEta_pos hN1 hε b
  have hzb : 0 < z.im := by rw [gridPt_im]; exact hηp
  have hsf := gridEta_scale_facts hN1 hε (η₀ := η₀) (δ₁ := δ₁) b
  have hinvN_le : (N : ℝ)⁻¹ ≤ η₁ / ((N : ℝ) * η) := by
    have hhi := (gridEta_bounds hN1 hε b).2
    rw [inv_eq_one_div, div_le_div_iff₀ hNpos (mul_pos hNpos hηp)]; nlinarith
  have hm_ge : c_m ≤ ‖resolventTransform (semicircleReal 0 1) z‖ :=
    norm_semicircle_ge hzb (by rw [gridPt_re]; exact abs_gridE_le hE₀ a)
      (by rw [gridPt_im]; exact (gridEta_bounds hN1 hε b).2)
  have hdb := diag_bounds_of_le_delta0 hzb hcm_pos hm_ge (min_le_left _ _) hΛb
  set S : Fin N → Fin N → ℝ := fun i j ↦ ∫ w : ℂ, ‖w‖ ^ 2 ∂μ (upperPair i j)
  have hSsym : ∀ i j, S i j = S j i := fun i j ↦ by simp only [S, upperPair_symm]
  have hSnn : ∀ i j, 0 ≤ S i j := fun i j ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hsum_im (i : Fin N) :
      ∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
        (minorResEntry (hermOfUpper x) z (insert i ∅) k k).im ≤ (N : ℝ) * 3 := by
    refine (sum_im_minor_single_le (isHermitian_hermOfUpper x) hzb i).trans ?_
    have hsum2 : ∑ k : Fin N, ((hermOfUpper x - z • 1)⁻¹ k k).im ≤ (N : ℝ) * 2 := by
      calc _ ≤ ∑ _k : Fin N, (2 : ℝ) := Finset.sum_le_sum fun k _ ↦
            ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hdb.2.1 k)
        _ = (N : ℝ) * 2 := by simp
    have hinv_leN : z.im⁻¹ ≤ (N : ℝ) := by
      rw [gridPt_im, inv_le_comm₀ hηp hNpos, inv_eq_one_div, div_le_iff₀ hNpos]
      linarith [hsf.2.1]
    linarith
  have hΥ (i : Fin N) :
      let G := (hermOfUpper x - z • 1)⁻¹
      ‖rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x +
          (S i i : ℂ) * G i i +
          ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * (G k i * G i k / G i i)‖ ≤
        C_Υ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) := by
    intro G
    have hQ : ‖rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x‖ ≤
        Real.sqrt (η₁ + 3) * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) := by
      have h1 := hfl_b i (hsum_im i)
      have hrad : (N : ℝ)⁻¹ + 3 / ((N : ℝ) * η) ≤ (η₁ + 3) * ((N : ℝ) * η)⁻¹ := by
        rw [div_eq_mul_inv] at hinvN_le ⊢; linarith
      calc _ ≤ (N : ℝ) ^ δ₁ * Real.sqrt ((N : ℝ)⁻¹ + 3 / ((N : ℝ) * η)) := h1
        _ ≤ (N : ℝ) ^ δ₁ * Real.sqrt ((η₁ + 3) * ((N : ℝ) * η)⁻¹) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (Real.rpow_nonneg hNpos.le _)
        _ = _ := by rw [Real.sqrt_mul (by positivity)]; ring
    have hrem := norm_schur_rem_weak_le (isHermitian_hermOfUpper x) hzb hN1 hc₂_pos.le
      hSnn hW.hShi i
    rw [gridPt_im] at hrem
    have hrem2 : 2 * c₂ / ((N : ℝ) * η) ≤
        2 * c₂ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) := by
      rw [div_eq_mul_inv]
      calc 2 * c₂ * ((N : ℝ) * η)⁻¹
          ≤ 2 * c₂ * Real.sqrt (((N : ℝ) * η)⁻¹) :=
            mul_le_mul_of_nonneg_left hsf.2.2.1 (by positivity)
        _ ≤ 2 * c₂ * ((N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.sqrt_nonneg _) hNδ1)
              (by positivity)
        _ = _ := by ring
    rw [add_assoc]
    have heq : C_Υ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) =
        Real.sqrt (η₁ + 3) * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) +
          2 * c₂ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) := by
      dsimp only [C_Υ]; ring
    exact (norm_add_le _ _).trans (by linarith)
  have hschur (i : Fin N) := inv_diag_eq_schur_fluct hW.hmean (fun q ↦ hW.hlp q 2) hzb i x
  have hU_all := norm_sub_avg_le_of_schur hzb hW.hc₁ hW.hc₃ hcm_pos hm_ge hSsym hSnn hW.hSlo
    hW.hSrow hΥ hschur hN_schur hΛb
  have hinvN_sr : (N : ℝ)⁻¹ ≤ η₁ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) := by
    calc (N : ℝ)⁻¹ ≤ η₁ * ((N : ℝ) * η)⁻¹ := by simpa [div_eq_mul_inv] using hinvN_le
      _ ≤ η₁ * Real.sqrt (((N : ℝ) * η)⁻¹) := mul_le_mul_of_nonneg_left hsf.2.2.1 hη₁_pos.le
      _ ≤ η₁ * ((N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.sqrt_nonneg _) hNδ1) hη₁_pos.le
      _ = _ := by ring
  have hUb (i : Fin N) : ‖(hermOfUpper x - z • 1)⁻¹ i i - mN‖ ≤
      C_u * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) := by
    refine (hU_all i).trans ?_
    have hterm : (8 * c₃ / α) / N ≤
        (8 * c₃ / α) * η₁ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) := by
      rw [div_eq_mul_inv _ (N : ℝ)]
      calc (8 * c₃ / α) * (N : ℝ)⁻¹
          ≤ (8 * c₃ / α) * (η₁ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹)) :=
            mul_le_mul_of_nonneg_left hinvN_sr (by have := hW.hc₃; positivity)
        _ = _ := by ring
    have hEq : C_u * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) =
        (4 / α) * (C_Υ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹)) +
          (8 * c₃ / α) * η₁ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) := by
      dsimp only [C_u]; ring
    linarith
  have hAvgΥ : ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
      (rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x +
        (S i i : ℂ) * (hermOfUpper x - z • 1)⁻¹ i i +
        ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) *
          ((hermOfUpper x - z • 1)⁻¹ k i * (hermOfUpper x - z • 1)⁻¹ i k /
            (hermOfUpper x - z • 1)⁻¹ i i))‖ ≤
      C_Υ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, _‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖_‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (C_Υ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hΥ i) (inv_nonneg.mpr hNpos.le)
      _ = _ := by simp [hNpos.ne']
  have hres := norm_semicircleResidual_le_of_schur hW.hc₃ hcm_pos hSsym hW.hSrow hdb.1 hdb.2.1
    hdb.2.2.2.1 hdb.2.2.2.2.1 hUb hAvgΥ hschur
  have hρ_sq : (C_u * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹)) ^ 2 ≤
      C_u ^ 2 * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) := by
    have hs_le1 : (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) ≤ 1 := by
      have h1 := (mul_le_mul_of_nonneg_left hsf.2.2.2.1 (Real.rpow_nonneg hNpos.le _)).trans
        hsf.2.2.2.2
      exact h1.trans (Real.rpow_le_one_of_one_le_of_nonpos hN_cast1 (by linarith))
    have hs_nn : 0 ≤ (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) := by positivity
    calc (C_u * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹)) ^ 2
        = C_u ^ 2 * ((N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹)) ^ 2 := by ring
      _ ≤ C_u ^ 2 * ((N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      _ = _ := by ring
  have hc3_term : 4 * c₃ / N ≤ 4 * c₃ * η₁ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) := by
    rw [div_eq_mul_inv]
    calc 4 * c₃ * (N : ℝ)⁻¹ ≤
        4 * c₃ * (η₁ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹)) :=
          mul_le_mul_of_nonneg_left hinvN_sr (by have := hW.hc₃; positivity)
      _ = _ := by ring
  refine ⟨hUb, hres.trans ?_⟩
  have hEq : C_rw * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) =
      2 * (C_Υ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹)) +
        (4 / c_m ^ 2) * (C_u ^ 2 * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹)) +
        4 * c₃ * η₁ * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η)⁻¹) := by
    dsimp only [C_rw]; ring
  have := mul_le_mul_of_nonneg_left hρ_sq (by positivity : (0 : ℝ) ≤ 4 / c_m ^ 2)
  linarith

private lemma weak_diag_on_line {N : ℕ} [NeZero N] {c₁ c₂ c₃ ϑ B E₀ η₀ ε δ₁ : ℝ}
    {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    (hW : WignerProdHyp N c₁ c₂ c₃ ϑ B μ) (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hδ₁ : 0 < δ₁) (hδ₁_le : 64 * δ₁ ≤ ε) {x : UpperIdx N → ℂ} (a : Fin (gridKE N E₀ + 1))
    (hfl_ok : ∀ (b : Fin (gridKEta N η₀ + 1)) (i : Fin N),
      (∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
        (minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b) (insert i ∅) k k).im) ≤
          (N : ℝ) * 3 →
      ‖rowColFluct μ i (fun y ↦
        (minorResEntry (hermOfUpper y) (gridPt N ε E₀ η₀ a b) ∅ i i)⁻¹) x‖ ≤
        (N : ℝ) ^ δ₁ * Real.sqrt ((N : ℝ)⁻¹ + 3 / ((N : ℝ) * gridEta N ε η₀ b)))
    (hN_ge1 : max (max 2 (c₃ + 1)) (max (4 * (2 * min c₁ (1 / 2) + 2 * c₃) / min c₁ (1 / 2))
      ((1 + E₀ + max η₀ 4) * 64)) ≤ (N : ℝ))
    (hN_ge2 :
      let η₁ := max η₀ 4
      let c_m := (1 + E₀ + η₁)⁻¹
      let α := min c₁ (1 / 2)
      let δ₀ := min (c_m / 4) (α * c_m ^ 2 / 96)
      let C_Υ := Real.sqrt (η₁ + 3) + 2 * c₂
      let C_u := (4 / α) * C_Υ + (8 * c₃ / α) * η₁
      let C_rw := 2 * C_Υ + (4 / c_m ^ 2) * C_u ^ 2 + 4 * c₃ * η₁
      max ((6 * Real.sqrt C_rw + C_u) / δ₀) ((C_Υ + c₃) / δ₀) ≤ (N : ℝ) ^ (ε / 4 - δ₁))
    (hN_ge3 :
      let η₁ := max η₀ 4
      let c_m := (1 + E₀ + η₁)⁻¹
      let α := min c₁ (1 / 2)
      let C_Υ := Real.sqrt (η₁ + 3) + 2 * c₂
      let C_u := (4 / α) * C_Υ + (8 * c₃ / α) * η₁
      let C_rw := 2 * C_Υ + (4 / c_m ^ 2) * C_u ^ 2 + 4 * c₃ * η₁
      6 * Real.sqrt C_rw + C_u + 1 ≤ (N : ℝ) ^ (4 * δ₁))
    (hN_ge4 :
      let η₁ := max η₀ 4
      let c_m := (1 + E₀ + η₁)⁻¹
      let α := min c₁ (1 / 2)
      let C_Υ := Real.sqrt (η₁ + 3) + 2 * c₂
      let C_u := (4 / α) * C_Υ + (8 * c₃ / α) * η₁
      let C_rw := 2 * C_Υ + (4 / c_m ^ 2) * C_u ^ 2 + 4 * c₃ * η₁
      2 / Real.sqrt C_rw ≤ (N : ℝ) ^ 2) :
    let δ₀ := min ((1 + E₀ + max η₀ 4)⁻¹ / 4) (min c₁ (1 / 2) * (1 + E₀ + max η₀ 4)⁻¹ ^ 2 / 96)
    ∀ b : Fin (gridKEta N η₀ + 1),
      (∀ i : Fin N, ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖ ≤ δ₀) ∧
      (∀ i : Fin N, ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖ ≤
        weakScale N δ₁ (gridPt N ε E₀ η₀ a b)) := by
  intro δ₀
  have hN1 : 1 ≤ N := NeZero.one_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_cast1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  set η₁ : ℝ := max η₀ 4
  have hη₁_ge4 : 4 ≤ η₁ := le_max_right η₀ 4
  have hη₁_pos : 0 < η₁ := by linarith
  set c_m : ℝ := (1 + E₀ + η₁)⁻¹
  have hcm_pos : 0 < c_m := inv_pos.mpr (by linarith)
  set α : ℝ := min c₁ (1 / 2)
  have hα_pos : 0 < α := lt_min hW.hc₁ (by norm_num)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hW.hc₁ hW.hc₁₂
  set C_Υ : ℝ := Real.sqrt (η₁ + 3) + 2 * c₂
  have hCΥ_pos : 0 < C_Υ := by positivity
  set C_u : ℝ := (4 / α) * C_Υ + (8 * c₃ / α) * η₁
  have hCu_pos : 0 < C_u := by have := hW.hc₃; positivity
  set C_rw : ℝ := 2 * C_Υ + (4 / c_m ^ 2) * C_u ^ 2 + 4 * c₃ * η₁
  have hCrw_pos : 0 < C_rw := by have := hW.hc₃; positivity
  have hc₃N : c₃ / N ≤ 1 := (div_le_one hNpos).mpr (by
    have := le_trans (le_max_right 2 (c₃ + 1)) (le_trans (le_max_left _ _) hN_ge1); linarith)
  have hN_ge_η : η₁ ≤ (N : ℝ) := by
    have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN_ge1); linarith
  have hN_schur : (2 * α + 2 * c₃) / N ≤ α / 4 := by
    rw [div_le_iff₀ hNpos]
    have h1 : 4 * (2 * α + 2 * c₃) / α ≤ (N : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_ge1)
    have h2 := (div_le_iff₀ hα_pos).mp h1
    nlinarith
  let E := gridE N E₀ a
  let η : Fin (gridKEta N η₀ + 1) → ℝ := gridEta N ε η₀
  let zf (b : Fin (gridKEta N η₀ + 1)) : ℂ := gridPt N ε E₀ η₀ a b
  have hzf_eq (b : Fin (gridKEta N η₀ + 1)) : (E : ℂ) + (η b : ℂ) * Complex.I = zf b := rfl
  let mN (b : Fin (gridKEta N η₀ + 1)) : ℂ :=
    (N : ℂ)⁻¹ * ∑ i : Fin N, (hermOfUpper x - zf b • 1)⁻¹ i i
  let Λ_d (b : Fin (gridKEta N η₀ + 1)) : ℝ :=
    (Finset.univ.image fun i : Fin N ↦
      ‖(hermOfUpper x - zf b • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) (zf b)‖).max'
        (Finset.univ_nonempty.image _)
  let U_inf (b : Fin (gridKEta N η₀ + 1)) : ℝ :=
    (Finset.univ.image fun i : Fin N ↦ ‖(hermOfUpper x - zf b • 1)⁻¹ i i - mN b‖).max'
      (Finset.univ_nonempty.image _)
  let ρ (b : Fin (gridKEta N η₀ + 1)) : ℝ :=
    C_u * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η b)⁻¹)
  let r (b : Fin (gridKEta N η₀ + 1)) : ℝ :=
    C_rw * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η b)⁻¹)
  let Δ : ℝ := 2 * ((N : ℝ) ^ 3)⁻¹
  have hΛ_pt (b : Fin (gridKEta N η₀ + 1)) (i : Fin N) :
      ‖(hermOfUpper x - zf b • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) (zf b)‖ ≤
        Λ_d b := by
    dsimp only [Λ_d]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem
      (fun k : Fin N ↦
        ‖(hermOfUpper x - zf b • 1)⁻¹ k k - resolventTransform (semicircleReal 0 1) (zf b)‖)
      (Finset.mem_univ i))
  have hU_pt (b : Fin (gridKEta N η₀ + 1)) (i : Fin N) :
      ‖(hermOfUpper x - zf b • 1)⁻¹ i i - mN b‖ ≤ U_inf b := by
    dsimp only [U_inf]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem
      (fun k : Fin N ↦ ‖(hermOfUpper x - zf b • 1)⁻¹ k k - mN b‖) (Finset.mem_univ i))
  have hNδ1 : 1 ≤ (N : ℝ) ^ δ₁ := Real.one_le_rpow hN_cast1 hδ₁.le
  have hsqrt_r (b : Fin (gridKEta N η₀ + 1)) :
      Real.sqrt (r b) ≤ Real.sqrt C_rw * ((N : ℝ) ^ δ₁ * ((N : ℝ) * η b)⁻¹ ^ ((1 : ℝ) / 4)) := by
    have hηb : 0 < η b := gridEta_pos hN1 hε b
    dsimp only [r]
    rw [mul_assoc, Real.sqrt_mul hCrw_pos.le, Real.sqrt_mul (Real.rpow_nonneg hNpos.le _)]
    have h1 : Real.sqrt ((N : ℝ) ^ δ₁) ≤ (N : ℝ) ^ δ₁ :=
      Real.sqrt_le_iff.mpr ⟨Real.rpow_nonneg hNpos.le _, by nlinarith⟩
    have h2 : Real.sqrt (Real.sqrt (((N : ℝ) * η b)⁻¹)) = ((N : ℝ) * η b)⁻¹ ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (inv_nonneg.mpr (mul_pos hNpos hηb).le)]
      congr 1; norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h1 (by positivity)) (Real.sqrt_nonneg _)
  have hρ_le (b : Fin (gridKEta N η₀ + 1)) :
      ρ b ≤ C_u * ((N : ℝ) ^ δ₁ * ((N : ℝ) * η b)⁻¹ ^ ((1 : ℝ) / 4)) := by
    dsimp only [ρ]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (gridEta_scale_facts hN1 hε (δ₁ := δ₁) b).2.2.2.1 (Real.rpow_nonneg hNpos.le _)) hCu_pos.le
  have hbase := weak_diag_base_le hW hE₀ hε hδ₁ a (hfl_ok 0) hc₃N hN_ge_η
    (le_trans (le_max_right _ _) hN_ge2)
  have hbase_Λ : Λ_d 0 ≤ δ₀ := Finset.max'_le _ _ _ fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hbase.1 i
  have hdich := vertical_grid_continuity_dichotomy (K := gridKEta N η₀) (E := E) (δ₀ := δ₀)
    (Δ := Δ) (η := η) (r := r) (ρ := ρ) (Λ_d := Λ_d) (U_inf := U_inf) (mN := mN)
    (fun b ↦ gridEta_pos hN1 hε b)
    (fun b ↦ gridEta_antitone hN1 hε b)
    (fun b ↦ by have hηp := gridEta_pos hN1 hε b; dsimp only [r]; positivity)
    (fun b ↦ by
      dsimp only [r]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
      exact inv_anti₀ (mul_pos hNpos (gridEta_pos hN1 hε b.succ))
        (mul_le_mul_of_nonneg_left (gridEta_antitone hN1 hε b) hNpos.le))
    (fun b ↦ by
      have hη_le : η b ≤ η₁ := (gridEta_bounds hN1 hε b).2
      have hNη_le : (N : ℝ) * η b ≤ (N : ℝ) ^ 2 := by nlinarith
      have hinv_ge : ((N : ℝ) ^ 2)⁻¹ ≤ ((N : ℝ) * η b)⁻¹ :=
        inv_anti₀ (mul_pos hNpos (gridEta_pos hN1 hε b)) hNη_le
      have hsq_ge : (N : ℝ)⁻¹ ≤ Real.sqrt (((N : ℝ) * η b)⁻¹) := by
        calc (N : ℝ)⁻¹ = Real.sqrt (((N : ℝ) ^ 2)⁻¹) := by
              rw [Real.sqrt_inv, Real.sqrt_sq hNpos.le]
          _ ≤ Real.sqrt (((N : ℝ) * η b)⁻¹) := Real.sqrt_le_sqrt hinv_ge
      have hr_ge : C_rw * (N : ℝ)⁻¹ ≤ r b := by
        dsimp only [r]
        calc C_rw * (N : ℝ)⁻¹ ≤ C_rw * ((N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η b)⁻¹)) :=
              mul_le_mul_of_nonneg_left
                (hsq_ge.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hNδ1)) hCrw_pos.le
          _ = _ := by ring
      have hΔ_le' : 2 * ((N : ℝ) ^ 3)⁻¹ ≤ Real.sqrt (C_rw * (N : ℝ)⁻¹) := by
        have hsqN : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr hN_cast1
        have hN2_le : 2 / Real.sqrt C_rw ≤ (N : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by
          nlinarith [sq_nonneg (N : ℝ)]
        have hmul := (div_le_iff₀ (Real.sqrt_pos.mpr hCrw_pos)).mp hN2_le
        have hsqrtN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
        have hrhs : Real.sqrt (C_rw * (N : ℝ)⁻¹) = Real.sqrt C_rw / Real.sqrt (N : ℝ) := by
          rw [Real.sqrt_mul hCrw_pos.le, Real.sqrt_inv, div_eq_mul_inv]
        rw [hrhs, le_div_iff₀ (Real.sqrt_pos.mpr hNpos)]
        have hpow3 : (N : ℝ) ^ 3 = (N : ℝ) ^ 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
          rw [hsqrtN]; ring
        rw [hpow3, mul_inv, mul_inv]
        have hsqp : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
        have h1 : 2 * (((N : ℝ) ^ 2)⁻¹ * ((Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹)) *
            Real.sqrt (N : ℝ) = 2 / ((N : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
          field_simp [hNpos.ne', hsqp.ne']
        rw [h1, div_le_iff₀ (by positivity)]; linarith
      exact hΔ_le'.trans (Real.sqrt_le_sqrt hr_ge))
    (fun b ↦ by
      have hsf := gridEta_scale_facts hN1 hε (η₀ := η₀) (δ₁ := δ₁) b
      have hdec1 : ((6 * Real.sqrt C_rw + C_u) / δ₀) *
          ((N : ℝ) ^ δ₁ * ((N : ℝ) * η b)⁻¹ ^ ((1 : ℝ) / 4)) ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left hsf.2.2.2.2 (by positivity)).trans ?_
        rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
        exact le_trans (le_max_left _ _) hN_ge2
      rw [div_mul_eq_mul_div, div_le_one hδ₀_pos] at hdec1
      linarith [hsqrt_r b, hρ_le b])
    (fun b ↦ by
      rw [hzf_eq]
      exact Finset.max'_le _ _ _ fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        have htri := norm_add_le ((hermOfUpper x - zf b • 1)⁻¹ i i - mN b)
          (mN b - resolventTransform (semicircleReal 0 1) (zf b))
        simp only [sub_add_sub_cancel] at htri
        exact htri.trans (add_le_add (hU_pt b i) le_rfl))
    (fun b ↦ Finset.max'_le _ _ _ fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      have hG := norm_inv_sub_smul_one_apply_sub_le (isHermitian_hermOfUpper x)
        (z := zf b.succ) (w := zf b.castSucc)
        (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.succ)
        (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.castSucc) i i
      have hm := norm_semicircle_sub_le (z := zf b.castSucc) (z' := zf b.succ)
        (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.castSucc)
        (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.succ)
      rw [mul_comm (zf b.castSucc).im] at hm
      have hstep := gridPt_step_div_im_le hN1 hε a b
      have htri1 := norm_add_le
        ((hermOfUpper x - zf b.succ • 1)⁻¹ i i - (hermOfUpper x - zf b.castSucc • 1)⁻¹ i i)
        ((hermOfUpper x - zf b.castSucc • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) (zf b.castSucc))
      have htri2 := norm_sub_le
        ((hermOfUpper x - zf b.succ • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) (zf b.castSucc))
        (resolventTransform (semicircleReal 0 1) (zf b.succ) -
          resolventTransform (semicircleReal 0 1) (zf b.castSucc))
      simp only [sub_add_sub_cancel, sub_sub_sub_cancel_right] at htri1 htri2
      have hΛ := hΛ_pt b.castSucc i
      dsimp only [Δ]; linarith)
    (fun b ↦ by
      rw [hzf_eq, hzf_eq]
      have hG := norm_avg_inv_sub_smul_one_sub_le (isHermitian_hermOfUpper x)
        (z := zf b.succ) (w := zf b.castSucc)
        (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.succ)
        (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.castSucc)
      have hm := norm_semicircle_sub_le (z := zf b.castSucc) (z' := zf b.succ)
        (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.castSucc)
        (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.succ)
      rw [mul_comm (zf b.castSucc).im] at hm
      have hstep := gridPt_step_div_im_le hN1 hε a b
      have htri1 := norm_add_le (mN b.succ - mN b.castSucc)
        (mN b.castSucc - resolventTransform (semicircleReal 0 1) (zf b.castSucc))
      have htri2 := norm_sub_le
        (mN b.succ - resolventTransform (semicircleReal 0 1) (zf b.castSucc))
        (resolventTransform (semicircleReal 0 1) (zf b.succ) -
          resolventTransform (semicircleReal 0 1) (zf b.castSucc))
      simp only [sub_add_sub_cancel, sub_sub_sub_cancel_right] at htri1 htri2
      dsimp only [Δ]; linarith)
    (fun b hΛb ↦ by
      rw [hzf_eq]
      have hstep := weak_diag_schur_step hW hE₀ hε hδ₁ hδ₁_le a b (hfl_ok b) hN_schur
        (fun i ↦ (hΛ_pt b i).trans hΛb)
      exact ⟨Finset.max'_le _ _ _ fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hstep.1 i, hstep.2⟩)
    hbase_Λ hbase.2
  intro b
  obtain ⟨hΛb, hUb, _, _, hmNb⟩ := hdich b
  rw [hzf_eq] at hmNb
  refine ⟨fun i ↦ (hΛ_pt b i).trans hΛb, fun i ↦ ?_⟩
  have htri := norm_add_le ((hermOfUpper x - zf b • 1)⁻¹ i i - mN b)
    (mN b - resolventTransform (semicircleReal 0 1) (zf b))
  simp only [sub_add_sub_cancel] at htri
  have hηb : 0 < η b := gridEta_pos hN1 hε b
  have hconst : C_u + 5 * Real.sqrt C_rw ≤ (N : ℝ) ^ (4 * δ₁) := by
    linarith [Real.sqrt_nonneg C_rw]
  have hprod : (C_u + 5 * Real.sqrt C_rw) *
      ((N : ℝ) ^ δ₁ * ((N : ℝ) * η b)⁻¹ ^ ((1 : ℝ) / 4)) ≤
      (N : ℝ) ^ (5 * δ₁) * ((N : ℝ) * η b)⁻¹ ^ ((1 : ℝ) / 4) := by
    calc _ ≤ (N : ℝ) ^ (4 * δ₁) * ((N : ℝ) ^ δ₁ * ((N : ℝ) * η b)⁻¹ ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = (N : ℝ) ^ (5 * δ₁) * ((N : ℝ) * η b)⁻¹ ^ ((1 : ℝ) / 4) := by
          rw [← mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
  have hweak_ge : (N : ℝ) ^ (5 * δ₁) * ((N : ℝ) * η b)⁻¹ ^ ((1 : ℝ) / 4) ≤
      weakScale N δ₁ (zf b) := by
    rw [weakScale_def, gridPt_im]
    have hloc := localScale_pos (NeZero.pos N) (z := zf b)
      (by rw [gridPt_im]; exact gridEta_pos hN1 hε b)
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hNpos.le _)
  linarith [hU_pt b i, hUb, hmNb, hρ_le b, hsqrt_r b]

private lemma weak_offdiag_on_line {N : ℕ} [NeZero N] {c₁ E₀ η₀ ε δ₁ : ℝ}
    (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {x : UpperIdx N → ℂ} (a : Fin (gridKE N E₀ + 1))
    (hdiag : ∀ (b : Fin (gridKEta N η₀ + 1)) (i : Fin N),
      ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖ ≤
      min ((1 + E₀ + max η₀ 4)⁻¹ / 4) (min c₁ (1 / 2) * (1 + E₀ + max η₀ 4)⁻¹ ^ 2 / 96))
    (hln_ok : ∀ (b : Fin (gridKEta N η₀ + 1)) (i j : Fin N), i ≠ j →
      (minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b)
        (insert i (∅ : Finset (Fin N))) j j).im ≤ 3 →
      ‖∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
        hermOfUpper x i k *
          minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b) (insert i ∅) k j‖ ≤
        (N : ℝ) ^ δ₁ * Real.sqrt (3 / ((N : ℝ) * gridEta N ε η₀ b)))
    (hN_dec : 64 * (2 * Real.sqrt 3) / (1 + E₀ + max η₀ 4)⁻¹ ≤ (N : ℝ) ^ (ε / 4 - δ₁))
    (hN_pow : 2 * Real.sqrt 3 + 1 ≤ (N : ℝ) ^ (4 * δ₁))
    (hN_sq : 64 / (1 + E₀ + max η₀ 4)⁻¹ ≤ (N : ℝ) ^ 2) :
    ∀ (b : Fin (gridKEta N η₀ + 1)) (i j : Fin N), i ≠ j →
      ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j‖ ≤
        weakScale N δ₁ (gridPt N ε E₀ η₀ a b) := by
  set η₁ : ℝ := max η₀ 4
  set c_m : ℝ := (1 + E₀ + η₁)⁻¹
  have hη₁_ge4 : 4 ≤ η₁ := le_max_right η₀ 4
  have hcm_pos : 0 < c_m := inv_pos.mpr (by linarith)
  have hcm_lt1 : c_m < 1 := by rw [inv_lt_one_iff₀]; right; linarith
  have hN1 : 1 ≤ N := NeZero.one_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_cast1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  set δ₀ := min (c_m / 4) (min c₁ (1 / 2) * c_m ^ 2 / 96)
  have hδ₀_cm : δ₀ ≤ c_m / 4 := min_le_left _ _
  let η : Fin (gridKEta N η₀ + 1) → ℝ := gridEta N ε η₀
  let zf (b : Fin (gridKEta N η₀ + 1)) : ℂ := gridPt N ε E₀ η₀ a b
  have hoff_ok : ∀ m : ℕ, ∀ hm : m < gridKEta N η₀ + 1,
      ∀ i j : Fin N, i ≠ j →
        ‖(hermOfUpper x - zf ⟨m, hm⟩ • 1)⁻¹ i j‖ ≤
          2 * Real.sqrt 3 * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η ⟨m, hm⟩)⁻¹) := by
    intro m
    induction m with
    | zero =>
      intro hm i j hij
      have h0eq : (⟨0, hm⟩ : Fin (gridKEta N η₀ + 1)) = 0 := Fin.ext rfl
      rw [h0eq]
      have hz0 : 0 < (zf 0).im := by rw [gridPt_im]; exact gridEta_pos hN1 hε 0
      have hm_ge : c_m ≤ ‖resolventTransform (semicircleReal 0 1) (zf 0)‖ :=
        norm_semicircle_ge hz0 (by rw [gridPt_re]; exact abs_gridE_le hE₀ a)
          (by rw [gridPt_im]; exact (gridEta_bounds hN1 hε 0).2)
      have hdb := diag_bounds_of_le_delta0 hz0 hcm_pos hm_ge hδ₀_cm (hdiag 0)
      have him_j :
          (minorResEntry (hermOfUpper x) (zf 0) (insert i (∅ : Finset (Fin N))) j j).im ≤ 3 := by
        have h1 := norm_minorResEntry_le (isHermitian_hermOfUpper x) hz0 (insert i ∅) j j
        have h2 : (zf 0).im⁻¹ ≤ 1 / 4 := by
          rw [inv_le_comm₀ hz0 (by norm_num), gridPt_im, gridEta_zero]
          norm_num
        exact (((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans h1).trans (by linarith)
      have hlin := hln_ok 0 i j hij him_j
      have hrow := minorResEntry_offDiag_row (isHermitian_hermOfUpper x) hz0.ne'
        (T := ∅) (Finset.notMem_empty i) (Finset.notMem_empty j) hij
      rw [minorResEntry_empty, minorResEntry_empty] at hrow
      rw [hrow, norm_mul, norm_neg]
      calc ‖(hermOfUpper x - zf 0 • 1)⁻¹ i i‖ * _
          ≤ 2 * ((N : ℝ) ^ δ₁ * Real.sqrt (3 / ((N : ℝ) * η 0))) :=
            mul_le_mul (hdb.2.1 i) hlin (norm_nonneg _) zero_le_two
        _ = 2 * Real.sqrt 3 * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η 0)⁻¹) := by
            rw [div_eq_mul_inv, Real.sqrt_mul (by norm_num)]; ring
    | succ m ih =>
      intro hm i j hij
      have hmK : m < gridKEta N η₀ := by omega
      let b : Fin (gridKEta N η₀) := ⟨m, hmK⟩
      have hb_cast : b.castSucc = ⟨m, by omega⟩ := rfl
      have hb_succ : b.succ = ⟨m + 1, hm⟩ := rfl
      rw [← hb_succ]
      have hzs : 0 < (zf b.succ).im := by rw [gridPt_im]; exact gridEta_pos hN1 hε b.succ
      have hm_ge : c_m ≤ ‖resolventTransform (semicircleReal 0 1) (zf b.succ)‖ :=
        norm_semicircle_ge hzs (by rw [gridPt_re]; exact abs_gridE_le hE₀ a)
          (by rw [gridPt_im]; exact (gridEta_bounds hN1 hε b.succ).2)
      have hdb := diag_bounds_of_le_delta0 hzs hcm_pos hm_ge hδ₀_cm (hdiag b.succ)
      have hoff_prev (u v : Fin N) (huv : u ≠ v) :
          ‖(hermOfUpper x - zf b.succ • 1)⁻¹ u v‖ ≤ c_m / 16 := by
        have hprev := ih (by omega) u v huv
        rw [← hb_cast] at hprev
        have hlip := norm_inv_sub_smul_one_apply_sub_le (isHermitian_hermOfUpper x)
          (z := zf b.succ) (w := zf b.castSucc)
          hzs (by rw [gridPt_im]; exact gridEta_pos hN1 hε b.castSucc) u v
        have htri := norm_add_le
          ((hermOfUpper x - zf b.succ • 1)⁻¹ u v - (hermOfUpper x - zf b.castSucc • 1)⁻¹ u v)
          ((hermOfUpper x - zf b.castSucc • 1)⁻¹ u v)
        simp only [sub_add_cancel] at htri
        have hstep := gridPt_step_div_im_le hN1 hε a b
        have hterm1 : ((N : ℝ) ^ 3)⁻¹ ≤ c_m / 32 := by
          have hN3 : 32 / c_m ≤ (N : ℝ) ^ 3 := by
            have hsq : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith [sq_nonneg (N : ℝ)]
            have h32 : 32 / c_m ≤ 64 / c_m := div_le_div_of_nonneg_right (by norm_num) hcm_pos.le
            linarith
          rw [inv_le_iff_one_le_mul₀ (pow_pos hNpos 3)]
          have := (div_le_iff₀ hcm_pos).mp hN3
          linarith
        have hsf := gridEta_scale_facts hN1 hε (η₀ := η₀) (δ₁ := δ₁) b.castSucc
        have hterm2 : 2 * Real.sqrt 3 * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η b.castSucc)⁻¹) ≤
            c_m / 32 := by
          have h1 : 2 * Real.sqrt 3 * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η b.castSucc)⁻¹) ≤
              (2 * Real.sqrt 3) *
                ((N : ℝ) ^ δ₁ * ((N : ℝ) * η b.castSucc)⁻¹ ^ ((1 : ℝ) / 4)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsf.2.2.2.1 (Real.rpow_nonneg hNpos.le _)) (by positivity)
          have hdec1 : (64 * (2 * Real.sqrt 3) / c_m) *
              ((N : ℝ) ^ δ₁ * ((N : ℝ) * η b.castSucc)⁻¹ ^ ((1 : ℝ) / 4)) ≤ 1 := by
            refine (mul_le_mul_of_nonneg_left hsf.2.2.2.2 (by positivity)).trans ?_
            rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
            exact hN_dec
          rw [div_mul_eq_mul_div, div_le_one hcm_pos] at hdec1
          linarith
        linarith
      have hmb := minorResEntry_bounds_of_base (isHermitian_hermOfUpper x) hzs.ne'
        (c₀ := c_m / 2) (Φ := c_m / 16) (by positivity) (by positivity) hdb.1 hoff_prev
        (insert i (∅ : Finset (Fin N))) (by simp; linarith)
      have hj_not : j ∉ insert i (∅ : Finset (Fin N)) := by simp [hij.symm]
      have hshift := hmb.2.1 j hj_not
      rw [Finset.card_insert_of_notMem (Finset.notMem_empty i), Finset.card_empty, zero_add,
        pow_one] at hshift
      have hshift_le1 : ‖minorResEntry (hermOfUpper x) (zf b.succ) (insert i ∅) j j -
          (hermOfUpper x - zf b.succ • 1)⁻¹ j j‖ ≤ 1 := by
        refine hshift.trans ?_
        have hcalc : ((4 : ℝ) - 1) * (2 * (c_m / 16) ^ 2 / (c_m / 2)) = 3 * c_m / 64 := by
          field_simp [hcm_pos.ne']; ring
        rw [hcalc]; linarith
      have him_j : (minorResEntry (hermOfUpper x) (zf b.succ) (insert i ∅) j j).im ≤ 3 := by
        have htri := norm_add_le
          (minorResEntry (hermOfUpper x) (zf b.succ) (insert i ∅) j j -
            (hermOfUpper x - zf b.succ • 1)⁻¹ j j)
          ((hermOfUpper x - zf b.succ • 1)⁻¹ j j)
        simp only [sub_add_cancel] at htri
        exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
          (htri.trans (by linarith [hdb.2.1 j]))
      have hlin := hln_ok b.succ i j hij him_j
      have hrow := minorResEntry_offDiag_row (isHermitian_hermOfUpper x) hzs.ne'
        (T := ∅) (Finset.notMem_empty i) (Finset.notMem_empty j) hij
      rw [minorResEntry_empty, minorResEntry_empty] at hrow
      rw [hrow, norm_mul, norm_neg]
      calc ‖(hermOfUpper x - zf b.succ • 1)⁻¹ i i‖ * _
          ≤ 2 * ((N : ℝ) ^ δ₁ * Real.sqrt (3 / ((N : ℝ) * η b.succ))) :=
            mul_le_mul (hdb.2.1 i) hlin (norm_nonneg _) zero_le_two
        _ = 2 * Real.sqrt 3 * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η b.succ)⁻¹) := by
            rw [div_eq_mul_inv, Real.sqrt_mul (by norm_num)]; ring
  intro b i j hij
  have h1 := hoff_ok b.val b.isLt i j hij
  have hsf := gridEta_scale_facts hN1 hε (η₀ := η₀) (δ₁ := δ₁) b
  have hweak_ge : (N : ℝ) ^ (5 * δ₁) * ((N : ℝ) * η b)⁻¹ ^ ((1 : ℝ) / 4) ≤
      weakScale N δ₁ (zf b) := by
    rw [weakScale_def, gridPt_im]
    have hloc := localScale_pos (NeZero.pos N) (z := zf b)
      (by rw [gridPt_im]; exact gridEta_pos hN1 hε b)
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hNpos.le _)
  calc ‖(hermOfUpper x - zf b • 1)⁻¹ i j‖
      ≤ 2 * Real.sqrt 3 * (N : ℝ) ^ δ₁ * Real.sqrt (((N : ℝ) * η b)⁻¹) := h1
    _ ≤ (N : ℝ) ^ (4 * δ₁) * ((N : ℝ) ^ δ₁ * ((N : ℝ) * η b)⁻¹ ^ ((1 : ℝ) / 4)) := by
        rw [mul_assoc]
        exact mul_le_mul (by linarith)
          (mul_le_mul_of_nonneg_left hsf.2.2.2.1 (Real.rpow_nonneg hNpos.le _))
          (by positivity) (Real.rpow_nonneg hNpos.le _)
    _ = (N : ℝ) ^ (5 * δ₁) * ((N : ℝ) * η b)⁻¹ ^ ((1 : ℝ) / 4) := by
        rw [← mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
    _ ≤ weakScale N δ₁ (zf b) := hweak_ge

/-- **Weak Local Semicircle Law on `Λ_N`**: for any `δ₁ > 0` with `64 * δ₁ ≤ ε` and any
`D_out > 0`, both the diagonal error `‖G_{ii}(z) - m_sc(z)‖` and the off-diagonal entries
`‖G_{ij}(z)‖` (`i ≠ j`) are uniformly bounded by `weakScale N δ₁ z` across the entire spectral
lattice `gridPt` with failure probability `≤ C * N ^ (-D_out)` for all `N ≥ N₀`. -/
theorem weak_local_law_on_grid {c₁ c₂ c₃ ϑ B E₀ η₀ ε δ₁ D_out : ℝ}
    (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ₁ : 0 < δ₁) (hδ₁_le : 64 * δ₁ ≤ ε) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ (μ : UpperIdx N → Measure ℂ) [∀ q, IsProbabilityMeasure (μ q)],
        WignerProdHyp N c₁ c₂ c₃ ϑ B μ →
        (Measure.pi μ).real {x |
            ∃ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
              (∃ i : Fin N, weakScale N δ₁ (gridPt N ε E₀ η₀ a b) <
                ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
                  resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖) ∨
              (∃ i j : Fin N, i ≠ j ∧ weakScale N δ₁ (gridPt N ε E₀ η₀ a b) <
                ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j‖)} ≤
          C * (N : ℝ) ^ (-D_out) := by
  set η₁ : ℝ := max η₀ 4
  set c_m : ℝ := (1 + E₀ + η₁)⁻¹
  set α : ℝ := min c₁ (1 / 2)
  set δ₀ : ℝ := min (c_m / 4) (α * c_m ^ 2 / 96)
  set p : ℕ := Nat.ceil ((D_out + 14) / (2 * δ₁)) + 1
  have hp : 1 ≤ p := Nat.le_add_left 1 _
  have hp_exp : D_out + 12 ≤ 2 * (p : ℝ) * δ₁ := by
    have hceil : (D_out + 14) / (2 * δ₁) ≤ (p : ℝ) := by
      dsimp only [p]; rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil ((D_out + 14) / (2 * δ₁))]
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * δ₁)).mp hceil
    linarith
  set C_tot : ℝ := max 1 (((2 * E₀ + 3) * (η₁ + 3)) *
    (fluctMomentConst p (momentBound ϑ B (2 * p)) +
      (2 * p : ℝ) ^ (2 * p) * (1 + momentBound ϑ B p) ^ (2 * p)))
  set C_Υ : ℝ := Real.sqrt (η₁ + 3) + 2 * c₂
  set C_u : ℝ := (4 / α) * C_Υ + (8 * c₃ / α) * η₁
  set C_rw : ℝ := 2 * C_Υ + (4 / c_m ^ 2) * C_u ^ 2 + 4 * c₃ * η₁
  obtain ⟨N₁, hN₁⟩ := exists_nat_rpow_ge (γ := 1) (by norm_num)
    (max (max 2 (c₃ + 1)) (max (4 * (2 * α + 2 * c₃) / α) ((1 + E₀ + η₁) * 64)))
  obtain ⟨N₂, hN₂⟩ := exists_nat_rpow_ge (γ := ε / 4 - δ₁) (by linarith)
    (max (max ((6 * Real.sqrt C_rw + C_u) / δ₀) ((C_Υ + c₃) / δ₀))
      (64 * (2 * Real.sqrt 3) / c_m))
  obtain ⟨N₃, hN₃⟩ := exists_nat_rpow_ge (γ := 4 * δ₁) (by linarith)
    (max (6 * Real.sqrt C_rw + C_u + 1) (2 * Real.sqrt 3 + 1))
  obtain ⟨N₄, hN₄⟩ := exists_nat_rpow_ge (γ := 2) (by norm_num)
    (max (2 / Real.sqrt C_rw) (64 / c_m))
  refine ⟨C_tot, lt_of_lt_of_le one_pos (le_max_left _ _),
    max (max N₁ N₂) (max N₃ N₄), fun N _ hN_ge μ _ hW ↦ ?_⟩
  have hN_ge1 : max (max 2 (c₃ + 1))
      (max (4 * (2 * α + 2 * c₃) / α) ((1 + E₀ + η₁) * 64)) ≤ (N : ℝ) := by
    simpa [Real.rpow_one] using
      hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge)
  have hN_ge2 := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge)
  have hN_ge3 := hN₃ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge)
  have hN_ge4 : max (2 / Real.sqrt C_rw) (64 / c_m) ≤ (N : ℝ) ^ 2 := by
    have h := hN₄ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge)
    rwa [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h
  refine (measureReal_mono ?_).trans (weak_bad_event_prob hW hE₀ hε hp hp_exp)
  intro x hx
  by_contra hx_good
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hx_good
  rcases hx_good with ⟨hfl_raw, hln_raw⟩
  have hall (a : Fin (gridKE N E₀ + 1)) :
      ∀ b : Fin (gridKEta N η₀ + 1),
        (∀ i : Fin N, ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖ ≤
          weakScale N δ₁ (gridPt N ε E₀ η₀ a b)) ∧
        (∀ i j : Fin N, i ≠ j → ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j‖ ≤
          weakScale N δ₁ (gridPt N ε E₀ η₀ a b)) := by
    have hfl_ok (b : Fin (gridKEta N η₀ + 1)) (i : Fin N) :
        (∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
          (minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b) (insert i ∅) k k).im) ≤
            (N : ℝ) * 3 →
        ‖rowColFluct μ i (fun y ↦
          (minorResEntry (hermOfUpper y) (gridPt N ε E₀ η₀ a b) ∅ i i)⁻¹) x‖ ≤
          (N : ℝ) ^ δ₁ * Real.sqrt ((N : ℝ)⁻¹ + 3 / ((N : ℝ) * gridEta N ε η₀ b)) := by
      have h := hfl_raw ((a, b), i)
      simp only [Set.mem_ofPred_eq, not_and, not_lt] at h
      exact h
    have hln_ok (b : Fin (gridKEta N η₀ + 1)) (i j : Fin N) (hij : i ≠ j) :
        (minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b)
          (insert i (∅ : Finset (Fin N))) j j).im ≤ 3 →
        ‖∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
          hermOfUpper x i k *
            minorResEntry (hermOfUpper x) (gridPt N ε E₀ η₀ a b) (insert i ∅) k j‖ ≤
          (N : ℝ) ^ δ₁ * Real.sqrt (3 / ((N : ℝ) * gridEta N ε η₀ b)) := by
      have h := hln_raw ((a, b), (i, j))
      simp only [hij, ↓reduceIte, Set.mem_ofPred_eq, not_and, not_lt] at h
      exact h
    have hdiag := weak_diag_on_line hW hE₀ hε hδ₁ hδ₁_le a hfl_ok hN_ge1
      (le_trans (le_max_left _ _) hN_ge2) (le_trans (le_max_left _ _) hN_ge3)
      (le_trans (le_max_left _ _) hN_ge4)
    have hoff := weak_offdiag_on_line hE₀ hε a (fun b ↦ (hdiag b).1) hln_ok
      (le_trans (le_max_right _ _) hN_ge2) (le_trans (le_max_right _ _) hN_ge3)
      (le_trans (le_max_right _ _) hN_ge4)
    exact fun b ↦ ⟨(hdiag b).2, hoff b⟩
  rcases hx with ⟨a, b, ⟨i, hi⟩ | ⟨i, j, hij, hij_gt⟩⟩
  · exact not_lt_of_ge ((hall a b).1 i) hi
  · exact not_lt_of_ge ((hall a b).2 i j hij) hij_gt

end WeakLocalLaw

end ProbabilityTheory
end
