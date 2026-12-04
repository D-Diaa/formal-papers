module

public import PaperLib.Probability.RandomMatrixUniversality.AiryTridiagBlocks

/-!
# Uniform Discrete Gårding Tightness for the Coupled GOE Tridiagonal Form

Defines the discrete Sobolev-Airy energy `airyDiscreteEnergy` and discrete Wiener quadratic form
`airyWienerForm`, proves the deterministic discrete Gårding bound under `IsAdmissibleNoise B C`,
establishes the master coupled error bound on `IsAiryGoodEvent N c` for arbitrary `c ≥ 0`, and
deduces uniform discrete Gårding tightness (`airyTridiagForm_garding_tightness`).

## Main definitions

* `ProbabilityTheory.airyDiscreteEnergy`: positive discrete Sobolev-Airy energy on indices `< M`.
* `ProbabilityTheory.airyWienerForm`: discrete Wiener quadratic form
  `2 h⁻¹ ∑_{i < M} (B((i + 1) h) - B(i h)) u_i²`.
* `ProbabilityTheory.airyDiscreteShift`: explicit Gårding shift `2 + 32 C² + 1048576 C⁴`.

## Main results

* `ProbabilityTheory.airyDetForm_ge_energy_add_tail`: lower bound on `airyDetForm`.
* `ProbabilityTheory.abs_airyWienerForm_le`: deterministic Wiener form bound under
  `IsAdmissibleNoise B C`.
* `ProbabilityTheory.airyDetForm_add_wienerForm_ge`: deterministic discrete Gårding bound.
* `ProbabilityTheory.abs_airyTridiagForm_sub_det_wiener_le`: master coupled error bound on
  `IsAiryGoodEvent N c`.
* `ProbabilityTheory.airyTridiagForm_garding_tightness`: uniform discrete Gårding tightness on
  `IsAdmissibleNoise (airyWienerPath p.1) C` and `IsAiryGoodEvent N (1 / 64) p`.

## References

* J. A. Ramírez, B. Rider, and B. Virág, *Beta ensembles, stochastic Airy spectrum, and a
  diffusion*, J. Amer. Math. Soc. 24 (2011), 919--944.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace ProbabilityTheory

/-! ### Discrete energy, Wiener form, and deterministic lower bound -/

/-- Discrete Sobolev-Airy positive energy functional on indices `< M`. -/
def airyDiscreteEnergy (N : ℕ) (hN : 1 ≤ N) (M : ℕ) (u : Fin N → ℝ) : ℝ :=
  (airyMesh N)⁻¹ ^ 2 * (u ⟨0, hN⟩) ^ 2 +
  (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < M,
    (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
  ∑ i : Fin (N - 1) with i.val < M,
    (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
      ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
        (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.airyDiscreteEnergy`. -/
theorem airyDiscreteEnergy_def (N : ℕ) (hN : 1 ≤ N) (M : ℕ) (u : Fin N → ℝ) :
    airyDiscreteEnergy N hN M u =
      (airyMesh N)⁻¹ ^ 2 * (u ⟨0, hN⟩) ^ 2 +
      (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < M,
        (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
      ∑ i : Fin (N - 1) with i.val < M,
        (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
          ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) := by rfl

@[simp]
theorem airyDiscreteEnergy_zero_vec (N : ℕ) (hN : 1 ≤ N) (M : ℕ) :
    airyDiscreteEnergy N hN M 0 = 0 := by
  simp [airyDiscreteEnergy]

theorem airyDiscreteEnergy_nonneg (N : ℕ) (hN : 1 ≤ N) (M : ℕ) (u : Fin N → ℝ) :
    0 ≤ airyDiscreteEnergy N hN M u := by
  dsimp only [airyDiscreteEnergy]
  have h1 : 0 ≤ (airyMesh N)⁻¹ ^ 2 * (u ⟨0, hN⟩) ^ 2 := by positivity
  have h2 : 0 ≤ (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < M,
      (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h3 : 0 ≤ ∑ i : Fin (N - 1) with i.val < M,
      (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
        ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (airyMesh_pos hN).le) (by positivity)
  linarith

/-- Discrete Wiener quadratic form `2 h⁻¹ ∑_{i < M} (B((i + 1) h) - B(i h)) u_i²`. -/
def airyWienerForm (N : ℕ) (M : ℕ) (B : ℝ → ℝ) (u : Fin N → ℝ) : ℝ :=
  2 * (airyMesh N)⁻¹ * ∑ i : Fin (N - 1) with i.val < M,
    (B ((((i : ℕ) + 1 : ℕ) : ℝ) * airyMesh N) - B (((i : ℕ) : ℝ) * airyMesh N)) *
      (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.airyWienerForm`. -/
theorem airyWienerForm_def (N : ℕ) (M : ℕ) (B : ℝ → ℝ) (u : Fin N → ℝ) :
    airyWienerForm N M B u =
      2 * (airyMesh N)⁻¹ * ∑ i : Fin (N - 1) with i.val < M,
        (B ((((i : ℕ) + 1 : ℕ) : ℝ) * airyMesh N) - B (((i : ℕ) : ℝ) * airyMesh N)) *
          (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 := by rfl

@[simp]
theorem airyWienerForm_zero_vec (N M : ℕ) (B : ℝ → ℝ) :
    airyWienerForm N M B 0 = 0 := by
  simp [airyWienerForm]

/-- Explicit Gårding shift constant `2 + 32 C² + 1048576 C⁴` for discrete tightness. -/
def airyDiscreteShift (C : ℝ) : ℝ := 2 + 32 * C ^ 2 + 1048576 * C ^ 4

/-- Definitional unfolding of `ProbabilityTheory.airyDiscreteShift`. -/
theorem airyDiscreteShift_def (C : ℝ) :
    airyDiscreteShift C = 2 + 32 * C ^ 2 + 1048576 * C ^ 4 := by rfl

theorem airyDiscreteShift_nonneg (C : ℝ) : 0 ≤ airyDiscreteShift C := by
  dsimp only [airyDiscreteShift]; positivity

/-- Helper: shifted filtered sum of squares over `< M` is bounded by total squared norm. -/
private lemma sum_sq_filter_lt_le {N M : ℕ} (u : Fin N → ℝ) (s : ℕ) (hs : s ≤ 1) :
    ∑ i : Fin (N - 1) with i.val < M, (u ⟨i.val + s, by omega⟩) ^ 2 ≤
      ∑ j : Fin N, (u j) ^ 2 := by
  let f : Fin (N - 1) → Fin N := fun i ↦ ⟨i.val + s, by omega⟩
  have hf : Function.Injective f := fun a b h ↦ by
    have hv := congrArg Fin.val h; dsimp only [f] at hv; exact Fin.ext (by omega)
  have himg := Finset.sum_image (f := fun j : Fin N ↦ (u j) ^ 2)
    (s := Finset.univ.filter (fun i : Fin (N - 1) ↦ i.val < M)) (g := f)
    (fun a _ b _ h ↦ hf h)
  rw [← himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- Helper: block end `coupledBlockStart N (n + 1)` is at most `coupledCutoffIdx N` for `n < K`. -/
private lemma coupledBlockStart_succ_le_cutoff {N n : ℕ} (hn : n < coupledCutoffBlocks N) :
    coupledBlockStart N (n + 1) ≤ coupledCutoffIdx N := by
  rw [coupledCutoffIdx_def]
  exact coupledBlockStart_mono N hn

/-- Helper: shifted filtered sum of squares over `≥ M` is bounded by tail squared norm. -/
private lemma sum_sq_filter_ge_le {N M : ℕ} (u : Fin N → ℝ) (s : ℕ) (hs : s ≤ 1) :
    ∑ i : Fin (N - 1) with M ≤ i.val, (u ⟨i.val + s, by omega⟩) ^ 2 ≤
      ∑ j : Fin N with M ≤ j.val, (u j) ^ 2 := by
  let f : Fin (N - 1) → Fin N := fun i ↦ ⟨i.val + s, by omega⟩
  have hf : Function.Injective f := fun a b h ↦ by
    have hv := congrArg Fin.val h; dsimp only [f] at hv; exact Fin.ext (by omega)
  have hsub : (Finset.univ.filter (fun i : Fin (N - 1) ↦ M ≤ i.val)).image f ⊆
      Finset.univ.filter (fun j : Fin N ↦ M ≤ j.val) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hi).2; dsimp only [f]; omega⟩
  have himg := Finset.sum_image (f := fun j : Fin N ↦ (u j) ^ 2)
    (s := Finset.univ.filter (fun i : Fin (N - 1) ↦ M ≤ i.val)) (g := f)
    (fun a _ b _ h ↦ hf h)
  rw [← himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _

/-- Lower bound on `airyDetForm` in terms of `airyDiscreteEnergy` and tail mass. -/
theorem airyDetForm_ge_energy_add_tail {N : ℕ} (hN : 64 ≤ N) (u : Fin N → ℝ) :
    (1 / 2 : ℝ) * airyDiscreteEnergy N (by omega) (coupledCutoffIdx N) u +
      (1 / 8 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) *
        (∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (u j) ^ 2) ≤
      airyDetForm N (by omega) u := by
  have hN1 : 1 ≤ N := by omega
  have hN8 : 8 ≤ N := by omega
  let M := coupledCutoffIdx N
  have hM_half : M < N / 2 := coupledCutoffIdx_lt_half hN
  have hM_pred : M ≤ N - 1 := coupledCutoffIdx_le_pred hN
  rw [airyDetForm_def]
  dsimp only [airyDiscreteEnergy]
  have hsplit : ∑ i : Fin (N - 1),
        (airySubdiagRatio N i *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
          (1 - airySubdiagRatio N i) *
            ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)) =
      (∑ i : Fin (N - 1) with i.val < M,
        (airySubdiagRatio N i *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
          (1 - airySubdiagRatio N i) *
            ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2))) +
      (∑ i : Fin (N - 1) with M ≤ i.val,
        (airySubdiagRatio N i *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
          (1 - airySubdiagRatio N i) *
            ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2))) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (N - 1) ↦ i.val < M)]
    congr 1
    refine Finset.sum_congr (by ext i; simp [not_lt]) fun _ _ ↦ rfl
  rw [hsplit]
  have hlow : (1 / 2 : ℝ) * ((airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < M,
        (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
      ∑ i : Fin (N - 1) with i.val < M,
        (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
          ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)) ≤
      (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < M,
        (airySubdiagRatio N i *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
          (1 - airySubdiagRatio N i) *
            ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiM : i.val < M := (Finset.mem_filter.mp hi).2
    have hrat : (1 / 2 : ℝ) ≤ airySubdiagRatio N i :=
      airySubdiagRatio_ge_half hN8 (hiM.trans hM_half)
    have hpot := airyMesh_inv_sq_mul_one_sub_ratio_ge hN1 i
    have h1 : (1 / 2 : ℝ) * ((airyMesh N)⁻¹ ^ 2 *
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) ≤
        (airyMesh N)⁻¹ ^ 2 * (airySubdiagRatio N i *
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) :=
              by
      have hnn : 0 ≤ (airyMesh N)⁻¹ ^ 2 *
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 :=
        by positivity
      nlinarith
    have h2 : (1 / 2 : ℝ) * ((((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
          ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)) ≤
        (airyMesh N)⁻¹ ^ 2 * ((1 - airySubdiagRatio N i) *
          ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)) := by
      have hnn : 0 ≤ (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 := by positivity
      nlinarith
    linarith
  have htail : (1 / 8 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) *
        (∑ j : Fin N with M ≤ j.val, (u j) ^ 2) ≤
      (airyMesh N)⁻¹ ^ 2 * (u ⟨N - 1, Nat.sub_lt hN1 zero_lt_one⟩) ^ 2 +
      (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with M ≤ i.val,
        (airySubdiagRatio N i *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
          (1 - airySubdiagRatio N i) *
            ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)) := by
    have htail_split : ∑ j : Fin N with M ≤ j.val, (u j) ^ 2 =
        (u ⟨N - 1, Nat.sub_lt hN1 zero_lt_one⟩) ^ 2 +
          ∑ i : Fin (N - 1) with M ≤ i.val, (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 := by
      have hmem : (⟨N - 1, Nat.sub_lt hN1 zero_lt_one⟩ : Fin N) ∈
          Finset.univ.filter (fun j : Fin N ↦ M ≤ j.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_pred⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine (Finset.sum_bij (fun i _ ↦ ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ?_ ?_ ?_ ?_).symm
      · intro i hi
        refine Finset.mem_erase.mpr ⟨?_,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩⟩
        intro hEq
        have hv := congrArg Fin.val hEq
        dsimp only at hv
        omega
      · intro a _ b _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
      · intro j hj
        rcases Finset.mem_erase.mp hj with ⟨hne, hjf⟩
        have hjlt : j.val < N - 1 := by
          have hneq : j.val ≠ N - 1 := fun h ↦ hne (Fin.ext h)
          omega
        exact ⟨⟨j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hjf).2⟩, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [htail_split, mul_add]
    have hend : (1 / 8 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) *
        (u ⟨N - 1, Nat.sub_lt hN1 zero_lt_one⟩) ^ 2 ≤
        (airyMesh N)⁻¹ ^ 2 * (u ⟨N - 1, Nat.sub_lt hN1 zero_lt_one⟩) ^ 2 := by
      rw [airyMesh_inv_sq hN1]
      have hnn : 0 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * (u ⟨N - 1, Nat.sub_lt hN1 zero_lt_one⟩) ^ 2 := by
        positivity
      linarith
    have hmid : (1 / 8 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) *
          (∑ i : Fin (N - 1) with M ≤ i.val, (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) ≤
        (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with M ≤ i.val,
          (airySubdiagRatio N i *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (1 - airySubdiagRatio N i) *
              ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hiM : M ≤ i.val := (Finset.mem_filter.mp hi).2
      have hge := airyMesh_inv_sq_mul_one_sub_ratio_ge_tail hN hiM
      have hnn1 : 0 ≤ airySubdiagRatio N i *
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 :=
        mul_nonneg (airySubdiagRatio_nonneg N i) (sq_nonneg _)
      have hnn2 : 0 ≤ (1 - airySubdiagRatio N i) *
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 :=
        mul_nonneg (sub_nonneg.mpr (airySubdiagRatio_le_one hN1 i)) (sq_nonneg _)
      have hnn3 : 0 ≤ (airyMesh N)⁻¹ ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_right hge (sq_nonneg (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩))
      nlinarith
    linarith
  have hu0 : (1 / 2 : ℝ) * ((airyMesh N)⁻¹ ^ 2 * (u ⟨0, hN1⟩) ^ 2) ≤
      (airyMesh N)⁻¹ ^ 2 * (u ⟨0, hN1⟩) ^ 2 := by
    have : 0 ≤ (airyMesh N)⁻¹ ^ 2 * (u ⟨0, hN1⟩) ^ 2 := by positivity
    linarith
  nlinarith

/-! ### Deterministic bound on the discrete Wiener quadratic form -/

/-- Double-sum helper: `∑_{j < m - 1} (v (k + j + 1) + v (k + j)) ≤ 2 * ∑_{j < m} v (k + j)`. -/
private lemma sum_adj_pair_le_two_mul {k m : ℕ} (hm : 0 < m) (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∑ j ∈ Finset.range (m - 1), (v (k + j + 1) + v (k + j)) ≤
      2 * ∑ j ∈ Finset.range m, v (k + j) := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.range (m - 1), v (k + j) ≤ ∑ j ∈ Finset.range m, v (k + j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le m 1)) (fun _ _ _ ↦ hv _)
  have h2 : ∑ j ∈ Finset.range (m - 1), v (k + j + 1) ≤ ∑ j ∈ Finset.range m, v (k + j) := by
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    conv_rhs => rw [hm_eq, Finset.sum_range_succ']
    have h0 : 0 ≤ v (k + 0) := hv _
    have hsh : ∑ j ∈ Finset.range (m - 1), v (k + j + 1) =
        ∑ j ∈ Finset.range (m - 1), v (k + (j + 1)) :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [Nat.add_assoc]
    linarith
  linarith

/-- Zero-padded shifted square `u_{i+s}^2` on `ℕ`. -/
private def airySqExt (N : ℕ) (u : Fin N → ℝ) (s i : ℕ) : ℝ :=
  if h : i + s < N then (u ⟨i + s, h⟩) ^ 2 else 0

/-- Zero-padded discrete gradient square `(u_{i+1} - u_i)^2` on `ℕ`. -/
private def airyGradSqExt (N : ℕ) (u : Fin N → ℝ) (i : ℕ) : ℝ :=
  if h : i < N - 1 then
    (u ⟨i + 1, Nat.add_lt_of_lt_sub h⟩ - u ⟨i, Nat.lt_of_lt_pred h⟩) ^ 2
  else 0

private lemma airySqExt_nonneg (N : ℕ) (u : Fin N → ℝ) (s i : ℕ) : 0 ≤ airySqExt N u s i := by
  dsimp only [airySqExt]; split_ifs <;> positivity

private lemma airyGradSqExt_nonneg (N : ℕ) (u : Fin N → ℝ) (i : ℕ) : 0 ≤ airyGradSqExt N u i := by
  dsimp only [airyGradSqExt]; split_ifs <;> positivity

private lemma sum_blocks_grad_eq {N : ℕ} (hN : 64 ≤ N) (u : Fin N → ℝ) :
    ∑ n ∈ Finset.range (coupledCutoffBlocks N),
      ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
        airyGradSqExt N u (coupledBlockStart N n + j) =
      ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
        (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 := by
  have hN8 : 8 ≤ N := by omega
  have hM_pred : coupledCutoffIdx N ≤ N - 1 := coupledCutoffIdx_le_pred hN
  rw [sum_lt_cutoff_eq_sum_blocks hN8 hM_pred]
  rfl

private lemma block_idx_lt_pred {N n j : ℕ} (hN : 64 ≤ N) (hn : n < coupledCutoffBlocks N)
    (hj : j < coupledBlockStart N (n + 1) - coupledBlockStart N n) :
    coupledBlockStart N n + j < N - 1 := by
  have hN8 : 8 ≤ N := by omega
  have hM_pred : coupledCutoffIdx N ≤ N - 1 := coupledCutoffIdx_le_pred hN
  have hkn_add : coupledBlockStart N n +
      (coupledBlockStart N (n + 1) - coupledBlockStart N n) = coupledBlockStart N (n + 1) :=
    Nat.add_sub_of_le (coupledBlockStart_lt_succ hN8 n).le
  have hkn_le : coupledBlockStart N (n + 1) ≤ coupledCutoffIdx N :=
    coupledBlockStart_succ_le_cutoff hn
  omega

private lemma sum_blocks_pot_eq {N : ℕ} (hN : 64 ≤ N) (u : Fin N → ℝ) (s : ℕ) (hs : s ≤ 1) :
    ∑ n ∈ Finset.range (coupledCutoffBlocks N),
      ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
        (((coupledBlockStart N n + j + 1 : ℕ) : ℝ) * airyMesh N) *
          airySqExt N u s (coupledBlockStart N n + j) =
      ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
        (((i.val + 1 : ℕ) : ℝ) * airyMesh N) * (u ⟨i.val + s, by omega⟩) ^ 2 := by
  rw [sum_lt_cutoff_eq_sum_blocks (by omega) (coupledCutoffIdx_le_pred hN)]
  refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt1 := block_idx_lt_pred hN (Finset.mem_range.mp hn) (Finset.mem_range.mp hj)
  have hlt2 : coupledBlockStart N n + j + s < N := by omega
  simp only [hlt1, dite_true, airySqExt, hlt2]

private lemma sum_blocks_sqExt_le {N : ℕ} (hN : 64 ≤ N) (u : Fin N → ℝ) (s : ℕ) (hs : s ≤ 1) :
    ∑ n ∈ Finset.range (coupledCutoffBlocks N),
      ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
        airySqExt N u s (coupledBlockStart N n + j) ≤ ∑ j : Fin N, (u j) ^ 2 := by
  have heq : ∑ n ∈ Finset.range (coupledCutoffBlocks N),
        ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
          airySqExt N u s (coupledBlockStart N n + j) =
      ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N, (u ⟨i.val + s, by omega⟩) ^ 2 := by
    rw [sum_lt_cutoff_eq_sum_blocks (by omega) (coupledCutoffIdx_le_pred hN)]
    refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt1 := block_idx_lt_pred hN (Finset.mem_range.mp hn) (Finset.mem_range.mp hj)
    have hlt2 : coupledBlockStart N n + j + s < N := by omega
    simp only [hlt1, dite_true, airySqExt, hlt2]
  rw [heq]
  exact sum_sq_filter_lt_le (M := coupledCutoffIdx N) u s hs

/-- Single-block estimate for `airyWienerForm` under `IsAdmissibleNoise B C`. -/
private lemma abs_airyWiener_block_le {N : ℕ} (hN : 64 ≤ N) {B : ℝ → ℝ} {C : ℝ}
    (hB : IsAdmissibleNoise B C) (u : Fin N → ℝ) {n : ℕ} (hn : n < coupledCutoffBlocks N) :
    2 * (airyMesh N)⁻¹ *
      |∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
        (B ((((coupledBlockStart N n + j + 1 : ℕ) : ℝ)) * airyMesh N) -
          B (((coupledBlockStart N n + j : ℕ) : ℝ) * airyMesh N)) *
        airySqExt N u 0 (coupledBlockStart N n + j)| ≤
      (1 / 8 : ℝ) * (airyMesh N)⁻¹ ^ 2 *
        ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
          airyGradSqExt N u (coupledBlockStart N n + j) +
      (1 / 8 : ℝ) *
        ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
          (((coupledBlockStart N n + j + 1 : ℕ) : ℝ) * airyMesh N) *
            airySqExt N u 0 (coupledBlockStart N n + j) +
      airyDiscreteShift C *
        ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
          airySqExt N u 0 (coupledBlockStart N n + j) := by
  set kn := coupledBlockStart N n
  set mn := coupledBlockStart N (n + 1) - kn
  let v : ℕ → ℝ := airySqExt N u 0
  let Δ : ℕ → ℝ := fun i ↦ B ((((i + 1 : ℕ) : ℝ)) * airyMesh N) - B ((i : ℝ) * airyMesh N)
  have hN1 : 1 ≤ N := by omega
  have hN8 : 8 ≤ N := by omega
  have hh := airyMesh_pos hN1
  have hh_le1 : airyMesh N ≤ 1 := (airyMesh_le_half hN8).trans (by norm_num)
  have hkn_lt : kn < coupledBlockStart N (n + 1) := coupledBlockStart_lt_succ hN8 n
  have hkn_add : kn + mn = coupledBlockStart N (n + 1) := Nat.add_sub_of_le hkn_lt.le
  have hkn_le_M : coupledBlockStart N (n + 1) ≤ coupledCutoffIdx N :=
    coupledBlockStart_succ_le_cutoff hn
  have hM_pred : coupledCutoffIdx N ≤ N - 1 := coupledCutoffIdx_le_pred hN
  have hosc : ∀ r ≤ mn, |∑ j ∈ Finset.range r, Δ (kn + j)| ≤
      2 * C * (1 + (n : ℝ)) ^ ((1 : ℝ) / 4) := by
    intro r hr
    have htele : ∑ j ∈ Finset.range r, Δ (kn + j) =
        B (((kn + r : ℕ) : ℝ) * airyMesh N) - B ((kn : ℝ) * airyMesh N) := by
      have hrew : ∑ j ∈ Finset.range r, Δ (kn + j) =
          ∑ j ∈ Finset.range r,
            (B (((kn + (j + 1) : ℕ) : ℝ) * airyMesh N) - B (((kn + j : ℕ) : ℝ) * airyMesh N)) :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [Δ, Nat.add_assoc]
      rw [hrew]
      simpa using Finset.sum_range_sub (fun j ↦ B (((kn + j : ℕ) : ℝ) * airyMesh N)) r
    rw [htele]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [add_zero, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg zero_le_two hB.nonneg) (by positivity)
    · have hkn_le_n : (kn : ℝ) * airyMesh N ≤ (n : ℝ) := coupledBlockStart_mul_mesh_le hN1 n
      have hn_le_kn1 : (n : ℝ) ≤ (kn : ℝ) * airyMesh N + 1 := by
        have hlt := lt_coupledBlockStart_add_one_mul_mesh hN1 n
        push_cast at hlt
        nlinarith only [hlt, hh_le1]
      have hosc1 : |B (n : ℝ) - B ((kn : ℝ) * airyMesh N)| ≤
          C * (1 + (n : ℝ)) ^ ((1 : ℝ) / 4) := by
        have h1 := hB.osc_le ((kn : ℝ) * airyMesh N) (by positivity) (n : ℝ) ⟨hkn_le_n, hn_le_kn1⟩
        have hrp : (1 + (kn : ℝ) * airyMesh N) ^ ((1 : ℝ) / 4) ≤
            (1 + (n : ℝ)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) (by linarith only [hkn_le_n]) (by positivity)
        exact h1.trans (mul_le_mul_of_nonneg_left hrp hB.nonneg)
      have hbds := block_elem_mesh_bounds hN1 (by omega : kn ≤ kn + r - 1)
        (by omega : kn + r - 1 < coupledBlockStart N (n + 1))
      have hr_eq : kn + r - 1 + 1 = kn + r := by omega
      rw [hr_eq] at hbds
      have hosc2 : |B (((kn + r : ℕ) : ℝ) * airyMesh N) - B (n : ℝ)| ≤
          C * (1 + (n : ℝ)) ^ ((1 : ℝ) / 4) :=
        hB.osc_le (n : ℝ) (Nat.cast_nonneg n) _ ⟨hbds.1.le, hbds.2⟩
      have htri : |B (((kn + r : ℕ) : ℝ) * airyMesh N) - B ((kn : ℝ) * airyMesh N)| ≤
          |B (((kn + r : ℕ) : ℝ) * airyMesh N) - B (n : ℝ)| +
            |B (n : ℝ) - B ((kn : ℝ) * airyMesh N)| := by
        rw [show B (((kn + r : ℕ) : ℝ) * airyMesh N) - B ((kn : ℝ) * airyMesh N) =
          (B (((kn + r : ℕ) : ℝ) * airyMesh N) - B (n : ℝ)) +
            (B (n : ℝ) - B ((kn : ℝ) * airyMesh N)) by ring]
        exact abs_add_le _ _
      linarith only [htri, hosc1, hosc2]
  have hv_nn : ∀ i, 0 ≤ v i := airySqExt_nonneg N u 0
  have hsbp := abs_block_weighted_sum_le hkn_lt Δ v hosc
  simp_rw [abs_of_nonneg (hv_nn _)] at hsbp
  have hmul_sbp := mul_le_mul_of_nonneg_left hsbp (by positivity : 0 ≤ 2 * (airyMesh N)⁻¹)
  rw [mul_add] at hmul_sbp
  have hmn_ge := coupledBlockLen_ge hN8 n
  have hmn_pos : (0 : ℝ) < (mn : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn_lt)
  have hinv_le : (airyMesh N)⁻¹ / (mn : ℝ) ≤ 2 :=
    (div_le_iff₀ hmn_pos).mpr (by linarith only [hmn_ge])
  let x : ℝ := 1 + (n : ℝ)
  have hx_pos : 0 < x := by positivity
  have hx14_sq : (x ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hx_pos.le]
    congr 1; norm_num
  have hx12_sq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx_pos.le
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range mn, v (kn + j) := Finset.sum_nonneg fun _ _ ↦ hv_nn _
  have hpart1 : 2 * (airyMesh N)⁻¹ * ((2 * C * x ^ ((1 : ℝ) / 4) / (mn : ℝ)) *
      ∑ j ∈ Finset.range mn, v (kn + j)) ≤
      ((1 / 16 : ℝ) * x + 32 * C ^ 2 + 1) * ∑ j ∈ Finset.range mn, v (kn + j) := by
    have hcoef : 2 * (airyMesh N)⁻¹ * (2 * C * x ^ ((1 : ℝ) / 4) / (mn : ℝ)) ≤
        8 * C * x ^ ((1 : ℝ) / 4) := by
      have hrew : 2 * (airyMesh N)⁻¹ * (2 * C * x ^ ((1 : ℝ) / 4) / (mn : ℝ)) =
          4 * C * x ^ ((1 : ℝ) / 4) * ((airyMesh N)⁻¹ / (mn : ℝ)) := by ring
      rw [hrew]
      have hnn : 0 ≤ 4 * C * x ^ ((1 : ℝ) / 4) :=
        mul_nonneg (mul_nonneg (by norm_num) hB.nonneg) (by positivity)
      nlinarith only [hinv_le, hnn]
    have hyoung : 8 * C * x ^ ((1 : ℝ) / 4) ≤ (1 / 16 : ℝ) * x + 32 * C ^ 2 + 1 := by
      have h1 : 8 * C * x ^ ((1 : ℝ) / 4) ≤ 32 * C ^ 2 + (1 / 2 : ℝ) * Real.sqrt x := by
        nlinarith only [sq_nonneg (8 * C - x ^ ((1 : ℝ) / 4)), hx14_sq]
      have h2 : (1 / 2 : ℝ) * Real.sqrt x ≤ (1 / 16 : ℝ) * x + 1 := by
        nlinarith only [sq_nonneg (Real.sqrt x - 4), hx12_sq]
      linarith only [h1, h2]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcoef.trans hyoung) hsum_nn
  have hpart2 : 2 * (airyMesh N)⁻¹ * ((2 * (2 * C * x ^ ((1 : ℝ) / 4))) *
      ∑ j ∈ Finset.range (mn - 1), |v (kn + j + 1) - v (kn + j)|) ≤
      (1 / 8 : ℝ) * (airyMesh N)⁻¹ ^ 2 * ∑ j ∈ Finset.range mn, airyGradSqExt N u (kn + j) +
      ((1 / 16 : ℝ) * x + 1048576 * C ^ 4) * ∑ j ∈ Finset.range mn, v (kn + j) := by
    have hterm (j : ℕ) (hj : j ∈ Finset.range (mn - 1)) :
        8 * C * x ^ ((1 : ℝ) / 4) * (airyMesh N)⁻¹ * |v (kn + j + 1) - v (kn + j)| ≤
          (1 / 8 : ℝ) * (airyMesh N)⁻¹ ^ 2 * airyGradSqExt N u (kn + j) +
          256 * C ^ 2 * Real.sqrt x * (v (kn + j + 1) + v (kn + j)) := by
      have hjlt : j < mn - 1 := Finset.mem_range.mp hj
      have hlt1 : kn + j < N - 1 := by omega
      have hlt2 : kn + j < N := by omega
      have hlt3 : kn + j + 1 < N := by omega
      simp only [airyGradSqExt, hlt1, dite_true, v, airySqExt, add_zero, hlt2, hlt3]
      let a := u ⟨kn + j + 1, by omega⟩
      let b := u ⟨kn + j, by omega⟩
      rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
      let α := 8 * C * x ^ ((1 : ℝ) / 4)
      have hα_sq : α ^ 2 = 64 * C ^ 2 * Real.sqrt x := by
        dsimp only [α]; rw [mul_pow, mul_pow, hx14_sq]; ring
      have h1 : α * ((airyMesh N)⁻¹ * |a - b|) * |a + b| ≤
          (1 / 8 : ℝ) * ((airyMesh N)⁻¹ * |a - b|) ^ 2 + 2 * α ^ 2 * |a + b| ^ 2 := by
        nlinarith only [sq_nonneg ((airyMesh N)⁻¹ * |a - b| - 4 * α * |a + b|)]
      have h2 : |a + b| ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
        rw [sq_abs]; nlinarith only [sq_nonneg (a - b)]
      have h3 : ((airyMesh N)⁻¹ * |a - b|) ^ 2 = (airyMesh N)⁻¹ ^ 2 * (a - b) ^ 2 := by
        rw [mul_pow, sq_abs]
      have hα2_nn : 0 ≤ α ^ 2 := sq_nonneg α
      have hrew : 8 * C * x ^ ((1 : ℝ) / 4) * (airyMesh N)⁻¹ * (|a - b| * |a + b|) =
          α * ((airyMesh N)⁻¹ * |a - b|) * |a + b| := by dsimp only [α]; ring
      rw [hrew]
      nlinarith only [h1, h2, h3, hα_sq, hα2_nn]
    have hsum_le : 2 * (airyMesh N)⁻¹ * ((2 * (2 * C * x ^ ((1 : ℝ) / 4))) *
        ∑ j ∈ Finset.range (mn - 1), |v (kn + j + 1) - v (kn + j)|) ≤
        (1 / 8 : ℝ) * (airyMesh N)⁻¹ ^ 2 *
          ∑ j ∈ Finset.range (mn - 1), airyGradSqExt N u (kn + j) +
        256 * C ^ 2 * Real.sqrt x *
          ∑ j ∈ Finset.range (mn - 1), (v (kn + j + 1) + v (kn + j)) := by
      have hlhs : 2 * (airyMesh N)⁻¹ * ((2 * (2 * C * x ^ ((1 : ℝ) / 4))) *
          ∑ j ∈ Finset.range (mn - 1), |v (kn + j + 1) - v (kn + j)|) =
          ∑ j ∈ Finset.range (mn - 1),
            8 * C * x ^ ((1 : ℝ) / 4) * (airyMesh N)⁻¹ * |v (kn + j + 1) - v (kn + j)| := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hlhs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hterm
    have hgrad_mono : ∑ j ∈ Finset.range (mn - 1), airyGradSqExt N u (kn + j) ≤
        ∑ j ∈ Finset.range mn, airyGradSqExt N u (kn + j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le mn 1))
        (fun _ _ _ ↦ airyGradSqExt_nonneg N u _)
    have hv_double := sum_adj_pair_le_two_mul (k := kn) (Nat.sub_pos_of_lt hkn_lt) v hv_nn
    have hsqrt_young : 512 * C ^ 2 * Real.sqrt x ≤ (1 / 16 : ℝ) * x + 1048576 * C ^ 4 := by
      nlinarith only [sq_nonneg (Real.sqrt x / 4 - 1024 * C ^ 2), hx12_sq]
    have hA := mul_le_mul_of_nonneg_left hgrad_mono
      (by positivity : 0 ≤ (1 / 8 : ℝ) * (airyMesh N)⁻¹ ^ 2)
    have hB' := mul_le_mul_of_nonneg_left hv_double (by positivity : 0 ≤ 256 * C ^ 2 * Real.sqrt x)
    have hC' := mul_le_mul_of_nonneg_right hsqrt_young hsum_nn
    linarith only [hsum_le, hA, hB', hC']
  have hpot_x : (1 / 8 : ℝ) * x * ∑ j ∈ Finset.range mn, v (kn + j) ≤
      (1 / 8 : ℝ) * ∑ j ∈ Finset.range mn, (((kn + j + 1 : ℕ) : ℝ) * airyMesh N) * v (kn + j) +
      (1 / 8 : ℝ) * ∑ j ∈ Finset.range mn, v (kn + j) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjlt := Finset.mem_range.mp hj
    have hbds := block_elem_mesh_bounds hN1 (Nat.le_add_right kn j) (by omega)
    have hvn : 0 ≤ v (kn + j) := hv_nn _
    have h1x : x ≤ ((kn + j + 1 : ℕ) : ℝ) * airyMesh N + 1 := by
      dsimp only [x]; linarith only [hbds.1]
    have hmul_x := mul_le_mul_of_nonneg_right h1x hvn
    linarith only [hmul_x]
  have hshift : (32 * C ^ 2 + 1 + 1048576 * C ^ 4 + 1 / 8 : ℝ) ≤ airyDiscreteShift C := by
    dsimp only [airyDiscreteShift]; linarith
  have hcomb : ((1 / 16 : ℝ) * x + 32 * C ^ 2 + 1) * ∑ j ∈ Finset.range mn, v (kn + j) +
      ((1 / 16 : ℝ) * x + 1048576 * C ^ 4) * ∑ j ∈ Finset.range mn, v (kn + j) ≤
      (1 / 8 : ℝ) * ∑ j ∈ Finset.range mn, (((kn + j + 1 : ℕ) : ℝ) * airyMesh N) * v (kn + j) +
      airyDiscreteShift C * ∑ j ∈ Finset.range mn, v (kn + j) := by
    have hmul_s := mul_le_mul_of_nonneg_right hshift hsum_nn
    linarith only [hpot_x, hmul_s]
  linarith only [hmul_sbp, hpart1, hpart2, hcomb]

/-- Deterministic bound on `|airyWienerForm N (coupledCutoffIdx N) B u|` under
`IsAdmissibleNoise B C`. -/
theorem abs_airyWienerForm_le {N : ℕ} (hN : 64 ≤ N) {B : ℝ → ℝ} {C : ℝ}
    (hB : IsAdmissibleNoise B C) (u : Fin N → ℝ) :
    |airyWienerForm N (coupledCutoffIdx N) B u| ≤
      (1 / 8 : ℝ) * airyDiscreteEnergy N (by omega) (coupledCutoffIdx N) u +
        airyDiscreteShift C * (∑ j : Fin N, (u j) ^ 2) := by
  have hN1 : 1 ≤ N := by omega
  have hN8 : 8 ≤ N := by omega
  have hh := airyMesh_pos hN1
  have hM_pred : coupledCutoffIdx N ≤ N - 1 := coupledCutoffIdx_le_pred hN
  rw [airyWienerForm, sum_lt_cutoff_eq_sum_blocks hN8 hM_pred, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * (airyMesh N)⁻¹)]
  have hsum_eq :
      2 * (airyMesh N)⁻¹ * |∑ n ∈ Finset.range (coupledCutoffBlocks N),
        ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
          if h : coupledBlockStart N n + j < N - 1 then
            (B ((((coupledBlockStart N n + j : ℕ) + 1 : ℕ) : ℝ) * airyMesh N) -
              B (((coupledBlockStart N n + j : ℕ) : ℝ) * airyMesh N)) *
              (u ⟨coupledBlockStart N n + j, Nat.lt_of_lt_pred h⟩) ^ 2
          else 0| ≤
      ∑ n ∈ Finset.range (coupledCutoffBlocks N),
        2 * (airyMesh N)⁻¹ * |∑ j ∈ Finset.range
          (coupledBlockStart N (n + 1) - coupledBlockStart N n),
            (B ((((coupledBlockStart N n + j + 1 : ℕ) : ℝ)) * airyMesh N) -
              B (((coupledBlockStart N n + j : ℕ) : ℝ) * airyMesh N)) *
              airySqExt N u 0 (coupledBlockStart N n + j)| := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun n hn ↦ ?_))
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt1 := block_idx_lt_pred hN (Finset.mem_range.mp hn) (Finset.mem_range.mp hj)
    have hlt2 : coupledBlockStart N n + j < N := by omega
    simp only [hlt1, dite_true, airySqExt, add_zero, hlt2]
  have hsum_bd := hsum_eq.trans
    (Finset.sum_le_sum fun n hn ↦ abs_airyWiener_block_le hN hB u (Finset.mem_range.mp hn))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_blocks_grad_eq hN u, sum_blocks_pot_eq hN u 0 (by omega)] at hsum_bd
  simp only [add_zero] at hsum_bd
  have hnorm_le := sum_blocks_sqExt_le hN u 0 (by omega)
  have hpot_le : ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
        (((i.val + 1 : ℕ) : ℝ) * airyMesh N) * (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 ≤
      ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
        (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
          ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) hh.le)
  have hu0_nn : 0 ≤ (airyMesh N)⁻¹ ^ 2 * (u ⟨0, hN1⟩) ^ 2 := by positivity
  have hnorm_mul := mul_le_mul_of_nonneg_left hnorm_le (airyDiscreteShift_nonneg C)
  dsimp only [airyDiscreteEnergy]
  linarith only [hsum_bd, hpot_le, hu0_nn, hnorm_mul]

/-- Deterministic discrete Gårding lower bound for `airyDetForm + airyWienerForm` under
`IsAdmissibleNoise B C`. -/
theorem airyDetForm_add_wienerForm_ge {N : ℕ} (hN : 64 ≤ N) {B : ℝ → ℝ} {C : ℝ}
    (hB : IsAdmissibleNoise B C) (u : Fin N → ℝ) :
    (3 / 8 : ℝ) * airyDiscreteEnergy N (by omega) (coupledCutoffIdx N) u +
      (1 / 8 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) *
        (∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (u j) ^ 2) -
      airyDiscreteShift C * (∑ j : Fin N, (u j) ^ 2) ≤
      airyDetForm N (by omega) u + airyWienerForm N (coupledCutoffIdx N) B u := by
  have hdet := airyDetForm_ge_energy_add_tail hN u
  have hW := abs_airyWienerForm_le hN hB u
  linarith [(abs_le.mp hW).1]

/-! ### Per-term bounds and master coupled error bound -/

private noncomputable def airyCenteredDelta (N : ℕ) (p : AiryCouplingSpace) (i : ℕ) : ℝ :=
  if h : i < N - 1 then (N : ℝ) ^ (-(1 : ℝ) / 6) * coupledCenteredRes N p ⟨i, h⟩ else 0

/-- Single-block estimate for a centered residual weighted sum on `IsAiryGoodEvent N c`. -/
private lemma abs_centeredRes_block_le {N : ℕ} (hN : 64 ≤ N) {c : ℝ} (hc : 0 ≤ c)
    {p : AiryCouplingSpace} (hp : IsAiryGoodEvent N c p) (u : Fin N → ℝ) (s : ℕ) (hs : s ≤ 1)
    {n : ℕ} (hn : n < coupledCutoffBlocks N) :
    (1 / 2 : ℝ) * (airyMesh N)⁻¹ *
      |∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
        airyCenteredDelta N p (coupledBlockStart N n + j) *
          airySqExt N u s (coupledBlockStart N n + j)| ≤
      (c / 2) * (airyMesh N)⁻¹ ^ 2 *
        ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
          airyGradSqExt N u (coupledBlockStart N n + j) +
      (3 * c) *
        ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
          (((coupledBlockStart N n + j + 1 : ℕ) : ℝ) * airyMesh N) *
            airySqExt N u s (coupledBlockStart N n + j) +
      (3 * c) *
        ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
          airySqExt N u s (coupledBlockStart N n + j) := by
  set kn := coupledBlockStart N n
  set mn := coupledBlockStart N (n + 1) - kn
  let Δ : ℕ → ℝ := airyCenteredDelta N p
  let v : ℕ → ℝ := airySqExt N u s
  have hN1 : 1 ≤ N := by omega
  have hN8 : 8 ≤ N := by omega
  have hh := airyMesh_pos hN1
  have hkn_lt : kn < coupledBlockStart N (n + 1) := coupledBlockStart_lt_succ hN8 n
  have hkn_add : kn + mn = coupledBlockStart N (n + 1) := Nat.add_sub_of_le hkn_lt.le
  have hkn_le_M : coupledBlockStart N (n + 1) ≤ coupledCutoffIdx N :=
    coupledBlockStart_succ_le_cutoff hn
  have hM_pred : coupledCutoffIdx N ≤ N - 1 := coupledCutoffIdx_le_pred hN
  have hB : ∀ r ≤ mn, |∑ j ∈ Finset.range r, Δ (kn + j)| ≤
      c * (1 + (n : ℝ)) ^ ((3 : ℝ) / 8) := by
    intro r hr
    have heq : ∑ j ∈ Finset.range r, Δ (kn + j) = coupledBlockSum N p n r := by
      rw [coupledBlockSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Δ, airyCenteredDelta]; split_ifs <;> ring
    rw [heq]
    exact ((isAiryGoodEvent_def N c p).mp hp).2.2.2 n hn r hr
  have hv_nn : ∀ i, 0 ≤ v i := airySqExt_nonneg N u s
  have hsbp := abs_block_weighted_sum_le hkn_lt Δ v hB
  simp_rw [abs_of_nonneg (hv_nn _)] at hsbp
  have hmul := mul_le_mul_of_nonneg_left hsbp (by positivity : 0 ≤ (1 / 2 : ℝ) * (airyMesh N)⁻¹)
  rw [mul_add] at hmul
  let x : ℝ := 1 + (n : ℝ)
  have hx_ge1 : (1 : ℝ) ≤ x := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx38_le : x ^ ((3 : ℝ) / 8) ≤ x := by
    calc x ^ ((3 : ℝ) / 8) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
      _ = x := Real.rpow_one x
  have hx38_sq_le : (x ^ ((3 : ℝ) / 8)) ^ 2 ≤ x := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    calc x ^ ((3 : ℝ) / 8 * 2) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
      _ = x := Real.rpow_one x
  have hmn_ge := coupledBlockLen_ge hN8 n
  have hmn_pos : (0 : ℝ) < (mn : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn_lt)
  have hinv_le : (airyMesh N)⁻¹ / (mn : ℝ) ≤ 2 :=
    (div_le_iff₀ hmn_pos).mpr (by linarith only [hmn_ge])
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range mn, v (kn + j) := Finset.sum_nonneg fun _ _ ↦ hv_nn _
  have hpart1 : (1 / 2 : ℝ) * (airyMesh N)⁻¹ * ((c * x ^ ((3 : ℝ) / 8) / (mn : ℝ)) *
      ∑ j ∈ Finset.range mn, v (kn + j)) ≤ c * x * ∑ j ∈ Finset.range mn, v (kn + j) := by
    have hrew1 : (1 / 2 : ℝ) * (airyMesh N)⁻¹ * ((c * x ^ ((3 : ℝ) / 8) / (mn : ℝ)) *
        ∑ j ∈ Finset.range mn, v (kn + j)) =
        ((1 / 2 : ℝ) * ((airyMesh N)⁻¹ / (mn : ℝ)) * (c * x ^ ((3 : ℝ) / 8))) *
          ∑ j ∈ Finset.range mn, v (kn + j) := by ring
    rw [hrew1]
    refine mul_le_mul_of_nonneg_right ?_ hsum_nn
    have h1 : (1 / 2 : ℝ) * ((airyMesh N)⁻¹ / (mn : ℝ)) ≤ 1 := by linarith only [hinv_le]
    have h2 : c * x ^ ((3 : ℝ) / 8) ≤ c * x := mul_le_mul_of_nonneg_left hx38_le hc
    have hnn : 0 ≤ c * x ^ ((3 : ℝ) / 8) := mul_nonneg hc (by positivity)
    nlinarith only [h1, h2, hnn]
  have hpart2 : (1 / 2 : ℝ) * (airyMesh N)⁻¹ * ((2 * (c * x ^ ((3 : ℝ) / 8))) *
      ∑ j ∈ Finset.range (mn - 1), |v (kn + j + 1) - v (kn + j)|) ≤
      (c / 2) * (airyMesh N)⁻¹ ^ 2 * ∑ j ∈ Finset.range mn, airyGradSqExt N u (kn + j) +
      (2 * c * x) * ∑ j ∈ Finset.range mn, v (kn + j) := by
    have hterm (j : ℕ) (hj : j ∈ Finset.range (mn - 1)) :
        c * x ^ ((3 : ℝ) / 8) * (airyMesh N)⁻¹ * |v (kn + j + 1) - v (kn + j)| ≤
          (c / 2) * (airyMesh N)⁻¹ ^ 2 * airyGradSqExt N u (kn + j + s) +
          c * x * (v (kn + j + 1) + v (kn + j)) := by
      have hjlt := Finset.mem_range.mp hj
      have hlt1 : kn + j + s < N - 1 := by omega
      have hlt2 : kn + j + s < N := by omega
      have hlt3 : kn + j + 1 + s < N := by omega
      have hlt3' : kn + j + s + 1 < N := by omega
      simp only [airyGradSqExt, hlt1, dite_true, v, airySqExt, hlt2, hlt3]
      have hfin : (⟨kn + j + 1 + s, hlt3⟩ : Fin N) = ⟨kn + j + s + 1, hlt3'⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]
      let a := u ⟨kn + j + s + 1, hlt3'⟩
      let b := u ⟨kn + j + s, hlt2⟩
      rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
      let γ := x ^ ((3 : ℝ) / 8)
      have hγ_sq : γ ^ 2 ≤ x := hx38_sq_le
      have ham : γ * ((airyMesh N)⁻¹ * |a - b|) * |a + b| ≤
          (1 / 2 : ℝ) * ((airyMesh N)⁻¹ * |a - b|) ^ 2 + (1 / 2 : ℝ) * γ ^ 2 * |a + b| ^ 2 := by
        nlinarith only [sq_nonneg ((airyMesh N)⁻¹ * |a - b| - γ * |a + b|)]
      have hsq : |a + b| ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
        rw [sq_abs]; nlinarith only [sq_nonneg (a - b)]
      have hsq2 : ((airyMesh N)⁻¹ * |a - b|) ^ 2 = (airyMesh N)⁻¹ ^ 2 * (a - b) ^ 2 := by
        rw [mul_pow, sq_abs]
      have hrew2 : c * x ^ ((3 : ℝ) / 8) * (airyMesh N)⁻¹ * (|a - b| * |a + b|) =
          c * (γ * ((airyMesh N)⁻¹ * |a - b|) * |a + b|) := by dsimp only [γ]; ring
      rw [hrew2]
      have hγ2_nn : 0 ≤ γ ^ 2 := sq_nonneg γ
      have hab_nn : 0 ≤ a ^ 2 + b ^ 2 := add_nonneg (sq_nonneg a) (sq_nonneg b)
      have hmid : γ * ((airyMesh N)⁻¹ * |a - b|) * |a + b| ≤
          (1 / 2 : ℝ) * (airyMesh N)⁻¹ ^ 2 * (a - b) ^ 2 + x * (a ^ 2 + b ^ 2) := by
        nlinarith only [ham, hsq, hsq2, hγ_sq, hγ2_nn, hab_nn]
      have hmul_c := mul_le_mul_of_nonneg_left hmid hc
      linarith only [hmul_c]
    have hsum_le : (1 / 2 : ℝ) * (airyMesh N)⁻¹ * ((2 * (c * x ^ ((3 : ℝ) / 8))) *
        ∑ j ∈ Finset.range (mn - 1), |v (kn + j + 1) - v (kn + j)|) ≤
        (c / 2) * (airyMesh N)⁻¹ ^ 2 *
          ∑ j ∈ Finset.range (mn - 1), airyGradSqExt N u (kn + j + s) +
        c * x * ∑ j ∈ Finset.range (mn - 1), (v (kn + j + 1) + v (kn + j)) := by
      have hlhs : (1 / 2 : ℝ) * (airyMesh N)⁻¹ * ((2 * (c * x ^ ((3 : ℝ) / 8))) *
          ∑ j ∈ Finset.range (mn - 1), |v (kn + j + 1) - v (kn + j)|) =
          ∑ j ∈ Finset.range (mn - 1),
            c * x ^ ((3 : ℝ) / 8) * (airyMesh N)⁻¹ * |v (kn + j + 1) - v (kn + j)| := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hlhs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hterm
    have hgrad_le : ∑ j ∈ Finset.range (mn - 1), airyGradSqExt N u (kn + j + s) ≤
        ∑ j ∈ Finset.range mn, airyGradSqExt N u (kn + j) := by
      have hmn_eq : mn = (mn - 1) + 1 := (Nat.sub_add_cancel (Nat.sub_pos_of_lt hkn_lt)).symm
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
      · simp only [add_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le mn 1))
          (fun _ _ _ ↦ airyGradSqExt_nonneg N u _)
      · conv_rhs => rw [hmn_eq, Finset.sum_range_succ']
        have h0 : 0 ≤ airyGradSqExt N u (kn + 0) := airyGradSqExt_nonneg N u _
        have hsh : ∑ j ∈ Finset.range (mn - 1), airyGradSqExt N u (kn + j + 1) =
            ∑ j ∈ Finset.range (mn - 1), airyGradSqExt N u (kn + (j + 1)) :=
          Finset.sum_congr rfl fun j _ ↦ by simp only [Nat.add_assoc]
        linarith only [h0, hsh]
    have hv_double := sum_adj_pair_le_two_mul (k := kn) (Nat.sub_pos_of_lt hkn_lt) v hv_nn
    have hA := mul_le_mul_of_nonneg_left hgrad_le (by positivity : 0 ≤ (c / 2) * (airyMesh N)⁻¹ ^ 2)
    have hB' := mul_le_mul_of_nonneg_left hv_double (by positivity : 0 ≤ c * x)
    linarith only [hsum_le, hA, hB']
  have hpot_x : (3 * c * x) * ∑ j ∈ Finset.range mn, v (kn + j) ≤
      (3 * c) * ∑ j ∈ Finset.range mn, (((kn + j + 1 : ℕ) : ℝ) * airyMesh N) * v (kn + j) +
      (3 * c) * ∑ j ∈ Finset.range mn, v (kn + j) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjlt := Finset.mem_range.mp hj
    have hbds := block_elem_mesh_bounds hN1 (Nat.le_add_right kn j) (by omega)
    have hvn : 0 ≤ v (kn + j) := hv_nn _
    have h1x : x ≤ ((kn + j + 1 : ℕ) : ℝ) * airyMesh N + 1 := by
      dsimp only [x]; linarith only [hbds.1]
    have h3c : 0 ≤ 3 * c := by positivity
    have hmul_x := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1x hvn) h3c
    linarith only [hmul_x]
  linarith only [hmul, hpart1, hpart2, hpot_x]

/-- Full centered residual quadratic sum bound (shift `s ∈ {0, 1}`) on `IsAiryGoodEvent N c`. -/
private lemma abs_centeredRes_weighted_sum_le {N : ℕ} (hN : 64 ≤ N) {c : ℝ} (hc : 0 ≤ c)
    {p : AiryCouplingSpace} (hp : IsAiryGoodEvent N c p) (u : Fin N → ℝ) (s : ℕ) (hs : s ≤ 1) :
    |(1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) *
      ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
        coupledCenteredRes N p i * (u ⟨i.val + s, by omega⟩) ^ 2| ≤
      (c / 2) * (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
        (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
      (3 * c) * ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
        (((i.val + 1 : ℕ) : ℝ) * airyMesh N) * (u ⟨i.val + s, by omega⟩) ^ 2 +
      (3 * c) * ∑ j : Fin N, (u j) ^ 2 := by
  have hN1 : 1 ≤ N := by omega
  have hN8 : 8 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hh := airyMesh_pos hN1
  have hM_pred : coupledCutoffIdx N ≤ N - 1 := coupledCutoffIdx_le_pred hN
  have hfac : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) =
      (1 / 2 : ℝ) * (airyMesh N)⁻¹ * (N : ℝ) ^ (-(1 : ℝ) / 6) := by
    rw [airyMesh_inv_eq hN1, mul_assoc, ← Real.rpow_add hNpos]
    congr 2; norm_num
  have hrew : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) *
        ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
          coupledCenteredRes N p i * (u ⟨i.val + s, by omega⟩) ^ 2 =
      (1 / 2 : ℝ) * (airyMesh N)⁻¹ *
        ∑ n ∈ Finset.range (coupledCutoffBlocks N),
          ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
            airyCenteredDelta N p (coupledBlockStart N n + j) *
              airySqExt N u s (coupledBlockStart N n + j) := by
    rw [hfac, mul_assoc, Finset.mul_sum, sum_lt_cutoff_eq_sum_blocks hN8 hM_pred]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt1 := block_idx_lt_pred hN (Finset.mem_range.mp hn) (Finset.mem_range.mp hj)
    have hlt2 : coupledBlockStart N n + j + s < N := by omega
    simp only [hlt1, dite_true, airyCenteredDelta, airySqExt, hlt2]; ring
  rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) * (airyMesh N)⁻¹)]
  have hsum_bd :
      (1 / 2 : ℝ) * (airyMesh N)⁻¹ * |∑ n ∈ Finset.range (coupledCutoffBlocks N),
        ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
          airyCenteredDelta N p (coupledBlockStart N n + j) *
            airySqExt N u s (coupledBlockStart N n + j)| ≤
      ∑ n ∈ Finset.range (coupledCutoffBlocks N),
        ((c / 2) * (airyMesh N)⁻¹ ^ 2 * ∑ j ∈ Finset.range
          (coupledBlockStart N (n + 1) - coupledBlockStart N n),
            airyGradSqExt N u (coupledBlockStart N n + j) +
        (3 * c) * ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
          (((coupledBlockStart N n + j + 1 : ℕ) : ℝ) * airyMesh N) *
            airySqExt N u s (coupledBlockStart N n + j) +
        (3 * c) * ∑ j ∈ Finset.range (coupledBlockStart N (n + 1) - coupledBlockStart N n),
          airySqExt N u s (coupledBlockStart N n + j)) := by
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn ↦
      abs_centeredRes_block_le hN hc hp u s hs (Finset.mem_range.mp hn)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_blocks_grad_eq hN u, sum_blocks_pot_eq hN u s hs] at hsum_bd
  have hnorm_mul := mul_le_mul_of_nonneg_left (sum_blocks_sqExt_le hN u s hs)
    (by positivity : 0 ≤ 3 * c)
  linarith only [hsum_bd, hnorm_mul]

/-- Deterministic mean-shift error bound (shift `s ∈ {0, 1}`). -/
private lemma abs_meanShift_weighted_sum_le {N : ℕ} (hN : 64 ≤ N) (u : Fin N → ℝ)
    (s : ℕ) (hs : s ≤ 1) :
    |(1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) *
      ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
        coupledMeanShift (N - 1 - i.val) * (u ⟨i.val + s, by omega⟩) ^ 2| ≤
      (2 * airyMesh N) * ∑ j : Fin N, (u j) ^ 2 := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hh := airyMesh_pos hN1
  let M := coupledCutoffIdx N
  have hM_half : M < N / 2 := coupledCutoffIdx_lt_half hN
  have hM_pred : M ≤ N - 1 := coupledCutoffIdx_le_pred hN
  rw [abs_mul, abs_of_pos (by positivity)]
  have h1 : |∑ i : Fin (N - 1) with i.val < M,
        coupledMeanShift (N - 1 - i.val) * (u ⟨i.val + s, by omega⟩) ^ 2| ≤
      (4 / Real.sqrt (N : ℝ)) * ∑ i : Fin (N - 1) with i.val < M,
        (u ⟨i.val + s, by omega⟩) ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hiM : i.val < M := (Finset.mem_filter.mp hi).2
    have hm1 : 1 ≤ N - 1 - i.val := by omega
    have hge : (N : ℝ) / 4 ≤ ((N - 1 - i.val : ℕ) : ℝ) := by
      have hnat : N ≤ 4 * (N - 1 - i.val) := by omega
      have hcast : (N : ℝ) ≤ 4 * ((N - 1 - i.val : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hsq : Real.sqrt (N : ℝ) / 2 ≤ Real.sqrt ((N - 1 - i.val : ℕ) : ℝ) := by
      have h := Real.sqrt_le_sqrt hge
      have h4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rwa [Real.sqrt_div hNpos.le, h4] at h
    have hshift : |coupledMeanShift (N - 1 - i.val)| ≤ 4 / Real.sqrt (N : ℝ) := by
      refine (abs_coupledMeanShift_le hm1).trans ?_
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm1)) (Real.sqrt_pos.mpr hNpos)]
      linarith
    rw [abs_mul, abs_of_nonneg (sq_nonneg (u ⟨i.val + s, by omega⟩))]
    exact mul_le_mul_of_nonneg_right hshift (sq_nonneg _)
  have hpow : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) * (4 / Real.sqrt (N : ℝ)) = 2 * airyMesh N := by
    rw [Real.sqrt_eq_rpow, airyMesh_def]
    have hrew : (N : ℝ) ^ ((1 : ℝ) / 6) / (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_sub hNpos]; congr 1; norm_num
    linarith [show (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) * (4 / (N : ℝ) ^ ((1 : ℝ) / 2)) =
      2 * ((N : ℝ) ^ ((1 : ℝ) / 6) / (N : ℝ) ^ ((1 : ℝ) / 2)) by ring]
  calc (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) *
        |∑ i : Fin (N - 1) with i.val < M,
          coupledMeanShift (N - 1 - i.val) * (u ⟨i.val + s, by omega⟩) ^ 2|
      ≤ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) *
          ((4 / Real.sqrt (N : ℝ)) * ∑ i : Fin (N - 1) with i.val < M,
            (u ⟨i.val + s, by omega⟩) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 * airyMesh N) * ∑ i : Fin (N - 1) with i.val < M, (u ⟨i.val + s, by omega⟩) ^ 2 := by
        rw [← mul_assoc, hpow]
    _ ≤ (2 * airyMesh N) * ∑ j : Fin N, (u j) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_sq_filter_lt_le (M := M) u s hs) (by positivity)

/-- Bound on the Gaussian difference term on `IsAiryGoodEvent N c`. -/
private lemma abs_gaussZ_diff_sum_le {N : ℕ} (hN : 64 ≤ N) {c : ℝ} (hc : 0 ≤ c)
    {p : AiryCouplingSpace} (hp : IsAiryGoodEvent N c p) (u : Fin N → ℝ) :
    |(N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
        (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ / Real.sqrt 2) *
          ((u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 -
            (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2)| ≤
      c * (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
        (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
      (2 * c) * ∑ j : Fin N, (u j) ^ 2 := by
  rw [isAiryGoodEvent_def] at hp
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let M := coupledCutoffIdx N
  rw [abs_mul, abs_of_pos (by positivity)]
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hpowZ : (N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 6) = (airyMesh N)⁻¹ := by
    rw [airyMesh_inv_eq hN1, ← Real.rpow_add hNpos]; congr 1; norm_num
  have hstep : (N : ℝ) ^ ((1 : ℝ) / 6) * |∑ i : Fin (N - 1) with i.val < M,
        (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ / Real.sqrt 2) *
          ((u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 -
            (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2)| ≤
      c * ∑ i : Fin (N - 1) with i.val < M,
        ((airyMesh N)⁻¹ ^ 2 *
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
        ((u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 +
          (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2)) := by
    calc (N : ℝ) ^ ((1 : ℝ) / 6) * |∑ i : Fin (N - 1) with i.val < M,
            (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ / Real.sqrt 2) *
              ((u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 -
                (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2)|
        ≤ (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
            |(coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ / Real.sqrt 2) *
              ((u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 -
                (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ i : Fin (N - 1) with i.val < M, (N : ℝ) ^ ((1 : ℝ) / 6) *
            |(coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ / Real.sqrt 2) *
              ((u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 -
                (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2)| := by rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin (N - 1) with i.val < M, c *
            ((airyMesh N)⁻¹ ^ 2 *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            ((u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 +
              (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          let a := u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
          let b := u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
          have hZdiv : |coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ / Real.sqrt 2| ≤
              c * (N : ℝ) ^ ((1 : ℝ) / 6) := by
            rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]
            exact (div_le_self (abs_nonneg _) hsqrt2).trans
              (hp.2.2.1 ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩)
          rw [abs_mul, show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
          have h1 : (N : ℝ) ^ ((1 : ℝ) / 6) *
              (|coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ / Real.sqrt 2| *
                (|a - b| * |a + b|)) ≤
              c * ((airyMesh N)⁻¹ * |a - b| * |a + b|) := by
            have hmul := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hZdiv
                (mul_nonneg (abs_nonneg (a - b)) (abs_nonneg (a + b))))
              (by positivity : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 6))
            have hrew : (N : ℝ) ^ ((1 : ℝ) / 6) * (c * (N : ℝ) ^ ((1 : ℝ) / 6) *
                (|a - b| * |a + b|)) =
                c * ((airyMesh N)⁻¹ * |a - b| * |a + b|) := by
              calc (N : ℝ) ^ ((1 : ℝ) / 6) * (c * (N : ℝ) ^ ((1 : ℝ) / 6) *
                      (|a - b| * |a + b|))
                  = c * (((N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 6)) *
                      |a - b| * |a + b|) := by ring
                _ = c * ((airyMesh N)⁻¹ * |a - b| * |a + b|) := by rw [hpowZ]
            linarith
          have h2 : (airyMesh N)⁻¹ * |a - b| * |a + b| ≤
              (airyMesh N)⁻¹ ^ 2 * (a - b) ^ 2 + (a ^ 2 + b ^ 2) := by
            have ham : (airyMesh N)⁻¹ * |a - b| * |a + b| ≤
                (1 / 2 : ℝ) * ((airyMesh N)⁻¹ * |a - b|) ^ 2 + (1 / 2 : ℝ) * |a + b| ^ 2 := by
              nlinarith [sq_nonneg ((airyMesh N)⁻¹ * |a - b| - |a + b|)]
            have hsq1 : ((airyMesh N)⁻¹ * |a - b|) ^ 2 = (airyMesh N)⁻¹ ^ 2 * (a - b) ^ 2 := by
              rw [mul_pow, sq_abs]
            have hsq2 : |a + b| ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
              rw [sq_abs]; nlinarith [sq_nonneg (a - b)]
            have hnn : 0 ≤ (airyMesh N)⁻¹ ^ 2 * (a - b) ^ 2 := by positivity
            nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hc)
      _ = c * ∑ i : Fin (N - 1) with i.val < M,
            ((airyMesh N)⁻¹ ^ 2 *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            ((u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 +
              (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2)) := by rw [Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_add] at hstep
  have h0 := sum_sq_filter_lt_le (M := M) u 0 (by omega)
  have h1 := sum_sq_filter_lt_le (M := M) u 1 (by omega)
  simp only [add_zero] at h0
  nlinarith

/-- Bounds on the low gradient subdiagonal error and tail diagonal / subdiagonal terms on
`IsAiryGoodEvent N c`. -/
private lemma abs_subdiag_and_tail_le {N : ℕ} (hN : 64 ≤ N) {c : ℝ} (hc : 0 ≤ c)
    {p : AiryCouplingSpace} (hp : IsAiryGoodEvent N c p) (u : Fin N → ℝ) :
    |(N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
        coupledSubdiagErr N p i *
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
            u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2| ≤
      c * (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
        (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
          u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 ∧
    |(N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin N with coupledCutoffIdx N ≤ i.val,
        coupledDiag N p i * (u i) ^ 2| ≤
      c * (N : ℝ) ^ ((2 : ℝ) / 3) * ∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (u j) ^ 2 ∧
    |2 * (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with coupledCutoffIdx N ≤ i.val,
        coupledSubdiagErr N p i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
          u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩| ≤
      (2 * c) * (N : ℝ) ^ ((2 : ℝ) / 3) *
        ∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (u j) ^ 2 := by
  rw [isAiryGoodEvent_def] at hp
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let M := coupledCutoffIdx N
  have hpow23 : (N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hNpos]; congr 1; norm_num
  have hpow_h2 : (N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 2) = (airyMesh N)⁻¹ ^ 2 := by
    rw [hpow23, airyMesh_inv_sq hN1]
  refine ⟨?_, ?_, ?_⟩
  · let G := ∑ i : Fin (N - 1) with i.val < M,
        (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (N : ℝ) ^ ((1 : ℝ) / 6) * |∑ i : Fin (N - 1) with i.val < M,
            coupledSubdiagErr N p i *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2|
        ≤ (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
            (c * (N : ℝ) ^ ((1 : ℝ) / 2)) *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity)
          rw [abs_mul, abs_of_nonneg (sq_nonneg
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩))]
          exact mul_le_mul_of_nonneg_right (hp.2.1 i) (sq_nonneg _)
      _ = (N : ℝ) ^ ((1 : ℝ) / 6) * ((c * (N : ℝ) ^ ((1 : ℝ) / 2)) * G) := by rw [← Finset.mul_sum]
      _ = c * ((N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 2)) * G := by ring
      _ = c * (airyMesh N)⁻¹ ^ 2 * G := by rw [hpow_h2]
  · let T := ∑ j : Fin N with M ≤ j.val, (u j) ^ 2
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (N : ℝ) ^ ((1 : ℝ) / 6) * |∑ i : Fin N with M ≤ i.val, coupledDiag N p i * (u i) ^ 2|
        ≤ (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin N with M ≤ i.val,
            (c * (N : ℝ) ^ ((1 : ℝ) / 2)) * (u i) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity)
          rw [abs_mul, abs_of_nonneg (sq_nonneg (u i))]
          exact mul_le_mul_of_nonneg_right (hp.1 i) (sq_nonneg _)
      _ = (N : ℝ) ^ ((1 : ℝ) / 6) * ((c * (N : ℝ) ^ ((1 : ℝ) / 2)) * T) := by rw [← Finset.mul_sum]
      _ = c * ((N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 2)) * T := by ring
      _ = c * (N : ℝ) ^ ((2 : ℝ) / 3) * T := by rw [hpow23]
  · let T := ∑ j : Fin N with M ≤ j.val, (u j) ^ 2
    rw [abs_mul, abs_of_pos (by positivity)]
    have hstep : |∑ i : Fin (N - 1) with M ≤ i.val,
          coupledSubdiagErr N p i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
            u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩| ≤
        (1 / 2 : ℝ) * (c * (N : ℝ) ^ ((1 : ℝ) / 2)) *
          ∑ i : Fin (N - 1) with M ≤ i.val,
            ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      let a := u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
      let b := u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
      rw [mul_assoc, abs_mul, abs_mul]
      have ham : |a| * |b| ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
        nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
      have h1 := mul_le_mul (hp.2.1 i) ham (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (by positivity)
      linarith
    have h0 := sum_sq_filter_ge_le (M := M) u 0 (by omega)
    have h1 := sum_sq_filter_ge_le (M := M) u 1 (by omega)
    simp only [add_zero] at h0
    rw [Finset.sum_add_distrib] at hstep
    have hcomb : |∑ i : Fin (N - 1) with M ≤ i.val,
          coupledSubdiagErr N p i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
            u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩| ≤
        (c * (N : ℝ) ^ ((1 : ℝ) / 2)) * T := by
      have hnn : 0 ≤ c * (N : ℝ) ^ ((1 : ℝ) / 2) := by positivity
      nlinarith
    calc 2 * (N : ℝ) ^ ((1 : ℝ) / 6) * |∑ i : Fin (N - 1) with M ≤ i.val,
            coupledSubdiagErr N p i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
              u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩|
        ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 6) * ((c * (N : ℝ) ^ ((1 : ℝ) / 2)) * T) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (2 * c) * ((N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 2)) * T := by ring
      _ = (2 * c) * (N : ℝ) ^ ((2 : ℝ) / 3) * T := by rw [hpow23]

/-- Master coupled error bound: on `IsAiryGoodEvent N c p` (`64 ≤ N`, `0 ≤ c`), the coupled
tridiagonal quadratic form agrees with `airyDetForm + airyWienerForm` up to an error linear in `c`
and `airyMesh N`. -/
theorem abs_airyTridiagForm_sub_det_wiener_le {N : ℕ} (hN : 64 ≤ N) {c : ℝ} (hc : 0 ≤ c)
    {p : AiryCouplingSpace} (hp : IsAiryGoodEvent N c p) (u : Fin N → ℝ) :
    |airyTridiagForm N (coupledDiag N p) (coupledSubdiag N p) u -
      (airyDetForm N (by omega) u +
        airyWienerForm N (coupledCutoffIdx N) (airyWienerPath p.1) u)| ≤
      (5 * c) * airyDiscreteEnergy N (by omega) (coupledCutoffIdx N) u +
      (8 * c + 4 * airyMesh N) * (∑ j : Fin N, (u j) ^ 2) +
      (3 * c) * (N : ℝ) ^ ((2 : ℝ) / 3) *
        (∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (u j) ^ 2) := by
  have hN1 : 1 ≤ N := by omega
  let M := coupledCutoffIdx N
  have hM_pred : M ≤ N - 1 := coupledCutoffIdx_le_pred hN
  have hsplit := airyTridiagForm_coupled_split hN1 M hM_pred p u
  have hdiff_eq :
      airyTridiagForm N (coupledDiag N p) (coupledSubdiag N p) u -
        (airyDetForm N hN1 u + airyWienerForm N M (airyWienerPath p.1) u) =
      - ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
          coupledResidual N p i * (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) -
      ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
          coupledResidual N p i * (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) -
      ((N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
          (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ / Real.sqrt 2) *
            ((u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 -
              (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2)) +
      ((N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
          coupledSubdiagErr N p i *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) -
      ((N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin N with M ≤ i.val,
          coupledDiag N p i * (u i) ^ 2) -
      (2 * (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with M ≤ i.val,
          coupledSubdiagErr N p i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
            u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := by
    rw [hsplit, airyWienerForm]; ring
  rw [hdiff_eq]
  have hres_bd (s : ℕ) (hs : s ≤ 1) :
      |(1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) *
        ∑ i : Fin (N - 1) with i.val < M,
          coupledResidual N p i * (u ⟨i.val + s, by omega⟩) ^ 2| ≤
        (c / 2) * (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < M,
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
        (3 * c) * ∑ i : Fin (N - 1) with i.val < M,
          (((i.val + 1 : ℕ) : ℝ) * airyMesh N) * (u ⟨i.val + s, by omega⟩) ^ 2 +
        (3 * c + 2 * airyMesh N) * ∑ j : Fin N, (u j) ^ 2 := by
    have hsp : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) *
          ∑ i : Fin (N - 1) with i.val < M,
            coupledResidual N p i * (u ⟨i.val + s, by omega⟩) ^ 2 =
        (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) *
          ∑ i : Fin (N - 1) with i.val < M,
            coupledCenteredRes N p i * (u ⟨i.val + s, by omega⟩) ^ 2 +
        (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) *
          ∑ i : Fin (N - 1) with i.val < M,
            coupledMeanShift (N - 1 - i.val) * (u ⟨i.val + s, by omega⟩) ^ 2 := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coupledCenteredRes_def]; ring
    rw [hsp]
    have h1 := abs_centeredRes_weighted_sum_le hN hc hp u s hs
    have h2 := abs_meanShift_weighted_sum_le hN u s hs
    have htri := abs_add_le
      ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) *
        ∑ i : Fin (N - 1) with i.val < M,
          coupledCenteredRes N p i * (u ⟨i.val + s, by omega⟩) ^ 2)
      ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) *
        ∑ i : Fin (N - 1) with i.val < M,
          coupledMeanShift (N - 1 - i.val) * (u ⟨i.val + s, by omega⟩) ^ 2)
    linarith
  have hr0 := hres_bd 0 (by omega)
  simp only [add_zero] at hr0
  have hr1 := hres_bd 1 (by omega)
  have hZ := abs_gaussZ_diff_sum_le hN hc hp u
  obtain ⟨hgrad, htailD, htailG⟩ := abs_subdiag_and_tail_le hN hc hp u
  have hpot_add :
      (∑ i : Fin (N - 1) with i.val < M,
          (((i.val + 1 : ℕ) : ℝ) * airyMesh N) * (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) +
      (∑ i : Fin (N - 1) with i.val < M,
          (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) =
      ∑ i : Fin (N - 1) with i.val < M,
        (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
          ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htri6 (a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
      |-a₁ - a₂ - a₃ + a₄ - a₅ - a₆| ≤ |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| := by
    have h1 := abs_sub (-a₁ - a₂ - a₃ + a₄ - a₅) a₆
    have h2 := abs_sub (-a₁ - a₂ - a₃ + a₄) a₅
    have h3 := abs_add_le (-a₁ - a₂ - a₃) a₄
    have h4 := abs_sub (-a₁ - a₂) a₃
    have h5 := abs_sub (-a₁) a₂
    rw [abs_neg] at h5
    linarith
  have hcomb := htri6
    ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
      coupledResidual N p i * (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2)
    ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
      coupledResidual N p i * (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)
    ((N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
      (coupledGaussZ N p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ / Real.sqrt 2) *
        ((u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 -
          (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2))
    ((N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with i.val < M,
      coupledSubdiagErr N p i *
        (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2)
    ((N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin N with M ≤ i.val, coupledDiag N p i * (u i) ^ 2)
    (2 * (N : ℝ) ^ ((1 : ℝ) / 6) * ∑ i : Fin (N - 1) with M ≤ i.val,
      coupledSubdiagErr N p i * u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
        u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)
  have hu0_nn : 0 ≤ (airyMesh N)⁻¹ ^ 2 * (u ⟨0, hN1⟩) ^ 2 := by positivity
  have hgrad_nn : 0 ≤ (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < M,
      (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hpot_nn : 0 ≤ ∑ i : Fin (N - 1) with i.val < M,
      (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
        ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (airyMesh_pos hN1).le) (by positivity)
  dsimp only [airyDiscreteEnergy]
  nlinarith [hcomb, hr0, hr1, hZ, hgrad, htailD, htailG, hpot_add, hu0_nn, hgrad_nn, hpot_nn, hc]

/-- **Uniform Discrete Gårding Tightness** for the coupled GOE tridiagonal quadratic form:
for `64 ≤ N`, on the intersection of `IsAdmissibleNoise (airyWienerPath p.1) C` and
`IsAiryGoodEvent N (1 / 64) p`, the discrete form dominates
`(1 / 4) * airyDiscreteEnergy + (1 / 16) * N^{2/3} * tail - (airyDiscreteShift C + 2) * ‖u‖²`. -/
theorem airyTridiagForm_garding_tightness {N : ℕ} (hN : 64 ≤ N) {C : ℝ} {p : AiryCouplingSpace}
    (hB : IsAdmissibleNoise (airyWienerPath p.1) C) (hp : IsAiryGoodEvent N (1 / 64) p)
    (u : Fin N → ℝ) :
    (1 / 4 : ℝ) * airyDiscreteEnergy N (by omega) (coupledCutoffIdx N) u +
      (1 / 16 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) *
        (∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (u j) ^ 2) -
      (airyDiscreteShift C + 2) * (∑ j : Fin N, (u j) ^ 2) ≤
      airyTridiagForm N (coupledDiag N p) (coupledSubdiag N p) u := by
  have hdet := airyDetForm_add_wienerForm_ge hN hB u
  have herr := abs_airyTridiagForm_sub_det_wiener_le hN (by norm_num : (0 : ℝ) ≤ 1 / 64) hp u
  have hmesh := airyMesh_le_quarter hN
  have he_nn := airyDiscreteEnergy_nonneg N (by omega) (coupledCutoffIdx N) u
  have hu_nn : 0 ≤ ∑ j : Fin N, (u j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ht_nn : 0 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) *
      (∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (u j) ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlow := (abs_le.mp herr).1
  nlinarith

end ProbabilityTheory
