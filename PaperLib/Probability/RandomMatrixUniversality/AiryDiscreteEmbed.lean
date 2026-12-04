module

public import PaperLib.Probability.RandomMatrixUniversality.AiryFormDensity
public import PaperLib.Probability.RandomMatrixUniversality.AiryOperator
public import PaperLib.Probability.RandomMatrixUniversality.AiryTridiagTightness

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise-Linear Embedding for the Stochastic Airy Operator

Connects the discrete coupled tridiagonal quadratic form on `ℝ^N` to the continuous Stochastic Airy
Operator quadratic form `airyForm` on `AiryFormSpace`:

* `ProbabilityTheory.airyDiscreteEmbed`: linear piecewise-linear interpolation map
  `(Fin N → ℝ) →ₗ[ℝ] AiryFormSpace` with exact `H¹` and `L²` norm identities.
* `ProbabilityTheory.abs_airyForm_discreteEmbed_sub_det_wiener_le`: master continuous-discrete form
  comparison up to the uniform continuity modulus `ω` of `B` and `O(h + R² h²)`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace ProbabilityTheory

/-! ### `AiryFormSpace` extensionality and elementary interval integrals -/

/-- Two elements of `AiryFormSpace` with the same weak derivative are equal. -/
theorem airyFormSpace_eq_of_airyDeriv_eq {u v : AiryFormSpace}
    (h : airyDeriv u = airyDeriv v) : u = v := by
  have heval : ∀ x : ℝ, airyEval u x = airyEval v x := fun x ↦ by
    rw [airyEval_def, airyEval_def, h]
  have hw : airyWeight u = airyWeight v := by
    apply Lp.ext
    filter_upwards [airyWeight_ae_eq u, airyWeight_ae_eq v] with x h1 h2
    rw [h1, h2, heval x]
  rw [airyDeriv_def, airyDeriv_def] at h
  rw [airyWeight_def, airyWeight_def] at hw
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext h hw

/-- Squared `L²` norm of an `AiryL2` element as an integral over `airyMeasure`. -/
theorem airyL2_norm_sq_eq_integral (f : AiryL2) :
    ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂airyMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, sq]

/-- Exact integral of the square of an affine function on `(a, b]`. -/
private lemma integral_Ioc_affine_sq (a b y₀ y₁ : ℝ) (hab : a < b) :
    ∫ t in Ioc a b, (y₀ + ((y₁ - y₀) / (b - a)) * (t - a)) ^ 2 =
      (b - a) / 2 * (y₀ ^ 2 + y₁ ^ 2) - (b - a) / 6 * (y₁ - y₀) ^ 2 := by
  rw [← intervalIntegral.integral_of_le hab.le]
  set m : ℝ := (y₁ - y₀) / (b - a)
  let F : ℝ → ℝ := fun t ↦ y₀ ^ 2 * (t - a) + y₀ * m * (t - a) ^ 2 + m ^ 2 / 3 * (t - a) ^ 3
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt F ((y₀ + m * (t - a)) ^ 2) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
    have h2 : HasDerivAt (fun s ↦ y₀ ^ 2 * (s - a)) (y₀ ^ 2 * 1) t := h1.const_mul (y₀ ^ 2)
    have h3 : HasDerivAt (fun s ↦ y₀ * m * (s - a) ^ 2)
        (y₀ * m * (2 * (t - a) ^ (2 - 1) * 1)) t := (h1.pow 2).const_mul (y₀ * m)
    have h4 : HasDerivAt (fun s ↦ m ^ 2 / 3 * (s - a) ^ 3)
        (m ^ 2 / 3 * (3 * (t - a) ^ (3 - 1) * 1)) t := (h1.pow 3).const_mul (m ^ 2 / 3)
    convert (h2.add h3).add h4 using 1; ring
  have hint : IntervalIntegrable (fun t ↦ (y₀ + m * (t - a)) ^ 2) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  dsimp only [F, m]
  field_simp [hne]; ring

/-- Exact integral of an affine function times its slope on `(a, b]`. -/
private lemma integral_Ioc_affine_mul_slope (a b y₀ y₁ : ℝ) (hab : a < b) :
    ∫ t in Ioc a b, (y₀ + ((y₁ - y₀) / (b - a)) * (t - a)) * ((y₁ - y₀) / (b - a)) =
      (y₁ ^ 2 - y₀ ^ 2) / 2 := by
  rw [← intervalIntegral.integral_of_le hab.le]
  set m : ℝ := (y₁ - y₀) / (b - a)
  let F : ℝ → ℝ := fun t ↦ (y₀ + m * (t - a)) ^ 2 / 2
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt F ((y₀ + m * (t - a)) * m) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ y₀ + m * (s - a)) (0 + m * 1) t :=
      (hasDerivAt_const t y₀).add (((hasDerivAt_id t).sub_const a).const_mul m)
    convert (h1.pow 2).div_const 2 using 1; ring
  have hint : IntervalIntegrable (fun t ↦ (y₀ + m * (t - a)) * m) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  dsimp only [F, m]
  field_simp [hne]; ring

/-- Partition of an integral over `(0, m * h]` into mesh intervals `(k * h, (k + 1) * h]`. -/
theorem integral_Ioc_mesh_split {h : ℝ} (hh : 0 < h) (m : ℕ) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioc (0 : ℝ) ((m : ℝ) * h)) volume) :
    ∫ x in Ioc (0 : ℝ) ((m : ℝ) * h), f x =
      ∑ k ∈ Finset.range m, ∫ x in Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h), f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hle1 : (0 : ℝ) ≤ (m : ℝ) * h := by positivity
    have hle2 : (m : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith only [hh]
    have hsub1 : Ioc (0 : ℝ) ((m : ℝ) * h) ⊆ Ioc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * h) :=
      Ioc_subset_Ioc_right hle2
    have hsub2 : Ioc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h) ⊆
        Ioc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * h) := Ioc_subset_Ioc_left hle1
    rw [Finset.sum_range_succ, ← ih (hf.mono_set hsub1),
      ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hf.mono_set hsub1) (hf.mono_set hsub2),
      Ioc_union_Ioc_eq_Ioc hle1 hle2]

/-- Partition of `(0, ∞)` into `(0, L]` and `(L, ∞)` for `airyMeasure`. -/
theorem integral_airyMeasure_eq_Ioc_of_ae_zero {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ)
    (hf : Integrable f airyMeasure) (hzero : f =ᵐ[volume.restrict (Ioi L)] 0) :
    ∫ x, f x ∂airyMeasure = ∫ x in Ioc (0 : ℝ) L, f x := by
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) L ∪ Ioi L := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun hx ↦ (le_or_gt x L).imp (fun h ↦ ⟨hx, h⟩) id,
      fun h ↦ h.elim And.left (lt_of_le_of_lt hL)⟩
  have hdisj : Disjoint (Ioc (0 : ℝ) L) (Ioi L) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h1.2 h2
  have hout : ∫ x in Ioi L, f x = 0 := by rw [integral_congr_ae hzero]; simp
  rw [airyMeasure_def, hunion, setIntegral_union hdisj measurableSet_Ioi
    (hf.mono_measure (restrict_le_airyMeasure (by rw [hunion]; exact subset_union_left)))
    (hf.mono_measure (restrict_le_airyMeasure (by rw [hunion]; exact subset_union_right))),
    hout, add_zero]

/-! ### Discrete-to-continuous piecewise-linear embedding -/

/-- Node values `a_k` for the piecewise-linear embedding of `u : Fin N → ℝ` truncated at `M`:
`a_0 = 0`, `a_{i+1} = h^{-1/2} u_i` for `i < M`, and `a_k = 0` for `k > M`. -/
def airyDiscreteNode (N : ℕ) (M : ℕ) (u : Fin N → ℝ) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ M ∧ k - 1 < N then (Real.sqrt (airyMesh N))⁻¹ * u ⟨k - 1, h.2.2⟩ else 0

/-- Definitional expansion of `ProbabilityTheory.airyDiscreteNode`. -/
theorem airyDiscreteNode_def (N : ℕ) (M : ℕ) (u : Fin N → ℝ) (k : ℕ) :
    airyDiscreteNode N M u k =
      if h : 1 ≤ k ∧ k ≤ M ∧ k - 1 < N then
        (Real.sqrt (airyMesh N))⁻¹ * u ⟨k - 1, h.2.2⟩
      else 0 := by rfl

@[simp]
theorem airyDiscreteNode_zero (N M : ℕ) (u : Fin N → ℝ) :
    airyDiscreteNode N M u 0 = 0 := by
  simp [airyDiscreteNode_def]

@[simp]
theorem airyDiscreteNode_zero_vec (N M k : ℕ) :
    airyDiscreteNode N M 0 k = 0 := by
  simp [airyDiscreteNode_def]

theorem airyDiscreteNode_of_gt {N M k : ℕ} (hk : M < k) (u : Fin N → ℝ) :
    airyDiscreteNode N M u k = 0 := by
  rw [airyDiscreteNode_def, dite_eq_right]; omega

theorem airyDiscreteNode_succ {N M i : ℕ} (hiM : i < M) (hiN : i < N) (u : Fin N → ℝ) :
    airyDiscreteNode N M u (i + 1) = (Real.sqrt (airyMesh N))⁻¹ * u ⟨i, hiN⟩ := by
  rw [airyDiscreteNode_def, dite_eq_left ⟨by omega, by omega, by omega⟩]; rfl

theorem airyDiscreteNode_add (N M : ℕ) (u v : Fin N → ℝ) (k : ℕ) :
    airyDiscreteNode N M (u + v) k =
      airyDiscreteNode N M u k + airyDiscreteNode N M v k := by
  simp only [airyDiscreteNode_def, Pi.add_apply]; split_ifs <;> ring

theorem airyDiscreteNode_smul (N M : ℕ) (c : ℝ) (u : Fin N → ℝ) (k : ℕ) :
    airyDiscreteNode N M (c • u) k = c * airyDiscreteNode N M u k := by
  simp only [airyDiscreteNode_def, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Constant slope `(a_{k+1} - a_k) / h` on mesh interval `(k * h, (k + 1) * h]`. -/
def airyDiscreteSlope (N : ℕ) (M : ℕ) (u : Fin N → ℝ) (k : ℕ) : ℝ :=
  (airyMesh N)⁻¹ * (airyDiscreteNode N M u (k + 1) - airyDiscreteNode N M u k)

/-- Definitional expansion of `ProbabilityTheory.airyDiscreteSlope`. -/
theorem airyDiscreteSlope_def (N : ℕ) (M : ℕ) (u : Fin N → ℝ) (k : ℕ) :
    airyDiscreteSlope N M u k =
      (airyMesh N)⁻¹ * (airyDiscreteNode N M u (k + 1) - airyDiscreteNode N M u k) := by rfl

@[simp]
theorem airyDiscreteSlope_zero_vec (N M k : ℕ) :
    airyDiscreteSlope N M 0 k = 0 := by
  simp [airyDiscreteSlope_def]

theorem airyDiscreteSlope_add (N M : ℕ) (u v : Fin N → ℝ) (k : ℕ) :
    airyDiscreteSlope N M (u + v) k =
      airyDiscreteSlope N M u k + airyDiscreteSlope N M v k := by
  simp only [airyDiscreteSlope_def, airyDiscreteNode_add]; ring

theorem airyDiscreteSlope_smul (N M : ℕ) (c : ℝ) (u : Fin N → ℝ) (k : ℕ) :
    airyDiscreteSlope N M (c • u) k = c * airyDiscreteSlope N M u k := by
  simp only [airyDiscreteSlope_def, airyDiscreteNode_smul]; ring

/-- Step-function derivative of the piecewise-linear embedding on `(0, (M + 1) * h]`. -/
def airyDiscreteDerivFn (N : ℕ) (M : ℕ) (u : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (M + 1),
    airyDiscreteSlope N M u k *
      Set.indicator (Ioc ((k : ℝ) * airyMesh N) (((k + 1 : ℕ) : ℝ) * airyMesh N)) (fun _ ↦ 1) x

/-- Definitional expansion of `ProbabilityTheory.airyDiscreteDerivFn`. -/
theorem airyDiscreteDerivFn_def (N : ℕ) (M : ℕ) (u : Fin N → ℝ) (x : ℝ) :
    airyDiscreteDerivFn N M u x =
      ∑ k ∈ Finset.range (M + 1),
        airyDiscreteSlope N M u k *
          Set.indicator (Ioc ((k : ℝ) * airyMesh N) (((k + 1 : ℕ) : ℝ) * airyMesh N))
            (fun _ ↦ 1) x := by rfl

theorem airyDiscreteDerivFn_eq_on_Ioc {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : Fin N → ℝ)
    {k : ℕ} (hk : k ≤ M) {x : ℝ}
    (hx : x ∈ Ioc ((k : ℝ) * airyMesh N) (((k + 1 : ℕ) : ℝ) * airyMesh N)) :
    airyDiscreteDerivFn N M u x = airyDiscreteSlope N M u k := by
  have hh := airyMesh_pos hN
  rw [airyDiscreteDerivFn_def, Finset.sum_eq_single k]
  · rw [Set.indicator_of_mem hx, mul_one]
  · intro j _ hjk
    have hnot : x ∉ Ioc ((j : ℝ) * airyMesh N) (((j + 1 : ℕ) : ℝ) * airyMesh N) := by
      intro hjx
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hle : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlt
        nlinarith only [hx.1, hjx.2, hle, hh]
      · have hle : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgt
        nlinarith only [hx.2, hjx.1, hle, hh]
    rw [Set.indicator_of_notMem hnot, mul_zero]
  · intro hkmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hkmem

private lemma airyDiscreteDerivFn_eq_zero_of_gt {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : Fin N → ℝ)
    {x : ℝ} (hx : ((M + 1 : ℕ) : ℝ) * airyMesh N < x) :
    airyDiscreteDerivFn N M u x = 0 := by
  have hh := airyMesh_pos hN
  rw [airyDiscreteDerivFn_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hle : ((k + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
    exact_mod_cast Finset.mem_range.mp hk
  have hnot : x ∉ Ioc ((k : ℝ) * airyMesh N) (((k + 1 : ℕ) : ℝ) * airyMesh N) := by
    intro hmem; nlinarith only [hx, hmem.2, hle, hh]
  rw [Set.indicator_of_notMem hnot, mul_zero]

private lemma memLp_airyDiscreteDerivFn (N M : ℕ) (u : Fin N → ℝ) :
    MemLp (airyDiscreteDerivFn N M u) 2 airyMeasure := by
  unfold airyDiscreteDerivFn
  refine memLp_finsetSum (Finset.range (M + 1)) fun k _ ↦ ?_
  exact (memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1
    (Or.inr (airyMeasure_Ioc_lt_top _ _).ne)).const_mul _

/-- Exact primitive of `airyDiscreteDerivFn` on `[k * h, (k + 1) * h]` for `k ≤ M`. -/
private lemma integral_airyDiscreteDerivFn_of_mem {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : Fin N → ℝ)
    {k : ℕ} (hk : k ≤ M) {x : ℝ}
    (hx : x ∈ Icc ((k : ℝ) * airyMesh N) (((k + 1 : ℕ) : ℝ) * airyMesh N)) :
    ∫ t in (0 : ℝ)..x, airyDiscreteDerivFn N M u t =
      airyDiscreteNode N M u k + airyDiscreteSlope N M u k * (x - (k : ℝ) * airyMesh N) := by
  have hh := airyMesh_pos hN
  have h0x : 0 ≤ x := (mul_nonneg (Nat.cast_nonneg k) hh.le).trans hx.1
  rw [intervalIntegral.integral_of_le h0x]
  have hint_term : ∀ j ∈ Finset.range (M + 1), IntegrableOn (fun t ↦
      airyDiscreteSlope N M u j *
        Set.indicator (Ioc ((j : ℝ) * airyMesh N) (((j + 1 : ℕ) : ℝ) * airyMesh N))
          (fun _ ↦ 1) t) (Ioc (0 : ℝ) x) volume := fun j _ ↦
    ((integrableOn_const (by simp [Real.volume_Ioc])).indicator measurableSet_Ioc).const_mul _
  simp_rw [airyDiscreteDerivFn_def]
  rw [integral_finsetSum _ hint_term]
  have hterm_eq : ∀ j ∈ Finset.range (M + 1),
      ∫ t in Ioc (0 : ℝ) x, airyDiscreteSlope N M u j *
          Set.indicator (Ioc ((j : ℝ) * airyMesh N) (((j + 1 : ℕ) : ℝ) * airyMesh N))
            (fun _ ↦ 1) t =
        if j < k then airyDiscreteNode N M u (j + 1) - airyDiscreteNode N M u j
        else if j = k then airyDiscreteSlope N M u k * (x - (k : ℝ) * airyMesh N)
        else 0 := fun j _ ↦ by
    rw [integral_const_mul, setIntegral_indicator measurableSet_Ioc,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Ioc_inter_Ioc, max_eq_right (by positivity : (0 : ℝ) ≤ _)]
    split_ifs with hlt heq
    · have hle : ((j + 1 : ℕ) : ℝ) * airyMesh N ≤ x := by
        have hjk : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlt
        nlinarith only [hjk, hh, hx.1]
      rw [min_eq_right hle, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by push_cast; nlinarith only [hh]), airyDiscreteSlope_def]
      have hne : airyMesh N ≠ 0 := hh.ne'
      push_cast; field_simp [hne]; ring
    · subst heq
      rw [min_eq_left hx.2, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.1)]
    · have hle : x ≤ (j : ℝ) * airyMesh N := by
        have hkj : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ j)
        nlinarith only [hkj, hh, hx.2]
      rw [Ioc_eq_empty_of_le ((min_le_left _ _).trans hle)]; simp
  rw [Finset.sum_congr rfl hterm_eq]
  have hsplit : ∑ j ∈ Finset.range (M + 1),
      (if j < k then airyDiscreteNode N M u (j + 1) - airyDiscreteNode N M u j
        else if j = k then airyDiscreteSlope N M u k * (x - (k : ℝ) * airyMesh N)
        else 0) =
      (∑ j ∈ Finset.range k, (airyDiscreteNode N M u (j + 1) - airyDiscreteNode N M u j)) +
      airyDiscreteSlope N M u k * (x - (k : ℝ) * airyMesh N) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (· < k)]
    have hf1 : (Finset.range (M + 1)).filter (· < k) = Finset.range k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hf1]
    congr 1
    · exact Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (Finset.mem_range.mp hj)]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j hj hjk
        have hnotlt : ¬ j < k := (Finset.mem_filter.mp hj).2
        simp [hnotlt, hjk]
      · intro hkmem
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
          lt_irrefl k⟩) hkmem
  rw [hsplit, Finset.sum_range_sub (airyDiscreteNode N M u) k, airyDiscreteNode_zero, sub_zero]

/-- Exact primitive of `airyDiscreteDerivFn` vanishes for all `x ≥ (M + 1) * h`. -/
private lemma integral_airyDiscreteDerivFn_of_ge {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : Fin N → ℝ)
    {x : ℝ} (hx : ((M + 1 : ℕ) : ℝ) * airyMesh N ≤ x) :
    ∫ t in (0 : ℝ)..x, airyDiscreteDerivFn N M u t = 0 := by
  have hh := airyMesh_pos hN
  have hL_nn : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * airyMesh N := by positivity
  have hint : IntegrableOn (airyDiscreteDerivFn N M u) (Ioc (0 : ℝ) x) volume := by
    refine (integrableOn_Ioc_of_airyL2
      ((memLp_airyDiscreteDerivFn N M u).toLp _) le_rfl).congr_fun_ae ?_
    exact ae_restrict_of_airyMeasure (fun _ (ht : _ ∈ Ioc (0 : ℝ) x) ↦ ht.1)
      (MemLp.coeFn_toLp (memLp_airyDiscreteDerivFn N M u))
  rw [intervalIntegral.integral_of_le (hL_nn.trans hx), ← Ioc_union_Ioc_eq_Ioc hL_nn hx,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set (Ioc_subset_Ioc_right hx)) (hint.mono_set (Ioc_subset_Ioc_left hL_nn))]
  have hout : ∫ t in Ioc (((M + 1 : ℕ) : ℝ) * airyMesh N) x, airyDiscreteDerivFn N M u t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ airyDiscreteDerivFn_eq_zero_of_gt hN M u ht.1
  have hin : ∫ t in Ioc (0 : ℝ) (((M + 1 : ℕ) : ℝ) * airyMesh N),
      airyDiscreteDerivFn N M u t = 0 := by
    rw [← intervalIntegral.integral_of_le hL_nn,
      integral_airyDiscreteDerivFn_of_mem hN M u (k := M) le_rfl
        ⟨by push_cast; nlinarith only [hh], le_rfl⟩,
      airyDiscreteSlope_def, airyDiscreteNode_of_gt (Nat.lt_succ_self M) u]
    have hne : airyMesh N ≠ 0 := hh.ne'
    push_cast; field_simp [hne]; ring
  rw [hin, hout, add_zero]

/-- Explicit piecewise-affine formula for the primitive of `airyDiscreteDerivFn` on `(0, ∞)`. -/
private lemma integral_airyDiscreteDerivFn_eq_sum {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : Fin N → ℝ)
    {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, airyDiscreteDerivFn N M u t =
      ∑ k ∈ Finset.range (M + 1),
        Set.indicator (Ioc ((k : ℝ) * airyMesh N) (((k + 1 : ℕ) : ℝ) * airyMesh N))
          (fun t ↦ airyDiscreteNode N M u k +
            airyDiscreteSlope N M u k * (t - (k : ℝ) * airyMesh N)) x := by
  have hh := airyMesh_pos hN
  by_cases hgt : ((M + 1 : ℕ) : ℝ) * airyMesh N < x
  · rw [integral_airyDiscreteDerivFn_of_ge hN M u hgt.le]
    symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hle : ((k + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
      exact_mod_cast Finset.mem_range.mp hk
    exact Set.indicator_of_notMem (fun hm ↦ by nlinarith only [hgt, hm.2, hle, hh]) _
  · push Not at hgt
    have hpos : 0 < x / airyMesh N := div_pos hx hh
    let k0 : ℕ := ⌈x / airyMesh N⌉₊ - 1
    have hceil_pos : 1 ≤ ⌈x / airyMesh N⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (by intro hz; have h0 := Nat.ceil_eq_zero.mp hz; linarith only [hpos, h0])
    have hk0_lt : (k0 : ℝ) * airyMesh N < x := by
      have h1 : (k0 : ℝ) < x / airyMesh N := by
        have hlt := Nat.lt_ceil.mp (show k0 < ⌈x / airyMesh N⌉₊ by omega)
        exact hlt
      exact (lt_div_iff₀ hh).mp h1
    have hk0_le : x ≤ ((k0 + 1 : ℕ) : ℝ) * airyMesh N := by
      have h1 : k0 + 1 = ⌈x / airyMesh N⌉₊ := by omega
      rw [h1]
      exact (div_le_iff₀ hh).mp (Nat.le_ceil _)
    have hk0_M : k0 ≤ M := by
      by_contra hM
      have hge : ((M + 1 : ℕ) : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ k0)
      nlinarith only [hgt, hk0_lt, hge, hh]
    rw [integral_airyDiscreteDerivFn_of_mem hN M u hk0_M ⟨hk0_lt.le, hk0_le⟩]
    symm; rw [Finset.sum_eq_single k0]
    · exact Set.indicator_of_mem
        (show x ∈ Ioc ((k0 : ℝ) * airyMesh N) (((k0 + 1 : ℕ) : ℝ) * airyMesh N) from
          ⟨hk0_lt, hk0_le⟩) _
    · intro j _ hjk
      refine Set.indicator_of_notMem (fun hjx ↦ ?_) _
      rcases lt_or_gt_of_ne hjk with hlt | hgt'
      · have hle : ((j + 1 : ℕ) : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hlt
        nlinarith only [hk0_lt, hjx.2, hle, hh]
      · have hle : ((k0 + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgt'
        nlinarith only [hk0_le, hjx.1, hle, hh]
    · intro hkm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk0_M)) hkm

private lemma memLp_weight_airyDiscreteEmbed {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : Fin N → ℝ) :
    MemLp (fun x : ℝ ↦ Real.sqrt (1 + x) *
      ∫ t in (0 : ℝ)..x, ((memLp_airyDiscreteDerivFn N M u).toLp _ : ℝ → ℝ) t) 2 airyMeasure := by
  have hh := airyMesh_pos hN
  have hge : (((memLp_airyDiscreteDerivFn N M u).toLp _ : AiryL2) : ℝ → ℝ) =ᵐ[airyMeasure]
      airyDiscreteDerivFn N M u := MemLp.coeFn_toLp (memLp_airyDiscreteDerivFn N M u)
  let rhs : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range (M + 1),
    Set.indicator (Ioc ((k : ℝ) * airyMesh N) (((k + 1 : ℕ) : ℝ) * airyMesh N))
      (fun t ↦ Real.sqrt (1 + t) * (airyDiscreteNode N M u k +
        airyDiscreteSlope N M u k * (t - (k : ℝ) * airyMesh N))) x
  have hmem_rhs : MemLp rhs 2 airyMeasure := by
    refine memLp_finsetSum (Finset.range (M + 1)) fun k _ ↦ ?_
    set a : ℝ := (k : ℝ) * airyMesh N
    set b : ℝ := ((k + 1 : ℕ) : ℝ) * airyMesh N
    set Ck : ℝ := Real.sqrt (1 + b) *
      (|airyDiscreteNode N M u k| + |airyDiscreteSlope N M u k| * (b - a))
    have hCk : 0 ≤ Ck := by
      have hab : 0 ≤ b - a := by dsimp only [a, b]; push_cast; nlinarith only [hh]
      positivity
    refine (memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet Ck
      (Or.inr (airyMeasure_Ioc_lt_top a b).ne)).mono ?_ ?_
    · exact ((Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ioc)
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ Ioc a b
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hCk, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsq : Real.sqrt (1 + x) ≤ Real.sqrt (1 + b) :=
          Real.sqrt_le_sqrt (by linarith only [hx.2])
        have hxa : |x - a| ≤ b - a := by
          rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]; linarith only [hx.2]
        have hlin : |airyDiscreteNode N M u k + airyDiscreteSlope N M u k * (x - a)| ≤
            |airyDiscreteNode N M u k| + |airyDiscreteSlope N M u k| * (b - a) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxa (abs_nonneg _))
        exact mul_le_mul hsq hlin (abs_nonneg _) (Real.sqrt_nonneg _)
      · simp [Set.indicator_of_notMem hx]
  refine hmem_rhs.ae_eq ?_
  filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
  have hint_eq : ∫ t in (0 : ℝ)..x,
        (((memLp_airyDiscreteDerivFn N M u).toLp _ : AiryL2) : ℝ → ℝ) t =
      ∫ t in (0 : ℝ)..x, airyDiscreteDerivFn N M u t := by
    rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
    exact integral_congr_ae
      (ae_restrict_of_airyMeasure (fun _ (ht : _ ∈ Ioc (0 : ℝ) x) ↦ ht.1) hge)
  rw [hint_eq, integral_airyDiscreteDerivFn_eq_sum hN M u hx]
  dsimp only [rhs]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hmem : x ∈ Ioc ((k : ℝ) * airyMesh N) (((k + 1 : ℕ) : ℝ) * airyMesh N)
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]

/-- Piecewise-linear embedding `(Fin N → ℝ) →ₗ[ℝ] AiryFormSpace` truncated at index `M`. -/
def airyDiscreteEmbed (N : ℕ) (hN : 1 ≤ N) (M : ℕ) : (Fin N → ℝ) →ₗ[ℝ] AiryFormSpace where
  toFun u := mkAiryFormSpace ((memLp_airyDiscreteDerivFn N M u).toLp _)
    (memLp_weight_airyDiscreteEmbed hN M u)
  map_add' u v := by
    apply airyFormSpace_eq_of_airyDeriv_eq
    simp only [airyDeriv_add, airyDeriv_mkAiryFormSpace]
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_airyDiscreteDerivFn N M (u + v)),
      Lp.coeFn_add ((memLp_airyDiscreteDerivFn N M u).toLp _)
        ((memLp_airyDiscreteDerivFn N M v).toLp _),
      MemLp.coeFn_toLp (memLp_airyDiscreteDerivFn N M u),
      MemLp.coeFn_toLp (memLp_airyDiscreteDerivFn N M v)] with x h1 h2 h3 h4
    simp only [Pi.add_apply] at h2 ⊢
    rw [h1, h2, h3, h4, airyDiscreteDerivFn_def, airyDiscreteDerivFn_def,
      airyDiscreteDerivFn_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [airyDiscreteSlope_add]; ring
  map_smul' c u := by
    apply airyFormSpace_eq_of_airyDeriv_eq
    simp only [airyDeriv_smul, airyDeriv_mkAiryFormSpace, RingHom.id_apply]
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_airyDiscreteDerivFn N M (c • u)),
      Lp.coeFn_smul c ((memLp_airyDiscreteDerivFn N M u).toLp _),
      MemLp.coeFn_toLp (memLp_airyDiscreteDerivFn N M u)] with x h1 h2 h3
    simp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢
    rw [h1, h2, h3, airyDiscreteDerivFn_def, airyDiscreteDerivFn_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [airyDiscreteSlope_smul]; ring

@[simp]
theorem airyDiscreteEmbed_zero (N : ℕ) (hN : 1 ≤ N) (M : ℕ) :
    airyDiscreteEmbed N hN M 0 = 0 :=
  map_zero _

theorem airyDeriv_airyDiscreteEmbed_ae {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : Fin N → ℝ) :
    (airyDeriv (airyDiscreteEmbed N hN M u) : ℝ → ℝ) =ᵐ[airyMeasure]
      airyDiscreteDerivFn N M u := by
  have hd : airyDeriv (airyDiscreteEmbed N hN M u) =
      (memLp_airyDiscreteDerivFn N M u).toLp (airyDiscreteDerivFn N M u) := by
    dsimp only [airyDiscreteEmbed, LinearMap.coe_mk, AddHom.coe_mk]
    exact airyDeriv_mkAiryFormSpace _ _
  rw [hd]
  exact MemLp.coeFn_toLp (memLp_airyDiscreteDerivFn N M u)

theorem airyEval_airyDiscreteEmbed_of_mem {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : Fin N → ℝ)
    {k : ℕ} (hk : k ≤ M) {x : ℝ}
    (hx : x ∈ Icc ((k : ℝ) * airyMesh N) (((k + 1 : ℕ) : ℝ) * airyMesh N)) :
    airyEval (airyDiscreteEmbed N hN M u) x =
      airyDiscreteNode N M u k + airyDiscreteSlope N M u k * (x - (k : ℝ) * airyMesh N) := by
  have hh := airyMesh_pos hN
  have h0x : 0 ≤ x := (mul_nonneg (Nat.cast_nonneg k) hh.le).trans hx.1
  rw [airyEval_def, intervalIntegral.integral_of_le h0x]
  have heq := integral_congr_ae
    (ae_restrict_of_airyMeasure (fun _ (ht : _ ∈ Ioc (0 : ℝ) x) ↦ ht.1)
      (airyDeriv_airyDiscreteEmbed_ae hN M u))
  rw [heq, ← intervalIntegral.integral_of_le h0x]
  exact integral_airyDiscreteDerivFn_of_mem hN M u hk hx

theorem airyEval_airyDiscreteEmbed_of_ge {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : Fin N → ℝ)
    {x : ℝ} (hx : ((M + 1 : ℕ) : ℝ) * airyMesh N ≤ x) :
    airyEval (airyDiscreteEmbed N hN M u) x = 0 := by
  have hh := airyMesh_pos hN
  have h0x : 0 ≤ x := (by positivity : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * airyMesh N).trans hx
  rw [airyEval_def, intervalIntegral.integral_of_le h0x]
  have heq := integral_congr_ae
    (ae_restrict_of_airyMeasure (fun _ (ht : _ ∈ Ioc (0 : ℝ) x) ↦ ht.1)
      (airyDeriv_airyDiscreteEmbed_ae hN M u))
  rw [heq, ← intervalIntegral.integral_of_le h0x]
  exact integral_airyDiscreteDerivFn_of_ge hN M u hx

theorem airyDeriv_airyDiscreteEmbed_ae_zero_Ioi {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : Fin N → ℝ) :
    (airyDeriv (airyDiscreteEmbed N hN M u) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioi (((M + 1 : ℕ) : ℝ) * airyMesh N))] 0 := by
  have hh := airyMesh_pos hN
  have hsub : Ioi (((M + 1 : ℕ) : ℝ) * airyMesh N) ⊆ Ioi (0 : ℝ) :=
    Ioi_subset_Ioi (by positivity)
  filter_upwards [ae_restrict_of_airyMeasure hsub (airyDeriv_airyDiscreteEmbed_ae hN M u),
    ae_restrict_mem measurableSet_Ioi] with x h1 hx
  rw [h1, airyDiscreteDerivFn_eq_zero_of_gt hN M u hx]; rfl

/-! ### Exact `H¹` and `L²` norm identities for `airyDiscreteEmbed` -/

/-- Exact `H¹` seminorm of `airyDiscreteEmbed N hN M u` in terms of node differences. -/
private lemma norm_airyDeriv_airyDiscreteEmbed_sq_nodes {N : ℕ} (hN : 1 ≤ N) (M : ℕ)
    (u : Fin N → ℝ) :
    ‖airyDeriv (airyDiscreteEmbed N hN M u)‖ ^ 2 =
      (airyMesh N)⁻¹ * ∑ k ∈ Finset.range (M + 1),
        (airyDiscreteNode N M u (k + 1) - airyDiscreteNode N M u k) ^ 2 := by
  have hh := airyMesh_pos hN
  rw [airyL2_norm_sq_eq_integral]
  have hint : Integrable (fun x ↦ (airyDeriv (airyDiscreteEmbed N hN M u) x) ^ 2) airyMeasure :=
    (Lp.memLp (airyDeriv (airyDiscreteEmbed N hN M u))).integrable_sq
  have hzero : (fun x ↦ (airyDeriv (airyDiscreteEmbed N hN M u) x) ^ 2) =ᵐ[
      volume.restrict (Ioi (((M + 1 : ℕ) : ℝ) * airyMesh N))] 0 := by
    filter_upwards [airyDeriv_airyDiscreteEmbed_ae_zero_Ioi hN M u] with x hx
    rw [hx, Pi.zero_apply, zero_pow two_ne_zero]
  rw [integral_airyMeasure_eq_Ioc_of_ae_zero (by positivity) _ hint hzero,
    integral_Ioc_mesh_split hh (M + 1) _
      (hint.mono_measure (restrict_le_airyMeasure (fun _ ht ↦ ht.1))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : Ioc ((k : ℝ) * airyMesh N) (((k + 1 : ℕ) : ℝ) * airyMesh N) ⊆ Ioi (0 : ℝ) :=
    fun _ ht ↦ lt_of_le_of_lt (by positivity) ht.1
  have hae : (fun x ↦ (airyDeriv (airyDiscreteEmbed N hN M u) x) ^ 2) =ᵐ[
      volume.restrict (Ioc ((k : ℝ) * airyMesh N) (((k + 1 : ℕ) : ℝ) * airyMesh N))]
      fun _ ↦ (airyDiscreteSlope N M u k) ^ 2 := by
    filter_upwards [ae_restrict_of_airyMeasure hsub (airyDeriv_airyDiscreteEmbed_ae hN M u),
      ae_restrict_mem measurableSet_Ioc] with x h1 hx
    rw [h1, airyDiscreteDerivFn_eq_on_Ioc hN M u hkM hx]
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real_def,
    Real.volume_Ioc,
    ENNReal.toReal_ofReal (by push_cast; nlinarith only [hh]), airyDiscreteSlope_def]
  have hne : airyMesh N ≠ 0 := hh.ne'
  push_cast; field_simp [hne]; ring

/-- Exact `H¹` seminorm of `airyDiscreteEmbed N hN M u` for `u` supported on `< M` (`M ≤ N - 1`). -/
theorem norm_airyDeriv_airyDiscreteEmbed_sq {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : M ≤ N - 1)
    {u : Fin N → ℝ} (hu : ∀ j : Fin N, M ≤ j.val → u j = 0) :
    ‖airyDeriv (airyDiscreteEmbed N hN M u)‖ ^ 2 =
      (airyMesh N)⁻¹ ^ 2 * ((u ⟨0, hN⟩) ^ 2 +
        ∑ i : Fin (N - 1) with i.val < M,
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
            u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) := by
  have hh := airyMesh_pos hN
  rw [norm_airyDeriv_airyDiscreteEmbed_sq_nodes hN M u, Finset.sum_range_succ']
  have h0 : (airyDiscreteNode N M u 1 - airyDiscreteNode N M u 0) ^ 2 =
      (airyMesh N)⁻¹ * (u ⟨0, hN⟩) ^ 2 := by
    rw [airyDiscreteNode_zero, sub_zero]
    by_cases hM0 : M = 0
    · subst hM0
      rw [airyDiscreteNode_of_gt zero_lt_one u, hu ⟨0, hN⟩ (le_refl 0)]; ring
    · rw [airyDiscreteNode_succ (by omega : 0 < M) hN u, mul_pow, inv_pow, Real.sq_sqrt hh.le]
  have hrest : ∑ k ∈ Finset.range M,
        (airyDiscreteNode N M u (k + 1 + 1) - airyDiscreteNode N M u (k + 1)) ^ 2 =
      (airyMesh N)⁻¹ * ∑ i : Fin (N - 1) with i.val < M,
        (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k hk ↦ (⟨k, by have := Finset.mem_range.mp hk; omega⟩ : Fin (N - 1)))
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩)
      (fun a _ b _ hab ↦ by simpa [Fin.ext_iff] using hab)
      (fun i hi ↦ ⟨i.val, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
      (fun k hk ↦ ?_)
    have hkM : k < M := Finset.mem_range.mp hk
    have ha : airyDiscreteNode N M u (k + 1) =
        (Real.sqrt (airyMesh N))⁻¹ * u ⟨k, by omega⟩ :=
      airyDiscreteNode_succ hkM (by omega) u
    have hb : airyDiscreteNode N M u (k + 1 + 1) =
        (Real.sqrt (airyMesh N))⁻¹ * u ⟨k + 1, by omega⟩ := by
      by_cases hk1 : k + 1 < M
      · exact airyDiscreteNode_succ hk1 (by omega) u
      · rw [airyDiscreteNode_of_gt (by omega) u,
          hu ⟨k + 1, by omega⟩ (show M ≤ k + 1 by omega), mul_zero]
    rw [ha, hb, ← mul_sub, mul_pow, inv_pow, Real.sq_sqrt hh.le]
  rw [h0, hrest]; ring

/-- Exact `L²` norm of `airyDiscreteEmbed N hN M u` for `u` supported on `< M` (`M ≤ N - 1`). -/
theorem norm_airyFormInclusion_airyDiscreteEmbed_sq {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : M ≤ N - 1)
    {u : Fin N → ℝ} (hu : ∀ j : Fin N, M ≤ j.val → u j = 0) :
    ‖airyFormInclusion (airyDiscreteEmbed N hN M u)‖ ^ 2 =
      (∑ j : Fin N, (u j) ^ 2) -
        (airyMesh N) ^ 2 / 6 * ‖airyDeriv (airyDiscreteEmbed N hN M u)‖ ^ 2 := by
  have hh := airyMesh_pos hN
  rw [airyL2_norm_sq_eq_integral, norm_airyDeriv_airyDiscreteEmbed_sq_nodes hN M u]
  have hint : Integrable (fun x ↦ (airyFormInclusion (airyDiscreteEmbed N hN M u) x) ^ 2)
      airyMeasure := (Lp.memLp _).integrable_sq
  have hzero : (fun x ↦ (airyFormInclusion (airyDiscreteEmbed N hN M u) x) ^ 2) =ᵐ[
      volume.restrict (Ioi (((M + 1 : ℕ) : ℝ) * airyMesh N))] 0 := by
    have hsub : Ioi (((M + 1 : ℕ) : ℝ) * airyMesh N) ⊆ Ioi (0 : ℝ) :=
      Ioi_subset_Ioi (by positivity)
    filter_upwards [ae_restrict_of_airyMeasure hsub
        (airyFormInclusion_ae_eq (airyDiscreteEmbed N hN M u)),
      ae_restrict_mem measurableSet_Ioi] with x h1 (hx : _ < x)
    rw [h1, airyEval_airyDiscreteEmbed_of_ge hN M u hx.le, zero_pow two_ne_zero]; rfl
  rw [integral_airyMeasure_eq_Ioc_of_ae_zero (by positivity) _ hint hzero,
    integral_Ioc_mesh_split hh (M + 1) _
      (hint.mono_measure (restrict_le_airyMeasure (fun _ ht ↦ ht.1)))]
  have hseg : ∀ k ∈ Finset.range (M + 1),
      ∫ x in Ioc ((k : ℝ) * airyMesh N) (((k + 1 : ℕ) : ℝ) * airyMesh N),
          (airyFormInclusion (airyDiscreteEmbed N hN M u) x) ^ 2 =
        airyMesh N / 2 * ((airyDiscreteNode N M u k) ^ 2 + (airyDiscreteNode N M u (k + 1)) ^ 2) -
        airyMesh N / 6 * (airyDiscreteNode N M u (k + 1) - airyDiscreteNode N M u k) ^ 2 := by
    intro k hk
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : Ioc ((k : ℝ) * airyMesh N) (((k + 1 : ℕ) : ℝ) * airyMesh N) ⊆ Ioi (0 : ℝ) :=
      fun _ ht ↦ lt_of_le_of_lt (by positivity) ht.1
    have hdiff : ((k + 1 : ℕ) : ℝ) * airyMesh N - (k : ℝ) * airyMesh N = airyMesh N := by
      push_cast; ring
    have hae : (fun x ↦ (airyFormInclusion (airyDiscreteEmbed N hN M u) x) ^ 2) =ᵐ[
        volume.restrict (Ioc ((k : ℝ) * airyMesh N) (((k + 1 : ℕ) : ℝ) * airyMesh N))]
        fun x ↦ (airyDiscreteNode N M u k +
          ((airyDiscreteNode N M u (k + 1) - airyDiscreteNode N M u k) /
            (((k + 1 : ℕ) : ℝ) * airyMesh N - (k : ℝ) * airyMesh N)) *
            (x - (k : ℝ) * airyMesh N)) ^ 2 := by
      filter_upwards [ae_restrict_of_airyMeasure hsub
          (airyFormInclusion_ae_eq (airyDiscreteEmbed N hN M u)),
        ae_restrict_mem measurableSet_Ioc] with x h1 hx
      rw [h1, airyEval_airyDiscreteEmbed_of_mem hN M u hkM ⟨hx.1.le, hx.2⟩, hdiff,
        airyDiscreteSlope_def, div_eq_inv_mul]
    rw [integral_congr_ae hae, integral_Ioc_affine_sq _ _ _ _ (by linarith only [hdiff, hh]), hdiff]
  rw [Finset.sum_congr rfl hseg, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hnodes : airyMesh N / 2 * ∑ k ∈ Finset.range (M + 1),
        ((airyDiscreteNode N M u k) ^ 2 + (airyDiscreteNode N M u (k + 1)) ^ 2) =
      ∑ j : Fin N, (u j) ^ 2 := by
    rw [Finset.sum_add_distrib]
    have hshift : ∑ k ∈ Finset.range (M + 1), (airyDiscreteNode N M u (k + 1)) ^ 2 =
        ∑ k ∈ Finset.range (M + 1), (airyDiscreteNode N M u k) ^ 2 := by
      rw [Finset.sum_range_succ, airyDiscreteNode_of_gt (Nat.lt_succ_self M) u,
        zero_pow two_ne_zero, add_zero, Finset.sum_range_succ', airyDiscreteNode_zero,
        zero_pow two_ne_zero, add_zero]
    rw [hshift, ← two_mul, Finset.sum_range_succ', airyDiscreteNode_zero, zero_pow two_ne_zero,
      add_zero]
    have hsq : ∑ k ∈ Finset.range M, (airyDiscreteNode N M u (k + 1)) ^ 2 =
        (airyMesh N)⁻¹ * ∑ j : Fin N, (u j) ^ 2 := by
      have hsplit : ∑ j : Fin N, (u j) ^ 2 = ∑ j : Fin N with j.val < M, (u j) ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.val < M)]
        have hzero_hi : ∑ j : Fin N with ¬ j.val < M, (u j) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [hu j (Nat.le_of_not_lt (Finset.mem_filter.mp hj).2), zero_pow two_ne_zero]
        rw [hzero_hi, add_zero]
      rw [hsplit, Finset.mul_sum]
      refine Finset.sum_bij (fun k hk ↦ (⟨k, by have := Finset.mem_range.mp hk; omega⟩ : Fin N))
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩)
        (fun a _ b _ hab ↦ by simpa [Fin.ext_iff] using hab)
        (fun j hj ↦ ⟨j.val, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
        (fun k hk ↦ ?_)
      rw [airyDiscreteNode_succ (Finset.mem_range.mp hk)
        (by have := Finset.mem_range.mp hk; omega) u,
        mul_pow, inv_pow, Real.sq_sqrt hh.le]
    rw [hsq]
    have hne : airyMesh N ≠ 0 := hh.ne'
    field_simp [hne]
  rw [hnodes]
  have hne : airyMesh N ≠ 0 := hh.ne'
  field_simp [hne]

/-! ### Master continuous-discrete form comparison -/

/-- Exact telescoping of the piecewise-constant Wiener integral into `airyWienerForm`. -/
private lemma wiener_const_sum_eq {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : M ≤ N - 1)
    (B : ℝ → ℝ) (u : Fin N → ℝ) :
    ∑ k ∈ Finset.range (M + 1),
        (-2 * B ((k : ℝ) * airyMesh N) *
          ((airyDiscreteNode N M u (k + 1)) ^ 2 - (airyDiscreteNode N M u k) ^ 2)) =
      airyWienerForm N M B u := by
  have hh := airyMesh_pos hN
  have hexp : ∑ k ∈ Finset.range (M + 1),
        (-2 * B ((k : ℝ) * airyMesh N) *
          ((airyDiscreteNode N M u (k + 1)) ^ 2 - (airyDiscreteNode N M u k) ^ 2)) =
      (∑ k ∈ Finset.range (M + 1),
        2 * B ((k : ℝ) * airyMesh N) * (airyDiscreteNode N M u k) ^ 2) -
      (∑ k ∈ Finset.range (M + 1),
        2 * B ((k : ℝ) * airyMesh N) * (airyDiscreteNode N M u (k + 1)) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, Finset.sum_range_succ', airyDiscreteNode_zero, zero_pow two_ne_zero, mul_zero,
    add_zero, Finset.sum_range_succ, airyDiscreteNode_of_gt (Nat.lt_succ_self M) u,
    zero_pow two_ne_zero, mul_zero, add_zero, ← Finset.sum_sub_distrib, airyWienerForm_def,
    Finset.mul_sum]
  refine Finset.sum_bij (fun i hi ↦ (⟨i, by have := Finset.mem_range.mp hi; omega⟩ : Fin (N - 1)))
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩)
    (fun a _ b _ hab ↦ by simpa [Fin.ext_iff] using hab)
    (fun i hi ↦ ⟨i.val, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
    (fun i hi ↦ ?_)
  have hiM : i < M := Finset.mem_range.mp hi
  rw [airyDiscreteNode_succ hiM (by omega) u, mul_pow, inv_pow, Real.sq_sqrt hh.le]
  ring

/-- Subdiagonal ratio deviation bounds for `0 ≤ i < M` with `(M + 1) * h ≤ R`. -/
private lemma subdiagRatio_deviation_bounds {N : ℕ} (hN : 1 ≤ N) {R : ℝ}
    {i : Fin (N - 1)} (hiR : (((i.val + 1 : ℕ) : ℝ) * airyMesh N) ≤ R) :
    1 - airySubdiagRatio N i ≤ R * (airyMesh N) ^ 2 ∧
    0 ≤ (airyMesh N)⁻¹ ^ 2 * (1 - airySubdiagRatio N i) -
      (((i.val + 1 : ℕ) : ℝ) * airyMesh N) / 2 ∧
    (airyMesh N)⁻¹ ^ 2 * (1 - airySubdiagRatio N i) -
      (((i.val + 1 : ℕ) : ℝ) * airyMesh N) / 2 ≤ R ^ 2 * (airyMesh N) ^ 2 / 2 := by
  have hh := airyMesh_pos hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrat_nn := airySubdiagRatio_nonneg N i
  have hrat_le1 := airySubdiagRatio_le_one hN i
  have hone_sub := one_sub_airySubdiagRatio_eq hN i
  have hh3 : (airyMesh N) ^ 3 = (N : ℝ)⁻¹ := by
    rw [airyMesh_def, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hNpos.le]
    norm_num; exact Real.rpow_neg_one (N : ℝ)
  have ht_eq : ((i.val + 1 : ℕ) : ℝ) / (N : ℝ) =
      (((i.val + 1 : ℕ) : ℝ) * airyMesh N) * (airyMesh N) ^ 2 := by
    rw [div_eq_mul_inv, ← hh3]; ring
  have hden_ge1 : (1 : ℝ) ≤ 1 + airySubdiagRatio N i := by linarith only [hrat_nn]
  have h1 : 1 - airySubdiagRatio N i ≤ R * (airyMesh N) ^ 2 := by
    rw [hone_sub, ht_eq]
    have hle : (((i.val + 1 : ℕ) : ℝ) * airyMesh N) * (airyMesh N) ^ 2 ≤ R * (airyMesh N) ^ 2 :=
      mul_le_mul_of_nonneg_right hiR (sq_nonneg _)
    exact (div_le_self (by positivity) hden_ge1).trans hle
  have hscaled : (airyMesh N)⁻¹ ^ 2 * (1 - airySubdiagRatio N i) =
      (((i.val + 1 : ℕ) : ℝ) * airyMesh N) / (1 + airySubdiagRatio N i) := by
    rw [hone_sub, ht_eq]
    have hne : airyMesh N ≠ 0 := hh.ne'
    have hden_ne : 1 + airySubdiagRatio N i ≠ 0 := by linarith only [hden_ge1]
    field_simp [hne, hden_ne]
  have hdiff_eq : (airyMesh N)⁻¹ ^ 2 * (1 - airySubdiagRatio N i) -
      (((i.val + 1 : ℕ) : ℝ) * airyMesh N) / 2 =
      (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
        (1 - airySubdiagRatio N i) / (2 * (1 + airySubdiagRatio N i)) := by
    rw [hscaled]
    have hden_ne : 1 + airySubdiagRatio N i ≠ 0 := by linarith only [hden_ge1]
    field_simp [hden_ne]; ring
  refine ⟨h1, ?_, ?_⟩
  · rw [hdiff_eq]
    exact div_nonneg (mul_nonneg (by positivity) (by linarith only [hrat_le1]))
      (by linarith only [hden_ge1])
  · rw [hdiff_eq]
    have hnum : (((i.val + 1 : ℕ) : ℝ) * airyMesh N) * (1 - airySubdiagRatio N i) ≤
        R ^ 2 * (airyMesh N) ^ 2 := by
      calc (((i.val + 1 : ℕ) : ℝ) * airyMesh N) * (1 - airySubdiagRatio N i)
          ≤ R * (R * (airyMesh N) ^ 2) :=
            mul_le_mul hiR h1 (by linarith only [hrat_le1])
              ((by positivity : (0 : ℝ) ≤ _).trans hiR)
        _ = R ^ 2 * (airyMesh N) ^ 2 := by ring
    have hden2 : (2 : ℝ) ≤ 2 * (1 + airySubdiagRatio N i) := by linarith only [hden_ge1]
    calc (((i.val + 1 : ℕ) : ℝ) * airyMesh N) * (1 - airySubdiagRatio N i) /
            (2 * (1 + airySubdiagRatio N i))
        ≤ (R ^ 2 * (airyMesh N) ^ 2) / (2 * (1 + airySubdiagRatio N i)) :=
          div_le_div_of_nonneg_right hnum (by linarith only [hden2])
      _ ≤ (R ^ 2 * (airyMesh N) ^ 2) / 2 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_two hden2

/-- Master continuous-discrete quadratic form comparison for vectors supported on `< M`
(`M ≤ coupledCutoffIdx N`). -/
theorem abs_airyForm_discreteEmbed_sub_det_wiener_le {N : ℕ} (hN : 64 ≤ N) {M : ℕ}
    (hM : M ≤ coupledCutoffIdx N) {B : ℝ → ℝ} {C : ℝ} (hB : IsAdmissibleNoise B C)
    {R ω : ℝ} (hR : ((M + 1 : ℕ) : ℝ) * airyMesh N ≤ R) (hω : 0 ≤ ω)
    (hmod : ∀ x ∈ Icc (0 : ℝ) R, ∀ y ∈ Icc (0 : ℝ) R, |x - y| ≤ airyMesh N → |B x - B y| ≤ ω)
    {u : Fin N → ℝ} (hu : ∀ j : Fin N, M ≤ j.val → u j = 0) :
    |airyForm B hB (airyDiscreteEmbed N (by omega) M u) (airyDiscreteEmbed N (by omega) M u) -
      (airyDetForm N (by omega) u + airyWienerForm N (coupledCutoffIdx N) B u)| ≤
      (2 * ω + 2 * R * (airyMesh N) ^ 2) *
        airyDiscreteEnergy N (by omega) (coupledCutoffIdx N) u +
      (2 * ω + airyMesh N + R ^ 2 * (airyMesh N) ^ 2) * (∑ j : Fin N, (u j) ^ 2) := by
  have hN1 : 1 ≤ N := by omega
  have hh := airyMesh_pos hN1
  have hM_pred : M ≤ N - 1 := hM.trans (coupledCutoffIdx_le_pred hN)
  set φ : AiryFormSpace := airyDiscreteEmbed N hN1 M u
  set L : ℝ := ((M + 1 : ℕ) : ℝ) * airyMesh N
  have hL_nn : 0 ≤ L := by positivity
  have hR_nn : 0 ≤ R := hL_nn.trans hR
  -- Apply compact-support form formula on `(0, L]`.
  have hform := airyForm_compactSupport_eq B hB hL_nn φ φ
    (fun _ hx ↦ airyEval_airyDiscreteEmbed_of_ge hN1 M u hx)
    (fun _ hx ↦ airyEval_airyDiscreteEmbed_of_ge hN1 M u hx)
    (airyDeriv_airyDiscreteEmbed_ae_zero_Ioi hN1 M u)
    (airyDeriv_airyDiscreteEmbed_ae_zero_Ioi hN1 M u)
  -- Split into kinetic, potential, and Wiener integrals on `(0, L]`.
  have hsubL : Ioc (0 : ℝ) L ⊆ Ioi (0 : ℝ) := fun _ ht ↦ ht.1
  have hint_kin : IntegrableOn (fun x ↦ (airyDeriv φ x) ^ 2) (Ioc (0 : ℝ) L) volume :=
    ((Lp.memLp (airyDeriv φ)).integrable_sq).mono_measure (restrict_le_airyMeasure hsubL)
  have hint_eval2 : IntegrableOn (fun x ↦ (airyEval φ x) ^ 2) (Ioc (0 : ℝ) L) volume := by
    have h1 : IntegrableOn (fun x ↦ (airyFormInclusion φ x) ^ 2) (Ioc (0 : ℝ) L) volume :=
      ((Lp.memLp (airyFormInclusion φ)).integrable_sq).mono_measure (restrict_le_airyMeasure hsubL)
    refine h1.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_airyMeasure hsubL (airyFormInclusion_ae_eq φ)] with x hx
    rw [hx]
  have hint_pot : IntegrableOn (fun x ↦ x * (airyEval φ x) ^ 2) (Ioc (0 : ℝ) L) volume := by
    have hcont : ContinuousOn (fun x ↦ x * (airyEval φ x) ^ 2) (Icc (0 : ℝ) L) :=
      continuousOn_id.mul
        (((continuousOn_airyEval φ).mono (fun _ (ht : _ ∈ Icc (0 : ℝ) L) ↦ ht.1)).pow 2)
    exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint_wien : IntegrableOn (fun x ↦ 4 * B x * airyEval φ x * airyDeriv φ x)
      (Ioc (0 : ℝ) L) volume := by
    have hB_cont : ContinuousOn (fun x ↦ 4 * B x * airyEval φ x) (Icc (0 : ℝ) L) :=
      ((continuousOn_const.mul
        (hB.continuousOn.mono (fun _ (ht : _ ∈ Icc (0 : ℝ) L) ↦ ht.1))).mul
        ((continuousOn_airyEval φ).mono (fun _ (ht : _ ∈ Icc (0 : ℝ) L) ↦ ht.1)))
    obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_cont
    have hderiv_int : IntegrableOn (fun x ↦ airyDeriv φ x) (Ioc (0 : ℝ) L) volume :=
      integrableOn_Ioc_of_airyL2 (airyDeriv φ) le_rfl
    refine (hderiv_int.norm.const_mul MB).mono' ?_ ?_
    · exact ((hB_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
        ((Lp.aestronglyMeasurable (airyDeriv φ)).mono_measure (restrict_le_airyMeasure hsubL))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using hMB x (Ioc_subset_Icc_self hx))
        (abs_nonneg _)
  have hform_split : airyForm B hB φ φ =
      (∫ x in Ioc (0 : ℝ) L, (airyDeriv φ x) ^ 2) +
      (∫ x in Ioc (0 : ℝ) L, x * (airyEval φ x) ^ 2) -
      (∫ x in Ioc (0 : ℝ) L, 4 * B x * airyEval φ x * airyDeriv φ x) := by
    rw [hform]
    have hrew : (fun x ↦ airyDeriv φ x * airyDeriv φ x + x * airyEval φ x * airyEval φ x -
        2 * B x * (airyDeriv φ x * airyEval φ x + airyEval φ x * airyDeriv φ x)) =
        fun x ↦ ((airyDeriv φ x) ^ 2 + x * (airyEval φ x) ^ 2) -
          (4 * B x * airyEval φ x * airyDeriv φ x) := funext fun _ ↦ by ring
    have hint_kp : IntegrableOn (fun x ↦ (airyDeriv φ x) ^ 2 + x * (airyEval φ x) ^ 2)
        (Ioc (0 : ℝ) L) volume := hint_kin.add hint_pot
    rw [hrew, integral_sub hint_kp hint_wien, integral_add hint_kin hint_pot]
  -- Simplify discrete forms using `u j = 0` for `j ≥ M`.
  have hW_eq : airyWienerForm N (coupledCutoffIdx N) B u = airyWienerForm N M B u := by
    rw [airyWienerForm_def, airyWienerForm_def]
    congr 1
    symm
    refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hnot ↦ ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hM⟩
    · have hge : M ≤ i.val := by
        have h1 : ¬ i.val < M := fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        omega
      rw [hu ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ hge, zero_pow two_ne_zero, mul_zero]
  have hdet_eq : airyDetForm N hN1 u =
      (airyMesh N)⁻¹ ^ 2 * ((u ⟨0, hN1⟩) ^ 2 +
        ∑ i : Fin (N - 1) with i.val < M,
          airySubdiagRatio N i *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) +
      ∑ i : Fin (N - 1) with i.val < M,
        ((airyMesh N)⁻¹ ^ 2 * (1 - airySubdiagRatio N i)) *
          ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) := by
    rw [airyDetForm_def, hu ⟨N - 1, Nat.sub_lt hN1 zero_lt_one⟩ hM_pred, zero_pow two_ne_zero,
      add_zero]
    have hcut : ∑ i : Fin (N - 1),
          (airySubdiagRatio N i *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (1 - airySubdiagRatio N i) *
              ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)) =
        ∑ i : Fin (N - 1) with i.val < M,
          (airySubdiagRatio N i *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (1 - airySubdiagRatio N i) *
              ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (N - 1) ↦ i.val < M)]
      have h0 : ∑ i : Fin (N - 1) with ¬ i.val < M,
          (airySubdiagRatio N i *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (1 - airySubdiagRatio N i) *
              ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hge : M ≤ i.val := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
          rw [hu ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ hge,
            hu ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ (show M ≤ i.val + 1 by omega)]
          ring
      rw [h0, add_zero]
    rw [hcut, Finset.sum_add_distrib, ← add_assoc, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  -- Energy and norm comparisons.
  have hkin_eq : ∫ x in Ioc (0 : ℝ) L, (airyDeriv φ x) ^ 2 = ‖airyDeriv φ‖ ^ 2 := by
    rw [airyL2_norm_sq_eq_integral]
    symm
    refine integral_airyMeasure_eq_Ioc_of_ae_zero hL_nn _ (Lp.memLp (airyDeriv φ)).integrable_sq ?_
    filter_upwards [airyDeriv_airyDiscreteEmbed_ae_zero_Ioi hN1 M u] with x hx
    rw [hx, Pi.zero_apply, zero_pow two_ne_zero]
  have hderiv_le_E : ‖airyDeriv φ‖ ^ 2 ≤
      airyDiscreteEnergy N hN1 (coupledCutoffIdx N) u := by
    rw [norm_airyDeriv_airyDiscreteEmbed_sq hN1 hM_pred hu, airyDiscreteEnergy_def, mul_add]
    have hsub_grad : ∑ i : Fin (N - 1) with i.val < M,
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 ≤
        ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hM⟩)
        (fun _ _ _ ↦ sq_nonneg _)
    have hpot_nn : 0 ≤ ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
        (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
          ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hmul := mul_le_mul_of_nonneg_left hsub_grad (sq_nonneg (airyMesh N)⁻¹)
    linarith only [hmul, hpot_nn]
  have hL2_le : ‖airyFormInclusion φ‖ ^ 2 ≤ ∑ j : Fin N, (u j) ^ 2 := by
    rw [norm_airyFormInclusion_airyDiscreteEmbed_sq hN1 hM_pred hu]
    have hnn : 0 ≤ (airyMesh N) ^ 2 / 6 * ‖airyDeriv φ‖ ^ 2 := by positivity
    linarith only [hnn]
  -- Piece 1: Kinetic difference.
  have hkin_diff : |(∫ x in Ioc (0 : ℝ) L, (airyDeriv φ x) ^ 2) -
      (airyMesh N)⁻¹ ^ 2 * ((u ⟨0, hN1⟩) ^ 2 +
        ∑ i : Fin (N - 1) with i.val < M,
          airySubdiagRatio N i *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2)| ≤
      R * (airyMesh N) ^ 2 * airyDiscreteEnergy N hN1 (coupledCutoffIdx N) u := by
    rw [hkin_eq, norm_airyDeriv_airyDiscreteEmbed_sq hN1 hM_pred hu]
    have heq : (airyMesh N)⁻¹ ^ 2 * ((u ⟨0, hN1⟩) ^ 2 +
          ∑ i : Fin (N - 1) with i.val < M,
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) -
        (airyMesh N)⁻¹ ^ 2 * ((u ⟨0, hN1⟩) ^ 2 +
          ∑ i : Fin (N - 1) with i.val < M,
            airySubdiagRatio N i *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) =
        (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < M,
          (1 - airySubdiagRatio N i) *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 := by
      rw [← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (airySubdiagRatio_le_one hN1 i)) (sq_nonneg _)))]
    have hbd : ∑ i : Fin (N - 1) with i.val < M,
          (1 - airySubdiagRatio N i) *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 ≤
        R * (airyMesh N) ^ 2 * ∑ i : Fin (N - 1) with i.val < M,
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
            u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hiM : i.val < M := (Finset.mem_filter.mp hi).2
      have hiR : ((i.val + 1 : ℕ) : ℝ) * airyMesh N ≤ R :=
        (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : i.val + 1 ≤ M + 1)) hh.le).trans hR
      exact mul_le_mul_of_nonneg_right (subdiagRatio_deviation_bounds hN1 hiR).1 (sq_nonneg _)
    have hgrad_le_deriv : (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < M,
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
            u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 ≤ ‖airyDeriv φ‖ ^ 2 := by
      rw [norm_airyDeriv_airyDiscreteEmbed_sq hN1 hM_pred hu, mul_add]
      have h0 : 0 ≤ (airyMesh N)⁻¹ ^ 2 * (u ⟨0, hN1⟩) ^ 2 := by positivity
      linarith only [h0]
    have h1 := mul_le_mul_of_nonneg_left hbd (sq_nonneg (airyMesh N)⁻¹)
    have h2 : (airyMesh N)⁻¹ ^ 2 * (R * (airyMesh N) ^ 2 * ∑ i : Fin (N - 1) with i.val < M,
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
            u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) =
        R * (airyMesh N) ^ 2 * ((airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < M,
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
            u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) := by ring
    have h3 := mul_le_mul_of_nonneg_left (hgrad_le_deriv.trans hderiv_le_E)
      (mul_nonneg hR_nn (sq_nonneg (airyMesh N)))
    linarith only [h1, h2, h3]
  -- Piece 2: Potential difference.
  have hpot_diff : |(∫ x in Ioc (0 : ℝ) L, x * (airyEval φ x) ^ 2) -
      ∑ i : Fin (N - 1) with i.val < M,
        ((airyMesh N)⁻¹ ^ 2 * (1 - airySubdiagRatio N i)) *
          ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)| ≤
      R * (airyMesh N) ^ 2 * airyDiscreteEnergy N hN1 (coupledCutoffIdx N) u +
      (airyMesh N + R ^ 2 * (airyMesh N) ^ 2) * (∑ j : Fin N, (u j) ^ 2) := by
    rw [integral_Ioc_mesh_split hh (M + 1) _ hint_pot, Finset.sum_range_succ']
    -- Step 2a: `k = 0` integral `∫_0^h x φ^2` is in `[0, h ∫_0^h φ^2]`.
    have h0_nn : 0 ≤ ∫ x in Ioc (0 : ℝ) ((1 : ℕ) * airyMesh N), x * (airyEval φ x) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioc fun x hx ↦ mul_nonneg hx.1.le (sq_nonneg _)
    have h0_le : ∫ x in Ioc (0 : ℝ) ((1 : ℕ) * airyMesh N), x * (airyEval φ x) ^ 2 ≤
        airyMesh N * ∫ x in Ioc (0 : ℝ) ((1 : ℕ) * airyMesh N), (airyEval φ x) ^ 2 := by
      rw [← integral_const_mul]
      have h1L : ((1 : ℕ) : ℝ) * airyMesh N ≤ L := by
        dsimp only [L]; push_cast; nlinarith only [hh]
      refine setIntegral_mono_on (hint_pot.mono_set (Ioc_subset_Ioc_right h1L))
        ((hint_eval2.mono_set (Ioc_subset_Ioc_right h1L)).const_mul _)
        measurableSet_Ioc fun x hx ↦ ?_
      have hx1 : x ≤ airyMesh N := by simpa using hx.2
      exact mul_le_mul_of_nonneg_right hx1 (sq_nonneg _)
    -- Step 2b: on each `((i+1)h, (i+2)h]`, compare `x` with `(i+1)h`.
    have hstep_sum :
        |((∫ x in Ioc ((0 : ℕ) * airyMesh N) (((0 + 1 : ℕ) : ℝ) * airyMesh N),
            x * (airyEval φ x) ^ 2) +
          ∑ k ∈ Finset.range M,
            ∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N),
              x * (airyEval φ x) ^ 2) -
          ∑ k ∈ Finset.range M,
            (((k + 1 : ℕ) : ℝ) * airyMesh N) *
              ∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N),
                (airyEval φ x) ^ 2| ≤
        airyMesh N * (∑ j : Fin N, (u j) ^ 2) := by
      have hdiff_nonneg_le : ∀ k ∈ Finset.range M,
          0 ≤ (∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N),
              x * (airyEval φ x) ^ 2) -
            (((k + 1 : ℕ) : ℝ) * airyMesh N) *
              ∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N),
                (airyEval φ x) ^ 2 ∧
          (∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N),
              x * (airyEval φ x) ^ 2) -
            (((k + 1 : ℕ) : ℝ) * airyMesh N) *
              ∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N),
                (airyEval φ x) ^ 2 ≤
          airyMesh N * ∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N)
            (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N), (airyEval φ x) ^ 2 := by
        intro k hk
        have hkM : k < M := Finset.mem_range.mp hk
        have hsubk : Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N) ⊆
            Ioc (0 : ℝ) L := Ioc_subset_Ioc (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 + 1 ≤ M + 1)) hh.le)
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub (hint_pot.mono_set hsubk) ((hint_eval2.mono_set hsubk).const_mul _)]
        refine ⟨setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_,
          setIntegral_mono_on
            ((hint_pot.mono_set hsubk).sub ((hint_eval2.mono_set hsubk).const_mul _))
            ((hint_eval2.mono_set hsubk).const_mul _) measurableSet_Ioc fun x hx ↦ ?_⟩
        · have hx1 : 0 ≤ x - ((k + 1 : ℕ) : ℝ) * airyMesh N := sub_nonneg.mpr hx.1.le
          have hrew : x * (airyEval φ x) ^ 2 - ((k + 1 : ℕ) : ℝ) * airyMesh N * (airyEval φ x) ^ 2 =
              (x - ((k + 1 : ℕ) : ℝ) * airyMesh N) * (airyEval φ x) ^ 2 := by ring
          rw [hrew]; exact mul_nonneg hx1 (sq_nonneg _)
        · have hx2 : x - ((k + 1 : ℕ) : ℝ) * airyMesh N ≤ airyMesh N := by
            have := hx.2; push_cast at this ⊢; linarith only [this]
          have hrew : x * (airyEval φ x) ^ 2 - ((k + 1 : ℕ) : ℝ) * airyMesh N * (airyEval φ x) ^ 2 =
              (x - ((k + 1 : ℕ) : ℝ) * airyMesh N) * (airyEval φ x) ^ 2 := by ring
          rw [hrew]; exact mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
      have htot_nn : 0 ≤ (∫ x in Ioc ((0 : ℕ) * airyMesh N) (((0 + 1 : ℕ) : ℝ) * airyMesh N),
            x * (airyEval φ x) ^ 2) +
          ∑ k ∈ Finset.range M,
            ((∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N),
                x * (airyEval φ x) ^ 2) -
              (((k + 1 : ℕ) : ℝ) * airyMesh N) *
                ∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N),
                  (airyEval φ x) ^ 2) :=
        add_nonneg (by simpa using h0_nn) (Finset.sum_nonneg fun k hk ↦ (hdiff_nonneg_le k hk).1)
      have htot_le : (∫ x in Ioc ((0 : ℕ) * airyMesh N) (((0 + 1 : ℕ) : ℝ) * airyMesh N),
            x * (airyEval φ x) ^ 2) +
          ∑ k ∈ Finset.range M,
            ((∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N),
                x * (airyEval φ x) ^ 2) -
              (((k + 1 : ℕ) : ℝ) * airyMesh N) *
                ∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N),
                  (airyEval φ x) ^ 2) ≤
          airyMesh N * ∫ x in Ioc (0 : ℝ) L, (airyEval φ x) ^ 2 := by
        rw [integral_Ioc_mesh_split hh (M + 1) _ hint_eval2, Finset.sum_range_succ', mul_add,
          Finset.mul_sum]
        conv_rhs => rw [add_comm]
        refine add_le_add (by simpa using h0_le)
          (Finset.sum_le_sum fun k hk ↦ (hdiff_nonneg_le k hk).2)
      have hL2_eq : ∫ x in Ioc (0 : ℝ) L, (airyEval φ x) ^ 2 = ‖airyFormInclusion φ‖ ^ 2 := by
        rw [airyL2_norm_sq_eq_integral]
        have hzero : (fun x ↦ (airyFormInclusion φ x) ^ 2) =ᵐ[volume.restrict (Ioi L)] 0 := by
          filter_upwards [ae_restrict_of_airyMeasure (Ioi_subset_Ioi hL_nn)
              (airyFormInclusion_ae_eq φ),
            ae_restrict_mem measurableSet_Ioi] with x h1 (hx : L < x)
          rw [h1, airyEval_airyDiscreteEmbed_of_ge hN1 M u hx.le, zero_pow two_ne_zero]; rfl
        rw [integral_airyMeasure_eq_Ioc_of_ae_zero hL_nn _
          (Lp.memLp (airyFormInclusion φ)).integrable_sq hzero]
        exact integral_congr_ae
          ((ae_restrict_of_airyMeasure hsubL (airyFormInclusion_ae_eq φ)).mono
            fun x hx ↦ by dsimp only; rw [hx])
      rw [show (∫ x in Ioc ((0 : ℕ) * airyMesh N) (((0 + 1 : ℕ) : ℝ) * airyMesh N),
              x * (airyEval φ x) ^ 2) +
            (∑ k ∈ Finset.range M, ∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N)
              (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N), x * (airyEval φ x) ^ 2) -
            (∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) * airyMesh N) *
              ∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N),
                (airyEval φ x) ^ 2) =
          (∫ x in Ioc ((0 : ℕ) * airyMesh N) (((0 + 1 : ℕ) : ℝ) * airyMesh N),
              x * (airyEval φ x) ^ 2) +
            ∑ k ∈ Finset.range M,
              ((∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N),
                  x * (airyEval φ x) ^ 2) -
                (((k + 1 : ℕ) : ℝ) * airyMesh N) *
                  ∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N),
                    (airyEval φ x) ^ 2) by rw [Finset.sum_sub_distrib]; ring,
        abs_of_nonneg htot_nn]
      exact htot_le.trans (by rw [hL2_eq]; exact mul_le_mul_of_nonneg_left hL2_le hh.le)
    -- Step 2c: evaluate `∫_{((k+1)h, (k+2)h]} (airyEval φ)^2` and compare with `airyDetForm`.
    have hexact_pot : ∑ k ∈ Finset.range M,
          (((k + 1 : ℕ) : ℝ) * airyMesh N) *
            ∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N),
              (airyEval φ x) ^ 2 =
        ∑ i : Fin (N - 1) with i.val < M,
          ((((i.val + 1 : ℕ) : ℝ) * airyMesh N) / 2 *
            ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) -
          (((i.val + 1 : ℕ) : ℝ) * airyMesh N) / 6 *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) := by
      refine Finset.sum_bij
        (fun k hk ↦ (⟨k, by have := Finset.mem_range.mp hk; omega⟩ : Fin (N - 1)))
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩)
        (fun a _ b _ hab ↦ by simpa [Fin.ext_iff] using hab)
        (fun i hi ↦ ⟨i.val, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
        (fun k hk ↦ ?_)
      have hkM : k < M := Finset.mem_range.mp hk
      have hdiff : (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N) - (((k + 1 : ℕ) : ℝ) * airyMesh N) =
          airyMesh N := by push_cast; ring
      have heq_int : ∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N)
            (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N), (airyEval φ x) ^ 2 =
          airyMesh N / 2 *
            ((airyDiscreteNode N M u (k + 1)) ^ 2 + (airyDiscreteNode N M u (k + 1 + 1)) ^ 2) -
          airyMesh N / 6 *
            (airyDiscreteNode N M u (k + 1 + 1) - airyDiscreteNode N M u (k + 1)) ^ 2 := by
        have hcongr : EqOn (fun x ↦ (airyEval φ x) ^ 2)
            (fun x ↦ (airyDiscreteNode N M u (k + 1) +
              ((airyDiscreteNode N M u (k + 1 + 1) - airyDiscreteNode N M u (k + 1)) /
                ((((k + 1 + 1 : ℕ) : ℝ) * airyMesh N) - (((k + 1 : ℕ) : ℝ) * airyMesh N))) *
                (x - ((k + 1 : ℕ) : ℝ) * airyMesh N)) ^ 2)
            (Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N)) :=
          fun x hx ↦ by
            dsimp only [φ]
            rw [airyEval_airyDiscreteEmbed_of_mem hN1 M u (by omega : k + 1 ≤ M) ⟨hx.1.le, hx.2⟩,
              hdiff, airyDiscreteSlope_def, div_eq_inv_mul]
        rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
          integral_Ioc_affine_sq _ _ _ _ (by linarith only [hdiff, hh]), hdiff]
      rw [heq_int]
      have ha : airyDiscreteNode N M u (k + 1) =
          (Real.sqrt (airyMesh N))⁻¹ * u ⟨k, by omega⟩ :=
        airyDiscreteNode_succ hkM (by omega) u
      have hb : airyDiscreteNode N M u (k + 1 + 1) =
          (Real.sqrt (airyMesh N))⁻¹ * u ⟨k + 1, by omega⟩ := by
        by_cases hk1 : k + 1 < M
        · exact airyDiscreteNode_succ hk1 (by omega) u
        · rw [airyDiscreteNode_of_gt (by omega) u,
            hu ⟨k + 1, by omega⟩ (show M ≤ k + 1 by omega), mul_zero]
      rw [ha, hb, ← mul_sub, mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hh.le]
      have hne : airyMesh N ≠ 0 := hh.ne'
      field_simp [hne]
    -- Step 2d: bound difference between `hexact_pot` and discrete potential sum.
    have hpot_alg : |(∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) * airyMesh N) *
          ∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N),
            (airyEval φ x) ^ 2) -
        ∑ i : Fin (N - 1) with i.val < M,
          ((airyMesh N)⁻¹ ^ 2 * (1 - airySubdiagRatio N i)) *
            ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)| ≤
        R * (airyMesh N) ^ 2 * airyDiscreteEnergy N hN1 (coupledCutoffIdx N) u +
        R ^ 2 * (airyMesh N) ^ 2 * (∑ j : Fin N, (u j) ^ 2) := by
      rw [hexact_pot, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ i ∈ Finset.univ.filter (fun i : Fin (N - 1) ↦ i.val < M),
          |((((i.val + 1 : ℕ) : ℝ) * airyMesh N) / 2 *
              ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) -
            (((i.val + 1 : ℕ) : ℝ) * airyMesh N) / 6 *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) -
            ((airyMesh N)⁻¹ ^ 2 * (1 - airySubdiagRatio N i)) *
              ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)| ≤
          R * (airyMesh N) ^ 2 * ((airyMesh N)⁻¹ ^ 2 *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) +
          (R ^ 2 * (airyMesh N) ^ 2 / 2) *
            ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) := by
        intro i hi
        have hiM : i.val < M := (Finset.mem_filter.mp hi).2
        have hiR : ((i.val + 1 : ℕ) : ℝ) * airyMesh N ≤ R :=
          (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : i.val + 1 ≤ M + 1)) hh.le).trans hR
        obtain ⟨_, hd_nn, hd_le⟩ := subdiagRatio_deviation_bounds hN1 hiR
        set A := (((airyMesh N)⁻¹ ^ 2 * (1 - airySubdiagRatio N i) -
            (((i.val + 1 : ℕ) : ℝ) * airyMesh N) / 2) *
          ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2))
        set D := ((((i.val + 1 : ℕ) : ℝ) * airyMesh N) / 6 *
          (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
            u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2)
        have hrew : ((((i.val + 1 : ℕ) : ℝ) * airyMesh N) / 2 *
              ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) -
            (((i.val + 1 : ℕ) : ℝ) * airyMesh N) / 6 *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) -
            ((airyMesh N)⁻¹ ^ 2 * (1 - airySubdiagRatio N i)) *
              ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) = -(A + D) := by
          dsimp only [A, D]; ring
        have hA_nn : 0 ≤ A := mul_nonneg hd_nn (by positivity)
        have hD_nn : 0 ≤ D := mul_nonneg (by positivity) (sq_nonneg _)
        rw [hrew, abs_neg, abs_of_nonneg (add_nonneg hA_nn hD_nn)]
        have hA_le : A ≤ (R ^ 2 * (airyMesh N) ^ 2 / 2) *
            ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) :=
          mul_le_mul_of_nonneg_right hd_le (by positivity)
        have hD_le : D ≤ R * (airyMesh N) ^ 2 * ((airyMesh N)⁻¹ ^ 2 *
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) := by
          have hne : airyMesh N ≠ 0 := hh.ne'
          have hsimp : R * (airyMesh N) ^ 2 * ((airyMesh N)⁻¹ ^ 2 *
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2) =
              R * (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 := by field_simp [hne]
          rw [hsimp]; dsimp only [D]
          have hle6 : (((i.val + 1 : ℕ) : ℝ) * airyMesh N) / 6 ≤ R := by linarith only [hiR, hR_nn]
          exact mul_le_mul_of_nonneg_right hle6 (sq_nonneg _)
        linarith only [hA_le, hD_le]
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have hgrad_le_E : (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < M,
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 ≤
          airyDiscreteEnergy N hN1 (coupledCutoffIdx N) u := by
        have h1 : (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < M,
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
              u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 ≤ ‖airyDeriv φ‖ ^ 2 := by
          rw [norm_airyDeriv_airyDiscreteEmbed_sq hN1 hM_pred hu, mul_add]
          have h0 : 0 ≤ (airyMesh N)⁻¹ ^ 2 * (u ⟨0, hN1⟩) ^ 2 := by positivity
          linarith only [h0]
        exact h1.trans hderiv_le_E
      have hsq_sum : ∑ i : Fin (N - 1) with i.val < M,
            ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
              (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) ≤
          2 * ∑ j : Fin N, (u j) ^ 2 := by
        rw [Finset.sum_add_distrib]
        have hle0 : ∑ i : Fin (N - 1) with i.val < M,
            (u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 ≤ ∑ j : Fin N, (u j) ^ 2 := by
          have hinj : Function.Injective (fun i : Fin (N - 1) ↦
              (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin N)) :=
            fun a b hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab)
          rw [← Finset.sum_image (f := fun j : Fin N ↦ (u j) ^ 2) (fun a _ b _ h ↦ hinj h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ sq_nonneg _)
        have hle1 : ∑ i : Fin (N - 1) with i.val < M,
            (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 ≤ ∑ j : Fin N, (u j) ^ 2 := by
          have hinj : Function.Injective (fun i : Fin (N - 1) ↦
              (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin N)) :=
            fun a b hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)
          rw [← Finset.sum_image (f := fun j : Fin N ↦ (u j) ^ 2) (fun a _ b _ h ↦ hinj h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ sq_nonneg _)
        linarith only [hle0, hle1]
      have hA1 := mul_le_mul_of_nonneg_left hgrad_le_E (mul_nonneg hR_nn (sq_nonneg (airyMesh N)))
      have hA2 := mul_le_mul_of_nonneg_left hsq_sum
        (by positivity : 0 ≤ R ^ 2 * (airyMesh N) ^ 2 / 2)
      linarith only [hA1, hA2]
    rw [add_comm (∑ k ∈ Finset.range M, _)]
    exact ((abs_sub_le _
      (∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) * airyMesh N) *
        ∫ x in Ioc (((k + 1 : ℕ) : ℝ) * airyMesh N) (((k + 1 + 1 : ℕ) : ℝ) * airyMesh N),
          (airyEval φ x) ^ 2) _).trans (add_le_add hstep_sum hpot_alg)).trans_eq (by ring)
  -- Piece 3: Wiener difference.
  have hwien_diff : |(-(∫ x in Ioc (0 : ℝ) L, 4 * B x * airyEval φ x * airyDeriv φ x)) -
      airyWienerForm N M B u| ≤
      2 * ω * (airyDiscreteEnergy N hN1 (coupledCutoffIdx N) u + ∑ j : Fin N, (u j) ^ 2) := by
    rw [← wiener_const_sum_eq hN1 hM_pred B u,
      integral_Ioc_mesh_split hh (M + 1) _ hint_wien, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hseg_wien : ∀ k ∈ Finset.range (M + 1),
        |-(∫ x in Ioc ((k : ℝ) * airyMesh N) (((k + 1 : ℕ) : ℝ) * airyMesh N),
            4 * B x * airyEval φ x * airyDeriv φ x) -
          (-2 * B ((k : ℝ) * airyMesh N) *
            ((airyDiscreteNode N M u (k + 1)) ^ 2 - (airyDiscreteNode N M u k) ^ 2))| ≤
        2 * ω * (∫ x in Ioc ((k : ℝ) * airyMesh N) (((k + 1 : ℕ) : ℝ) * airyMesh N),
          ((airyDeriv φ x) ^ 2 + (airyEval φ x) ^ 2)) := by
      intro k hk
      have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      set a : ℝ := (k : ℝ) * airyMesh N
      set b : ℝ := ((k + 1 : ℕ) : ℝ) * airyMesh N
      have hab : a < b := by dsimp only [a, b]; push_cast; nlinarith only [hh]
      have hdiff : b - a = airyMesh N := by dsimp only [a, b]; push_cast; ring
      have hsubk : Ioc a b ⊆ Ioc (0 : ℝ) L :=
        Ioc_subset_Ioc (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ M + 1)) hh.le)
      have hconst_int : ∫ x in Ioc a b, 4 * B a * airyEval φ x * airyDeriv φ x =
          2 * B a * ((airyDiscreteNode N M u (k + 1)) ^ 2 - (airyDiscreteNode N M u k) ^ 2) := by
        have hae : (fun x ↦ 4 * B a * airyEval φ x * airyDeriv φ x) =ᵐ[volume.restrict (Ioc a b)]
            fun x ↦ (4 * B a) * ((airyDiscreteNode N M u k +
              ((airyDiscreteNode N M u (k + 1) - airyDiscreteNode N M u k) / (b - a)) *
                (x - a)) *
              ((airyDiscreteNode N M u (k + 1) - airyDiscreteNode N M u k) / (b - a))) := by
          filter_upwards [ae_restrict_of_airyMeasure (hsubk.trans hsubL)
              (airyDeriv_airyDiscreteEmbed_ae hN1 M u),
            ae_restrict_mem measurableSet_Ioc] with x h1 hx
          rw [h1, airyDiscreteDerivFn_eq_on_Ioc hN1 M u hkM hx,
            airyEval_airyDiscreteEmbed_of_mem hN1 M u hkM ⟨hx.1.le, hx.2⟩,
            airyDiscreteSlope_def, hdiff, div_eq_inv_mul]; ring
        rw [integral_congr_ae hae, integral_const_mul, integral_Ioc_affine_mul_slope a b _ _ hab]
        ring
      have hint_c : IntegrableOn (fun x ↦ 4 * B a * airyEval φ x * airyDeriv φ x)
          (Ioc a b) volume := by
        have hderiv_int : IntegrableOn (fun x ↦ airyDeriv φ x) (Ioc a b) volume :=
          (integrableOn_Ioc_of_airyL2 (airyDeriv φ) le_rfl).mono_set hsubk
        have heval_cont : ContinuousOn (fun x ↦ 4 * B a * airyEval φ x) (Icc a b) :=
          continuousOn_const.mul ((continuousOn_airyEval φ).mono fun _ (ht : _ ∈ Icc a b) ↦
            (by positivity : (0 : ℝ) ≤ a).trans ht.1)
        obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn heval_cont
        refine (hderiv_int.norm.const_mul Mc).mono'
          (((heval_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
            ((Lp.aestronglyMeasurable (airyDeriv φ)).mono_measure
              (restrict_le_airyMeasure (hsubk.trans hsubL)))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hMc x (Ioc_subset_Icc_self hx)) (abs_nonneg _)
      have hsub_eq : -(∫ x in Ioc a b, 4 * B x * airyEval φ x * airyDeriv φ x) -
            (-2 * B a * ((airyDiscreteNode N M u (k + 1)) ^ 2 - (airyDiscreteNode N M u k) ^ 2)) =
          -(∫ x in Ioc a b, 4 * (B x - B a) * airyEval φ x * airyDeriv φ x) := by
        rw [show -2 * B a * ((airyDiscreteNode N M u (k + 1)) ^ 2 - (airyDiscreteNode N M u k) ^ 2)
              = -(2 * B a * ((airyDiscreteNode N M u (k + 1)) ^ 2 - (airyDiscreteNode N M u k) ^ 2))
            by ring, ← hconst_int, show -(∫ x in Ioc a b, 4 * B x * airyEval φ x * airyDeriv φ x) -
            -(∫ x in Ioc a b, 4 * B a * airyEval φ x * airyDeriv φ x) =
            -((∫ x in Ioc a b, 4 * B x * airyEval φ x * airyDeriv φ x) -
              ∫ x in Ioc a b, 4 * B a * airyEval φ x * airyDeriv φ x) by ring,
          ← integral_sub (hint_wien.mono_set hsubk) hint_c]
        congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
      rw [hsub_eq, abs_neg]
      refine (abs_integral_le_integral_abs).trans ?_
      rw [← integral_const_mul]
      have hint_sub : IntegrableOn (fun x ↦ 4 * (B x - B a) * airyEval φ x * airyDeriv φ x)
          (Ioc a b) volume :=
        ((hint_wien.mono_set hsubk).sub hint_c).congr_fun
          (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc
      have hint_rhs : IntegrableOn (fun x ↦ 2 * ω * ((airyDeriv φ x) ^ 2 + (airyEval φ x) ^ 2))
          (Ioc a b) volume :=
        ((hint_kin.mono_set hsubk).add (hint_eval2.mono_set hsubk)).const_mul (2 * ω)
      refine setIntegral_mono_on hint_sub.abs hint_rhs
        measurableSet_Ioc fun x hx ↦ ?_
      have hx_mem : x ∈ Icc (0 : ℝ) R := ⟨(by positivity : (0 : ℝ) ≤ a).trans hx.1.le,
        (hsubk hx).2.trans hR⟩
      have ha_mem : a ∈ Icc (0 : ℝ) R :=
        ⟨by positivity, hab.le.trans ((hsubk ⟨hab, le_rfl⟩).2.trans hR)⟩
      have hdist : |x - a| ≤ airyMesh N := by
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le), ← hdiff]; linarith only [hx.2]
      have hB_le : |B x - B a| ≤ ω := hmod x hx_mem a ha_mem hdist
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h1 : 4 * |B x - B a| * |airyEval φ x| * |airyDeriv φ x| ≤
          4 * ω * (|airyEval φ x| * |airyDeriv φ x|) := by
        have hnn : 0 ≤ |airyEval φ x| * |airyDeriv φ x| := by positivity
        nlinarith only [hB_le, hnn]
      have ham : 2 * (|airyEval φ x| * |airyDeriv φ x|) ≤
          (airyDeriv φ x) ^ 2 + (airyEval φ x) ^ 2 := by
        nlinarith only [sq_nonneg (|airyDeriv φ x| - |airyEval φ x|),
          sq_abs (airyDeriv φ x), sq_abs (airyEval φ x)]
      nlinarith only [h1, ham, hω]
    refine (Finset.sum_le_sum hseg_wien).trans ?_
    have hint_ke : IntegrableOn (fun x ↦ (airyDeriv φ x) ^ 2 + (airyEval φ x) ^ 2)
        (Ioc (0 : ℝ) L) volume := hint_kin.add hint_eval2
    rw [← Finset.mul_sum, ← integral_Ioc_mesh_split hh (M + 1) _ hint_ke,
      integral_add hint_kin hint_eval2, hkin_eq]
    have hL2_eq : ∫ x in Ioc (0 : ℝ) L, (airyEval φ x) ^ 2 = ‖airyFormInclusion φ‖ ^ 2 := by
      rw [airyL2_norm_sq_eq_integral]
      have hzero : (fun x ↦ (airyFormInclusion φ x) ^ 2) =ᵐ[volume.restrict (Ioi L)] 0 := by
        filter_upwards [ae_restrict_of_airyMeasure (Ioi_subset_Ioi hL_nn)
            (airyFormInclusion_ae_eq φ),
          ae_restrict_mem measurableSet_Ioi] with x h1 (hx : L < x)
        rw [h1, airyEval_airyDiscreteEmbed_of_ge hN1 M u hx.le, zero_pow two_ne_zero]; rfl
      rw [integral_airyMeasure_eq_Ioc_of_ae_zero hL_nn _
        (Lp.memLp (airyFormInclusion φ)).integrable_sq hzero]
      exact integral_congr_ae
        ((ae_restrict_of_airyMeasure hsubL (airyFormInclusion_ae_eq φ)).mono
          fun x hx ↦ by dsimp only; rw [hx])
    rw [hL2_eq]
    exact mul_le_mul_of_nonneg_left (add_le_add hderiv_le_E hL2_le) (by linarith only [hω])
  -- Combine the 3 differences.
  rw [hform_split, hdet_eq, hW_eq]
  set K₁ := ∫ x in Ioc (0 : ℝ) L, (airyDeriv φ x) ^ 2
  set K₂ := (airyMesh N)⁻¹ ^ 2 * ((u ⟨0, hN1⟩) ^ 2 +
    ∑ i : Fin (N - 1) with i.val < M,
      airySubdiagRatio N i *
        (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2)
  set P₁ := ∫ x in Ioc (0 : ℝ) L, x * (airyEval φ x) ^ 2
  set P₂ := ∑ i : Fin (N - 1) with i.val < M,
    ((airyMesh N)⁻¹ ^ 2 * (1 - airySubdiagRatio N i)) *
      ((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
        (u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2)
  set W₁ := -(∫ x in Ioc (0 : ℝ) L, 4 * B x * airyEval φ x * airyDeriv φ x)
  set W₂ := airyWienerForm N M B u
  have hrew : K₁ + P₁ - (∫ x in Ioc (0 : ℝ) L, 4 * B x * airyEval φ x * airyDeriv φ x) -
      (K₂ + P₂ + W₂) = (K₁ - K₂) + (P₁ - P₂) + (W₁ - W₂) := by dsimp only [W₁]; ring
  rw [hrew]
  have htri3 : |(K₁ - K₂) + (P₁ - P₂) + (W₁ - W₂)| ≤ |K₁ - K₂| + |P₁ - P₂| + |W₁ - W₂| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith only [htri3, hkin_diff, hpot_diff, hwien_diff]


end ProbabilityTheory
