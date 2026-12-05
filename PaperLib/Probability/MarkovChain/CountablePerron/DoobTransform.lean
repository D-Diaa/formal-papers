module

public import PaperLib.Probability.MarkovChain.CountablePerron.Eigenvectors

import PaperLib.Probability.MarkovChain.ExcessiveTransience
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.PMF

/-!
# Doob `h`-Transform Markov Kernel, Eigenvector Uniqueness, and Positive Recurrence

Doob `h`-transform Markov kernel `hTransformKernel F lam r`, equivalence of recurrence,
period, and mean return time with `F`, uniqueness of positive left/right `lam`-eigenvectors
(and subinvariant inequalities) up to scaling, and the `∑' i, l i * r i < ∞` characterization
of `IsPositiveRecurrentMat`.

## Main declarations

- `ProbabilityTheory.Kernel.hTransformMatrix`, `ProbabilityTheory.Kernel.hTransformKernel`,
  `ProbabilityTheory.Kernel.isMarkovKernel_hTransformKernel`,
  `ProbabilityTheory.Kernel.hTransformKernel_pow_apply_singleton`,
  `ProbabilityTheory.Kernel.isIrreducible_hTransformKernel`,
  `ProbabilityTheory.Kernel.isRecurrent_hTransformKernel`,
  `ProbabilityTheory.Kernel.period_hTransformKernel`,
  `ProbabilityTheory.Kernel.meanReturnTime_hTransformKernel`,
  `ProbabilityTheory.Kernel.isPositiveRecurrent_hTransformKernel_iff`,
  `ProbabilityTheory.Kernel.invariant_hTransform_sum`,
  `ProbabilityTheory.Kernel.eq_smul_of_right_subinvariant_of_isRecurrentMat`,
  `ProbabilityTheory.Kernel.eq_smul_of_right_eigenvector_of_isRecurrentMat`,
  `ProbabilityTheory.Kernel.eq_smul_of_left_eigenvector_of_isRecurrentMat`,
  `ProbabilityTheory.Kernel.eq_smul_of_left_subinvariant_of_isRecurrentMat`,
  `ProbabilityTheory.Kernel.isPositiveRecurrentMat_iff_summable_mul`,
  `ProbabilityTheory.Kernel.isRecurrentMat_iff_isPositiveRecurrentMat_or_isNullRecurrentMat`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators Topology

namespace ProbabilityTheory.Kernel

/-! ### 3. Doob `h`-transform Markov kernel, uniqueness, and positive-recurrence criterion -/

section MarkovBridge

variable {V : Type*}

/-- Doob `h`-transformed transition matrix `P_{ij} = F_{ij} * r_j / (lam * r_i)`. -/
noncomputable def hTransformMatrix (F : V → V → ℝ) (lam : ℝ) (r : V → ℝ) (i j : V) : ℝ :=
  F i j * r j / (lam * r i)

theorem hTransformMatrix_def (F : V → V → ℝ) (lam : ℝ) (r : V → ℝ) (i j : V) :
    hTransformMatrix F lam r i j = F i j * r j / (lam * r i) := rfl

@[simp, grind =] theorem hTransformMatrix_apply (F : V → V → ℝ) (lam : ℝ) (r : V → ℝ) (i j : V) :
    hTransformMatrix F lam r i j = F i j * r j / (lam * r i) := rfl

/-- Doob `h`-transformed Markov kernel associated to `(F, lam, r)`. -/
noncomputable def hTransformKernel [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (F : V → V → ℝ) (lam : ℝ) (r : V → ℝ) : Kernel V V :=
  Kernel.ofFunOfCountable fun i ↦ Measure.sum fun j ↦
    ENNReal.ofReal (hTransformMatrix F lam r i j) • Measure.dirac j

@[simp, grind =] theorem hTransformKernel_apply_singleton [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (F : V → V → ℝ) (lam : ℝ) (r : V → ℝ) (i j : V) :
    hTransformKernel F lam r i {j} = ENNReal.ofReal (hTransformMatrix F lam r i j) := by
  classical
  change (Measure.sum fun k ↦
    ENNReal.ofReal (hTransformMatrix F lam r i k) • Measure.dirac k) {j} = _
  rw [Measure.sum_apply _ (measurableSet_singleton j), tsum_eq_single j]
  · simp
  · intro k hkj; simp [hkj]

/-- `hTransformKernel F lam r` is a Markov kernel whenever `r > 0` is a right `lam`-eigenvector
of a nonnegative matrix `F`. -/
theorem isMarkovKernel_hTransformKernel [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {F : V → V → ℝ} {lam : ℝ} {r : V → ℝ}
    (hF : ∀ i j, 0 ≤ F i j) (hlam : 0 < lam) (hr : ∀ i, 0 < r i)
    (hr_eig : ∀ i, Summable (fun j ↦ F i j * r j) ∧ ∑' j, F i j * r j = lam * r i) :
    IsMarkovKernel (hTransformKernel F lam r) := by
  refine ⟨fun i ↦ ⟨?_⟩⟩
  change (Measure.sum fun j ↦ ENNReal.ofReal (hTransformMatrix F lam r i j) • Measure.dirac j)
    Set.univ = 1
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  have hnn : ∀ j, 0 ≤ hTransformMatrix F lam r i j := fun j ↦
    div_nonneg (mul_nonneg (hF i j) (hr j).le) (mul_pos hlam (hr i)).le
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn ((hr_eig i).1.div_const _)]
  simp_rw [hTransformMatrix_apply]
  rw [tsum_div_const, (hr_eig i).2, div_self (mul_pos hlam (hr i)).ne', ENNReal.ofReal_one]

/-- Exact `n`-step singleton transition formula for `hTransformKernel`. -/
theorem hTransformKernel_pow_apply_singleton [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {F : V → V → ℝ} {lam : ℝ} {r : V → ℝ}
    (hF : ∀ i j, 0 ≤ F i j) (hlam : 0 < lam) (hr : ∀ i, 0 < r i) (n : ℕ) (i j : V) :
    ((hTransformKernel F lam r) ^ n) i {j} =
      nonnegMatPowENNReal F n i j * (ENNReal.ofReal lam)⁻¹ ^ n * ENNReal.ofReal (r j / r i) := by
  induction n generalizing j with
  | zero =>
    by_cases hij : i = j
    · subst hij; simp [Kernel.one_def, Kernel.id_apply, div_self (hr i).ne']
    · simp [Kernel.one_def, Kernel.id_apply, hij]
  | succ n ih =>
    rw [Kernel.pow_add_apply_singleton]
    simp_rw [pow_one, ih, hTransformKernel_apply_singleton, hTransformMatrix_apply]
    have hfac (k : V) :
        (nonnegMatPowENNReal F n i k * (ENNReal.ofReal lam)⁻¹ ^ n * ENNReal.ofReal (r k / r i)) *
          ENNReal.ofReal (F k j * r j / (lam * r k)) =
        (nonnegMatPowENNReal F n i k * ENNReal.ofReal (F k j)) *
          ((ENNReal.ofReal lam)⁻¹ ^ (n + 1) * ENNReal.ofReal (r j / r i)) := by
      have heq : ENNReal.ofReal (r k / r i) * ENNReal.ofReal (F k j * r j / (lam * r k)) =
          ENNReal.ofReal (F k j) * ((ENNReal.ofReal lam)⁻¹ * ENNReal.ofReal (r j / r i)) := by
        rw [← ENNReal.ofReal_inv_of_pos hlam,
          ← ENNReal.ofReal_mul (div_nonneg (hr k).le (hr i).le),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le), ← ENNReal.ofReal_mul (hF k j)]
        congr 1; field_simp [(hr k).ne', (hr i).ne', hlam.ne']
      rw [mul_assoc (nonnegMatPowENNReal F n i k * (ENNReal.ofReal lam)⁻¹ ^ n), heq,
        _root_.pow_succ]; ring
    simp_rw [hfac, ENNReal.tsum_mul_right, nonnegMatPowENNReal_succ, mul_assoc]

theorem isIrreducible_hTransformKernel [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {F : V → V → ℝ} {lam : ℝ} {r : V → ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : 0 < lam) (hr : ∀ i, 0 < r i) :
    Kernel.IsIrreducible Measure.count (hTransformKernel F lam r) := by
  refine isIrreducible_count_iff_forall_reaches.mpr fun i j ↦ (Kernel.reaches_def i j).mpr ?_
  obtain ⟨n, _, hn⟩ := hF.exists_pos_pow i j; refine ⟨n, ?_⟩
  rw [hTransformKernel_pow_apply_singleton hF.nonneg hlam hr n i j]
  exact ENNReal.mul_pos (ENNReal.mul_pos ((nonnegMatPow_pos_iff_ennreal hfin n i j).mp hn).ne'
    (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))).ne'
    (ENNReal.ofReal_pos.mpr (div_pos (hr j) (hr i))).ne'

theorem isRecurrent_hTransformKernel [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {F : V → V → ℝ} {lam : ℝ} {r : V → ℝ}
    [IsMarkovKernel (hTransformKernel F lam r)]
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : 0 < lam) (hr : ∀ i, 0 < r i)
    (hrec : IsRecurrentMat F lam) (i : V) : (hTransformKernel F lam r).IsRecurrent i := by
  rw [Kernel.isRecurrent_iff_tsum_eq_top]
  simp_rw [hTransformKernel_pow_apply_singleton hF.nonneg hlam hr _ i i,
    div_self (hr i).ne', ENNReal.ofReal_one, mul_one]
  exact (isRecurrentMat_iff_tsum_zero_eq_top hfin hF hlam i).mp hrec

theorem period_hTransformKernel [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {F : V → V → ℝ} {lam : ℝ} {r : V → ℝ} (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F)
    (hlam : 0 < lam) (hr : ∀ i, 0 < r i) (i : V) :
    (hTransformKernel F lam r).period i = matPeriod F := by
  rw [matPeriod_eq_matStatePeriod hfin hF i, Kernel.period_def, matStatePeriod_def]
  congr 1; ext n
  rw [Kernel.mem_returnLengths, mem_matReturnLengths,
    hTransformKernel_pow_apply_singleton hF.nonneg hlam hr n i i, div_self (hr i).ne',
    ENNReal.ofReal_one, mul_one, nonnegMatPow_pos_iff_ennreal hfin]
  have hpow : 0 < (ENNReal.ofReal lam)⁻¹ ^ n :=
    ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top) _
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ lt_of_not_ge fun h0 ↦ by simp [nonpos_iff_eq_zero.mp h0] at h,
      fun h ↦ ENNReal.mul_pos h.ne' hpow.ne'⟩

private def avoidReturnSet (i j : V) (n : ℕ) : Set (ℕ → V) :=
  {ω | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {i} 1 ω ∧ ω (n + 1) = j}

private lemma markovChainLaw_hTransformKernel_avoidReturnSet_eq [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {F : V → V → ℝ} {lam : ℝ} {r : V → ℝ}
    [IsMarkovKernel (hTransformKernel F lam r)]
    (hF : ∀ a b, 0 ≤ F a b) (hlam : 0 < lam) (hr : ∀ a, 0 < r a) (i j : V) (n : ℕ) :
    markovChainLaw (Measure.dirac i) (hTransformKernel F lam r) (avoidReturnSet i j n) =
      firstReturnWeightENNReal F i j (n + 1) * (ENNReal.ofReal lam)⁻¹ ^ (n + 1) *
        ENNReal.ofReal (r j / r i) := by
  set P := hTransformKernel F lam r
  induction n generalizing j with
  | zero =>
    have heq : avoidReturnSet i j 0 = (fun ω : ℕ → V ↦ ω 1) ⁻¹' {j} := by
      ext ω; simp only [avoidReturnSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        Nat.cast_zero, and_iff_right_iff_imp]
      intro _; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr Nat.zero_lt_one)
        (le_hittingAfter (u := fun k ω ↦ ω k) (s := {i}) (n := 1) ω)
    rw [heq]
    change markovChainLaw (Measure.dirac i) P ((fun ω : ℕ → V ↦ ω 1) ⁻¹' {j}) = _
    rw [← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton j),
      Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _), pow_one,
      hTransformKernel_apply_singleton, hTransformMatrix_apply, firstReturnWeightENNReal_one,
      pow_one, ← ENNReal.ofReal_inv_of_pos hlam, ← ENNReal.ofReal_mul (hF i j),
      ← ENNReal.ofReal_mul (mul_nonneg (hF i j) (inv_nonneg.mpr hlam.le))]
    congr 1; field_simp [(hr i).ne', hlam.ne']
  | succ n ih =>
    classical
    let B : Set (ℕ → V) :=
      {ω | ((n + 1 : ℕ) : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {i} 1 ω}
    have hB_pi : MeasurableSet[Filtration.piLE (n + 1)] B :=
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter
        (measurableSet_singleton i)).measurableSet_gt (n + 1)
    rw [show avoidReturnSet i j (n + 1) = B ∩ (fun ω : ℕ → V ↦ ω (n + 2)) ⁻¹' {j} from rfl,
      Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac i) P (n + 1)
        hB_pi (measurableSet_singleton j)]
    have hpart : B = ⋃ k : V, B ∩ (fun ω : ℕ → V ↦ ω (n + 1)) ⁻¹' {k} := by ext ω; simp [B]
    have hdisj : Pairwise (Disjoint on fun k : V ↦
        B ∩ (fun ω : ℕ → V ↦ ω (n + 1)) ⁻¹' {k}) := fun a b hab ↦
      Set.disjoint_left.mpr fun ω ⟨_, ha⟩ ⟨_, hb⟩ ↦ hab (ha.symm.trans hb)
    have hm_part (k : V) : MeasurableSet (B ∩ (fun ω : ℕ → V ↦ ω (n + 1)) ⁻¹' {k}) :=
      (Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ V)) (n + 1) _ hB_pi).inter
        ((measurableSet_singleton k).preimage (measurable_pi_apply (n + 1)))
    have hlint : ∫⁻ ω in B, P (ω (n + 1)) {j} ∂markovChainLaw (Measure.dirac i) P =
        ∑' k : V, P k {j} * markovChainLaw (Measure.dirac i) P
          (B ∩ (fun ω : ℕ → V ↦ ω (n + 1)) ⁻¹' {k}) := by
      conv_lhs => rw [hpart]
      rw [lintegral_iUnion hm_part hdisj]
      refine tsum_congr fun k ↦ ?_
      rw [setLIntegral_congr_fun (hm_part k) (f := fun ω ↦ P (ω (n + 1)) {j})
        (g := fun _ ↦ P k {j}) (fun ω hω ↦ by
          have hωk : ω (n + 1) = k := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hω.2)
          exact congrArg (fun x ↦ P x {j}) hωk)]
      rw [MeasureTheory.setLIntegral_const, mul_comm]
    rw [hlint]
    have hstep (k : V) :
        P k {j} * markovChainLaw (Measure.dirac i) P
            (B ∩ (fun ω : ℕ → V ↦ ω (n + 1)) ⁻¹' {k}) =
          (if k = i then 0 else firstReturnWeightENNReal F i k (n + 1) * ENNReal.ofReal (F k j)) *
            ((ENNReal.ofReal lam)⁻¹ ^ (n + 2) * ENNReal.ofReal (r j / r i)) := by
      by_cases hki : k = i
      · subst hki
        have hemp : B ∩ (fun ω : ℕ → V ↦ ω (n + 1)) ⁻¹' {k} = ∅ := by
          ext ω; simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
            Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hlt hω
          exact notMem_of_lt_hittingAfter hlt (by omega : 1 ≤ n + 1) (by simpa using hω)
        simp [hemp]
      · have hev : B ∩ (fun ω : ℕ → V ↦ ω (n + 1)) ⁻¹' {k} = avoidReturnSet i k n := by
          ext ω
          simp only [B, avoidReturnSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
            Set.mem_singleton_iff, and_congr_left_iff]
          intro hω
          refine ⟨fun h ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.le_succ n)) h, fun h ↦ ?_⟩
          cases hT : hittingAfter (fun m ω ↦ ω m) {i} 1 ω with
          | top => exact WithTop.coe_lt_top _
          | coe m =>
            rw [hT] at h
            have hnm : n < m := WithTop.coe_lt_coe.mp h
            have hm_ge : ((n + 1 : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ) :=
              WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt hnm)
            refine lt_of_le_of_ne hm_ge fun hmn ↦ hki ?_
            have hmem : ω (hittingAfter (fun m ω ↦ ω m) {i} 1 ω).untopA ∈ ({i} : Set V) :=
              hittingAfter_mem_set_of_ne_top (by rw [hT]; exact WithTop.coe_ne_top)
            have hm_eq : m = n + 1 := WithTop.coe_eq_coe.mp hmn.symm
            have huntop : (hittingAfter (fun m ω ↦ ω m) {i} 1 ω).untopA = n + 1 := by
              rw [hT, hm_eq]; rfl
            rw [huntop, hω, Set.mem_singleton_iff] at hmem; exact hmem
        simp only [hki, ↓reduceIte]
        rw [hev, ih k, hTransformKernel_apply_singleton, hTransformMatrix_apply]
        have hmul : ENNReal.ofReal (F k j * r j / (lam * r k)) * ENNReal.ofReal (r k / r i) =
            ENNReal.ofReal (F k j) * (ENNReal.ofReal lam)⁻¹ * ENNReal.ofReal (r j / r i) := by
          rw [← ENNReal.ofReal_inv_of_pos hlam,
            ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (hF k j) (hr j).le)
              (mul_pos hlam (hr k)).le),
            ← ENNReal.ofReal_mul (hF k j),
            ← ENNReal.ofReal_mul (mul_nonneg (hF k j) (inv_nonneg.mpr hlam.le))]
          congr 1; field_simp [(hr k).ne', (hr i).ne', hlam.ne']
        calc ENNReal.ofReal (F k j * r j / (lam * r k)) *
              (firstReturnWeightENNReal F i k (n + 1) * (ENNReal.ofReal lam)⁻¹ ^ (n + 1) *
                ENNReal.ofReal (r k / r i))
            = firstReturnWeightENNReal F i k (n + 1) * (ENNReal.ofReal lam)⁻¹ ^ (n + 1) *
                (ENNReal.ofReal (F k j * r j / (lam * r k)) * ENNReal.ofReal (r k / r i)) := by
              ring
          _ = firstReturnWeightENNReal F i k (n + 1) * (ENNReal.ofReal lam)⁻¹ ^ (n + 1) *
                (ENNReal.ofReal (F k j) * (ENNReal.ofReal lam)⁻¹ * ENNReal.ofReal (r j / r i)) := by
              rw [hmul]
          _ = firstReturnWeightENNReal F i k (n + 1) * ENNReal.ofReal (F k j) *
                ((ENNReal.ofReal lam)⁻¹ ^ (n + 2) * ENNReal.ofReal (r j / r i)) := by
              rw [_root_.pow_succ (ENNReal.ofReal lam)⁻¹ (n + 1)]; ring
    simp_rw [hstep, ENNReal.tsum_mul_right]
    classical rw [← firstReturnWeightENNReal_succ_succ, mul_assoc]

/-- Exact mean return time identity for `hTransformKernel`: `P.meanReturnTime i` equals
`∑' n, (n + 1) * t_{ii}(n + 1) * lam^{-(n + 1)}`. -/
theorem meanReturnTime_hTransformKernel [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {F : V → V → ℝ} {lam : ℝ} {r : V → ℝ}
    [IsMarkovKernel (hTransformKernel F lam r)]
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : 0 < lam) (hr : ∀ i, 0 < r i)
    (hrec : IsRecurrentMat F lam) (i : V) :
    (hTransformKernel F lam r).meanReturnTime i =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * firstReturnWeightENNReal F i i (n + 1) *
        (ENNReal.ofReal lam)⁻¹ ^ (n + 1) := by
  set P := hTransformKernel F lam r
  have hrecP : P.IsRecurrent i := isRecurrent_hTransformKernel hfin hF hlam hr hrec i
  have hae_set : ∀ᵐ ω ∂markovChainLaw (Measure.dirac i) P,
      hittingAfter (fun k ω ↦ ω k) {i} 1 ω ≠ ⊤ :=
    ae_iff.mpr ((prob_compl_eq_zero_iff (TauCeti.Probability.measurableSet_hittingAfter_coord_ne_top
      (measurableSet_singleton i) 1)).mpr (Kernel.isRecurrent_iff.mp hrecP))
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac i) P,
      ENat.toENNReal (hittingAfter (fun k ω ↦ ω k) {i} 1 ω) =
        ∑' n : ℕ, (avoidReturnSet i i n).indicator (fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)) ω := by
    filter_upwards [hae_set] with ω hω
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
    have hm1 : 1 ≤ m := WithTop.coe_le_coe.mp (hm ▸ le_hittingAfter ω)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    have hmem : ∀ k : ℕ, ω ∈ avoidReturnSet i i k ↔ k = n := fun k ↦ by
      simp only [avoidReturnSet, Set.mem_ofPred_eq, ← hm]
      refine ⟨fun ⟨hlt, hωk⟩ ↦ ?_, fun hk ↦ ?_⟩
      · have hkn : k < n + 1 := WithTop.coe_lt_coe.mp hlt
        refine le_antisymm (Nat.le_of_lt_succ hkn) (Nat.not_lt.mp fun hlt2 ↦ ?_)
        exact notMem_of_lt_hittingAfter
          (by rw [← hm]; exact WithTop.coe_lt_coe.mpr (Nat.succ_lt_succ hlt2))
          (by omega : 1 ≤ k + 1) (by simpa using hωk)
      · rw [hk]; refine ⟨WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n), ?_⟩
        have hhit : ω (hittingAfter (fun k ω ↦ ω k) {i} 1 ω).untopA ∈ ({i} : Set V) :=
          hittingAfter_mem_set_of_ne_top hω
        have huntop : (hittingAfter (fun k ω ↦ ω k) {i} 1 ω).untopA = n + 1 := by
          rw [← hm]; rfl
        rw [huntop, Set.mem_singleton_iff] at hhit; exact hhit
    rw [← hm]
    change ENat.toENNReal ((n + 1 : ℕ) : ℕ∞) = _
    rw [ENat.toENNReal_coe, tsum_eq_single n]
    · simp [(hmem n).mpr rfl]
    · intro k hk; simp [(hmem k).not.mpr hk]
  have hm_avoid (n : ℕ) : MeasurableSet (avoidReturnSet i i n) :=
    ((Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ V)) n _
      ((Filtration.adapted_piLE.isStoppingTime_hittingAfter
        (measurableSet_singleton i)).measurableSet_gt n)).inter
      ((measurableSet_singleton i).preimage (measurable_pi_apply (n + 1))))
  rw [Kernel.meanReturnTime_def, lintegral_congr_ae hae,
    lintegral_tsum fun n ↦ (measurable_const.indicator (hm_avoid n)).aemeasurable]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_indicator_const (hm_avoid n),
    markovChainLaw_hTransformKernel_avoidReturnSet_eq hF.nonneg hlam hr i i n,
    div_self (hr i).ne', ENNReal.ofReal_one, mul_one, mul_assoc]

theorem isPositiveRecurrent_hTransformKernel_iff [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {F : V → V → ℝ} {lam : ℝ} {r : V → ℝ}
    [IsMarkovKernel (hTransformKernel F lam r)]
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : 0 < lam) (hr : ∀ i, 0 < r i)
    (hrec : IsRecurrentMat F lam) :
    IsPositiveRecurrentMat F lam ↔ ∀ i : V, (hTransformKernel F lam r).IsPositiveRecurrent i := by
  simp only [isPositiveRecurrentMat_iff, hrec, true_and, Kernel.isPositiveRecurrent_iff,
    meanReturnTime_hTransformKernel hfin hF hlam hr hrec]

/-- A strictly positive left `lam`-eigenvector of `F` yields an invariant measure
`∑ k, ofReal (l k * r k) • dirac k` for `hTransformKernel F lam r`. -/
theorem invariant_hTransform_sum [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {F : V → V → ℝ} {lam : ℝ} {r w : V → ℝ}
    (hF : ∀ i j, 0 ≤ F i j) (hlam : 0 < lam) (hr : ∀ i, 0 < r i) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_eig : ∀ j, Summable (fun i ↦ w i * F i j) ∧ ∑' i, w i * F i j = lam * w j) :
    (hTransformKernel F lam r).Invariant
      (Measure.sum fun i ↦ ENNReal.ofReal (w i * r i) • Measure.dirac i) := by
  rw [Kernel.invariant_iff_singleton]; intro j
  have hsing : ∀ x : V, (Measure.sum fun i ↦ ENNReal.ofReal (w i * r i) • Measure.dirac i) {x} =
      ENNReal.ofReal (w x * r x) := fun x ↦ by
    classical rw [Measure.sum_apply _ (measurableSet_singleton x), tsum_eq_single x]
    · simp
    · intro y hy; simp [hy]
  simp_rw [hsing, hTransformKernel_apply_singleton, hTransformMatrix_apply]
  have hterm : (fun i : V ↦ ENNReal.ofReal (w i * r i) *
        ENNReal.ofReal (F i j * r j / (lam * r i))) =
      fun i ↦ ENNReal.ofReal ((w i * F i j) * (r j / lam)) := funext fun i ↦ by
    rw [← ENNReal.ofReal_mul (mul_nonneg (hw_nn i) (hr i).le)]
    congr 1; field_simp [(hr i).ne', hlam.ne']
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
    (fun i ↦ mul_nonneg (mul_nonneg (hw_nn i) (hF i j)) (div_nonneg (hr j).le hlam.le))
    ((hw_eig j).1.mul_right _), tsum_mul_right, (hw_eig j).2]
  congr 1; field_simp [hlam.ne']

/-- Uniqueness up to positive scaling for right subinvariant vectors via
`IsSuperharmonic.eq_const_of_isRecurrent`. -/
theorem eq_smul_of_right_subinvariant_of_isRecurrentMat [Countable V] [Nonempty V]
    {F : V → V → ℝ} {lam : ℝ} (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F)
    (hlam : 0 < lam) (hrec : IsRecurrentMat F lam) {r r' : V → ℝ} (hr : ∀ i, 0 < r i)
    (hr_eig : ∀ i, Summable (fun j ↦ F i j * r j) ∧ ∑' j, F i j * r j = lam * r i)
    (hr'_nn : ∀ i, 0 ≤ r' i)
    (hr'_sub : ∀ i, Summable (fun j ↦ F i j * r' j) ∧ ∑' j, F i j * r' j ≤ lam * r' i) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, r' i = c * r i := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let _ := isMarkovKernel_hTransformKernel hF.nonneg hlam hr hr_eig
  let _ := isIrreducible_hTransformKernel hfin hF hlam hr
  set P := hTransformKernel F lam r
  have hrecP : P.IsRecurrent i₀ := isRecurrent_hTransformKernel hfin hF hlam hr hrec i₀
  let u : V → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (r' i / r i)
  have hu_sup : P.IsSuperharmonic u := by
    refine ⟨Measurable.of_discrete, fun i ↦ ?_⟩
    rw [transitionOp_apply, lintegral_countable']
    have hterm : (fun j : V ↦ u j * P i {j}) =
        fun j ↦ ENNReal.ofReal (F i j * r' j / (lam * r i)) := funext fun j ↦ by
      dsimp only [u, P]
      rw [hTransformKernel_apply_singleton, hTransformMatrix_apply,
        ← ENNReal.ofReal_mul (div_nonneg (hr'_nn j) (hr j).le)]
      congr 1; field_simp [(hr j).ne', (hr i).ne', hlam.ne']
    rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ div_nonneg (mul_nonneg (hF.nonneg i j) (hr'_nn j)) (mul_pos hlam (hr i)).le)
      ((hr'_sub i).1.div_const _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [tsum_div_const]
    calc (∑' j : V, F i j * r' j) / (lam * r i) ≤ (lam * r' i) / (lam * r i) :=
          div_le_div_of_nonneg_right (hr'_sub i).2 (mul_pos hlam (hr i)).le
      _ = r' i / r i := by field_simp [hlam.ne', (hr i).ne']
  refine ⟨r' i₀ / r i₀, div_nonneg (hr'_nn i₀) (hr i₀).le, fun i ↦ ?_⟩
  have heq := (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (hr'_nn i) (hr i).le)
    (div_nonneg (hr'_nn i₀) (hr i₀).le)).mp (hu_sup.eq_const_of_isRecurrent hrecP i i₀)
  exact ((div_eq_iff (hr i).ne').mp heq).trans (by ring)

theorem eq_smul_of_right_eigenvector_of_isRecurrentMat [Countable V] [Nonempty V]
    {F : V → V → ℝ} {lam : ℝ} (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F)
    (hlam : 0 < lam) (hrec : IsRecurrentMat F lam) {r r' : V → ℝ} (hr : ∀ i, 0 < r i)
    (hr_eig : ∀ i, Summable (fun j ↦ F i j * r j) ∧ ∑' j, F i j * r j = lam * r i)
    (hr'_nn : ∀ i, 0 ≤ r' i) (hr'_ne : r' ≠ 0)
    (hr'_eig : ∀ i, Summable (fun j ↦ F i j * r' j) ∧ ∑' j, F i j * r' j = lam * r' i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, r' i = c * r i := by
  obtain ⟨c, hc0, hc⟩ := eq_smul_of_right_subinvariant_of_isRecurrentMat hfin hF hlam hrec hr hr_eig
    hr'_nn (fun i ↦ ⟨(hr'_eig i).1, (hr'_eig i).2.le⟩)
  refine ⟨c, hc0.lt_of_ne ?_, hc⟩; rintro rfl; apply hr'_ne; ext i; simp [hc i]

private lemma hTransform_sum_eq_smul_excursion [Countable V] {F : V → V → ℝ} {lam : ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : 0 < lam)
    (hrec : IsRecurrentMat F lam) {r w : V → ℝ} (hr : ∀ i, 0 < r i)
    (hr_eig : ∀ i, Summable (fun j ↦ F i j * r j) ∧ ∑' j, F i j * r j = lam * r i)
    (hw_nn : ∀ i, 0 ≤ w i)
    (hw_eig : ∀ j, Summable (fun i ↦ w i * F i j) ∧ ∑' i, w i * F i j = lam * w j) (i₀ : V) :
    let _ : MeasurableSpace V := ⊤
    let _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
    let _ := isMarkovKernel_hTransformKernel hF.nonneg hlam hr hr_eig
    (Measure.sum fun i ↦ ENNReal.ofReal (w i * r i) • Measure.dirac i) =
      ENNReal.ofReal (w i₀ * r i₀) • (hTransformKernel F lam r).excursionMeasure i₀ := by
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let _ := isMarkovKernel_hTransformKernel hF.nonneg hlam hr hr_eig
  let _ := isIrreducible_hTransformKernel hfin hF hlam hr
  have hrecP := isRecurrent_hTransformKernel hfin hF hlam hr hrec i₀
  have hsing : (Measure.sum fun i ↦ ENNReal.ofReal (w i * r i) • Measure.dirac i) {i₀} =
      ENNReal.ofReal (w i₀ * r i₀) := by
    classical rw [Measure.sum_apply _ (measurableSet_singleton i₀), tsum_eq_single i₀]
    · simp
    · intro k hk; simp [hk]
  simpa only [hsing] using (invariant_hTransform_sum hF.nonneg hlam hr hw_nn
    hw_eig).eq_smul_excursionMeasure_of_isRecurrent hrecP
    (by rw [hsing]; exact ENNReal.ofReal_ne_top)

/-- Uniqueness up to positive scaling for left `lam`-eigenvectors via
`Invariant.eq_smul_excursionMeasure_of_isRecurrent`. -/
theorem eq_smul_of_left_eigenvector_of_isRecurrentMat [Countable V] [Nonempty V]
    {F : V → V → ℝ} {lam : ℝ} (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F)
    (hlam : 0 < lam) (hrec : IsRecurrentMat F lam) {l l' r : V → ℝ}
    (hl : ∀ i, 0 < l i) (hr : ∀ i, 0 < r i)
    (hl_eig : ∀ j, Summable (fun i ↦ l i * F i j) ∧ ∑' i, l i * F i j = lam * l j)
    (hr_eig : ∀ i, Summable (fun j ↦ F i j * r j) ∧ ∑' j, F i j * r j = lam * r i)
    (hl'_nn : ∀ i, 0 ≤ l' i) (hl'_ne : l' ≠ 0)
    (hl'_eig : ∀ j, Summable (fun i ↦ l' i * F i j) ∧ ∑' i, l' i * F i j = lam * l' j) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, l' i = c * l i := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let _ := isMarkovKernel_hTransformKernel hF.nonneg hlam hr hr_eig
  have hμ_ex := hTransform_sum_eq_smul_excursion hfin hF hlam hrec hr hr_eig
    (fun i ↦ (hl i).le) hl_eig i₀
  have hμ'_ex := hTransform_sum_eq_smul_excursion hfin hF hlam hrec hr hr_eig hl'_nn hl'_eig i₀
  have hsing : ∀ (w : V → ℝ) (i : V),
      (Measure.sum fun x ↦ ENNReal.ofReal (w x * r x) • Measure.dirac x) {i} =
        ENNReal.ofReal (w i * r i) := fun w i ↦ by
    classical rw [Measure.sum_apply _ (measurableSet_singleton i), tsum_eq_single i]
    · simp
    · intro k hk; simp [hk]
  have hratio : ∀ i, l' i = (l' i₀ / l i₀) * l i := fun i ↦ by
    have heq : ENNReal.ofReal (l' i * r i) * ENNReal.ofReal (l i₀ * r i₀) =
        ENNReal.ofReal (l i * r i) * ENNReal.ofReal (l' i₀ * r i₀) := by
      have h1 := congrArg (fun m : Measure V ↦ m {i}) hμ_ex
      have h2 := congrArg (fun m : Measure V ↦ m {i}) hμ'_ex
      simp only [smul_apply, smul_eq_mul, hsing] at h1 h2
      rw [h2, h1]; ring
    rw [← ENNReal.ofReal_mul (mul_nonneg (hl'_nn i) (hr i).le),
      ← ENNReal.ofReal_mul (mul_nonneg (hl i).le (hr i).le)] at heq
    have hreal := (ENNReal.ofReal_eq_ofReal_iff
      (mul_nonneg (mul_nonneg (hl'_nn i) (hr i).le) (mul_nonneg (hl i₀).le (hr i₀).le))
      (mul_nonneg (mul_nonneg (hl i).le (hr i).le) (mul_nonneg (hl'_nn i₀) (hr i₀).le))).mp heq
    have hdiv : l' i * l i₀ = l i * l' i₀ :=
      mul_right_cancel₀ (mul_ne_zero (hr i).ne' (hr i₀).ne') (by linarith)
    field_simp [(hl i₀).ne']; linarith
  refine ⟨l' i₀ / l i₀, (div_nonneg (hl'_nn i₀) (hl i₀).le).lt_of_ne ?_, hratio⟩
  intro h0; apply hl'_ne; ext i; rw [hratio i, ← h0, zero_mul, Pi.zero_apply]

/-- Dual uniqueness up to scaling for left subinvariant vectors via `Fᵀ` and
`IsSuperharmonic.eq_const_of_isRecurrent`. -/
theorem eq_smul_of_left_subinvariant_of_isRecurrentMat [Countable V] [Nonempty V]
    {F : V → V → ℝ} {lam : ℝ} (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F)
    (hlam : 0 < lam) (hrec : IsRecurrentMat F lam) {l l' : V → ℝ} (hl : ∀ i, 0 < l i)
    (hl_eig : ∀ j, Summable (fun i ↦ l i * F i j) ∧ ∑' i, l i * F i j = lam * l j)
    (hl'_nn : ∀ i, 0 ≤ l' i)
    (hl'_sub : ∀ j, Summable (fun i ↦ l' i * F i j) ∧ ∑' i, l' i * F i j ≤ lam * l' j) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, l' i = c * l i :=
  eq_smul_of_right_subinvariant_of_isRecurrentMat
    (hasFiniteMatPowers_transpose_iff.mpr hfin) (isIrreducibleMat_transpose_iff.mpr hF) hlam
    (isRecurrentMat_transpose_iff.mpr hrec) hl
    (fun j ↦ by simpa only [mul_comm _ (F _ j)] using hl_eig j)
    hl'_nn (fun j ↦ by simpa only [mul_comm _ (F _ j)] using hl'_sub j)

/-- **Positive recurrence criterion**: for a recurrent irreducible countable matrix `F`,
`IsPositiveRecurrentMat F lam ↔ Summable (fun i ↦ l i * r i)`. -/
theorem isPositiveRecurrentMat_iff_summable_mul [Countable V] {F : V → V → ℝ} {lam : ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : 0 < lam)
    (hrec : IsRecurrentMat F lam) {l r : V → ℝ} (hl : ∀ i, 0 < l i) (hr : ∀ i, 0 < r i)
    (hl_eig : ∀ j, Summable (fun i ↦ l i * F i j) ∧ ∑' i, l i * F i j = lam * l j)
    (hr_eig : ∀ i, Summable (fun j ↦ F i j * r j) ∧ ∑' j, F i j * r j = lam * r i) :
    IsPositiveRecurrentMat F lam ↔ Summable (fun i : V ↦ l i * r i) := by
  by_cases hne : Nonempty V
  · obtain ⟨i₀⟩ := hne
    let _ : MeasurableSpace V := ⊤
    have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
    let _ := isMarkovKernel_hTransformKernel hF.nonneg hlam hr hr_eig
    set P := hTransformKernel F lam r
    set μ : Measure V := Measure.sum fun i ↦ ENNReal.ofReal (l i * r i) • Measure.dirac i
    have hμ_ex := hTransform_sum_eq_smul_excursion hfin hF hlam hrec hr hr_eig
      (fun i ↦ (hl i).le) hl_eig i₀
    have hμ_univ : μ Set.univ = ENNReal.ofReal (l i₀ * r i₀) * P.meanReturnTime i₀ := by
      have h1 := congrArg (fun m : Measure V ↦ m Set.univ) hμ_ex
      simpa only [smul_apply, smul_eq_mul, excursionMeasure_univ] using h1
    have hsum_eq : μ Set.univ = ∑' i : V, ENNReal.ofReal (l i * r i) := by
      rw [Measure.sum_apply _ MeasurableSet.univ]; simp [smul_eq_mul]
    rw [isPositiveRecurrent_hTransformKernel_iff hfin hF hlam hr hrec]
    constructor
    · intro hpos
      have hm_lt : P.meanReturnTime i₀ < ⊤ := (hpos i₀).meanReturnTime_lt_top
      have hfin_enn : ∑' i : V, ENNReal.ofReal (l i * r i) ≠ ⊤ := by
        rw [← hsum_eq, hμ_univ]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm_lt.ne
      simpa [ENNReal.toReal_ofReal (mul_pos (hl _) (hr _)).le] using
        ENNReal.summable_toReal hfin_enn
    · intro hs i
      have hfin_enn : ∑' k : V, ENNReal.ofReal (l k * r k) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (mul_pos (hl k) (hr k)).le) hs]
        exact ENNReal.ofReal_lt_top
      have hm_lt : P.meanReturnTime i₀ < ⊤ := by
        rw [← hsum_eq, hμ_univ] at hfin_enn
        exact lt_top_iff_ne_top.mpr fun htop ↦ hfin_enn.ne
          (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos (hl i₀) (hr i₀))).ne'])
      exact (isIrreducible_count_iff_forall_communicates.mp
        (isIrreducible_hTransformKernel hfin hF hlam hr) i i₀).isPositiveRecurrent_iff.mpr
        ((P.isPositiveRecurrent_iff i₀).mpr hm_lt)
  · rw [not_nonempty_iff] at hne
    simp [isPositiveRecurrentMat_iff, isRecurrentMat_iff, hlam, summable_empty]

theorem isPositiveRecurrentMat_iff_at [Countable V] {F : V → V → ℝ} {lam : ℝ}
    (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F) (hlam : HasPerronValue F lam)
    (hrec : IsRecurrentMat F lam) (i₀ : V) :
    IsPositiveRecurrentMat F lam ↔
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) *
        firstReturnWeightENNReal F i₀ i₀ (n + 1) * (ENNReal.ofReal lam)⁻¹ ^ (n + 1)) < ⊤ := by
  have _ : Nonempty V := ⟨i₀⟩
  obtain ⟨_, r, _, hr, _, hr_eig⟩ :=
    exists_left_right_perron_eigenvectors_of_isRecurrentMat hfin hF hlam hrec
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let _ := isMarkovKernel_hTransformKernel hF.nonneg hlam.pos hr hr_eig
  let _ := isIrreducible_hTransformKernel hfin hF hlam.pos hr
  rw [isPositiveRecurrent_hTransformKernel_iff hfin hF hlam.pos hr hrec]
  refine ⟨fun h ↦ ?_, fun hi₀ i ↦ ?_⟩
  · simpa only [Kernel.isPositiveRecurrent_iff,
      meanReturnTime_hTransformKernel hfin hF hlam.pos hr hrec i₀] using h i₀
  · rw [← meanReturnTime_hTransformKernel hfin hF hlam.pos hr hrec i₀,
      ← Kernel.isPositiveRecurrent_iff] at hi₀
    exact (isIrreducible_count_iff_forall_communicates.mp ‹_› i i₀).isPositiveRecurrent_iff.mpr hi₀

theorem isPositiveRecurrentMat_iff_not_isNullRecurrentMat [Countable V] [Nonempty V]
    {F : V → V → ℝ} {lam : ℝ} (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F)
    (hlam : HasPerronValue F lam) (hrec : IsRecurrentMat F lam) :
    IsPositiveRecurrentMat F lam ↔ ¬ IsNullRecurrentMat F lam := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  refine ⟨fun h ↦ h.not_isNullRecurrentMat, fun hnot ↦ ?_⟩
  rw [isPositiveRecurrentMat_iff_at hfin hF hlam hrec i₀, lt_top_iff_ne_top]
  intro htop; apply hnot; refine ⟨hrec, fun i ↦ ?_⟩
  by_contra hlt
  have hpos := (isPositiveRecurrentMat_iff_at hfin hF hlam hrec i).mpr (lt_top_iff_ne_top.mpr hlt)
  exact ((isPositiveRecurrentMat_iff_at hfin hF hlam hrec i₀).mp hpos).ne htop

theorem isRecurrentMat_iff_isPositiveRecurrentMat_or_isNullRecurrentMat [Countable V]
    {F : V → V → ℝ} {lam : ℝ} (hfin : HasFiniteMatPowers F) (hF : IsIrreducibleMat F)
    (hlam : HasPerronValue F lam) :
    IsRecurrentMat F lam ↔ IsPositiveRecurrentMat F lam ∨ IsNullRecurrentMat F lam := by
  refine ⟨fun hrec ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  by_cases hne : Nonempty V
  · by_cases hnull : IsNullRecurrentMat F lam
    · exact Or.inr hnull
    · exact Or.inl ((isPositiveRecurrentMat_iff_not_isNullRecurrentMat hfin hF hlam hrec).mpr hnull)
  · rw [not_nonempty_iff] at hne; exact Or.inl ⟨hrec, fun i ↦ isEmptyElim i⟩

end MarkovBridge

end ProbabilityTheory.Kernel
