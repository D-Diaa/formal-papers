module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannDissipLimit
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannVelocityLimit

/-!
# Renormalized Boltzmann Weak Limits and Exhausting Spacetime Boxes

Supports the DiPerna–Lions (1989) characteristic subsolution theorem (`BoltzmannSubsol`) by
defining the exhausting sequence of finite-measure spacetime boxes `subsolBox d m`, establishing
diagonal Dunford–Pettis weak $L^1$ extraction on monotone box exhaustions, proving the exact
distributional transport identity with initial trace at $t = 0$ for the logarithmically
renormalized damped approximation $\Gamma_\delta(f_n) = \delta^{-1}\log(1 + \delta f_n)$, and
recording local box integrability of the unregularized loss frequency and uniform `lintegral`
dissipation bounds.

## Main declarations

- `MeasureTheory.subsolBox`, `MeasureTheory.subsolBox_def`, `MeasureTheory.mem_subsolBox_iff`,
  `MeasureTheory.subsolBox_measurableSet`, `MeasureTheory.subsolBox_mono`,
  `MeasureTheory.subsolBox_measure_lt_top`, `MeasureTheory.iUnion_subsolBox_eq`: exhausting
  finite-measure spacetime boxes $(0, m + 1] \times \overline{B}(0, m + 1) \times
  \overline{B}(0, m + 1)$ and their measure-theoretic properties.
- `MeasureTheory.locallyIntegrableOn_Ici_univ_of_subsolBox`,
  `MeasureTheory.ae_Ioi_univ_of_subsolBox`: lifting box integrability and a.e. properties to
  $[0, \infty) \times \mathbb{R}^{2d}$ and $(0, \infty) \times \mathbb{R}^{2d}$.
- `MeasureTheory.unifEquiIntegrable_of_tendsto_L1`,
  `MeasureTheory.exists_subseq_tendstoWeakL1_boxes`: equi-integrability from strong $L^1$
  convergence and diagonal Dunford–Pettis weak $L^1$ extraction on monotone finite-measure sets.
- `MeasureTheory.abs_boltzmannGamma_sub_le`, `MeasureTheory.integral_sub_dipernaLionsCutoff_le`:
  $1$-Lipschitz bound for $\Gamma_\delta$ and uniform $L^1$ cutoff approximation under mass and
  $L \log L$ bounds.
- `MeasureTheory.dampedApprox_gamma_dist_eq`: exact distributional transport identity with initial
  trace at $t = 0$ for $\Gamma_\delta(f_n)$.
- `MeasureTheory.weakBoltzmannLimit_integrableOn_lossFreq_subsolBox`: integrability of the
  unregularized loss frequency `boltzmannLossFreq B W.fSt` on every `subsolBox d m`.
- `MeasureTheory.dampedEntropyDissipationIntegrand_nonneg_of_nonneg`,
  `MeasureTheory.lintegral_dampedDissip_le`: pointwise nonnegativity and uniform `lintegral` bound
  for the damped entropy dissipation integrand.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace MeasureTheory

/-! ### Section 1: Exhausting Spacetime Boxes, Equi-Integrability, and Elementary Bounds -/

section SubsolWeakHelpers

/-- Exhausting sequence of finite-measure spacetime boxes
$(0, m+1] \times (\overline{B}(0, m+1) \times \overline{B}(0, m+1))$. -/
noncomputable def subsolBox (d m : ℕ) :
    Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
  Set.Ioc (0 : ℝ) ((m : ℝ) + 1) ×ˢ
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1))

/-- Definitional unfolding of the exhausting spacetime box `subsolBox d m`. -/
lemma subsolBox_def (d m : ℕ) :
    subsolBox d m = Set.Ioc (0 : ℝ) ((m : ℝ) + 1) ×ˢ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1)) :=
  rfl

/-- Membership characterization for the exhausting spacetime box `subsolBox d m`. -/
@[simp]
lemma mem_subsolBox_iff {d m : ℕ}
    {q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    q ∈ subsolBox d m ↔
      (0 < q.1 ∧ q.1 ≤ (m : ℝ) + 1) ∧ ‖q.2.1‖ ≤ (m : ℝ) + 1 ∧ ‖q.2.2‖ ≤ (m : ℝ) + 1 := by
  simp only [subsolBox_def, Set.mem_prod, Set.mem_Ioc, Metric.mem_closedBall, dist_zero_right]

/-- Each exhausting spacetime box `subsolBox d m` is measurable. -/
lemma subsolBox_measurableSet (d m : ℕ) : MeasurableSet (subsolBox d m) :=
  measurableSet_Ioc.prod (measurableSet_closedBall.prod measurableSet_closedBall)

/-- The exhausting spacetime boxes `subsolBox d m` are monotone in `m`. -/
lemma subsolBox_mono (d : ℕ) : Monotone (subsolBox d) := by
  intro m₁ m₂ h12
  have hle : ((m₁ : ℝ) + 1) ≤ ((m₂ : ℝ) + 1) := by exact_mod_cast Nat.add_le_add_right h12 1
  exact Set.prod_mono (Set.Ioc_subset_Ioc_right hle)
    (Set.prod_mono (Metric.closedBall_subset_closedBall hle)
      (Metric.closedBall_subset_closedBall hle))

/-- Each exhausting spacetime box `subsolBox d m` has finite Lebesgue measure. -/
lemma subsolBox_measure_lt_top (d m : ℕ) : volume (subsolBox d m) < ⊤ := by
  dsimp only [subsolBox]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top)

/-- The countable union of the spacetime boxes `subsolBox d m` exhausts
$(0, \infty) \times \mathbb{R}^{2d}$. -/
lemma iUnion_subsolBox_eq (d : ℕ) :
    (⋃ m : ℕ, subsolBox d m) = Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
  ext q
  simp only [mem_iUnion, mem_subsolBox_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true]
  constructor
  · rintro ⟨_, ⟨h1, _⟩, _⟩; exact h1
  · intro hq0
    obtain ⟨m₁, hm₁⟩ := exists_nat_ge q.1
    obtain ⟨m₂, hm₂⟩ := exists_nat_ge ‖q.2.1‖
    obtain ⟨m₃, hm₃⟩ := exists_nat_ge ‖q.2.2‖
    let m : ℕ := max m₁ (max m₂ m₃)
    refine ⟨m, ⟨hq0, ?_⟩, ?_, ?_⟩
    · have : (m₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_left _ _); linarith
    · have : (m₂ : ℝ) ≤ (m : ℝ) :=
        Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _))
      linarith
    · have : (m₃ : ℝ) ≤ (m : ℝ) :=
        Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith

/-- Integrability on every `subsolBox d m` implies `LocallyIntegrableOn` on `[0, ∞) × ℝ^{2d}`. -/
lemma locallyIntegrableOn_Ici_univ_of_subsolBox {d : ℕ}
    {F : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ}
    (hF : ∀ m : ℕ, IntegrableOn F (subsolBox d m) volume) :
    LocallyIntegrableOn F (Set.Ici (0 : ℝ) ×ˢ Set.univ) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  intro q hq
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt q.1
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt ‖q.2.1‖
  obtain ⟨m₃, hm₃⟩ := exists_nat_gt ‖q.2.2‖
  let m : ℕ := max m₁ (max m₂ m₃)
  let R : ℝ := (m : ℝ) + 1
  have hm1 : q.1 < R := by
    have : (m₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_left _ _); dsimp only [R]; linarith
  have hm2 : ‖q.2.1‖ < R := by
    have : (m₂ : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _))
    dsimp only [R]; linarith
  have hm3 : ‖q.2.2‖ < R := by
    have : (m₃ : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))
    dsimp only [R]; linarith
  let U : Set (ℝ × (E × E)) :=
    Set.Iio R ×ˢ (Metric.ball (0 : E) R ×ˢ Metric.ball (0 : E) R)
  let K : Set (ℝ × (E × E)) :=
    Set.Icc (0 : ℝ) R ×ˢ (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R)
  have hU_open : IsOpen U := isOpen_Iio.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hqU : q ∈ U := ⟨hm1, by simpa [Metric.mem_ball, dist_zero_right] using hm2,
    by simpa [Metric.mem_ball, dist_zero_right] using hm3⟩
  have hmem : K ∈ 𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] q := by
    refine mem_nhdsWithin.mpr ⟨U, hU_open, hqU, fun r ⟨hrU, hrI⟩ ↦ ?_⟩
    exact ⟨⟨hrI.1, hrU.1.le⟩, Metric.ball_subset_closedBall hrU.2.1,
      Metric.ball_subset_closedBall hrU.2.2⟩
  refine ⟨K, hmem, ?_⟩
  have hEq : volume.restrict K = volume.restrict (subsolBox d m) := by
    dsimp only [K, subsolBox, R]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  rw [IntegrableOn, hEq]
  exact hF m

/-- A.e. property on every `subsolBox d m` implies the same a.e. property on `(0, ∞) × ℝ^{2d}`. -/
lemma ae_Ioi_univ_of_subsolBox {d : ℕ}
    {P : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → Prop}
    (hP : ∀ m : ℕ, ∀ᵐ q ∂volume.restrict (subsolBox d m), P q) :
    ∀ᵐ q ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), P q := by
  rw [ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ), ae_iff]
  have hsub : {q | ¬ (q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ → P q)} ⊆
      ⋃ m : ℕ, {q | q ∈ subsolBox d m ∧ ¬ P q} := fun q hq ↦ by
    push Not at hq
    have hm : q ∈ ⋃ m : ℕ, subsolBox d m := by rw [iUnion_subsolBox_eq]; exact hq.1
    obtain ⟨m, hqm⟩ := Set.mem_iUnion.mp hm
    exact Set.mem_iUnion.mpr ⟨m, hqm, hq.2⟩
  refine measure_mono_null hsub (measure_iUnion_null fun m ↦ ?_)
  have hm := hP m
  rw [ae_restrict_iff' (subsolBox_measurableSet d m), ae_iff] at hm
  refine measure_mono_null ?_ hm
  intro q hq hmem
  exact hq.2 (hmem hq.1)

/-- Any strongly $L^1$-convergent sequence is uniformly equi-integrable. -/
lemma unifEquiIntegrable_of_tendsto_L1 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ}
    (hu : ∀ n, Integrable (u n) μ) (hf : Integrable f μ)
    (hL1 : Tendsto (fun n ↦ ∫ x, |u n x - f x| ∂μ) atTop (𝓝 0)) :
    UnifEquiIntegrable μ u := by
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hL1) (ε / 2) (half_pos hε)
  obtain ⟨δf, hδf_pos, hδf⟩ := exists_setIntegral_abs_le_of_integrable hf (half_pos hε)
  have hfin : ∀ k : Fin N, ∃ δ : ℝ, 0 < δ ∧
      ∀ s : Set α, MeasurableSet s → μ s ≤ ENNReal.ofReal δ → ∫ x in s, |u k x| ∂μ ≤ ε :=
    fun k ↦ exists_setIntegral_abs_le_of_integrable (hu k) hε
  choose δk hδk_pos hδk using hfin
  by_cases hN0 : N = 0
  · refine ⟨δf, hδf_pos, fun n s hs hμs ↦ ?_⟩
    have htail : ∫ x, |u n x - f x| ∂μ ≤ ε / 2 := by
      have h := hN n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
      exact h.le
    calc (∫ x in s, |u n x| ∂μ)
        ≤ ∫ x in s, (|u n x - f x| + |f x|) ∂μ :=
          integral_mono (hu n).abs.integrableOn
            (((hu n).sub hf).abs.integrableOn.add hf.abs.integrableOn) fun x ↦ by
              have := abs_add_le (u n x - f x) (f x); simpa using this
      _ = (∫ x in s, |u n x - f x| ∂μ) + ∫ x in s, |f x| ∂μ :=
          integral_add ((hu n).sub hf).abs.integrableOn hf.abs.integrableOn
      _ ≤ (∫ x, |u n x - f x| ∂μ) + ε / 2 :=
          add_le_add (setIntegral_le_integral ((hu n).sub hf).abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _)) (hδf s hs hμs)
      _ ≤ ε := by linarith
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
    let δ' : ℝ := (Finset.univ : Finset (Fin N)).inf' hne (fun k ↦ min δf (δk k))
    have hδ'_pos : 0 < δ' := by
      dsimp only [δ']
      rw [Finset.lt_inf'_iff]; intro k _; exact lt_min hδf_pos (hδk_pos k)
    refine ⟨δ', hδ'_pos, fun n s hs hμs ↦ ?_⟩
    by_cases hlt : n < N
    · have hle : δ' ≤ δk ⟨n, hlt⟩ :=
        (Finset.inf'_le (f := fun k : Fin N ↦ min δf (δk k))
          (Finset.mem_univ ⟨n, hlt⟩)).trans (min_le_right _ _)
      exact hδk ⟨n, hlt⟩ s hs (hμs.trans (ENNReal.ofReal_le_ofReal hle))
    · have hle : δ' ≤ δf :=
        (Finset.inf'_le (f := fun k : Fin N ↦ min δf (δk k))
          (Finset.mem_univ ⟨0, hNpos⟩)).trans (min_le_left _ _)
      have htail : ∫ x, |u n x - f x| ∂μ ≤ ε / 2 := by
        have h := hN n (not_lt.mp hlt)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
        exact h.le
      calc (∫ x in s, |u n x| ∂μ)
          ≤ ∫ x in s, (|u n x - f x| + |f x|) ∂μ :=
            integral_mono (hu n).abs.integrableOn
              (((hu n).sub hf).abs.integrableOn.add hf.abs.integrableOn) fun x ↦ by
                have := abs_add_le (u n x - f x) (f x); simpa using this
        _ = (∫ x in s, |u n x - f x| ∂μ) + ∫ x in s, |f x| ∂μ :=
            integral_add ((hu n).sub hf).abs.integrableOn hf.abs.integrableOn
        _ ≤ (∫ x, |u n x - f x| ∂μ) + ε / 2 :=
            add_le_add (setIntegral_le_integral ((hu n).sub hf).abs
              (Eventually.of_forall fun _ ↦ abs_nonneg _))
              (hδf s hs (hμs.trans (ENNReal.ofReal_le_ofReal hle)))
        _ ≤ ε := by linarith

/-- Diagonal Dunford–Pettis weak $L^1$ extraction on a monotone family of measurable,
finite-measure sets `B m` (without requiring tightness on the complement) for a sequence `u` that
is $L^1$-bounded and uniformly equi-integrable on every `B m`. -/
theorem exists_subseq_tendstoWeakL1_boxes {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {B : ℕ → Set α}
    (hB_meas : ∀ m, MeasurableSet (B m)) (hB_mono : Monotone B) (hB_fin : ∀ m, μ (B m) < ⊤)
    {u : ℕ → α → ℝ}
    (hu_int : ∀ m n, IntegrableOn (u n) (B m) μ)
    (hu_bdd : ∀ m, ∃ C : ℝ, ∀ n, (∫ x in B m, |u n x| ∂μ) ≤ C)
    (hu_equi : ∀ m, UnifEquiIntegrable (μ.restrict (B m)) u) :
    ∃ (f : α → ℝ) (Φ : ℕ → ℕ),
      Measurable f ∧ StrictMono Φ ∧
      ∀ m, TendstoWeakL1 (μ.restrict (B m)) (u ∘ Φ) f := by
  have hfin_inst : ∀ m, IsFiniteMeasure (μ.restrict (B m)) := fun m ↦ ⟨by simp [hB_fin m]⟩
  let P : ℕ → (ℕ → ℕ) → Prop := fun m ψ ↦
    ∃ fm : α → ℝ, Measurable fm ∧ TendstoWeakL1 (μ.restrict (B m)) (u ∘ ψ) fm
  have hstep : ∀ m (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P m (φ ∘ ψ) := fun m φ _ ↦ by
    have _ : IsFiniteMeasure (μ.restrict (B m)) := hfin_inst m
    obtain ⟨C, hC⟩ := hu_bdd m
    obtain ⟨fm, ψ, hfm, hψ, hlim⟩ := exists_subseq_tendstoWeakL1_of_finite
      (μ := μ.restrict (B m)) (u := u ∘ φ) (C := C)
      (fun n ↦ hu_int m (φ n)) (fun n ↦ hC (φ n))
      (fun ε hε ↦ by
        obtain ⟨δ, hδ, hδu⟩ := hu_equi m ε hε
        exact ⟨δ, hδ, fun n s hs hμs ↦ hδu (φ n) s hs hμs⟩)
    exact ⟨ψ, hψ, fm, hfm, hlim⟩
  have htail : ∀ m (φ₁ φ₂ : ℕ → ℕ), P m φ₁ →
      (∃ (N : ℕ) (θ : ℕ → ℕ),
        Tendsto θ atTop atTop ∧ ∀ n, N ≤ n → φ₂ n = φ₁ (θ n)) →
      P m φ₂ := by
    rintro m φ₁ φ₂ ⟨fm, hfm, hlim⟩ htl
    refine ⟨fm, hfm, fun n ↦ hu_int m (φ₂ n), hlim.2.1, fun g hgm hgb ↦ ?_⟩
    exact tendsto_comp_of_eventually_eq_comp
      (u := fun k ↦ ∫ x in B m, u k x * g x ∂μ) (hlim.2.2 g hgm hgb) htl
  obtain ⟨Φ, hΦ, hP⟩ := exists_strictMono_diagonal hstep htail
  choose fm hfm_meas hfm_lim using hP
  have hcompat : ∀ k l, k ≤ l → fm k =ᵐ[μ.restrict (B k)] fm l := fun k l hkl ↦ by
    have _ : IsFiniteMeasure (μ.restrict (B k)) := hfin_inst k
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ (hfm_lim k).2.1.integrableOn)
      (fun _ _ _ ↦ ((hfm_lim l).2.1.mono_measure
        (Measure.restrict_mono (hB_mono hkl) le_rfl)).integrableOn) ?_
    intro s hs _
    have h1 := (hfm_lim k).tendsto_setIntegral hs
    have h2 := ((hfm_lim l).restrict (hB_meas k)).tendsto_setIntegral hs
    rw [Measure.restrict_restrict_of_subset (hB_mono hkl)] at h2
    exact tendsto_nhds_unique h1 h2
  let D : ℕ → Set α := fun k ↦ Nat.casesOn k (B 0) (fun j ↦ B (j + 1) \ B j)
  have hD_meas : ∀ k, MeasurableSet (D k) := fun k ↦ by
    cases k with
    | zero => exact hB_meas 0
    | succ j => exact (hB_meas (j + 1)).diff (hB_meas j)
  have hD_sub : ∀ k, D k ⊆ B k := fun k ↦ by
    cases k with
    | zero => exact Subset.rfl
    | succ j => exact sdiff_subset
  have hD_disj : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    cases j with
    | zero => omega
    | succ m =>
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxm
      exact hxm.2 (hB_mono (Nat.lt_succ_iff.mp hlt) (hD_sub i hxi))
  let f : α → ℝ := fun x ↦ ∑' k : ℕ, (D k).indicator (fm k) x
  have hf_meas : Measurable f := by
    classical
    have hlim_pt : ∀ x, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (D k).indicator (fm k) x)
        atTop (𝓝 (f x)) := fun x ↦ by
      by_cases hx : ∃ k, x ∈ B k
      · let k₀ := Nat.find hx
        have hk₀ : x ∈ D k₀ := by
          have hmem : x ∈ B k₀ := Nat.find_spec hx
          cases hk : k₀ with
          | zero => simpa [D, hk] using hmem
          | succ j => exact ⟨by simpa [hk] using hmem, Nat.find_min hx (by omega)⟩
        have hval : f x = (D k₀).indicator (fm k₀) x :=
          tsum_eq_single k₀ fun j hj ↦
            indicator_of_notMem (fun hxj ↦ Set.disjoint_left.mp (hD_disj hj) hxj hk₀) _
        refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN ↦ ?_
        rw [hval, Finset.sum_eq_single k₀]
        · intro j _ hj
          exact indicator_of_notMem (fun hxj ↦ Set.disjoint_left.mp (hD_disj hj) hxj hk₀) _
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · have hzero : ∀ k, (D k).indicator (fm k) x = 0 := fun k ↦
          indicator_of_notMem (fun hxk ↦ hx ⟨k, hD_sub k hxk⟩) _
        have hf0 : f x = 0 := by simp [f, hzero]
        refine tendsto_const_nhds.congr fun N ↦ ?_
        simp [hf0, hzero]
    exact measurable_of_tendsto_metrizable
      (fun N ↦ Finset.measurable_sum _ fun k _ ↦ (hfm_meas k).indicator (hD_meas k))
      (tendsto_pi_nhds.mpr hlim_pt)
  refine ⟨f, Φ, hf_meas, hΦ, fun m ↦ (hfm_lim m).congr_limit ?_⟩
  have hBm_eq : B m = ⋃ j ∈ Finset.range (m + 1), D j := by
    ext x
    simp only [mem_iUnion, Finset.mem_range]
    constructor
    · intro hxm
      classical
      let k₀ := Nat.find (⟨m, hxm⟩ : ∃ k, x ∈ B k)
      have hk₀_le : k₀ ≤ m := Nat.find_min' ⟨m, hxm⟩ hxm
      refine ⟨k₀, Nat.lt_succ_of_le hk₀_le, ?_⟩
      have hmem : x ∈ B k₀ := Nat.find_spec (⟨m, hxm⟩ : ∃ k, x ∈ B k)
      cases hk : k₀ with
      | zero => simpa [D, hk] using hmem
      | succ j =>
          exact ⟨by simpa [hk] using hmem,
            Nat.find_min (m := j) (⟨m, hxm⟩ : ∃ k, x ∈ B k) (by change j < k₀; omega)⟩
    · rintro ⟨j, hj, hxj⟩
      exact hB_mono (Nat.lt_succ_iff.mp hj) (hD_sub j hxj)
  have hshell : ∀ j ∈ Finset.range (m + 1), fm m =ᵐ[μ.restrict (D j)] f := fun j hj ↦ by
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcomp := ae_restrict_of_ae_restrict_of_subset (hD_sub j) (hcompat j m hjm)
    filter_upwards [ae_restrict_mem (hD_meas j), hcomp] with x hxj hEq
    have hfx : f x = fm j x := by
      dsimp only [f]
      rw [tsum_eq_single j fun k hk ↦
        indicator_of_notMem (fun hxk ↦ Set.disjoint_left.mp (hD_disj hk) hxk hxj) _,
        indicator_of_mem hxj]
    rw [hfx, hEq]
  rw [EventuallyEq, ae_restrict_iff' (hB_meas m), ae_iff]
  have hsub : {x | ¬ (x ∈ B m → fm m x = f x)} ⊆
      ⋃ j ∈ Finset.range (m + 1), {x | x ∈ D j ∧ fm m x ≠ f x} := fun x hx ↦ by
    push Not at hx
    rw [hBm_eq] at hx
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx.1
    exact Set.mem_iUnion₂.mpr ⟨j, hj, hxj, hx.2⟩
  refine measure_mono_null hsub (measure_iUnion_null fun j ↦ measure_iUnion_null fun hj ↦ ?_)
  have hDj := hshell j hj
  rw [EventuallyEq, ae_restrict_iff' (hD_meas j), ae_iff] at hDj
  refine measure_mono_null ?_ hDj
  intro x hx hmem
  exact hx.2 (hmem hx.1)

/-- Pointwise $1$-Lipschitz bound for $\Gamma_\delta$ on $[0, \infty)$. -/
lemma abs_boltzmannGamma_sub_le {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |boltzmannGamma δ a - boltzmannGamma δ b| ≤ |a - b| := by
  have hone : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      boltzmannGamma δ y - boltzmannGamma δ x ≤ y - x := fun x y hx hxy ↦ by
    have hpx : 0 < 1 + δ * x := by nlinarith
    have hpy : 0 < 1 + δ * y := by nlinarith
    rw [boltzmannGamma_apply, boltzmannGamma_apply, ← mul_sub, ← Real.log_div hpy.ne' hpx.ne',
      inv_mul_le_iff₀ hδ]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpy hpx)
    have hrat : (1 + δ * y) / (1 + δ * x) - 1 ≤ δ * (y - x) := by
      have heq : (1 + δ * y) / (1 + δ * x) - 1 = δ * (y - x) / (1 + δ * x) := by field_simp; ring
      rw [heq, div_le_iff₀ hpx]
      nlinarith [mul_nonneg hδ.le hx, mul_nonneg hδ.le (sub_nonneg.mpr hxy)]
    linarith
  have hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → boltzmannGamma δ x ≤ boltzmannGamma δ y :=
    fun x y hx hxy ↦ mul_le_mul_of_nonneg_left
      (Real.log_le_log (by nlinarith) (by nlinarith)) (inv_nonneg.mpr hδ.le)
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono a b ha hab)),
      abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith [hone a b ha hab]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono b a hb hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hone b a hb hba

/-- Uniform $L^1$ approximation of a nonnegative density $g$ by the DiPerna–Lions cutoff
$h_\delta(g) = g / (1 + \delta g)$ under mass and $L \log L$ bounds. -/
lemma integral_sub_dipernaLionsCutoff_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} {C₀ C_log L δ : ℝ} (hL : 2 ≤ L) (hδ : 0 < δ)
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g μ) (hg_le : (∫ x, g x ∂μ) ≤ C₀)
    (hlog_int : Integrable (fun x ↦ g x * |Real.log (g x)|) μ)
    (hlog_le : (∫ x, g x * |Real.log (g x)| ∂μ) ≤ C_log) :
    Integrable (fun x ↦ g x - dipernaLionsCutoff δ (g x)) μ ∧
    (∫ x, (g x - dipernaLionsCutoff δ (g x)) ∂μ) ≤ δ * L * C₀ + C_log / Real.log L := by
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hh_meas : Measurable (fun x ↦ dipernaLionsCutoff δ (g x)) := by
    simp only [dipernaLionsCutoff_apply]
    exact hg_meas.div (measurable_const.add (measurable_const.mul hg_meas))
  have hsub_nn : ∀ x, 0 ≤ g x - dipernaLionsCutoff δ (g x) := fun x ↦
    sub_dipernaLionsCutoff_nonneg hδ (hg_nn x)
  have hsub_int : Integrable (fun x ↦ g x - dipernaLionsCutoff δ (g x)) μ :=
    hg_int.mono' (hg_meas.sub hh_meas).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hsub_nn x)]
      linarith [dipernaLionsCutoff_nonneg hδ (hg_nn x)])
  have hpt : ∀ x, g x - dipernaLionsCutoff δ (g x) ≤
      δ * L * g x + g x * |Real.log (g x)| / Real.log L := fun x ↦ by
    rcases le_or_gt (g x) L with hle | hgt
    · have h1 := sub_dipernaLionsCutoff_le_mul_sq hδ (hg_nn x)
      have h2 : δ * (g x) ^ 2 ≤ δ * L * g x := by
        have : (g x) ^ 2 ≤ L * g x := by rw [sq]; exact mul_le_mul_of_nonneg_right hle (hg_nn x)
        have := mul_le_mul_of_nonneg_left this hδ.le
        linarith
      have h3 : 0 ≤ g x * |Real.log (g x)| / Real.log L :=
        div_nonneg (mul_nonneg (hg_nn x) (abs_nonneg _)) hlogL.le
      linarith
    · have hlog_ge : Real.log L ≤ |Real.log (g x)| := by
        have h1 : Real.log L ≤ Real.log (g x) := Real.log_le_log (by linarith) hgt.le
        rw [abs_of_nonneg (hlogL.le.trans h1)]; exact h1
      have h1 : g x ≤ g x * |Real.log (g x)| / Real.log L := by
        rw [le_div_iff₀ hlogL]; exact mul_le_mul_of_nonneg_left hlog_ge (hg_nn x)
      have h2 : 0 ≤ δ * L * g x := mul_nonneg (mul_nonneg hδ.le (by linarith)) (hg_nn x)
      have h3 : 0 ≤ dipernaLionsCutoff δ (g x) := dipernaLionsCutoff_nonneg hδ (hg_nn x)
      linarith
  refine ⟨hsub_int, ?_⟩
  calc (∫ x, (g x - dipernaLionsCutoff δ (g x)) ∂μ)
      ≤ ∫ x, (δ * L * g x + g x * |Real.log (g x)| / Real.log L) ∂μ :=
        integral_mono hsub_int ((hg_int.const_mul (δ * L)).add (hlog_int.div_const (Real.log L)))
          hpt
    _ = δ * L * (∫ x, g x ∂μ) + (∫ x, g x * |Real.log (g x)| ∂μ) / Real.log L := by
        rw [integral_add (hg_int.const_mul (δ * L)) (hlog_int.div_const (Real.log L)),
          integral_const_mul, integral_div]
    _ ≤ δ * L * C₀ + C_log / Real.log L :=
        add_le_add (mul_le_mul_of_nonneg_left hg_le (by positivity))
          (div_le_div_of_nonneg_right hlog_le hlogL.le)

end SubsolWeakHelpers

/-! ### Section 2: Distributional Transport Identity for $\Gamma_\delta(f_n)$ -/

section ApproxDistIdentity

/-- Exact distributional transport identity on $[0, \infty) \times \mathbb{R}^{2d}$ (with initial
trace at $t = 0$) for the logarithmically renormalized damped Boltzmann approximation
$\Gamma_\delta(f_n)$. -/
theorem dampedApprox_gamma_dist_eq {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    {φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        boltzmannGamma δ (W.S.f n 0 p.1 p.2) * φ (0, p)) +
      ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d))),
        (boltzmannGamma δ (W.S.f n q.1 q.2.1 q.2.2) *
            (deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2) +
          (dampedCollisionGainOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2 /
              (1 + δ * W.S.f n q.1 q.2.1 q.2.2) -
            dipernaLionsCutoff δ (W.S.f n q.1 q.2.1 q.2.2) *
              dampedCollisionLossFreq B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2) * φ q) = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let e := galileanSpacetimeEquiv d
  have he_mp := measurePreserving_galileanSpacetime d
  obtain ⟨Rφ, hRφ⟩ := hφ_cs.isBounded.subset_closedBall (0 : ℝ × (E × E))
  let T : ℝ := max Rφ 0 + 1
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  let Lφ : ℝ × (E × E) → ℝ := fun q ↦
    deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2
  have hφ_zero_of_ge : ∀ q : ℝ × (E × E), T ≤ q.1 → φ q = 0 := fun q hq ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have h1 : ‖q‖ ≤ Rφ := by simpa [Metric.mem_closedBall, dist_zero_right] using hRφ hmem
      have h2 : q.1 ≤ ‖q‖ := (le_abs_self q.1).trans (norm_fst_le q)
      dsimp only [T] at hq
      linarith [le_max_left Rφ 0]
  have hLφ_zero_of_ge : ∀ q : ℝ × (E × E), T ≤ q.1 → Lφ q = 0 := fun q hq ↦ by
    have hnb : ∀ᶠ r in 𝓝 q, r ∉ tsupport φ := by
      have hgt : Rφ < ‖q‖ := by
        have h1 : q.1 ≤ ‖q‖ := (le_abs_self q.1).trans (norm_fst_le q)
        dsimp only [T] at hq
        linarith [le_max_left Rφ 0]
      exact (isOpen_lt continuous_const continuous_norm).mem_nhds hgt |>
        Filter.mem_of_superset <| fun r hr hmem ↦ by
          have hr' : Rφ < ‖r‖ := hr
          have hle := hRφ hmem
          rw [Metric.mem_closedBall, dist_zero_right] at hle
          linarith
    have h1 : deriv (fun s ↦ φ (s, q.2)) q.1 = 0 := by
      have hcont : ContinuousAt (fun s : ℝ ↦ (s, q.2)) q.1 :=
        (continuous_id.prodMk continuous_const).continuousAt
      have hev : (fun s : ℝ ↦ φ (s, q.2)) =ᶠ[𝓝 q.1] 0 :=
        (hcont.eventually hnb).mono fun s hs ↦ image_eq_zero_of_notMem_tsupport hs
      rw [hev.deriv_eq]; simp
    have h2 : fderiv ℝ (fun z : E ↦ φ (q.1, (z, q.2.2))) q.2.1 = 0 := by
      have hcont : ContinuousAt (fun z : E ↦ (q.1, (z, q.2.2))) q.2.1 :=
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
      have hev : (fun z : E ↦ φ (q.1, (z, q.2.2))) =ᶠ[𝓝 q.2.1] 0 :=
        (hcont.eventually hnb).mono fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
      rw [hev.fderiv_eq]; simp
    dsimp only [Lφ]; rw [h1, h2]; simp
  have hLφ_cont : Continuous Lφ := by
    have hfd : Continuous (fderiv ℝ φ) := hφ_cd.continuous_fderiv (by simp)
    have h1 : Continuous (fun q : ℝ × (E × E) ↦ deriv (fun s ↦ φ (s, q.2)) q.1) := by
      have heq : (fun q : ℝ × (E × E) ↦ deriv (fun s ↦ φ (s, q.2)) q.1) =
          fun q ↦ fderiv ℝ φ q (1, (0, 0)) := funext fun q ↦ by
        have hdiff := (hφ_cd.differentiable (by simp)).differentiableAt (x := q)
        have hd : HasDerivAt (fun s : ℝ ↦ (s, q.2)) (1, (0, 0)) q.1 :=
          (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
        exact (hdiff.hasFDerivAt.comp_hasDerivAt q.1 hd).deriv
      rw [heq]; exact hfd.clm_apply continuous_const
    have h2 : Continuous (fun q : ℝ × (E × E) ↦
        fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2) := by
      have heq : (fun q : ℝ × (E × E) ↦
          fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2) =
          fun q ↦ fderiv ℝ φ q (0, (q.2.2, 0)) := funext fun q ↦ by
        have hdiff := (hφ_cd.differentiable (by simp)).differentiableAt (x := q)
        have hx_d : HasFDerivAt (fun z : E ↦ (q.1, (z, q.2.2)))
            ((0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E))) q.2.1 :=
          (hasFDerivAt_const q.1 q.2.1).prodMk
            ((hasFDerivAt_id q.2.1).prodMk (hasFDerivAt_const q.2.2 q.2.1))
        have hc := hdiff.hasFDerivAt.comp q.2.1 hx_d
        change fderiv ℝ (φ ∘ fun z : E ↦ (q.1, (z, q.2.2))) q.2.1 q.2.2 = _
        rw [hc.fderiv]; simp
      rw [heq]
      exact hfd.clm_apply (continuous_const.prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_const))
    exact h1.add h2
  have hLφ_cs : HasCompactSupport Lφ :=
    HasCompactSupport.of_support_subset_isCompact hφ_cs fun q hq ↦ by
      by_contra hnot
      refine hq ?_
      have hnb : ∀ᶠ r in 𝓝 q, r ∉ tsupport φ := (isClosed_tsupport φ).isOpen_compl.mem_nhds hnot
      have h1 : deriv (fun s ↦ φ (s, q.2)) q.1 = 0 := by
        have hcont : ContinuousAt (fun s : ℝ ↦ (s, q.2)) q.1 :=
          (continuous_id.prodMk continuous_const).continuousAt
        have hev : (fun s : ℝ ↦ φ (s, q.2)) =ᶠ[𝓝 q.1] 0 :=
          (hcont.eventually hnb).mono fun s hs ↦ image_eq_zero_of_notMem_tsupport hs
        rw [hev.deriv_eq]; simp
      have h2 : fderiv ℝ (fun z : E ↦ φ (q.1, (z, q.2.2))) q.2.1 = 0 := by
        have hcont : ContinuousAt (fun z : E ↦ (q.1, (z, q.2.2))) q.2.1 :=
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
        have hev : (fun z : E ↦ φ (q.1, (z, q.2.2))) =ᶠ[𝓝 q.2.1] 0 :=
          (hcont.eventually hnb).mono fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
        rw [hev.fderiv_eq]; simp
      dsimp only [Lφ]; rw [h1, h2]; simp
  obtain ⟨Mφ, hMφ⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_cs
  obtain ⟨MLφ, hMLφ⟩ := hLφ_cont.bounded_above_of_compact_support hLφ_cs
  let F : ℝ × (E × E) → ℝ := fun q ↦
    boltzmannGamma δ (W.S.f n q.1 q.2.1 q.2.2) * Lφ q +
      (1 + δ * W.S.f n q.1 q.2.1 q.2.2)⁻¹ *
        dampedCollisionOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2 * φ q
  have hF_eq : ∀ q : ℝ × (E × E),
      boltzmannGamma δ (W.S.f n q.1 q.2.1 q.2.2) * Lφ q +
        (dampedCollisionGainOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2 /
            (1 + δ * W.S.f n q.1 q.2.1 q.2.2) -
          dipernaLionsCutoff δ (W.S.f n q.1 q.2.1 q.2.2) *
            dampedCollisionLossFreq B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2) * φ q = F q :=
    fun q ↦ by
      dsimp only [F]
      rw [dampedCollisionOp_apply, dampedCollisionLossOp_apply, dipernaLionsCutoff_apply]
      ring
  have hF_meas : Measurable F := by
    have hmΓ : Measurable (fun q : ℝ × (E × E) ↦ boltzmannGamma δ (W.S.f n q.1 q.2.1 q.2.2)) := by
      simp only [boltzmannGamma_apply]
      exact measurable_const.mul (Real.measurable_log.comp
        (measurable_const.add (measurable_const.mul (W.S.meas n))))
    have hmQ : Measurable (fun q : ℝ × (E × E) ↦
        dampedCollisionOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2) :=
      (measurable_dampedCollisionOp_param hB.measurable (W.S.idx n) (W.S.meas n)).2.2
    have hmD : Measurable (fun q : ℝ × (E × E) ↦ (1 + δ * W.S.f n q.1 q.2.1 q.2.2)⁻¹) :=
      (measurable_const.add (measurable_const.mul (W.S.meas n))).inv
    exact (hmΓ.mul hLφ_cont.measurable).add ((hmD.mul hmQ).mul hφ_cd.continuous.measurable)
  have hF_Ioc : IntegrableOn F (Set.Ioc (0 : ℝ) T ×ˢ Set.univ) volume := by
    have h1 : IntegrableOn (fun q : ℝ × (E × E) ↦
        boltzmannGamma δ (W.S.f n q.1 q.2.1 q.2.2) * Lφ q) (Set.Ioc 0 T ×ˢ Set.univ) volume := by
      refine (((W.weak_spacetime T hT_pos).1 n).norm.const_mul (max MLφ 0)).mono' ?_ ?_
      · have hmΓ : Measurable (fun q : ℝ × (E × E) ↦
            boltzmannGamma δ (W.S.f n q.1 q.2.1 q.2.2)) := by
          simp only [boltzmannGamma_apply]
          exact measurable_const.mul (Real.measurable_log.comp
            (measurable_const.add (measurable_const.mul (W.S.meas n))))
        exact (hmΓ.mul hLφ_cont.measurable).aestronglyMeasurable
      · refine (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun q hq ↦ ?_
        have hnn := W.S.nonneg n hq.1.1.le q.2.1 q.2.2
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (boltzmannGamma_nonneg hδ hnn),
          Real.norm_of_nonneg hnn, mul_comm (max MLφ 0)]
        exact mul_le_mul (boltzmannGamma_le_self hδ hnn)
          ((by simpa [Real.norm_eq_abs] using hMLφ q : |Lφ q| ≤ MLφ).trans (le_max_left _ _))
          (abs_nonneg _) hnn
    have h2 : IntegrableOn (fun q : ℝ × (E × E) ↦
        (1 + δ * W.S.f n q.1 q.2.1 q.2.2)⁻¹ *
          dampedCollisionOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2 * φ q)
        (Set.Ioc 0 T ×ˢ Set.univ) volume := by
      have hmQ := (measurable_dampedCollisionOp_param hB.measurable (W.S.idx n) (W.S.meas n)).2.2
      have hmD : Measurable (fun q : ℝ × (E × E) ↦ (1 + δ * W.S.f n q.1 q.2.1 q.2.2)⁻¹) :=
        (measurable_const.add (measurable_const.mul (W.S.meas n))).inv
      refine ((W.S.Q_int n T hT_pos.le).norm.const_mul (max Mφ 0)).mono'
        (((hmD.mul hmQ).mul hφ_cd.continuous.measurable).aestronglyMeasurable)
        ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun q hq ↦ ?_)
      have hnn := W.S.nonneg n hq.1.1.le q.2.1 q.2.2
      have hden_ge : 1 ≤ 1 + δ * W.S.f n q.1 q.2.1 q.2.2 := by nlinarith
      have hinv_le : |(1 + δ * W.S.f n q.1 q.2.1 q.2.2)⁻¹| ≤ 1 := by
        rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hden_ge))]
        exact inv_le_one_of_one_le₀ hden_ge
      have hw_ge : 1 ≤ 1 + ‖q.2.1 - q.1 • q.2.2‖ ^ 2 + ‖q.2.2‖ ^ 2 := by
        nlinarith [sq_nonneg ‖q.2.1 - q.1 • q.2.2‖, sq_nonneg ‖q.2.2‖]
      have hφ_le : |φ q| ≤ max Mφ 0 :=
        (by simpa [Real.norm_eq_abs] using hMφ q : |φ q| ≤ Mφ).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        Real.norm_of_nonneg (mul_nonneg (by linarith) (abs_nonneg _))]
      calc |(1 + δ * W.S.f n q.1 q.2.1 q.2.2)⁻¹| *
              |dampedCollisionOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2| * |φ q|
          ≤ 1 * |dampedCollisionOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2| * max Mφ 0 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)) hφ_le (abs_nonneg _)
              (by positivity)
        _ = max Mφ 0 * (1 * |dampedCollisionOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2|) := by ring
        _ ≤ max Mφ 0 * ((1 + ‖q.2.1 - q.1 • q.2.2‖ ^ 2 + ‖q.2.2‖ ^ 2) *
              |dampedCollisionOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw_ge (abs_nonneg _))
              (le_max_right _ _)
    exact h1.add h2
  have hIoi_eq_Ioc : (∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)), F q) =
      ∫ q in Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set (E × E)), F q := by
    rw [← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ),
      ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    by_cases h1 : q ∈ Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set (E × E))
    · rw [indicator_of_mem h1,
        indicator_of_mem (show q ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)) from
          ⟨h1.1.1, trivial⟩)]
    · rw [indicator_of_notMem h1]
      by_cases h2 : q ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E))
      · rw [indicator_of_mem h2]
        have hgt : T < q.1 := by
          by_contra hle; exact h1 ⟨⟨h2.1, not_lt.mp hle⟩, trivial⟩
        dsimp only [F]; rw [hφ_zero_of_ge q hgt.le, hLφ_zero_of_ge q hgt.le]; ring
      · rw [indicator_of_notMem h2]
  have hgal : (∫ q in Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set (E × E)), F q) =
      -(∫ p : E × E, boltzmannGamma δ (W.S.f n 0 p.1 p.2) * φ (0, p)) := by
    have hpre : e ⁻¹' (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set (E × E))) =
        Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set (E × E)) := by
      ext q; simp [e, galileanSpacetimeEquiv_apply]
    have hmp_res : MeasurePreserving e
        (volume.restrict (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set (E × E))))
        (volume.restrict (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set (E × E)))) := by
      have h0 := he_mp.restrict_preimage_emb e.measurableEmbedding
        (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set (E × E)))
      rwa [hpre] at h0
    rw [← hmp_res.integral_comp e.measurableEmbedding F]
    have hFe_int : Integrable (fun q : ℝ × (E × E) ↦ F (e q))
        ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume) := by
      have hi := (hmp_res.integrable_comp_emb e.measurableEmbedding).mpr hF_Ioc
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hi
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod_symm _ hFe_int, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    let u : ℝ → ℝ := fun s ↦ W.S.f n s (p.1 + s • p.2) p.2
    let qv : ℝ → ℝ := fun s ↦ dampedCollisionOp B (W.S.idx n) (W.S.f n s (p.1 + s • p.2)) p.2
    let g : ℝ → ℝ := fun s ↦ φ (s, (p.1 + s • p.2, p.2))
    have hmild_T := W.S.mild n p.1 p.2 0 T le_rfl hT_pos.le
    have hu_ac : ∀ t ∈ Set.Icc (0 : ℝ) T, u t = u 0 + ∫ s in (0 : ℝ)..t, qv s := fun t ht ↦ by
      have h := (W.S.mild n p.1 p.2 0 t le_rfl ht.1).2
      simpa only [u, qv, zero_smul, add_zero] using h
    have hu_pos : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < u t := fun t ht ↦ W.S.pos n t ht.1 _ _
    have hΓ_ac : ∀ t ∈ Set.Icc (0 : ℝ) T,
        boltzmannGamma δ (u t) = boltzmannGamma δ (u 0) +
          ∫ s in (0 : ℝ)..t, (1 + δ * u s)⁻¹ * qv s := fun t ht ↦ by
      have h1 := boltzmannGamma_mild_eq ht.1 hδ
        (hmild_T.1.mono_set (Set.uIcc_subset_uIcc_left (by rwa [Set.uIcc_of_le hT_pos.le])))
        (fun r hr ↦ hu_ac r ⟨hr.1, hr.2.trans ht.2⟩)
        (fun r hr ↦ hu_pos r ⟨hr.1, hr.2.trans ht.2⟩)
      linarith
    have hu_cont : ContinuousOn u (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT_pos.le]
      exact (continuousOn_const.add (Set.uIcc_of_le hT_pos.le ▸
        intervalIntegral.continuousOn_primitive_interval' hmild_T.1 Set.left_mem_uIcc)).congr hu_ac
    have hinv_cont : ContinuousOn (fun s ↦ (1 + δ * u s)⁻¹) (Set.uIcc 0 T) :=
      (continuousOn_const.add (continuousOn_const.mul hu_cont)).inv₀ fun s hs ↦ by
        rw [Set.uIcc_of_le hT_pos.le] at hs
        change 1 + δ * u s ≠ 0
        linarith [mul_pos hδ (hu_pos s hs)]
    have hΓ'_int : IntervalIntegrable (fun s ↦ (1 + δ * u s)⁻¹ * qv s) volume 0 T := by
      simpa only [mul_comm] using hmild_T.1.continuousOn_mul hinv_cont
    have hg_cd : ContDiff ℝ ∞ g :=
      hφ_cd.comp (contDiff_id.prodMk ((contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk
        contDiff_const))
    have hg'_int : IntervalIntegrable (deriv g) volume 0 T :=
      (hg_cd.continuous_deriv (by simp)).intervalIntegrable 0 T
    have hg_ac : ∀ t ∈ Set.Icc (0 : ℝ) T, g t = g 0 + ∫ s in (0 : ℝ)..t, deriv g s := fun t ht ↦ by
      have hftc := intervalIntegral.integral_deriv_eq_sub (a := (0 : ℝ)) (b := t)
        (fun s _ ↦ (hg_cd.differentiable (by simp)).differentiableAt)
        ((hg_cd.continuous_deriv (by simp)).intervalIntegrable 0 t)
      linarith
    have hprod := integral_mul_of_eq_add_integral hT_pos.le hΓ'_int hg'_int hΓ_ac hg_ac
    have hgT : g T = 0 := hφ_zero_of_ge (T, (p.1 + T • p.2, p.2)) le_rfl
    have hcongr : (∫ s in Set.Ioc (0 : ℝ) T, F (e (s, p))) =
        ∫ s in (0 : ℝ)..T, ((1 + δ * u s)⁻¹ * qv s * g s + boltzmannGamma δ (u s) * deriv g s) := by
      rw [intervalIntegral.integral_of_le hT_pos.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      have hder := deriv_comp_characteristic (hφ_cd.of_le (by simp)) s p.1 p.2
      dsimp only [F, e, galileanSpacetimeEquiv_apply, Lφ, u, qv, g]
      rw [hder]; ring
    dsimp only
    rw [hcongr, ← hprod, hgT, mul_zero, zero_sub]
    simp [u, g]
  have hcongr0 : (∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)),
      (boltzmannGamma δ (W.S.f n q.1 q.2.1 q.2.2) * Lφ q +
        (dampedCollisionGainOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2 /
            (1 + δ * W.S.f n q.1 q.2.1 q.2.2) -
          dipernaLionsCutoff δ (W.S.f n q.1 q.2.1 q.2.2) *
            dampedCollisionLossFreq B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2) * φ q)) =
      ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)), F q :=
    setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q _ ↦ hF_eq q
  change (∫ p : E × E, boltzmannGamma δ (W.S.f n 0 p.1 p.2) * φ (0, p)) +
      (∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)),
        (boltzmannGamma δ (W.S.f n q.1 q.2.1 q.2.2) * Lφ q +
          (dampedCollisionGainOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2 /
              (1 + δ * W.S.f n q.1 q.2.1 q.2.2) -
            dipernaLionsCutoff δ (W.S.f n q.1 q.2.1 q.2.2) *
              dampedCollisionLossFreq B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2) * φ q)) = 0
  rw [hcongr0, hIoi_eq_Ioc, hgal, add_neg_cancel]

end ApproxDistIdentity

/-! ### Section 3: Equi-Integrability and Diagonal Weak $L^1$ Extraction -/

section GammaWeakTriple

/-- Local integrability of the unregularized loss frequency `boltzmannLossFreq B W.fSt` on every
exhausting spacetime box `subsolBox d m`. -/
theorem weakBoltzmannLimit_integrableOn_lossFreq_subsolBox {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀) (m : ℕ) :
    IntegrableOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2) (subsolBox d m) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let R : ℝ := (m : ℝ) + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let B_R : Set E := Metric.closedBall 0 R
  obtain ⟨C_A, hC_A_nn, hC_A⟩ := boltzmann_angular_global_ball_bound hB hR
  have hL_meas : Measurable (fun q : ℝ × (E × E) ↦ boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2) :=
    (measurable_boltzmannLossFreq_param (g := fun z : ℝ × E ↦ W.fSt z.1 z.2) hB
      (W.fSt_meas.comp MeasurableEquiv.prodAssoc.measurable)).comp
      MeasurableEquiv.prodAssoc.symm.measurable
  have hsub : subsolBox d m ⊆ Set.Ioc 0 R ×ˢ (Set.univ ×ˢ B_R) :=
    Set.prod_mono Subset.rfl (Set.prod_mono (Set.subset_univ _) Subset.rfl)
  suffices hcyl : IntegrableOn (fun q : ℝ × (E × E) ↦ boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2)
      (Set.Ioc 0 R ×ˢ (Set.univ ×ˢ B_R)) volume from
    hcyl.mono_set hsub
  refine ⟨hL_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hrew : (∫⁻ q in Set.Ioc 0 R ×ˢ (Set.univ ×ˢ B_R),
        ‖boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2‖ₑ) =
      ∫⁻ t in Set.Ioc (0 : ℝ) R, ∫⁻ p in Set.univ ×ˢ B_R,
        ENNReal.ofReal (boltzmannLossFreq B (W.fSt t p.1) p.2) := by
    have hpt : (fun q : ℝ × (E × E) ↦ ‖boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2‖ₑ) =
        fun q ↦ ENNReal.ofReal (boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2) := funext fun q ↦
      Real.eNorm_eq_ofReal (boltzmannLossFreq_nonneg hB (W.fSt_nn q.1 q.2.1) q.2.2)
    rw [hpt, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod (fun q : ℝ × (E × E) ↦
        ENNReal.ofReal (boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2))
        (ENNReal.continuous_ofReal.measurable.comp hL_meas).aemeasurable]
  rw [hrew]
  have hslice_ae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) R),
      (∫⁻ p in Set.univ ×ˢ B_R, ENNReal.ofReal (boltzmannLossFreq B (W.fSt t p.1) p.2)) ≤
        ENNReal.ofReal (C_A * W.S.C₀) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self W.ae_eq_spacetime] with t ht hEq
    obtain ⟨hmi, hmle⟩ := W.moment_le t ht.1.le
    have hcongr : (fun p : E × E ↦ (1 + ‖p.2‖ ^ 2) * W.fT t p.1 p.2) =ᵐ[volume]
        fun p : E × E ↦ (1 + ‖p.2‖ ^ 2) * W.fSt t p.1 p.2 :=
      hEq.mono fun _ hp ↦ by dsimp only at hp ⊢; rw [hp]
    have hle_pt : ∀ p : E × E, (1 + ‖p.2‖ ^ 2) * W.fT t p.1 p.2 ≤
        (1 + ‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * W.fT t p.1 p.2 := fun p ↦
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖p.1 - t • p.2‖])
        (W.fT_nn t ht.1.le p.1 p.2)
    have hiT : Integrable (fun p : E × E ↦ (1 + ‖p.2‖ ^ 2) * W.fT t p.1 p.2) volume :=
      hmi.mono' ((measurable_const.add ((continuous_norm.pow 2).comp
        continuous_snd).measurable).mul (W.fT_meas t ht.1.le)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (W.fT_nn t ht.1.le p.1 p.2))]
          exact hle_pt p)
    have hst_mom : Integrable (fun p : E × E ↦ (1 + ‖p.2‖ ^ 2) * W.fSt t p.1 p.2) volume :=
      hiT.congr hcongr
    have hst_le : (∫ p : E × E, (1 + ‖p.2‖ ^ 2) * W.fSt t p.1 p.2) ≤ W.S.C₀ := by
      rw [← integral_congr_ae hcongr]; exact (integral_mono hiT hmi hle_pt).trans hmle
    have hball := integrableOn_boltzmannLossFreq_ball (g := W.fSt t) hB hC_A
      (W.fSt_meas.comp (measurable_const.prodMk measurable_id)) (W.fSt_nn t) hst_mom
    rw [← ofReal_integral_eq_lintegral_ofReal hball.1
      (Eventually.of_forall fun p ↦ boltzmannLossFreq_nonneg hB (W.fSt_nn t p.1) p.2)]
    exact ENNReal.ofReal_le_ofReal (hball.2.1.trans (mul_le_mul_of_nonneg_left hst_le hC_A_nn))
  calc (∫⁻ t in Set.Ioc (0 : ℝ) R, ∫⁻ p in Set.univ ×ˢ B_R,
          ENNReal.ofReal (boltzmannLossFreq B (W.fSt t p.1) p.2))
      ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (C_A * W.S.C₀) := lintegral_mono_ae hslice_ae
    _ = ENNReal.ofReal (C_A * W.S.C₀) * ENNReal.ofReal R := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Pointwise nonnegativity of the damped entropy dissipation integrand for any nonnegative
collision kernel `B` and nonnegative velocity profile $g \ge 0$. -/
lemma dampedEntropyDissipationIntegrand_nonneg_of_nonneg {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : ∀ z σ, 0 ≤ B z σ) (k : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ∀ v, 0 ≤ g v)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    0 ≤ dampedEntropyDissipationIntegrand B k g q := by
  rw [dampedEntropyDissipationIntegrand_apply, mul_assoc]
  refine mul_nonneg (div_nonneg (truncBoltzmannKernel_nonneg hB k _ _)
    (dampedCollisionDenom_pos k (hg _) (hg _) (hg _) (hg _)).le) ?_
  let a := g (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2)
  let b := g q.1.1 * g q.1.2
  have ha : 0 ≤ a := mul_nonneg (hg _) (hg _)
  have hb : 0 ≤ b := mul_nonneg (hg _) (hg _)
  change 0 ≤ (a - b) * Real.log (a / b)
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · rw [← ha0, zero_div, Real.log_zero, mul_zero]
  · rcases eq_or_lt_of_le hb with hb0 | hb_pos
    · rw [← hb0, div_zero, Real.log_zero, mul_zero]
    · rcases le_or_gt a b with hab | hba
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
          (Real.log_nonpos (div_nonneg ha hb) ((div_le_one hb_pos).mpr hab))
      · exact mul_nonneg (sub_nonneg.mpr hba.le)
          (Real.log_nonneg ((one_le_div hb_pos).mpr hba.le))

private lemma measurable_dampedDissipIntegrand {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (k : ℕ) (c : ℝ)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      g q.1 q.2.1 q.2.2)) :
    let E := EuclideanSpace ℝ (Fin d)
    Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦
      ENNReal.ofReal (c * dampedEntropyDissipationIntegrand B k
        (g p.1.1.1 p.1.1.2.1) ((p.1.1.2.2, p.1.2), p.2))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hmK : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦
      truncBoltzmannKernel B k (p.1.1.2.2 - p.1.2) p.2) :=
    measurable_truncBoltzmannKernel_comp hB.measurable k
      (((measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).sub
        (measurable_snd.comp measurable_fst))) measurable_snd
  have hp1 : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦
      (p.1.1.1, (p.1.1.2.1, elasticPostVel p.1.1.2.2 p.1.2 p.2))) :=
    (by simp only [elasticPostVel_apply]; fun_prop :
      Continuous fun p : ((ℝ × (E × E)) × E) × E ↦
        (p.1.1.1, (p.1.1.2.1, elasticPostVel p.1.1.2.2 p.1.2 p.2))).measurable
  have hp2 : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦
      (p.1.1.1, (p.1.1.2.1, elasticPostVelStar p.1.1.2.2 p.1.2 p.2))) :=
    (by simp only [elasticPostVelStar_apply]; fun_prop :
      Continuous fun p : ((ℝ × (E × E)) × E) × E ↦
        (p.1.1.1, (p.1.1.2.1, elasticPostVelStar p.1.1.2.2 p.1.2 p.2))).measurable
  have hf1 : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦
      g p.1.1.1 p.1.1.2.1 (elasticPostVel p.1.1.2.2 p.1.2 p.2)) := hg.comp hp1
  have hf2 : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦
      g p.1.1.1 p.1.1.2.1 (elasticPostVelStar p.1.1.2.2 p.1.2 p.2)) := hg.comp hp2
  have hfv : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦
      g p.1.1.1 p.1.1.2.1 p.1.1.2.2) :=
    hg.comp (measurable_fst.comp measurable_fst)
  have hfvs : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦
      g p.1.1.1 p.1.1.2.1 p.1.2) :=
    hg.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_fst)))
  have hden : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦
      dampedCollisionDenom k (g p.1.1.1 p.1.1.2.1 (elasticPostVel p.1.1.2.2 p.1.2 p.2))
        (g p.1.1.1 p.1.1.2.1 (elasticPostVelStar p.1.1.2.2 p.1.2 p.2))
        (g p.1.1.1 p.1.1.2.1 p.1.1.2.2) (g p.1.1.1 p.1.1.2.1 p.1.2)) := by
    simp only [dampedCollisionDenom_apply]
    exact measurable_const.add (measurable_const.mul
      (((((hf1.add hf2).add hfv).add hfvs).add (hf1.mul hf2)).add (hfv.mul hfvs)))
  simp only [dampedEntropyDissipationIntegrand_apply]
  exact ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
    (((hmK.div hden).mul ((hf1.mul hf2).sub (hfv.mul hfvs))).mul
      (Real.measurable_log.comp ((hf1.mul hf2).div (hfv.mul hfvs)))))

/-- Uniform `lintegral` bound for the damped entropy dissipation integrand scaled by $c \ge 0$ over
any subset `A ⊆ (0, R] × ℝ^{2d}` (with $R > 0$) in terms of `W.S.cD`. -/
lemma lintegral_dampedDissip_le {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {R c : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (n : ℕ)
    {A : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
    (hA_slab : A ⊆ Set.Ioc (0 : ℝ) R ×ˢ Set.univ) :
    (∫⁻ q in A, ∫⁻ vStar : EuclideanSpace ℝ (Fin d), ∫⁻ σ,
      ENNReal.ofReal (c * dampedEntropyDissipationIntegrand B (W.S.idx n)
        (W.S.f n q.1 q.2.1) ((q.2.2, vStar), σ)) ∂sphereSurfaceMeasure d) ≤
    ENNReal.ofReal (4 * c * W.S.cD) := by
  let E := EuclideanSpace ℝ (Fin d)
  let k : ℕ := W.S.idx n
  have hD_meas : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦
      ENNReal.ofReal (c * dampedEntropyDissipationIntegrand B k
        (W.S.f n p.1.1.1 p.1.1.2.1) ((p.1.1.2.2, p.1.2), p.2))) :=
    measurable_dampedDissipIntegrand hB k c (W.S.meas n)
  let T : ℝ × (E × E) → ℝ≥0∞ := fun q ↦
    ∫⁻ vStar : E, ∫⁻ σ, ENNReal.ofReal (c * dampedEntropyDissipationIntegrand B k
      (W.S.f n q.1 q.2.1) ((q.2.2, vStar), σ)) ∂sphereSurfaceMeasure d
  have hT_meas : Measurable T :=
    Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hD_meas)
  have hslice_tx : ∀ t ∈ Set.Ioc (0 : ℝ) R, ∀ x : E,
      (∫⁻ v : E, T (t, (x, v))) =
        ENNReal.ofReal (4 * c * dampedEntropyDissipation B k (W.S.f n t x)) := fun t ht x ↦ by
    have hdi := W.S.diss_integrand_int n t ht.1.le x
    let F_loc : (E × E) × E → ℝ≥0∞ := fun q ↦
      ENNReal.ofReal (c * dampedEntropyDissipationIntegrand B k (W.S.f n t x) q)
    have hmap : Measurable (fun q : (E × E) × E ↦ (((t, (x, q.1.1)), q.1.2), q.2)) := by
      have hc : Continuous (fun q : (E × E) × E ↦ (((t, (x, q.1.1)), q.1.2), q.2)) := by fun_prop
      exact hc.measurable
    have hm_loc : Measurable F_loc := by
      have hcomp := hD_meas.comp hmap
      have heq : ((fun p : ((ℝ × (E × E)) × E) × E ↦
          ENNReal.ofReal (c * dampedEntropyDissipationIntegrand B k
            (W.S.f n p.1.1.1 p.1.1.2.1) ((p.1.1.2.2, p.1.2), p.2))) ∘
          fun q : (E × E) × E ↦ (((t, (x, q.1.1)), q.1.2), q.2)) = F_loc := by
        funext ⟨⟨v, vS⟩, σ⟩; rfl
      rwa [heq] at hcomp
    let G_pair : E × E → ℝ≥0∞ := fun p ↦ ∫⁻ σ, F_loc (p, σ) ∂sphereSurfaceMeasure d
    have hm_pair : Measurable G_pair := Measurable.lintegral_prod_right' hm_loc
    have h1 : (∫⁻ v : E, T (t, (x, v))) = ∫⁻ p : E × E, G_pair p ∂(volume.prod volume) :=
      (lintegral_prod G_pair hm_pair.aemeasurable).symm
    have h2 : (∫⁻ p : E × E, G_pair p ∂(volume.prod volume)) =
        ∫⁻ q : (E × E) × E, F_loc q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
      (lintegral_prod F_loc hm_loc.aemeasurable).symm
    rw [h1, h2, ← ofReal_integral_eq_lintegral_ofReal (hdi.const_mul c)
      (Eventually.of_forall fun q ↦ mul_nonneg hc
        (dampedEntropyDissipationIntegrand_nonneg_of_nonneg hB.nonneg k (W.S.nonneg n ht.1.le x)
          q))]
    congr 1
    rw [integral_const_mul, dampedEntropyDissipation_def, Measure.volume_eq_prod,
      ← integral_prod _ hdi]
    ring
  have hμtx : (volume : Measure (ℝ × E)).restrict (Set.Ioc (0 : ℝ) R ×ˢ Set.univ) =
      (volume.restrict (Set.Ioc (0 : ℝ) R)).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hd_prod : Integrable (fun z : ℝ × E ↦ dampedEntropyDissipation B k (W.S.f n z.1 z.2))
      ((volume.restrict (Set.Ioc (0 : ℝ) R)).prod volume) := hμtx ▸ W.S.diss_intOn n R hR.le
  have hd_nn : ∀ t ∈ Set.Ioc (0 : ℝ) R, ∀ x : E,
      0 ≤ dampedEntropyDissipation B k (W.S.f n t x) := fun t ht x ↦ by
    rw [dampedEntropyDissipation_def]
    exact mul_nonneg (by norm_num) (integral_nonneg fun p ↦ integral_nonneg fun σ ↦
      dampedEntropyDissipationIntegrand_nonneg_of_nonneg hB.nonneg k (W.S.nonneg n ht.1.le x)
        (p, σ))
  have hm_Tv : Measurable (fun z : ℝ × E ↦ ∫⁻ v : E, T (z.1, (z.2, v))) :=
    Measurable.lintegral_prod_right' (hT_meas.comp MeasurableEquiv.prodAssoc.measurable)
  calc (∫⁻ q in A, T q)
      ≤ ∫⁻ q in Set.Ioc (0 : ℝ) R ×ˢ (Set.univ : Set (E × E)), T q :=
        lintegral_mono_set hA_slab
    _ = ∫⁻ z in Set.Ioc (0 : ℝ) R ×ˢ (Set.univ : Set E), ∫⁻ v : E, T (z.1, (z.2, v)) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
          lintegral_prod T hT_meas.aemeasurable, hμtx,
          lintegral_prod (fun z : ℝ × E ↦ ∫⁻ v : E, T (z.1, (z.2, v))) hm_Tv.aemeasurable]
        refine lintegral_congr fun t ↦ ?_
        have hmap_t : Measurable (fun p : E × E ↦ (t, p)) :=
          (measurable_const : Measurable fun _ : E × E ↦ t).prodMk measurable_id
        rw [Measure.volume_eq_prod]
        exact lintegral_prod (fun p : E × E ↦ T (t, p)) (hT_meas.comp hmap_t).aemeasurable
    _ = ∫⁻ z in Set.Ioc (0 : ℝ) R ×ˢ (Set.univ : Set E),
          ENNReal.ofReal (4 * c * dampedEntropyDissipation B k (W.S.f n z.1 z.2)) :=
        lintegral_congr_ae ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono
          fun z hz ↦ hslice_tx z.1 hz.1 z.2)
    _ = ENNReal.ofReal (4 * c * ∫ t in Set.Ioc (0 : ℝ) R, ∫ x : E,
          dampedEntropyDissipation B k (W.S.f n t x)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal ((W.S.diss_intOn n R hR.le).const_mul (4 * c))
          ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun z hz ↦
            mul_nonneg (by positivity) (hd_nn z.1 hz.1 z.2))]
        congr 1
        rw [integral_const_mul, hμtx, integral_prod _ hd_prod]
    _ ≤ ENNReal.ofReal (4 * c * W.S.cD) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (W.S.dissip_le n R hR.le)
          (by positivity))

end GammaWeakTriple

end MeasureTheory
