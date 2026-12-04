module

public import PaperLib.Dynamics.Nonautonomous.TimedNormDichotomy.TimedLp

/-!
# Time-Dependent $C_b$ and $L^p \cap C_b$ Banach Function Spaces

This module constructs the time-dependent bounded continuous function space
$C_b(\mathbb{R}, X; \|\cdot\|_t)$ and the intersection Banach space
$Y_1 = L^p(\mathbb{R}, X; \|\cdot\|_t) \cap C_b(\mathbb{R}, X; \|\cdot\|_t)$ equipped with the
sum norm $\|f\|_{Y_1} = \|f\|_{L^p_t} + \|f\|_{C_b}$, and proves their completeness.

## Main definitions

- `PaperLib.MeasureTheory.TimedBCF`: the Banach space $C_b(\mathbb{R}, X; \|\cdot\|_t)$ of
  continuous functions $f : \mathbb{R} \to X$ with $\sup_{t \in \mathbb{R}} \|f(t)\|_t < \infty$.
- `PaperLib.MeasureTheory.TimedLpCapBCF`, `PaperLib.MeasureTheory.TimedLpCapBCF.toTimedLp`,
  `PaperLib.MeasureTheory.TimedLpCapBCF.ofContinuous`: the intersection Banach space
  $L^p(\mathbb{R}, X; \|\cdot\|_t) \cap C_b(\mathbb{R}, X; \|\cdot\|_t)$ and its canonical
  embedding into $L^p(\mathbb{R}, X; \|\cdot\|_t)$.

## Main results

- `PaperLib.MeasureTheory.TimedBCF.eval_le_norm`,
  `PaperLib.MeasureTheory.TimedLpCapBCF.norm_eq_add`,
  `PaperLib.MeasureTheory.TimedLpCapBCF.norm_toTimedLp_le`,
  `PaperLib.MeasureTheory.TimedLpCapBCF.eval_le_norm`: pointwise evaluation bounds, sum-norm
  identities, and Banach completeness of $C_b(\mathbb{R}, X; \|\cdot\|_t)$ and
  $L^p(\mathbb{R}, X; \|\cdot\|_t) \cap C_b(\mathbb{R}, X; \|\cdot\|_t)$.

## References

- C. Chicone and Y. Latushkin, *Evolution Semigroups in Dynamical Systems and Differential
  Equations*, Mathematical Surveys and Monographs **70**, AMS, Providence, RI, 1999,
  doi:10.1090/surv/070.
- N. V. Minh, F. Räbiger, and R. Schnaubelt, *Exponential stability, exponential expansiveness,
  and exponential dichotomy of evolution equations on the half-line*, Integral Equations Operator
  Theory **32** (1998), 332–353, doi:10.1007/BF01203774.
- L. Barreira and C. Valls, *Stability of Nonautonomous Differential Equations*, Lecture Notes in
  Mathematics **1926**, Springer, Berlin, 2007, doi:10.1007/978-3-540-74775-8.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Time-dependent bounded continuous space $C_b(\mathbb{R}, X; \|\cdot\|_t)$ -/

section TimedBCF

/-- Time-dependent bounded continuous function space $C_b(\mathbb{R}, X; \|\cdot\|_t)$ of
continuous functions $f : \mathbb{R} \to X$ with $\sup_{t \in \mathbb{R}} \|f(t)\|_t < \infty$. -/
@[ext]
structure TimedBCF (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (pNorm : ℝ → Seminorm 𝕜 X) where
  /-- Underlying continuous function on $\mathbb{R}$. -/
  toContinuousMap : C(ℝ, X)
  /-- Uniform boundedness of the time-dependent norm along the function. -/
  bddAbove_range : BddAbove (Set.range fun t ↦ pNorm t (toContinuousMap t))

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

lemma TimedBCF.toContinuousMap_injective {pNorm : ℝ → Seminorm 𝕜 X} :
    Function.Injective (TimedBCF.toContinuousMap : TimedBCF 𝕜 X pNorm → C(ℝ, X)) :=
  fun _ _ h ↦ TimedBCF.ext h

instance instCoeFunTimedBCF (pNorm : ℝ → Seminorm 𝕜 X) :
    CoeFun (TimedBCF 𝕜 X pNorm) (fun _ ↦ ℝ → X) := ⟨fun f ↦ f.toContinuousMap⟩

lemma TimedBCF.ext_coe {pNorm : ℝ → Seminorm 𝕜 X} {f g : TimedBCF 𝕜 X pNorm}
    (h : ∀ t, f t = g t) : f = g := TimedBCF.ext (ContinuousMap.ext h)

protected lemma TimedBCF.continuous {pNorm : ℝ → Seminorm 𝕜 X} (f : TimedBCF 𝕜 X pNorm) :
    Continuous f := f.toContinuousMap.continuous

noncomputable instance instNormTimedBCF (pNorm : ℝ → Seminorm 𝕜 X) :
    Norm (TimedBCF 𝕜 X pNorm) := ⟨fun f ↦ sSup (Set.range fun t ↦ pNorm t (f t))⟩

lemma TimedBCF.norm_def {pNorm : ℝ → Seminorm 𝕜 X} (f : TimedBCF 𝕜 X pNorm) :
    ‖f‖ = sSup (Set.range fun t ↦ pNorm t (f t)) := rfl

/-- Pointwise bound $\|f(t)\|_t \le \|f\|_{C_b}$ for $f \in C_b(\mathbb{R}, X; \|\cdot\|_t)$. -/
lemma TimedBCF.eval_le_norm {pNorm : ℝ → Seminorm 𝕜 X} (f : TimedBCF 𝕜 X pNorm) (t : ℝ) :
    pNorm t (f t) ≤ ‖f‖ := le_csSup f.bddAbove_range (Set.mem_range_self t)

lemma TimedBCF.norm_nonneg {pNorm : ℝ → Seminorm 𝕜 X} (f : TimedBCF 𝕜 X pNorm) :
    0 ≤ ‖f‖ := (apply_nonneg (pNorm 0) (f 0)).trans (f.eval_le_norm 0)

lemma TimedBCF.norm_le_of_forall {pNorm : ℝ → Seminorm 𝕜 X} (f : TimedBCF 𝕜 X pNorm)
    {M : ℝ} (hfM : ∀ t, pNorm t (f t) ≤ M) :
    ‖f‖ ≤ M := csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hfM)

instance instZeroTimedBCF (pNorm : ℝ → Seminorm 𝕜 X) : Zero (TimedBCF 𝕜 X pNorm) :=
  ⟨⟨0, ⟨0, Set.forall_mem_range.mpr fun _ ↦ by simp⟩⟩⟩

@[simp]
lemma TimedBCF.coe_zero {pNorm : ℝ → Seminorm 𝕜 X} : ((0 : TimedBCF 𝕜 X pNorm) : ℝ → X) = 0 := rfl

instance instNegTimedBCF (pNorm : ℝ → Seminorm 𝕜 X) : Neg (TimedBCF 𝕜 X pNorm) :=
  ⟨fun f ↦ ⟨-f.toContinuousMap,
    ⟨‖f‖, Set.forall_mem_range.mpr fun t ↦ by simpa [map_neg_eq_map] using f.eval_le_norm t⟩⟩⟩

@[simp]
lemma TimedBCF.coe_neg {pNorm : ℝ → Seminorm 𝕜 X} (f : TimedBCF 𝕜 X pNorm) :
    ((-f : TimedBCF 𝕜 X pNorm) : ℝ → X) = -f := rfl

private lemma bddAbove_range_smul {pNorm : ℝ → Seminorm 𝕜 X} (c : 𝕜) (f : TimedBCF 𝕜 X pNorm) :
    BddAbove (Set.range fun t ↦ pNorm t ((c • f.toContinuousMap : C(ℝ, X)) t)) :=
  ⟨‖c‖ * ‖f‖, Set.forall_mem_range.mpr fun t ↦ by
    simpa [map_smul_eq_mul] using mul_le_mul_of_nonneg_left (f.eval_le_norm t) (norm_nonneg c)⟩

instance instSMulTimedBCF (pNorm : ℝ → Seminorm 𝕜 X) : SMul 𝕜 (TimedBCF 𝕜 X pNorm) :=
  ⟨fun c f ↦ ⟨c • f.toContinuousMap, by exact bddAbove_range_smul c f⟩⟩

@[simp]
lemma TimedBCF.coe_smul {pNorm : ℝ → Seminorm 𝕜 X} (c : 𝕜) (f : TimedBCF 𝕜 X pNorm) :
    ((c • f : TimedBCF 𝕜 X pNorm) : ℝ → X) = c • f := rfl

private lemma bddAbove_range_add {pNorm : ℝ → Seminorm 𝕜 X} (f g : TimedBCF 𝕜 X pNorm) :
    BddAbove (Set.range fun t ↦ pNorm t ((f.toContinuousMap + g.toContinuousMap : C(ℝ, X)) t)) :=
  ⟨‖f‖ + ‖g‖, Set.forall_mem_range.mpr fun t ↦
    (map_add_le_add (pNorm t) (f t) (g t)).trans (add_le_add (f.eval_le_norm t) (g.eval_le_norm t))⟩

instance instAddTimedBCF (pNorm : ℝ → Seminorm 𝕜 X) : Add (TimedBCF 𝕜 X pNorm) :=
  ⟨fun f g ↦ ⟨f.toContinuousMap + g.toContinuousMap, by exact bddAbove_range_add f g⟩⟩

@[simp]
lemma TimedBCF.coe_add {pNorm : ℝ → Seminorm 𝕜 X} (f g : TimedBCF 𝕜 X pNorm) :
    ((f + g : TimedBCF 𝕜 X pNorm) : ℝ → X) = f + g := rfl

instance instSubTimedBCF (pNorm : ℝ → Seminorm 𝕜 X) : Sub (TimedBCF 𝕜 X pNorm) :=
  ⟨fun f g ↦ ⟨f.toContinuousMap - g.toContinuousMap, by
    rw [sub_eq_add_neg]
    exact bddAbove_range_add f (-g)⟩⟩

@[simp]
lemma TimedBCF.coe_sub {pNorm : ℝ → Seminorm 𝕜 X} (f g : TimedBCF 𝕜 X pNorm) :
    ((f - g : TimedBCF 𝕜 X pNorm) : ℝ → X) = f - g := rfl

instance instAddCommGroupTimedBCF (pNorm : ℝ → Seminorm 𝕜 X) :
    AddCommGroup (TimedBCF 𝕜 X pNorm) :=
  let instNSMul : SMul ℕ (TimedBCF 𝕜 X pNorm) :=
    ⟨fun n f ↦ ⟨n • f.toContinuousMap, by
      rw [← Nat.cast_smul_eq_nsmul 𝕜 n f.toContinuousMap]
      exact bddAbove_range_smul (n : 𝕜) f⟩⟩
  let instZSMul : SMul ℤ (TimedBCF 𝕜 X pNorm) :=
    ⟨fun z f ↦ ⟨z • f.toContinuousMap, by
      rw [← Int.cast_smul_eq_zsmul 𝕜 z f.toContinuousMap]
      exact bddAbove_range_smul (z : 𝕜) f⟩⟩
  Function.Injective.addCommGroup TimedBCF.toContinuousMap TimedBCF.toContinuousMap_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleTimedBCF (pNorm : ℝ → Seminorm 𝕜 X) :
    Module 𝕜 (TimedBCF 𝕜 X pNorm) :=
  Function.Injective.module 𝕜 ⟨⟨TimedBCF.toContinuousMap, rfl⟩, fun _ _ ↦ rfl⟩
    TimedBCF.toContinuousMap_injective (fun _ _ ↦ rfl)

lemma TimedBCF.norm_smul {pNorm : ℝ → Seminorm 𝕜 X} (c : 𝕜) (f : TimedBCF 𝕜 X pNorm) :
    ‖c • f‖ = ‖c‖ * ‖f‖ := by
  refine le_antisymm (TimedBCF.norm_le_of_forall (c • f) fun t ↦ ?_) ?_
  · simpa [map_smul_eq_mul] using
      mul_le_mul_of_nonneg_left (f.eval_le_norm t) (by positivity)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [TimedBCF.norm_nonneg]
    · rw [← le_inv_mul_iff₀ (norm_pos_iff.mpr hc)]
      refine TimedBCF.norm_le_of_forall f fun t ↦ ?_
      rw [le_inv_mul_iff₀ (norm_pos_iff.mpr hc), ← map_smul_eq_mul (pNorm t) c (f t)]
      exact (c • f).eval_le_norm t

noncomputable instance instNormedAddCommGroupTimedBCF (pNorm : ℝ → Seminorm 𝕜 X)
    [hNorm : Fact (HasTimedNormFamily pNorm)] :
    NormedAddCommGroup (TimedBCF 𝕜 X pNorm) :=
  fast_instance% (NormedAddCommGroup.ofCore
    { norm_nonneg := TimedBCF.norm_nonneg
      norm_triangle := fun f g ↦ TimedBCF.norm_le_of_forall (f + g) fun t ↦
        (map_add_le_add (pNorm t) (f t) (g t)).trans
          (add_le_add (f.eval_le_norm t) (g.eval_le_norm t))
      norm_smul := TimedBCF.norm_smul
      norm_eq_zero_iff := fun f ↦ by
        refine ⟨fun hf ↦ TimedBCF.ext_coe fun t ↦ ?_, fun hf ↦ ?_⟩
        · exact norm_eq_zero.mp (le_antisymm
            ((hNorm.out.norm_le t (f t)).trans ((f.eval_le_norm t).trans hf.le))
            (norm_nonneg (f t)))
        · subst hf
          exact le_antisymm (TimedBCF.norm_le_of_forall 0 fun t ↦ by simp)
            (TimedBCF.norm_nonneg 0) })

noncomputable instance instNormedSpaceTimedBCF (pNorm : ℝ → Seminorm 𝕜 X)
    [Fact (HasTimedNormFamily pNorm)] :
    NormedSpace 𝕜 (TimedBCF 𝕜 X pNorm) where
  norm_smul_le c f := (TimedBCF.norm_smul c f).le

noncomputable instance instCompleteSpaceTimedBCF [CompleteSpace X] (pNorm : ℝ → Seminorm 𝕜 X)
    [hNorm : Fact (HasTimedNormFamily pNorm)] :
    CompleteSpace (TimedBCF 𝕜 X pNorm) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hpt_cau : ∀ t, CauchySeq (fun n ↦ f n t) := fun t ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn := hN m hm n hn
      rw [dist_eq_norm] at hmn ⊢
      exact (hNorm.out.norm_le t ((f m - f n) t)).trans_lt
        (((f m - f n).eval_le_norm t).trans_lt hmn)
  choose g hg using fun t ↦ cauchySeq_tendsto_of_complete (hpt_cau t)
  have hunif : TendstoUniformly (fun n t ↦ f n t) g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨N, fun n hn t ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hle : ‖f n t - g t‖ ≤ ε / 2 := by
      refine le_of_tendsto (tendsto_const_nhds.sub (hg t)).norm
        (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
      have hnm := hN n hn m hm
      rw [dist_eq_norm] at hnm
      exact (hNorm.out.norm_le t ((f n - f m) t)).trans
        (((f n - f m).eval_le_norm t).trans hnm.le)
    exact hle.trans_lt (half_lt_self hε)
  have hg_cont : Continuous g :=
    hunif.continuous (Frequently.of_forall fun n ↦ (f n).continuous)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hf 1 zero_lt_one
  have hg_bdd : BddAbove (Set.range fun t ↦ pNorm t (g t)) := by
    refine ⟨‖f N₀‖ + 1, Set.forall_mem_range.mpr fun t ↦ ?_⟩
    refine le_of_tendsto (((hNorm.out.continuous_eval t).tendsto (g t)).comp (hg t))
      (eventually_atTop.mpr ⟨N₀, fun m hm ↦ ?_⟩)
    have hmN := hN₀ m hm N₀ le_rfl
    rw [dist_eq_norm] at hmN
    calc pNorm t (f m t)
        = pNorm t ((f m - f N₀) t + f N₀ t) := by simp
      _ ≤ pNorm t ((f m - f N₀) t) + pNorm t (f N₀ t) := map_add_le_add (pNorm t) _ _
      _ ≤ ‖f m - f N₀‖ + ‖f N₀‖ := add_le_add ((f m - f N₀).eval_le_norm t) ((f N₀).eval_le_norm t)
      _ ≤ 1 + ‖f N₀‖ := add_le_add hmN.le le_rfl
      _ = ‖f N₀‖ + 1 := add_comm _ _
  let gB : TimedBCF 𝕜 X pNorm := ⟨⟨g, hg_cont⟩, hg_bdd⟩
  refine ⟨gB, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnorm_le : ‖f n - gB‖ ≤ ε / 2 := by
    refine TimedBCF.norm_le_of_forall (f n - gB) fun t ↦ ?_
    have ht_lim : Tendsto (fun m ↦ pNorm t ((f n - f m) t)) atTop (𝓝 (pNorm t ((f n - gB) t))) :=
      ((hNorm.out.continuous_eval t).tendsto _).comp (tendsto_const_nhds.sub (hg t))
    refine le_of_tendsto ht_lim (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    have hnm := hN n hn m hm
    rw [dist_eq_norm] at hnm
    exact ((f n - f m).eval_le_norm t).trans hnm.le
  rw [dist_eq_norm]
  exact hnorm_le.trans_lt (half_lt_self hε)

end TimedBCF

/-! ### 2. Intersection Banach space $Y_1 = L^p \cap C_b$ -/

section TimedBCFAndCap

/-- Intersection Banach space $Y_1 = L^p(\mathbb{R}, X; \|\cdot\|_t) \cap
C_b(\mathbb{R}, X; \|\cdot\|_t)$ equipped with the sum norm $\|f\|_{Y_1} = \|f\|_{L^p_t} +
\|f\|_{C_b}$. -/
@[ext]
structure TimedLpCapBCF (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (pNorm : ℝ → Seminorm 𝕜 X) (p : ℝ≥0∞) where
  /-- Underlying time-dependent bounded continuous function. -/
  toTimedBCF : TimedBCF 𝕜 X pNorm
  /-- Finiteness of the extended time-dependent $L^p$ norm. -/
  timedELpNorm_lt_top : eLpNorm (fun t ↦ pNorm t (toTimedBCF t)) p (volume : Measure ℝ) < ⊤

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

lemma TimedLpCapBCF.toTimedBCF_injective {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞} :
    Function.Injective
      (TimedLpCapBCF.toTimedBCF : TimedLpCapBCF 𝕜 X pNorm p → TimedBCF 𝕜 X pNorm) :=
  fun _ _ h ↦ TimedLpCapBCF.ext h

instance instCoeFunTimedLpCapBCF (pNorm : ℝ → Seminorm 𝕜 X) (p : ℝ≥0∞) :
    CoeFun (TimedLpCapBCF 𝕜 X pNorm p) (fun _ ↦ ℝ → X) where
  coe f := f.toTimedBCF

lemma TimedLpCapBCF.ext_coe {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    {f g : TimedLpCapBCF 𝕜 X pNorm p} (h : ∀ t, f t = g t) : f = g :=
  TimedLpCapBCF.ext (TimedBCF.ext_coe h)

protected lemma TimedLpCapBCF.continuous {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (f : TimedLpCapBCF 𝕜 X pNorm p) : Continuous f :=
  f.toTimedBCF.continuous

/-- Embed $f \in L^p \cap C_b$ into $L^p(\mathbb{R}, X; \|\cdot\|_t)$. -/
@[expose] noncomputable def TimedLpCapBCF.toTimedLp {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    [hNorm : Fact (HasTimedNormFamily pNorm)] (f : TimedLpCapBCF 𝕜 X pNorm p) :
    TimedLp 𝕜 X pNorm p :=
  TimedLp.ofAEStronglyMeasurable hNorm.out f f.continuous.aestronglyMeasurable f.timedELpNorm_lt_top

lemma TimedLpCapBCF.coe_toTimedLp {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    [Fact (HasTimedNormFamily pNorm)] (f : TimedLpCapBCF 𝕜 X pNorm p) :
    (f.toTimedLp : ℝ → X) =ᵐ[volume] f :=
  TimedLp.coe_ofAEStronglyMeasurable _ _ _ _

@[simp]
lemma TimedLpCapBCF.norm_toTimedLp {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    [Fact (HasTimedNormFamily pNorm)] (f : TimedLpCapBCF 𝕜 X pNorm p) :
    ‖f.toTimedLp‖ = timedLpNorm pNorm f p :=
  TimedLp.norm_ofAEStronglyMeasurable _ _ _ _

noncomputable instance instNormTimedLpCapBCF (pNorm : ℝ → Seminorm 𝕜 X) (p : ℝ≥0∞) :
    Norm (TimedLpCapBCF 𝕜 X pNorm p) where
  norm f := timedLpNorm pNorm f p + ‖f.toTimedBCF‖

lemma TimedLpCapBCF.norm_def {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (f : TimedLpCapBCF 𝕜 X pNorm p) :
    ‖f‖ = timedLpNorm pNorm f p + ‖f.toTimedBCF‖ := rfl

lemma TimedLpCapBCF.norm_eq_add {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    [Fact (HasTimedNormFamily pNorm)] (f : TimedLpCapBCF 𝕜 X pNorm p) :
    ‖f‖ = ‖f.toTimedLp‖ + ‖f.toTimedBCF‖ := by
  rw [TimedLpCapBCF.norm_def, TimedLpCapBCF.norm_toTimedLp]

noncomputable instance instZeroTimedLpCapBCF (pNorm : ℝ → Seminorm 𝕜 X) (p : ℝ≥0∞) :
    Zero (TimedLpCapBCF 𝕜 X pNorm p) where
  zero := ⟨0, by simp⟩

@[simp]
lemma TimedLpCapBCF.coe_zero {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞} :
    ((0 : TimedLpCapBCF 𝕜 X pNorm p) : ℝ → X) = 0 := rfl

noncomputable instance instNegTimedLpCapBCF (pNorm : ℝ → Seminorm 𝕜 X) (p : ℝ≥0∞) :
    Neg (TimedLpCapBCF 𝕜 X pNorm p) where
  neg f := ⟨-f.toTimedBCF, by simpa [map_neg_eq_map] using f.timedELpNorm_lt_top⟩

@[simp]
lemma TimedLpCapBCF.coe_neg {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (f : TimedLpCapBCF 𝕜 X pNorm p) :
    ((-f : TimedLpCapBCF 𝕜 X pNorm p) : ℝ → X) = -f := rfl

private lemma timedLpCapBCF_smul_lt_top {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (c : 𝕜) (f : TimedLpCapBCF 𝕜 X pNorm p) :
    eLpNorm (fun t ↦ pNorm t ((c • f.toTimedBCF : TimedBCF 𝕜 X pNorm) t)) p volume < ⊤ := by
  have h_eq : (fun t ↦ pNorm t ((c • f.toTimedBCF : TimedBCF 𝕜 X pNorm) t)) =
      ‖c‖ • fun t ↦ pNorm t (f t) := by
    ext t
    simp [map_smul_eq_mul]
  rw [h_eq, eLpNorm_const_smul]
  exact ENNReal.mul_lt_top eNorm_lt_top f.timedELpNorm_lt_top

noncomputable instance instSMulTimedLpCapBCF (pNorm : ℝ → Seminorm 𝕜 X) (p : ℝ≥0∞) :
    SMul 𝕜 (TimedLpCapBCF 𝕜 X pNorm p) where
  smul c f := ⟨c • f.toTimedBCF, by exact timedLpCapBCF_smul_lt_top c f⟩

@[simp]
lemma TimedLpCapBCF.coe_smul {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (c : 𝕜) (f : TimedLpCapBCF 𝕜 X pNorm p) :
    ((c • f : TimedLpCapBCF 𝕜 X pNorm p) : ℝ → X) = c • f := rfl

private lemma timedLpCapBCF_add_lt_top {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (h : HasTimedNormFamily pNorm) (f g : TimedLpCapBCF 𝕜 X pNorm p) :
    eLpNorm (fun t ↦ pNorm t ((f.toTimedBCF + g.toTimedBCF : TimedBCF 𝕜 X pNorm) t))
      p volume < ⊤ := by
  have hsum : AEStronglyMeasurable (fun t ↦ pNorm t (f t + g t)) volume :=
    h.aestronglyMeasurable_eval (f.continuous.add g.continuous).aestronglyMeasurable
  calc eLpNorm (fun t ↦ pNorm t ((f.toTimedBCF + g.toTimedBCF : TimedBCF 𝕜 X pNorm) t)) p volume
      ≤ eLpNorm (fun t ↦ pNorm t (f t) + pNorm t (g t)) p volume := by
        refine eLpNorm_mono_real hsum fun t ↦ ?_
        rw [Real.norm_of_nonneg (apply_nonneg (pNorm t) _)]
        exact map_add_le_add (pNorm t) (f t) (g t)
    _ ≤ ENNReal.LpAddConst p *
          (eLpNorm (fun t ↦ pNorm t (f t)) p volume +
            eLpNorm (fun t ↦ pNorm t (g t)) p volume) := eLpNorm_add_le' p
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p)
        (ENNReal.add_lt_top.mpr ⟨f.timedELpNorm_lt_top, g.timedELpNorm_lt_top⟩)

noncomputable instance instAddTimedLpCapBCF (pNorm : ℝ → Seminorm 𝕜 X)
    [h : Fact (HasTimedNormFamily pNorm)] (p : ℝ≥0∞) :
    Add (TimedLpCapBCF 𝕜 X pNorm p) where
  add f g := ⟨f.toTimedBCF + g.toTimedBCF, by exact timedLpCapBCF_add_lt_top h.out f g⟩

@[simp]
lemma TimedLpCapBCF.coe_add {pNorm : ℝ → Seminorm 𝕜 X} [Fact (HasTimedNormFamily pNorm)]
    {p : ℝ≥0∞} (f g : TimedLpCapBCF 𝕜 X pNorm p) :
    ((f + g : TimedLpCapBCF 𝕜 X pNorm p) : ℝ → X) = f + g := rfl

noncomputable instance instSubTimedLpCapBCF (pNorm : ℝ → Seminorm 𝕜 X)
    [h : Fact (HasTimedNormFamily pNorm)] (p : ℝ≥0∞) :
    Sub (TimedLpCapBCF 𝕜 X pNorm p) where
  sub f g := ⟨f.toTimedBCF - g.toTimedBCF, by
    have hsub : (f.toTimedBCF - g.toTimedBCF : TimedBCF 𝕜 X pNorm) = f.toTimedBCF + -g.toTimedBCF :=
      sub_eq_add_neg f.toTimedBCF g.toTimedBCF
    rw [hsub]
    exact timedLpCapBCF_add_lt_top h.out f (-g)⟩

@[simp]
lemma TimedLpCapBCF.coe_sub {pNorm : ℝ → Seminorm 𝕜 X} [Fact (HasTimedNormFamily pNorm)]
    {p : ℝ≥0∞} (f g : TimedLpCapBCF 𝕜 X pNorm p) :
    ((f - g : TimedLpCapBCF 𝕜 X pNorm p) : ℝ → X) = f - g := rfl

noncomputable instance instAddCommGroupTimedLpCapBCF (pNorm : ℝ → Seminorm 𝕜 X)
    [Fact (HasTimedNormFamily pNorm)] (p : ℝ≥0∞) :
    AddCommGroup (TimedLpCapBCF 𝕜 X pNorm p) :=
  let instNSMul : SMul ℕ (TimedLpCapBCF 𝕜 X pNorm p) :=
    ⟨fun n f ↦ ⟨n • f.toTimedBCF, by
      rw [← Nat.cast_smul_eq_nsmul 𝕜 n f.toTimedBCF]
      exact timedLpCapBCF_smul_lt_top (n : 𝕜) f⟩⟩
  let instZSMul : SMul ℤ (TimedLpCapBCF 𝕜 X pNorm p) :=
    ⟨fun z f ↦ ⟨z • f.toTimedBCF, by
      rw [← Int.cast_smul_eq_zsmul 𝕜 z f.toTimedBCF]
      exact timedLpCapBCF_smul_lt_top (z : 𝕜) f⟩⟩
  Function.Injective.addCommGroup TimedLpCapBCF.toTimedBCF TimedLpCapBCF.toTimedBCF_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModuleTimedLpCapBCF (pNorm : ℝ → Seminorm 𝕜 X)
    [Fact (HasTimedNormFamily pNorm)] (p : ℝ≥0∞) :
    Module 𝕜 (TimedLpCapBCF 𝕜 X pNorm p) :=
  Function.Injective.module 𝕜 ⟨⟨TimedLpCapBCF.toTimedBCF, rfl⟩, fun _ _ ↦ rfl⟩
    TimedLpCapBCF.toTimedBCF_injective (fun _ _ ↦ rfl)

@[simp]
lemma TimedLpCapBCF.toTimedLp_add {pNorm : ℝ → Seminorm 𝕜 X} [Fact (HasTimedNormFamily pNorm)]
    {p : ℝ≥0∞} (f g : TimedLpCapBCF 𝕜 X pNorm p) :
    (f + g).toTimedLp = f.toTimedLp + g.toTimedLp := by
  refine TimedLp.ext_ae ?_
  have h1 : ((f + g).toTimedLp : ℝ → X) =ᵐ[volume] f + g := TimedLpCapBCF.coe_toTimedLp (f + g)
  have h2 : ((f.toTimedLp + g.toTimedLp : TimedLp 𝕜 X pNorm p) : ℝ → X) =ᵐ[volume]
      (f.toTimedLp : ℝ → X) + g.toTimedLp := TimedLp.coe_add f.toTimedLp g.toTimedLp
  exact h1.trans ((f.coe_toTimedLp.add g.coe_toTimedLp).symm.trans h2.symm)

@[simp]
lemma TimedLpCapBCF.toTimedLp_smul {pNorm : ℝ → Seminorm 𝕜 X} [Fact (HasTimedNormFamily pNorm)]
    {p : ℝ≥0∞} (c : 𝕜) (f : TimedLpCapBCF 𝕜 X pNorm p) :
    (c • f).toTimedLp = c • f.toTimedLp := by
  refine TimedLp.ext_ae ?_
  have h1 : ((c • f).toTimedLp : ℝ → X) =ᵐ[volume] c • f := TimedLpCapBCF.coe_toTimedLp (c • f)
  have h2 : ((c • f.toTimedLp : TimedLp 𝕜 X pNorm p) : ℝ → X) =ᵐ[volume]
      c • (f.toTimedLp : ℝ → X) := TimedLp.coe_smul c f.toTimedLp
  exact h1.trans ((f.coe_toTimedLp.const_smul c).symm.trans h2.symm)

@[simp]
lemma TimedLpCapBCF.toTimedLp_sub {pNorm : ℝ → Seminorm 𝕜 X} [Fact (HasTimedNormFamily pNorm)]
    {p : ℝ≥0∞} (f g : TimedLpCapBCF 𝕜 X pNorm p) :
    (f - g).toTimedLp = f.toTimedLp - g.toTimedLp := by
  refine TimedLp.ext_ae ?_
  exact ((TimedLpCapBCF.coe_toTimedLp (f - g)).trans
    (f.coe_toTimedLp.sub g.coe_toTimedLp).symm).trans
    (TimedLp.coe_sub f.toTimedLp g.toTimedLp).symm

lemma TimedLpCapBCF.norm_smul {pNorm : ℝ → Seminorm 𝕜 X}
    [Fact (HasTimedNormFamily pNorm)] {p : ℝ≥0∞}
    (c : 𝕜) (f : TimedLpCapBCF 𝕜 X pNorm p) :
    ‖c • f‖ = ‖c‖ * ‖f‖ := by
  rw [TimedLpCapBCF.norm_eq_add, TimedLpCapBCF.norm_eq_add, TimedLpCapBCF.toTimedLp_smul]
  have h1 : ‖c • f.toTimedLp‖ = ‖c‖ * ‖f.toTimedLp‖ := TimedLp.norm_smul c f.toTimedLp
  have h2 : ‖(c • f).toTimedBCF‖ = ‖c‖ * ‖f.toTimedBCF‖ := TimedBCF.norm_smul c f.toTimedBCF
  rw [h1, h2, mul_add]

lemma timedLpCapBCF_norm_triangle {pNorm : ℝ → Seminorm 𝕜 X}
    [Fact (HasTimedNormFamily pNorm)] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f g : TimedLpCapBCF 𝕜 X pNorm p) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  rw [TimedLpCapBCF.norm_eq_add, TimedLpCapBCF.norm_eq_add, TimedLpCapBCF.norm_eq_add,
    TimedLpCapBCF.toTimedLp_add]
  have h1 : ‖f.toTimedLp + g.toTimedLp‖ ≤ ‖f.toTimedLp‖ + ‖g.toTimedLp‖ := norm_add_le _ _
  have h2 : ‖(f + g).toTimedBCF‖ ≤ ‖f.toTimedBCF‖ + ‖g.toTimedBCF‖ := norm_add_le _ _
  linarith

lemma timedLpCapBCF_norm_eq_zero_iff {pNorm : ℝ → Seminorm 𝕜 X}
    [Fact (HasTimedNormFamily pNorm)] {p : ℝ≥0∞}
    (f : TimedLpCapBCF 𝕜 X pNorm p) :
    ‖f‖ = 0 ↔ f = 0 := by
  refine ⟨fun hf ↦ TimedLpCapBCF.toTimedBCF_injective ?_, fun hf ↦ ?_⟩
  · rw [TimedLpCapBCF.norm_def, timedLpNorm_def] at hf
    have hle : ‖f.toTimedBCF‖ ≤ 0 := by
      linarith [ENNReal.toReal_nonneg (a := timedELpNorm pNorm f p), f.toTimedBCF.norm_nonneg]
    exact norm_eq_zero.mp (le_antisymm hle f.toTimedBCF.norm_nonneg)
  · subst hf
    change timedLpNorm pNorm (0 : TimedLpCapBCF 𝕜 X pNorm p) p + ‖(0 : TimedBCF 𝕜 X pNorm)‖ = 0
    rw [timedLpNorm_def, timedELpNorm_def]
    simp

noncomputable instance instNormedAddCommGroupTimedLpCapBCF (pNorm : ℝ → Seminorm 𝕜 X)
    [Fact (HasTimedNormFamily pNorm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedAddCommGroup (TimedLpCapBCF 𝕜 X pNorm p) :=
  fast_instance% (NormedAddCommGroup.ofCore
    { norm_nonneg := fun f ↦ add_nonneg ENNReal.toReal_nonneg f.toTimedBCF.norm_nonneg
      norm_triangle := timedLpCapBCF_norm_triangle
      norm_smul := TimedLpCapBCF.norm_smul
      norm_eq_zero_iff := timedLpCapBCF_norm_eq_zero_iff })

noncomputable instance instNormedSpaceTimedLpCapBCF (pNorm : ℝ → Seminorm 𝕜 X)
    [Fact (HasTimedNormFamily pNorm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedSpace 𝕜 (TimedLpCapBCF 𝕜 X pNorm p) where
  norm_smul_le c f := (TimedLpCapBCF.norm_smul c f).le

lemma TimedLpCapBCF.norm_toTimedLp_le {pNorm : ℝ → Seminorm 𝕜 X}
    [Fact (HasTimedNormFamily pNorm)] {p : ℝ≥0∞} (f : TimedLpCapBCF 𝕜 X pNorm p) :
    ‖f.toTimedLp‖ ≤ ‖f‖ := by
  rw [f.norm_eq_add]
  exact le_add_of_nonneg_right f.toTimedBCF.norm_nonneg

lemma TimedLpCapBCF.norm_toTimedBCF_le {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (f : TimedLpCapBCF 𝕜 X pNorm p) :
    ‖f.toTimedBCF‖ ≤ ‖f‖ := by
  rw [TimedLpCapBCF.norm_def]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

lemma TimedLpCapBCF.eval_le_norm {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (f : TimedLpCapBCF 𝕜 X pNorm p) (t : ℝ) :
    pNorm t (f t) ≤ ‖f‖ :=
  (f.toTimedBCF.eval_le_norm t).trans f.norm_toTimedBCF_le

noncomputable instance instCompleteSpaceTimedLpCapBCF [CompleteSpace X] (pNorm : ℝ → Seminorm 𝕜 X)
    [hNorm : Fact (HasTimedNormFamily pNorm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (TimedLpCapBCF 𝕜 X pNorm p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  have hfLp : CauchySeq (fun n ↦ (f n).toTimedLp) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn := hN m hm n hn
      rw [dist_eq_norm] at hmn ⊢
      rw [← TimedLpCapBCF.toTimedLp_sub]
      exact (f m - f n).norm_toTimedLp_le.trans_lt hmn
  have hfBCF : CauchySeq (fun n ↦ (f n).toTimedBCF) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn := hN m hm n hn
      rw [dist_eq_norm] at hmn ⊢
      exact (f m - f n).norm_toTimedBCF_le.trans_lt hmn
  obtain ⟨gLp, hgLp⟩ := cauchySeq_tendsto_of_complete hfLp
  obtain ⟨gBCF, hgBCF⟩ := cauchySeq_tendsto_of_complete hfBCF
  have hgLp' : Tendsto (fun n ↦ (f n).toTimedLp.toLp) atTop (𝓝 gLp.toLp) := by
    rw [tendsto_iff_dist_tendsto_zero] at hgLp ⊢
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ TimedLp.dist_toLp_le (f n).toTimedLp gLp) hgLp
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hgLp').exists_seq_tendsto_ae
  have hφ_coe : ∀ᵐ t ∂volume, ∀ k, (f (φ k)).toTimedLp t = f (φ k) t :=
    ae_all_iff.mpr fun k ↦ (f (φ k)).coe_toTimedLp
  have hpt_bcf : ∀ t, Tendsto (fun n ↦ f n t) atTop (𝓝 (gBCF t)) := by
    intro t
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.mp hgBCF)
    rw [dist_eq_norm, dist_eq_norm]
    exact (hNorm.out.norm_le t ((f n).toTimedBCF t - gBCF t)).trans
      (((f n).toTimedBCF - gBCF).eval_le_norm t)
  have hae_eq : (gBCF : ℝ → X) =ᵐ[volume] gLp := by
    filter_upwards [hφ_ae, hφ_coe] with t ht_lp ht_coe
    have ht1 : Tendsto (fun k ↦ f (φ k) t) atTop (𝓝 (gLp t)) := by
      simpa only [ht_coe] using ht_lp
    have ht2 : Tendsto (fun k ↦ f (φ k) t) atTop (𝓝 (gBCF t)) :=
      (hpt_bcf t).comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique ht2 ht1
  have hg_fin : eLpNorm (fun t ↦ pNorm t (gBCF t)) p volume < ⊤ := by
    rw [eLpNorm_congr_ae (hae_eq.mono fun t ht ↦ congrArg (pNorm t) ht)]
    exact gLp.timedELpNorm_lt_top
  let gCap : TimedLpCapBCF 𝕜 X pNorm p := ⟨gBCF, hg_fin⟩
  have hgCap_lp : gCap.toTimedLp = gLp :=
    TimedLp.ext_ae ((TimedLpCapBCF.coe_toTimedLp gCap).trans hae_eq)
  refine ⟨gCap, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hdist_eq : (fun n ↦ dist (f n) gCap) =
      fun n ↦ dist (f n).toTimedLp gLp + dist (f n).toTimedBCF gBCF := by
    ext n
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, (f n - gCap).norm_eq_add,
      TimedLpCapBCF.toTimedLp_sub, hgCap_lp]
    rfl
  rw [hdist_eq, ← add_zero 0]
  exact (tendsto_iff_dist_tendsto_zero.mp hgLp).add (tendsto_iff_dist_tendsto_zero.mp hgBCF)

/-- Construct an element of `TimedLpCapBCF` from a continuous function $f : \mathbb{R} \to X$
whose time-dependent norm is both uniformly bounded and $L^p$-integrable. -/
@[expose] noncomputable def TimedLpCapBCF.ofContinuous {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (f : ℝ → X) (hf : Continuous f)
    (hbdd : BddAbove (Set.range fun t ↦ pNorm t (f t)))
    (hfin : timedELpNorm pNorm f p < ⊤) : TimedLpCapBCF 𝕜 X pNorm p where
  toTimedBCF := ⟨⟨f, hf⟩, hbdd⟩
  timedELpNorm_lt_top := hfin

@[simp]
lemma TimedLpCapBCF.coe_ofContinuous {pNorm : ℝ → Seminorm 𝕜 X} {p : ℝ≥0∞}
    (f : ℝ → X) (hf : Continuous f)
    (hbdd : BddAbove (Set.range fun t ↦ pNorm t (f t)))
    (hfin : timedELpNorm pNorm f p < ⊤) :
    (TimedLpCapBCF.ofContinuous f hf hbdd hfin : ℝ → X) = f := rfl

end TimedBCFAndCap

end PaperLib.MeasureTheory
