module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes

import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Revuz–Yor Occupation-Times Formula Extensions

Extensions of the occupation-times density identity for continuous semimartingales (Revuz–Yor,
*Continuous Martingales and Brownian Motion*) from deterministic Borel integrands `g(s, x)` to
product-measurable random integrands `h(s, ω, x)`, random horizons, Borel occupation measures,
full-halfline `[0, ∞)` integrals, and signed Bochner-integrable random integrands:

1. **Occupation-density interface (`HasOccupationDensity`)**:
   a process `X : ℝ≥0 → Ω → ℝ` admits local-time Stieltjes functions `L ω a` with respect to
   quadratic-variation Stieltjes functions `QV ω` if, for `P`-almost every `ω`, every measurable
   `g : ℝ≥0 × ℝ → ℝ≥0∞` and every `t : ℝ≥0` satisfy
   `∫⁻ s in Icc 0 t, g (s, X s ω) ∂(QV ω).measure`
   `= ∫⁻ a, (∫⁻ s in Icc 0 t, g (s, a) ∂(L ω a).measure) ∂volume`.
2. **Product-measurable random-integrand extensions**:
   - `HasOccupationDensity.lintegral_Icc_eq`: simultaneous extension to measurable
     `h : ℝ≥0 × Ω × ℝ → ℝ≥0∞` on `[0, t]` for all `t : ℝ≥0` on a single full-measure event.
   - `HasOccupationDensity.lintegral_Ioc_eq`, `HasOccupationDensity.lintegral_Ioc_sub_eq`,
     `HasOccupationDensity.lintegral_univ_eq`: half-open `(0, t]`, subinterval `(u, t]`, and
     full-halfline `[0, ∞)` extensions via monotone convergence and vanishing of Stieltjes mass
     at `0 : ℝ≥0`.
   - `HasOccupationDensity.lintegral_Icc_randomTime_eq`: random-horizon / stopping-time evaluation.
   - `HasOccupationDensity.measure_preimage_Icc_eq`: disintegration of measurable sets in
     `ℝ≥0 × Ω × ℝ`.
3. **Measurability of Stieltjes-kernel integrals and signed Bochner extension**:
   - `measurable_stieltjesMeasure_restrict_Icc`, `measurable_lintegral_stieltjes_Icc`: if
     `a ↦ L a s` is measurable for every `s : ℝ≥0`, then `a ↦ (L a).measure.restrict (Icc 0 t)`
     is measurable into `Measure ℝ≥0` and `a ↦ ∫⁻ s in Icc 0 t, g (s, a) ∂(L a).measure` is
     measurable for every measurable `g : ℝ≥0 × ℝ → ℝ≥0∞`.
   - `HasOccupationDensity.integral_Icc_eq`: signed Bochner-integrable Revuz–Yor extension.
4. **Canonical deterministic `[Nontrivial]` witnesses**:
   explicit Stieltjes functions `nnRealIdStieltjes` (Lebesgue clock on `ℝ≥0`) and
   `nnRealStepStieltjes` (Heaviside local time), yielding positive and negative separation
   witnesses for `HasOccupationDensity`.

## Main declarations

* `ProbabilityTheory.HasOccupationDensity`, `ProbabilityTheory.hasOccupationDensity_def`,
  `ProbabilityTheory.hasOccupationDensity_iff`.
* `ProbabilityTheory.HasOccupationDensity.lintegral_Icc_eq`,
  `ProbabilityTheory.HasOccupationDensity.lintegral_Ioc_eq`,
  `ProbabilityTheory.HasOccupationDensity.lintegral_Ioc_sub_eq`,
  `ProbabilityTheory.HasOccupationDensity.lintegral_Icc_randomTime_eq`,
  `ProbabilityTheory.HasOccupationDensity.measure_preimage_Icc_eq`,
  `ProbabilityTheory.HasOccupationDensity.lintegral_univ_eq`.
* `ProbabilityTheory.measurable_stieltjesMeasure_restrict_Icc`,
  `ProbabilityTheory.measurable_lintegral_stieltjes_Icc`,
  `ProbabilityTheory.HasOccupationDensity.integral_Icc_eq`.
* `ProbabilityTheory.nnRealIdStieltjes`, `ProbabilityTheory.nnRealStepStieltjes`,
  `ProbabilityTheory.hasOccupationDensity_linear`,
  `ProbabilityTheory.exists_nontrivial_hasOccupationDensity`,
  `ProbabilityTheory.exists_nontrivial_not_hasOccupationDensity`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Stieltjes-kernel measurability on `ℝ≥0` -/

section StieltjesKernel

private lemma stieltjes_measure_Icc_zero (f : StieltjesFunction ℝ≥0) (t : ℝ≥0) :
    f.measure (Icc 0 t) = ENNReal.ofReal (f t - f 0) := by
  have hbot : IsBot (0 : ℝ≥0) := isBot_bot
  rw [StieltjesFunction.measure_Icc, leftLim_eq_of_isBot hbot]

private lemma stieltjes_measure_Iic (f : StieltjesFunction ℝ≥0) (t : ℝ≥0) :
    f.measure (Iic t) = ENNReal.ofReal (f t - f 0) := by
  have hset : Iic t = Icc 0 t := by ext s; simp
  rw [hset, stieltjes_measure_Icc_zero]

private lemma stieltjes_restrict_Ioc_eq_Icc (f : StieltjesFunction ℝ≥0) (t : ℝ≥0) :
    f.measure.restrict (Ioc 0 t) = f.measure.restrict (Icc 0 t) := by
  have hzero : f.measure ({0} : Set ℝ≥0) = 0 := by
    have hbot : IsBot (0 : ℝ≥0) := isBot_bot
    rw [StieltjesFunction.measure_singleton, leftLim_eq_of_isBot hbot, sub_self,
      ENNReal.ofReal_zero]
  have hdiff : Icc (0 : ℝ≥0) t \ Ioc 0 t ⊆ {0} := by
    intro s hs
    simp only [Set.mem_sdiff, mem_Icc, mem_Ioc, not_and, not_le, mem_singleton_iff] at hs ⊢
    rcases eq_or_lt_of_le hs.1.1 with h0 | hpos
    · exact h0.symm
    · exact absurd hs.1.2 (not_le.mpr (hs.2 hpos))
  have hdiff' : Ioc (0 : ℝ≥0) t \ Icc 0 t = ∅ := Set.sdiff_eq_empty.mpr Ioc_subset_Icc_self
  exact Measure.restrict_congr_set (ae_eq_set.mpr
    ⟨by rw [hdiff']; exact measure_empty, measure_mono_null hdiff hzero⟩)

/-- If a parametrized family `L : α → StieltjesFunction ℝ≥0` is measurable at every time `s : ℝ≥0`,
then the restricted Stieltjes measures `a ↦ (L a).measure.restrict (Icc 0 t)` form a measurable
map into `Measure ℝ≥0`. -/
theorem measurable_stieltjesMeasure_restrict_Icc {α : Type*} [MeasurableSpace α]
    {L : α → StieltjesFunction ℝ≥0} (hL : ∀ s : ℝ≥0, Measurable (fun a ↦ L a s)) (t : ℝ≥0) :
    Measurable (fun a : α ↦ (L a).measure.restrict (Icc 0 t)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hgen : (inferInstance : MeasurableSpace ℝ≥0) =
      MeasurableSpace.generateFrom (range (Iic : ℝ≥0 → Set ℝ≥0)) := by
    rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Iic]
  have hpi : IsPiSystem (range (Iic : ℝ≥0 → Set ℝ≥0)) := by
    rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ _
    exact ⟨min r₁ r₂, by ext x; simp⟩
  refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_ s hs
  · simp only [measure_empty, measurable_const]
  · rintro _ ⟨r, rfl⟩
    have hrew (a : α) : ((L a).measure.restrict (Icc 0 t)) (Iic r) =
        ENNReal.ofReal (L a (min r t) - L a 0) := by
      rw [Measure.restrict_apply measurableSet_Iic]
      have hinter : Iic r ∩ Icc 0 t = Icc 0 (min r t) := by
        ext x; simp [and_comm]
      rw [hinter, stieltjes_measure_Icc_zero]
    simp_rw [hrew]
    exact ((hL (min r t)).sub (hL 0)).ennreal_ofReal
  · intro u hu hmu
    have hrew (a : α) : ((L a).measure.restrict (Icc 0 t)) uᶜ =
        ENNReal.ofReal (L a t - L a 0) - ((L a).measure.restrict (Icc 0 t)) u := by
      have hfin : ((L a).measure.restrict (Icc 0 t)) u ≠ ⊤ :=
        ne_top_of_le_ne_top (by
          rw [Measure.restrict_apply_univ, stieltjes_measure_Icc_zero]
          exact ENNReal.ofReal_ne_top) (measure_mono (subset_univ u))
      rw [measure_compl hu hfin, Measure.restrict_apply_univ, stieltjes_measure_Icc_zero]
    simp_rw [hrew]
    exact (((hL t).sub (hL 0)).ennreal_ofReal).sub hmu
  · intro f hdisj hf hmf
    simp_rw [measure_iUnion hdisj hf, ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun n ↦ Finset.measurable_sum (Finset.range n) fun i _ ↦ hmf i

/-- If `a ↦ L a s` is measurable for every `s : ℝ≥0`, then for every measurable nonnegative
function `g : ℝ≥0 × α → ℝ≥0∞`, the Stieltjes integral `a ↦ ∫⁻ s in Icc 0 t, g (s, a) ∂(L a).measure`
is measurable. -/
theorem measurable_lintegral_stieltjes_Icc {α : Type*} [MeasurableSpace α]
    {L : α → StieltjesFunction ℝ≥0} (hL : ∀ s : ℝ≥0, Measurable (fun a ↦ L a s))
    (t : ℝ≥0) {g : ℝ≥0 × α → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun a : α ↦ ∫⁻ s in Icc 0 t, g (s, a) ∂(L a).measure) := by
  let κ : Kernel α ℝ≥0 :=
    ⟨fun a ↦ (L a).measure.restrict (Icc 0 t), measurable_stieltjesMeasure_restrict_Icc hL t⟩
  have hκ_fin (a : α) : IsFiniteMeasure (κ a) :=
    ⟨by change ((L a).measure.restrict (Icc 0 t)) univ < ⊤
        rw [Measure.restrict_apply_univ, stieltjes_measure_Icc_zero]
        exact ENNReal.ofReal_lt_top⟩
  let g' : α × ℝ≥0 → ℝ≥0∞ := fun p ↦ g (p.2, p.1)
  have hg' : Measurable g' := hg.comp (measurable_snd.prodMk measurable_fst)
  let F : ℕ → SimpleFunc (α × ℝ≥0) ℝ≥0∞ := SimpleFunc.eapprox g'
  have hsup (a : α) (s : ℝ≥0) : ⨆ n, F n (a, s) = g (s, a) :=
    SimpleFunc.iSup_eapprox_apply hg' (a, s)
  have hrew (a : α) : (∫⁻ s in Icc 0 t, g (s, a) ∂(L a).measure) =
      ⨆ n, ∫⁻ s, F n (a, s) ∂κ a := by
    change (∫⁻ s, g (s, a) ∂κ a) = _
    simp_rw [← hsup a]
    exact lintegral_iSup (fun n ↦ (F n).measurable.comp measurable_prodMk_left)
      (fun _ _ hij _ ↦ SimpleFunc.monotone_eapprox g' hij _)
  simp_rw [hrew]
  refine Measurable.iSup fun n ↦ ?_
  refine SimpleFunc.induction
    (motive := fun f ↦ Measurable (fun a : α ↦ ∫⁻ s, f (a, s) ∂κ a)) ?_ ?_ (F n)
  · intro c u hu
    have hstep (a : α) :
        (∫⁻ s, ((SimpleFunc.const (α × ℝ≥0) c).piecewise u hu
          (SimpleFunc.const (α × ℝ≥0) 0)) (a, s) ∂κ a) = c * κ a (Prod.mk a ⁻¹' u) := by
      have hind :
          (fun s : ℝ≥0 ↦ ((SimpleFunc.const (α × ℝ≥0) c).piecewise u hu
            (SimpleFunc.const (α × ℝ≥0) 0)) (a, s)) =
          (Prod.mk a ⁻¹' u).indicator (fun _ ↦ c) := by
        ext s
        by_cases h : (a, s) ∈ u <;> simp [h]
      rw [hind, lintegral_indicator_const (hu.preimage measurable_prodMk_left)]
    simp_rw [hstep]
    exact (Kernel.measurable_kernel_prodMk_left_of_finite hu hκ_fin).const_mul c
  · intro f₁ f₂ _ hm₁ hm₂
    have hadd : (fun a : α ↦ ∫⁻ s, (f₁ + f₂) (a, s) ∂κ a) =
        (fun a : α ↦ ∫⁻ s, f₁ (a, s) ∂κ a) + fun a : α ↦ ∫⁻ s, f₂ (a, s) ∂κ a := by
      ext a
      exact lintegral_add_left (f₁.measurable.comp measurable_prodMk_left) _
    rw [hadd]
    exact hm₁.add hm₂

end StieltjesKernel

/-! ### Occupation-density interface and Revuz–Yor extensions -/

section OccupationExtensions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ≥0 → Ω → ℝ} {QV : Ω → StieltjesFunction ℝ≥0}
  {L : Ω → ℝ → StieltjesFunction ℝ≥0}

/-- A process `X : ℝ≥0 → Ω → ℝ` has occupation density `(QV, L)` under `P` if, for `P`-almost
every `ω`, every measurable nonnegative Borel integrand `g : ℝ≥0 × ℝ → ℝ≥0∞` and every horizon
`t : ℝ≥0` satisfy the Revuz–Yor occupation-times identity on `[0, t]`. -/
def HasOccupationDensity (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (QV : Ω → StieltjesFunction ℝ≥0) (L : Ω → ℝ → StieltjesFunction ℝ≥0) : Prop :=
  ∀ᵐ ω ∂P, ∀ (g : ℝ≥0 × ℝ → ℝ≥0∞), Measurable g → ∀ t : ℝ≥0,
    ∫⁻ s in Icc 0 t, g (s, X s ω) ∂(QV ω).measure =
      ∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, g (s, a) ∂(L ω a).measure) ∂volume

/-- Definitional expansion of `HasOccupationDensity`. -/
theorem hasOccupationDensity_def :
    HasOccupationDensity P X QV L =
      (∀ᵐ ω ∂P, ∀ (g : ℝ≥0 × ℝ → ℝ≥0∞), Measurable g → ∀ t : ℝ≥0,
        ∫⁻ s in Icc 0 t, g (s, X s ω) ∂(QV ω).measure =
          ∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, g (s, a) ∂(L ω a).measure) ∂volume) := by
  rfl

/-- Definitional `↔` characterization of `HasOccupationDensity`. -/
@[simp, grind =]
theorem hasOccupationDensity_iff :
    HasOccupationDensity P X QV L ↔
      ∀ᵐ ω ∂P, ∀ (g : ℝ≥0 × ℝ → ℝ≥0∞), Measurable g → ∀ t : ℝ≥0,
        ∫⁻ s in Icc 0 t, g (s, X s ω) ∂(QV ω).measure =
          ∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, g (s, a) ∂(L ω a).measure) ∂volume := by
  rfl

/-- **Revuz–Yor occupation-times extension to product-measurable random integrands**: if `X` has
occupation density `(QV, L)`, then for every measurable `h : ℝ≥0 × Ω × ℝ → ℝ≥0∞`, the
occupation-times identity holds almost surely simultaneously for all horizons `t : ℝ≥0`. -/
theorem HasOccupationDensity.lintegral_Icc_eq
    (h_occ : HasOccupationDensity P X QV L)
    {h : ℝ≥0 × Ω × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Icc 0 t, h (s, ω, X s ω) ∂(QV ω).measure =
        ∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, h (s, ω, a) ∂(L ω a).measure) ∂volume := by
  filter_upwards [h_occ] with ω hω
  exact hω (fun p : ℝ≥0 × ℝ ↦ h (p.1, ω, p.2))
    (hh.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))

/-- Half-open `(0, t]` Revuz–Yor occupation-times extension for measurable random integrands. -/
theorem HasOccupationDensity.lintegral_Ioc_eq
    (h_occ : HasOccupationDensity P X QV L)
    {h : ℝ≥0 × Ω × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Ioc 0 t, h (s, ω, X s ω) ∂(QV ω).measure =
        ∫⁻ a : ℝ, (∫⁻ s in Ioc 0 t, h (s, ω, a) ∂(L ω a).measure) ∂volume := by
  filter_upwards [h_occ.lintegral_Icc_eq hh] with ω hω t
  simp_rw [stieltjes_restrict_Ioc_eq_Icc]
  exact hω t

/-- Subinterval `(u, t]` Revuz–Yor occupation-times extension for measurable random integrands. -/
theorem HasOccupationDensity.lintegral_Ioc_sub_eq
    (h_occ : HasOccupationDensity P X QV L)
    {h : ℝ≥0 × Ω × ℝ → ℝ≥0∞} (hh : Measurable h) (u : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Ioc u t, h (s, ω, X s ω) ∂(QV ω).measure =
        ∫⁻ a : ℝ, (∫⁻ s in Ioc u t, h (s, ω, a) ∂(L ω a).measure) ∂volume := by
  let h' : ℝ≥0 × Ω × ℝ → ℝ≥0∞ := fun p ↦ if u < p.1 then h p else 0
  have hh' : Measurable h' :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst) hh measurable_const
  filter_upwards [h_occ.lintegral_Icc_eq hh'] with ω hω t
  have hset : Ioc u t = Ioi u ∩ Icc 0 t := by
    ext s; simp only [mem_Ioc, mem_inter_iff, mem_Ioi, mem_Icc, zero_le, true_and]
  have hrew (μ : Measure ℝ≥0) (f : ℝ≥0 → ℝ≥0∞) :
      ∫⁻ s in Ioc u t, f s ∂μ = ∫⁻ s in Icc 0 t, (if u < s then f s else 0) ∂μ := by
    rw [hset, ← Measure.restrict_restrict measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioi]
    exact lintegral_congr fun s ↦ by simp only [Set.indicator_apply, mem_Ioi]
  rw [hrew (QV ω).measure (fun s ↦ h (s, ω, X s ω))]
  simpa only [h', hrew] using hω t

/-- Random-horizon / stopping-time Revuz–Yor occupation-times identity for an arbitrary random
time `τ : Ω → ℝ≥0` and measurable `h : ℝ≥0 × Ω × ℝ → ℝ≥0∞`. -/
theorem HasOccupationDensity.lintegral_Icc_randomTime_eq
    (h_occ : HasOccupationDensity P X QV L)
    {h : ℝ≥0 × Ω × ℝ → ℝ≥0∞} (hh : Measurable h) (τ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P,
      ∫⁻ s in Icc 0 (τ ω), h (s, ω, X s ω) ∂(QV ω).measure =
        ∫⁻ a : ℝ, (∫⁻ s in Icc 0 (τ ω), h (s, ω, a) ∂(L ω a).measure) ∂volume :=
  (h_occ.lintegral_Icc_eq hh).mono fun ω hω ↦ hω (τ ω)

/-- Measurable-set disintegration corollary: for any measurable `S ⊆ ℝ≥0 × Ω × ℝ` and a process `X`
with almost surely measurable sample paths, the quadratic-variation occupation time of `S` on
`[0, t]` equals the Lebesgue integral over levels `a` of the local-time slice measure. -/
theorem HasOccupationDensity.measure_preimage_Icc_eq
    (h_occ : HasOccupationDensity P X QV L)
    (hX : ∀ᵐ ω ∂P, Measurable (fun s : ℝ≥0 ↦ X s ω))
    {S : Set (ℝ≥0 × Ω × ℝ)} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (QV ω).measure {s ∈ Icc 0 t | (s, ω, X s ω) ∈ S} =
        ∫⁻ a : ℝ, (L ω a).measure {s ∈ Icc 0 t | (s, ω, a) ∈ S} ∂volume := by
  have hind : Measurable (S.indicator (fun _ : ℝ≥0 × Ω × ℝ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator hS
  filter_upwards [h_occ.lintegral_Icc_eq hind, hX] with ω hω hXω t
  have hset_X : MeasurableSet {s : ℝ≥0 | (s, ω, X s ω) ∈ S} :=
    hS.preimage (measurable_id.prodMk (measurable_const.prodMk hXω))
  have hset_a (a : ℝ) : MeasurableSet {s : ℝ≥0 | (s, ω, a) ∈ S} :=
    hS.preimage (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  have hlhs :
      ∫⁻ s in Icc 0 t, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, ω, X s ω) ∂(QV ω).measure =
        (QV ω).measure {s ∈ Icc 0 t | (s, ω, X s ω) ∈ S} := by
    have heq : (fun s : ℝ≥0 ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, ω, X s ω)) =
        {s : ℝ≥0 | (s, ω, X s ω) ∈ S}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := rfl
    rw [heq, lintegral_indicator_const hset_X, one_mul, Measure.restrict_apply hset_X]
    congr 1; ext s; simp [and_comm]
  have hrhs (a : ℝ) :
      ∫⁻ s in Icc 0 t, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, ω, a) ∂(L ω a).measure =
        (L ω a).measure {s ∈ Icc 0 t | (s, ω, a) ∈ S} := by
    have heq : (fun s : ℝ≥0 ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, ω, a)) =
        {s : ℝ≥0 | (s, ω, a) ∈ S}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := rfl
    rw [heq, lintegral_indicator_const (hset_a a), one_mul, Measure.restrict_apply (hset_a a)]
    congr 1; ext s; simp [and_comm]
  simpa only [hlhs, hrhs] using hω t

/-- Full-halfline `[0, ∞)` Revuz–Yor occupation-times extension via monotone convergence along
`[0, n]` (`n : ℕ`), under almost-sure path measurability of `X` and level measurability of `L`. -/
theorem HasOccupationDensity.lintegral_univ_eq
    (h_occ : HasOccupationDensity P X QV L)
    (hX : ∀ᵐ ω ∂P, Measurable (fun s : ℝ≥0 ↦ X s ω))
    (hL : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, Measurable (fun a : ℝ ↦ L ω a s))
    {h : ℝ≥0 × Ω × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∀ᵐ ω ∂P,
      ∫⁻ s : ℝ≥0, h (s, ω, X s ω) ∂(QV ω).measure =
        ∫⁻ a : ℝ, (∫⁻ s : ℝ≥0, h (s, ω, a) ∂(L ω a).measure) ∂volume := by
  filter_upwards [h_occ.lintegral_Icc_eq hh, hX, hL] with ω hω hXω hLω
  have hmono_set : Monotone (fun n : ℕ ↦ Icc (0 : ℝ≥0) (n : ℝ≥0)) :=
    fun _ _ hij ↦ Icc_subset_Icc le_rfl (Nat.cast_le.mpr hij)
  have hsup_fun (f : ℝ≥0 → ℝ≥0∞) (s : ℝ≥0) :
      ⨆ n : ℕ, (Icc (0 : ℝ≥0) (n : ℝ≥0)).indicator f s = f s := by
    obtain ⟨N, hN⟩ := exists_nat_ge s
    refine le_antisymm (iSup_le fun n ↦ ?_) (le_iSup_of_le N ?_)
    · by_cases hs : s ∈ Icc (0 : ℝ≥0) (n : ℝ≥0)
      · simp [hs]
      · simp [hs]
    · simp [hN]
  have hmono_ind (f : ℝ≥0 → ℝ≥0∞) :
      Monotone (fun n : ℕ ↦ (Icc (0 : ℝ≥0) (n : ℝ≥0)).indicator f) :=
    fun _ _ hij s ↦ indicator_le_indicator_of_subset (hmono_set hij) (fun _ ↦ zero_le) s
  have hlhs : ∫⁻ s : ℝ≥0, h (s, ω, X s ω) ∂(QV ω).measure =
      ⨆ n : ℕ, ∫⁻ s in Icc (0 : ℝ≥0) (n : ℝ≥0), h (s, ω, X s ω) ∂(QV ω).measure := by
    have hm (n : ℕ) : Measurable ((Icc (0 : ℝ≥0) (n : ℝ≥0)).indicator
        (fun s : ℝ≥0 ↦ h (s, ω, X s ω))) :=
      (hh.comp (measurable_id.prodMk (measurable_const.prodMk hXω))).indicator measurableSet_Icc
    calc ∫⁻ s : ℝ≥0, h (s, ω, X s ω) ∂(QV ω).measure
      _ = ∫⁻ s : ℝ≥0, ⨆ n : ℕ, (Icc (0 : ℝ≥0) (n : ℝ≥0)).indicator
            (fun u ↦ h (u, ω, X u ω)) s ∂(QV ω).measure :=
          lintegral_congr fun s ↦ (hsup_fun (fun u ↦ h (u, ω, X u ω)) s).symm
      _ = ⨆ n : ℕ, ∫⁻ s : ℝ≥0, (Icc (0 : ℝ≥0) (n : ℝ≥0)).indicator
            (fun u ↦ h (u, ω, X u ω)) s ∂(QV ω).measure :=
          lintegral_iSup hm (hmono_ind _)
      _ = ⨆ n : ℕ, ∫⁻ s in Icc (0 : ℝ≥0) (n : ℝ≥0), h (s, ω, X s ω) ∂(QV ω).measure := by
          simp_rw [lintegral_indicator measurableSet_Icc]
  have hrhs_inner (a : ℝ) : ∫⁻ s : ℝ≥0, h (s, ω, a) ∂(L ω a).measure =
      ⨆ n : ℕ, ∫⁻ s in Icc (0 : ℝ≥0) (n : ℝ≥0), h (s, ω, a) ∂(L ω a).measure := by
    have hm (n : ℕ) : Measurable ((Icc (0 : ℝ≥0) (n : ℝ≥0)).indicator
        (fun s : ℝ≥0 ↦ h (s, ω, a))) :=
      (hh.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))).indicator
        measurableSet_Icc
    calc ∫⁻ s : ℝ≥0, h (s, ω, a) ∂(L ω a).measure
      _ = ∫⁻ s : ℝ≥0, ⨆ n : ℕ, (Icc (0 : ℝ≥0) (n : ℝ≥0)).indicator
            (fun u ↦ h (u, ω, a)) s ∂(L ω a).measure :=
          lintegral_congr fun s ↦ (hsup_fun (fun u ↦ h (u, ω, a)) s).symm
      _ = ⨆ n : ℕ, ∫⁻ s : ℝ≥0, (Icc (0 : ℝ≥0) (n : ℝ≥0)).indicator
            (fun u ↦ h (u, ω, a)) s ∂(L ω a).measure :=
          lintegral_iSup hm (hmono_ind _)
      _ = ⨆ n : ℕ, ∫⁻ s in Icc (0 : ℝ≥0) (n : ℝ≥0), h (s, ω, a) ∂(L ω a).measure := by
          simp_rw [lintegral_indicator measurableSet_Icc]
  have hg_meas : Measurable (fun p : ℝ≥0 × ℝ ↦ h (p.1, ω, p.2)) :=
    hh.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hrhs_meas (n : ℕ) :
      Measurable (fun a : ℝ ↦ ∫⁻ s in Icc (0 : ℝ≥0) (n : ℝ≥0), h (s, ω, a) ∂(L ω a).measure) :=
    measurable_lintegral_stieltjes_Icc hLω (n : ℝ≥0) hg_meas
  have hrhs_mono : Monotone (fun (n : ℕ) (a : ℝ) ↦
      ∫⁻ s in Icc (0 : ℝ≥0) (n : ℝ≥0), h (s, ω, a) ∂(L ω a).measure) :=
    fun _ _ hij _ ↦ lintegral_mono_set (hmono_set hij)
  calc ∫⁻ s : ℝ≥0, h (s, ω, X s ω) ∂(QV ω).measure
    _ = ⨆ n : ℕ, ∫⁻ s in Icc (0 : ℝ≥0) (n : ℝ≥0), h (s, ω, X s ω) ∂(QV ω).measure := hlhs
    _ = ⨆ n : ℕ, ∫⁻ a : ℝ, (∫⁻ s in Icc (0 : ℝ≥0) (n : ℝ≥0), h (s, ω, a) ∂(L ω a).measure)
          ∂volume := by simp_rw [hω]
    _ = ∫⁻ a : ℝ, (⨆ n : ℕ, ∫⁻ s in Icc (0 : ℝ≥0) (n : ℝ≥0), h (s, ω, a) ∂(L ω a).measure)
          ∂volume := (lintegral_iSup hrhs_meas hrhs_mono).symm
    _ = ∫⁻ a : ℝ, (∫⁻ s : ℝ≥0, h (s, ω, a) ∂(L ω a).measure) ∂volume := by
        simp_rw [hrhs_inner]

/-- **Signed Bochner-integrable Revuz–Yor occupation-times extension**: for a measurable real-valued
random integrand `h : ℝ≥0 × Ω × ℝ → ℝ`, under almost-sure level measurability of `L`, almost surely
for every horizon `t : ℝ≥0` at which `s ↦ h (s, ω, X s ω)` is Bochner integrable on `[0, t]`
against `(QV ω).measure`, we have:
1. for Lebesgue-almost every `a : ℝ`, `s ↦ h (s, ω, a)` is Bochner integrable on `[0, t]` against
   `(L ω a).measure`;
2. `a ↦ ∫ s in Icc 0 t, h (s, ω, a) ∂(L ω a).measure` is Bochner integrable against `volume`;
3. `∫ s in Icc 0 t, h (s, ω, X s ω) ∂(QV ω).measure` equals
   `∫ a, (∫ s in Icc 0 t, h (s, ω, a) ∂(L ω a).measure) ∂volume`. -/
theorem HasOccupationDensity.integral_Icc_eq
    (h_occ : HasOccupationDensity P X QV L)
    (hL : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, Measurable (fun a : ℝ ↦ L ω a s))
    {h : ℝ≥0 × Ω × ℝ → ℝ} (hh : Measurable h) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (fun s ↦ h (s, ω, X s ω)) (Icc 0 t) (QV ω).measure →
      (∀ᵐ a : ℝ ∂volume, IntegrableOn (fun s ↦ h (s, ω, a)) (Icc 0 t) (L ω a).measure) ∧
      Integrable (fun a : ℝ ↦ ∫ s in Icc 0 t, h (s, ω, a) ∂(L ω a).measure) volume ∧
      ∫ s in Icc 0 t, h (s, ω, X s ω) ∂(QV ω).measure =
        ∫ a : ℝ, (∫ s in Icc 0 t, h (s, ω, a) ∂(L ω a).measure) ∂volume := by
  have hh_pos : Measurable (fun p : ℝ≥0 × Ω × ℝ ↦ ENNReal.ofReal (h p)) := hh.ennreal_ofReal
  have hh_neg : Measurable (fun p : ℝ≥0 × Ω × ℝ ↦ ENNReal.ofReal (-h p)) := hh.neg.ennreal_ofReal
  have hh_abs : Measurable (fun p : ℝ≥0 × Ω × ℝ ↦ ENNReal.ofReal |h p|) :=
    (continuous_abs.measurable.comp hh).ennreal_ofReal
  filter_upwards [h_occ.lintegral_Icc_eq hh_pos, h_occ.lintegral_Icc_eq hh_neg,
    h_occ.lintegral_Icc_eq hh_abs, hL] with ω hpos hneg habs hLω t hint
  have hfin_abs : ∫⁻ s in Icc 0 t, ENNReal.ofReal |h (s, ω, X s ω)| ∂(QV ω).measure < ⊤ := by
    have h2 := hint.2
    rw [HasFiniteIntegral] at h2
    simpa only [← ofReal_norm, Real.norm_eq_abs] using h2
  have hfin_pos_lhs : ∫⁻ s in Icc 0 t, ENNReal.ofReal (h (s, ω, X s ω)) ∂(QV ω).measure < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal (le_abs_self _)) hfin_abs
  have hfin_neg_lhs : ∫⁻ s in Icc 0 t, ENNReal.ofReal (-h (s, ω, X s ω)) ∂(QV ω).measure < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal (neg_le_abs _)) hfin_abs
  have hfin_pos_rhs : ∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, ENNReal.ofReal (h (s, ω, a)) ∂(L ω a).measure)
      ∂volume < ⊤ := (hpos t).symm ▸ hfin_pos_lhs
  have hfin_neg_rhs : ∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, ENNReal.ofReal (-h (s, ω, a)) ∂(L ω a).measure)
      ∂volume < ⊤ := (hneg t).symm ▸ hfin_neg_lhs
  have hfin_abs_rhs : ∫⁻ a : ℝ, (∫⁻ s in Icc 0 t, ENNReal.ofReal |h (s, ω, a)| ∂(L ω a).measure)
      ∂volume < ⊤ := (habs t).symm ▸ hfin_abs
  have hm_pos : Measurable (fun a : ℝ ↦
      ∫⁻ s in Icc 0 t, ENNReal.ofReal (h (s, ω, a)) ∂(L ω a).measure) :=
    measurable_lintegral_stieltjes_Icc hLω t
      (hh_pos.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  have hm_neg : Measurable (fun a : ℝ ↦
      ∫⁻ s in Icc 0 t, ENNReal.ofReal (-h (s, ω, a)) ∂(L ω a).measure) :=
    measurable_lintegral_stieltjes_Icc hLω t
      (hh_neg.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  have hm_abs : Measurable (fun a : ℝ ↦
      ∫⁻ s in Icc 0 t, ENNReal.ofReal |h (s, ω, a)| ∂(L ω a).measure) :=
    measurable_lintegral_stieltjes_Icc hLω t
      (hh_abs.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  have hae_abs_fin : ∀ᵐ a : ℝ ∂volume,
      ∫⁻ s in Icc 0 t, ENNReal.ofReal |h (s, ω, a)| ∂(L ω a).measure < ⊤ :=
    ae_lt_top hm_abs hfin_abs_rhs.ne
  have hae_int : ∀ᵐ a : ℝ ∂volume,
      IntegrableOn (fun s ↦ h (s, ω, a)) (Icc 0 t) (L ω a).measure := by
    filter_upwards [hae_abs_fin] with a ha
    refine ⟨(hh.comp (measurable_id.prodMk (measurable_const.prodMk
      measurable_const))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simpa only [← ofReal_norm, Real.norm_eq_abs] using ha
  have hp_int : Integrable (fun a : ℝ ↦
      (∫⁻ s in Icc 0 t, ENNReal.ofReal (h (s, ω, a)) ∂(L ω a).measure).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top hm_pos.aemeasurable hfin_pos_rhs.ne
  have hn_int : Integrable (fun a : ℝ ↦
      (∫⁻ s in Icc 0 t, ENNReal.ofReal (-h (s, ω, a)) ∂(L ω a).measure).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top hm_neg.aemeasurable hfin_neg_rhs.ne
  have hae_eq : (fun a : ℝ ↦ ∫ s in Icc 0 t, h (s, ω, a) ∂(L ω a).measure) =ᵐ[volume]
      fun a : ℝ ↦ (∫⁻ s in Icc 0 t, ENNReal.ofReal (h (s, ω, a)) ∂(L ω a).measure).toReal -
        (∫⁻ s in Icc 0 t, ENNReal.ofReal (-h (s, ω, a)) ∂(L ω a).measure).toReal := by
    filter_upwards [hae_int] with a ha
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part ha
  refine ⟨hae_int, (hp_int.sub hn_int).congr hae_eq.symm, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, hpos t, hneg t,
    integral_congr_ae hae_eq, integral_sub hp_int hn_int,
    integral_toReal hm_pos.aemeasurable (ae_lt_top hm_pos hfin_pos_rhs.ne),
    integral_toReal hm_neg.aemeasurable (ae_lt_top hm_neg hfin_neg_rhs.ne)]

end OccupationExtensions

/-! ### Canonical deterministic Stieltjes clocks and `[Nontrivial]` witnesses -/

section Witnesses

/-- The linear Lebesgue clock `t ↦ (t : ℝ)` on `ℝ≥0` as a `StieltjesFunction ℝ≥0`. -/
noncomputable def nnRealIdStieltjes : StieltjesFunction ℝ≥0 where
  toFun := fun t ↦ (t : ℝ)
  mono' := fun _ _ h ↦ NNReal.coe_le_coe.mpr h
  right_continuous' := fun _ ↦ NNReal.continuous_coe.continuousWithinAt

/-- Pointwise evaluation of `nnRealIdStieltjes`. -/
@[simp, grind =]
theorem nnRealIdStieltjes_apply (t : ℝ≥0) : nnRealIdStieltjes t = (t : ℝ) := by rfl

/-- The Heaviside step function `t ↦ 1_{0 < a ≤ t}` on `ℝ≥0` as a `StieltjesFunction ℝ≥0`
(identically `0` when `a ≤ 0`, and jumping from `0` to `1` at `t = a` when `a > 0`). -/
noncomputable def nnRealStepStieltjes (a : ℝ) : StieltjesFunction ℝ≥0 where
  toFun := fun t ↦ if 0 < a ∧ a ≤ (t : ℝ) then 1 else 0
  mono' := fun s t hst ↦ by
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.trans (NNReal.coe_le_coe.mpr hst)⟩ h2
    · exact zero_le_one
    · exact le_rfl
  right_continuous' := fun x ↦ by
    by_cases ha : 0 < a
    · by_cases hax : a ≤ (x : ℝ)
      · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_
          (by simp [ha, hax])
        exact eventually_nhdsWithin_of_forall fun y hy ↦ by
          simp [ha, hax.trans (NNReal.coe_le_coe.mpr hy)]
      · push Not at hax
        have hopen : Iio a.toNNReal ∈ 𝓝 x :=
          isOpen_Iio.mem_nhds (show x < a.toNNReal by
            rwa [← NNReal.coe_lt_coe, Real.coe_toNNReal a ha.le])
        refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
          (by simp [not_le.mpr hax])
        filter_upwards [nhdsWithin_le_nhds hopen] with y hy
        have hya : (y : ℝ) < a := by
          simpa [Real.coe_toNNReal a ha.le] using NNReal.coe_lt_coe.mpr hy
        simp only [not_le.mpr hya, and_false, ↓reduceIte]
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (by simp [ha])
      exact eventually_nhdsWithin_of_forall fun y _ ↦ by simp [ha]

/-- Pointwise evaluation of `nnRealStepStieltjes`. -/
@[simp, grind =]
theorem nnRealStepStieltjes_apply (a : ℝ) (t : ℝ≥0) :
    nnRealStepStieltjes a t = if 0 < a ∧ a ≤ (t : ℝ) then 1 else 0 := by rfl

private lemma ext_measure_nnreal_of_Iic {μ ν : Measure ℝ≥0}
    (hfin : ∀ t : ℝ≥0, μ (Iic t) < ⊤) (heq : ∀ t : ℝ≥0, μ (Iic t) = ν (Iic t)) :
    μ = ν :=
  Measure.ext_of_generateFrom_of_iUnion (range (Iic : ℝ≥0 → Set ℝ≥0))
    (fun n : ℕ ↦ Iic (n : ℝ≥0))
    (by rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Iic])
    (by rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ _; exact ⟨min r₁ r₂, by ext x; simp⟩)
    (by ext s; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]; exact exists_nat_ge s)
    (fun n ↦ ⟨(n : ℝ≥0), rfl⟩)
    (fun n ↦ (hfin n).ne)
    (by rintro _ ⟨r, rfl⟩; exact heq r)

/-- For `a ≤ 0`, `nnRealStepStieltjes a` generates the zero measure. -/
theorem nnRealStepStieltjes_measure_of_nonpos {a : ℝ} (ha : a ≤ 0) :
    (nnRealStepStieltjes a).measure = 0 := by
  have hconst : nnRealStepStieltjes a = StieltjesFunction.const ℝ≥0 0 := by
    ext t; simp [not_lt.mpr ha]
  rw [hconst, StieltjesFunction.measure_const]

/-- For `0 < a`, `nnRealStepStieltjes a` generates the Dirac measure at `a.toNNReal`. -/
theorem nnRealStepStieltjes_measure_of_pos {a : ℝ} (ha : 0 < a) :
    (nnRealStepStieltjes a).measure = Measure.dirac a.toNNReal := by
  refine ext_measure_nnreal_of_Iic (fun t ↦ by
    rw [stieltjes_measure_Iic]; exact ENNReal.ofReal_lt_top) fun t ↦ ?_
  rw [stieltjes_measure_Iic, Measure.dirac_apply' a.toNNReal measurableSet_Iic,
    nnRealStepStieltjes_apply, nnRealStepStieltjes_apply]
  have h0 : ¬ (0 < a ∧ a ≤ ((0 : ℝ≥0) : ℝ)) := fun h ↦ not_lt_of_ge h.2 (by simpa using ha)
  simp only [h0, ↓reduceIte, sub_zero, indicator_apply, mem_Iic]
  by_cases hle : a ≤ (t : ℝ)
  · have hle' : a.toNNReal ≤ t := by rwa [← NNReal.coe_le_coe, Real.coe_toNNReal a ha.le]
    simp [ha, hle, hle']
  · have hle' : ¬ a.toNNReal ≤ t := by rwa [← NNReal.coe_le_coe, Real.coe_toNNReal a ha.le]
    simp [hle, hle']

/-- `nnRealIdStieltjes.measure` equals the pullback of Lebesgue measure along `(↑) : ℝ≥0 → ℝ`. -/
theorem nnRealIdStieltjes_measure_eq_comap :
    nnRealIdStieltjes.measure = Measure.comap ((↑) : ℝ≥0 → ℝ) volume := by
  refine ext_measure_nnreal_of_Iic (fun t ↦ by
    rw [stieltjes_measure_Iic]; exact ENNReal.ofReal_lt_top) fun t ↦ ?_
  rw [stieltjes_measure_Iic, nnRealIdStieltjes_apply, nnRealIdStieltjes_apply, NNReal.coe_zero,
    sub_zero, (NNReal.isClosedEmbedding_coe.measurableEmbedding).comap_apply]
  have himg : ((↑) : ℝ≥0 → ℝ) '' Iic t = Icc (0 : ℝ) (t : ℝ) := by
    ext x
    simp only [mem_image, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
    · rintro ⟨h0, ht⟩; exact ⟨⟨x, h0⟩, NNReal.coe_le_coe.mp ht, rfl⟩
  rw [himg, Real.volume_Icc, sub_zero]

/-- **Canonical deterministic occupation-density identity**: on any measurable space `(Ω, P)`, the
linear trajectory `X t ω = (t : ℝ)` with Lebesgue clock `nnRealIdStieltjes` and Heaviside local
time `nnRealStepStieltjes` satisfies `HasOccupationDensity`. -/
theorem hasOccupationDensity_linear {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    HasOccupationDensity P (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ))
      (fun _ ↦ nnRealIdStieltjes) (fun _ a ↦ nnRealStepStieltjes a) := by
  refine .of_forall fun _ g hg t ↦ ?_
  have hrhs_eval (a : ℝ) :
      ∫⁻ s in Icc 0 t, g (s, a) ∂(nnRealStepStieltjes a).measure =
        (Ioc (0 : ℝ) (t : ℝ)).indicator (fun x ↦ g (x.toNNReal, x)) a := by
    by_cases ha : 0 < a
    · have hmeas : Measurable ((Icc 0 t).indicator (fun s : ℝ≥0 ↦ g (s, a))) :=
        (hg.comp (measurable_id.prodMk measurable_const)).indicator measurableSet_Icc
      rw [← lintegral_indicator measurableSet_Icc, nnRealStepStieltjes_measure_of_pos ha,
        lintegral_dirac' _ hmeas]
      by_cases hat : a ≤ (t : ℝ)
      · have hmem : a.toNNReal ∈ Icc 0 t :=
          ⟨zero_le, by rwa [← NNReal.coe_le_coe, Real.coe_toNNReal a ha.le]⟩
        simp [hmem, ha, hat]
      · have hnot : a.toNNReal ∉ Icc 0 t := fun h ↦
          hat (by simpa [Real.coe_toNNReal a ha.le] using NNReal.coe_le_coe.mpr h.2)
        simp [hnot, hat]
    · rw [nnRealStepStieltjes_measure_of_nonpos (not_lt.mp ha), Measure.restrict_zero,
        lintegral_zero_measure]
      have hnot : a ∉ Ioc (0 : ℝ) (t : ℝ) := fun h ↦ ha h.1
      simp [hnot]
  simp_rw [hrhs_eval]
  rw [lintegral_indicator measurableSet_Ioc, ← stieltjes_restrict_Ioc_eq_Icc,
    nnRealIdStieltjes_measure_eq_comap]
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ)
      ((Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Ioc 0 t)) =
      volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
      Measure.restrict_apply (hs.preimage NNReal.continuous_coe.measurable),
      Measure.restrict_apply hs,
      (NNReal.isClosedEmbedding_coe.measurableEmbedding).comap_apply]
    congr 1
    ext x
    simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioc]
    constructor
    · rintro ⟨r, ⟨hrx, hr0, hrt⟩, rfl⟩
      exact ⟨hrx, NNReal.coe_pos.mpr hr0, NNReal.coe_le_coe.mpr hrt⟩
    · rintro ⟨hxs, hx0, hxt⟩
      exact ⟨⟨x, hx0.le⟩, ⟨hxs, NNReal.coe_pos.mp hx0, NNReal.coe_le_coe.mp hxt⟩, rfl⟩
  rw [← hmap, lintegral_map (f := fun x : ℝ ↦ g (x.toNNReal, x))
    (hg.comp (measurable_real_toNNReal.prodMk measurable_id)) NNReal.continuous_coe.measurable]
  exact lintegral_congr fun s ↦ by simp

/-- **Positive `[Nontrivial]` witness for `HasOccupationDensity`**: on the nontrivial probability
space `(Bool, Measure.dirac true)`, `X t ω = (t : ℝ)` satisfies `HasOccupationDensity` with
nonzero clock `nnRealIdStieltjes` and nonzero local time `nnRealStepStieltjes`. -/
theorem exists_nontrivial_hasOccupationDensity :
    Nontrivial Bool ∧
      ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
        (X : ℝ≥0 → Bool → ℝ) (QV : Bool → StieltjesFunction ℝ≥0)
        (L : Bool → ℝ → StieltjesFunction ℝ≥0),
        HasOccupationDensity P X QV L ∧ QV true 1 = 1 ∧ L true 1 1 = 1 :=
  ⟨inferInstance, Measure.dirac true, inferInstance,
    fun t _ ↦ (t : ℝ), fun _ ↦ nnRealIdStieltjes, fun _ a ↦ nnRealStepStieltjes a,
    hasOccupationDensity_linear _, by simp, by simp⟩

/-- **Negative `[Nontrivial]` witness for `HasOccupationDensity`**: on `(Bool, Measure.dirac true)`,
`X t ω = (t : ℝ)` with nonzero clock `nnRealIdStieltjes` and identically zero local time
`StieltjesFunction.const ℝ≥0 0` does NOT satisfy `HasOccupationDensity`. -/
theorem exists_nontrivial_not_hasOccupationDensity :
    Nontrivial Bool ∧
      ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
        (X : ℝ≥0 → Bool → ℝ) (QV : Bool → StieltjesFunction ℝ≥0)
        (L : Bool → ℝ → StieltjesFunction ℝ≥0),
        ¬ HasOccupationDensity P X QV L := by
  refine ⟨inferInstance, Measure.dirac true, inferInstance,
    fun t _ ↦ (t : ℝ), fun _ ↦ nnRealIdStieltjes, fun _ _ ↦ StieltjesFunction.const ℝ≥0 0, ?_⟩
  intro hocc
  rw [hasOccupationDensity_iff, ae_dirac_iff (by trivial)] at hocc
  have h1 := hocc (fun _ ↦ 1) measurable_const 1
  simp only [StieltjesFunction.measure_const, Measure.restrict_zero, lintegral_zero_measure] at h1
  simp only [lintegral_const, Measure.restrict_apply_univ, stieltjes_measure_Icc_zero,
    nnRealIdStieltjes_apply, NNReal.coe_one, NNReal.coe_zero, sub_zero, ENNReal.ofReal_one,
    one_mul, zero_mul] at h1
  exact one_ne_zero h1

end Witnesses

end ProbabilityTheory

end
