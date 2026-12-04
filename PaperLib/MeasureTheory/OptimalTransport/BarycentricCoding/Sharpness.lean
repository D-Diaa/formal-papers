module

public import PaperLib.MeasureTheory.OptimalTransport.BarycentricCoding.Basic

/-!
# Base Regimes and Sharpness for Wasserstein Barycentric Coding

This module establishes unconditional barycentric coding characterizations in the base regimes
$d = 0$ and $m = 1$, together with an explicit discrete counterexample in $\mathbb{R}^2$ showing
that the converse implication
`w ⬝ᵥ (barycentricGramMatrix μ D *ᵥ w) = 0 → IsWassersteinBarycenter D w μ` fails when absolute
continuity and open-convex support regularity are dropped. All results are proved under standard
Lean axioms.

## Main results

* `PaperLib.MeasureTheory.isWassersteinBarycenter_iff_quadraticForm_eq_zero_of_dim_zero`:
  unconditional characterization in zero ambient dimension (`d = 0`).
* `PaperLib.MeasureTheory.isWassersteinBarycenter_iff_quadraticForm_eq_zero_of_one_atom`:
  unconditional characterization for single-atom dictionaries (`m = 1`).
* `PaperLib.MeasureTheory.exists_not_isWassersteinBarycenter_of_quadraticForm_eq_zero_without_ac`:
  explicit discrete counterexample in $\mathbb{R}^2$ showing that `w ⬝ᵥ (G *ᵥ w) = 0` does not
  imply `MeasureTheory.IsWassersteinBarycenter D w μ` when absolute continuity fails.

## References

* M. Agueh and G. Carlier, *Barycenters in the Wasserstein space* (2011), SIAM Journal on
  Mathematical Analysis 43(2), 904-924, Sections 2-3, doi:10.1137/100805741, MR2801182.
* C. Villani, *Optimal Transport: Old and New* (2009), Springer-Verlag, Berlin-Heidelberg, Chapters
  5-6, doi:10.1007/978-3-540-71050-9, ISBN 978-3-540-71049-3.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians: Calculus of Variations, PDEs, and
  Modeling* (2015), Birkhäuser, Cham, Chapters 1-2, 5, doi:10.1007/978-3-319-20828-2, ISBN
  978-3-319-20827-5.

## Tags

optimal transport, Wasserstein barycenter, barycentric coding, Brenier map, sharpness
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal

namespace PaperLib.MeasureTheory

/-! ### 1. Unconditional Base Regimes ($d = 0$ and $m = 1$) -/

section BaseRegimes

private theorem eq_dirac_zero_dim_zero
    (ν : Measure (EuclideanSpace ℝ (Fin 0))) [IsProbabilityMeasure ν] :
    ν = Measure.dirac (0 : EuclideanSpace ℝ (Fin 0)) := by
  ext s _
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ s
  · have hs : s = Set.univ := Set.eq_univ_iff_forall.2 fun x ↦ by
      have hx : x = 0 := by ext i; exact Fin.elim0 i
      rwa [hx]
    rw [hs, measure_univ, measure_univ]
  · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ by
      have hx0 : x = 0 := by ext i; exact Fin.elim0 i
      exact h0 (hx0 ▸ hx)
    rw [hs, measure_empty, Measure.dirac_apply' 0 MeasurableSet.empty, Set.indicator_empty]

/-- **Unconditional barycentric coding characterization in dimension `d = 0`.** On
`EuclideanSpace ℝ (Fin 0)`, every probability measure equals `Measure.dirac 0` and the barycentric
Gram matrix vanishes identically, so `IsWassersteinBarycenter D w μ` and
`dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0` both hold unconditionally for any simplex
weight vector `w`. -/
theorem isWassersteinBarycenter_iff_quadraticForm_eq_zero_of_dim_zero
    (m : ℕ)
    (D : Fin m → Measure (EuclideanSpace ℝ (Fin 0)))
    (μ : Measure (EuclideanSpace ℝ (Fin 0)))
    [IsProbabilityMeasure μ]
    (hD : ∀ j, IsProbabilityMeasure (D j))
    {w : Fin m → ℝ} (hw : IsSimplexWeight w) :
    IsWassersteinBarycenter D w μ ↔
      dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0 := by
  have hμ_dirac : μ = Measure.dirac 0 := eq_dirac_zero_dim_zero μ
  have hD_dirac : ∀ j, D j = Measure.dirac 0 := fun j ↦
    @eq_dirac_zero_dim_zero (D j) (hD j)
  have hμ2 : HasFiniteMoment 2 μ := hμ_dirac ▸ hasFiniteMoment_dirac 2 0
  have hD2 : ∀ j, HasFiniteMoment 2 (D j) := fun j ↦
    (hD_dirac j).symm ▸ hasFiniteMoment_dirac 2 0
  have hbary : IsWassersteinBarycenter D w μ := by
    refine isWassersteinBarycenter_iff.2
      ⟨hw, ‹_›, hμ2, fun j ↦ ⟨hD j, hD2 j⟩, fun ν (hν : IsProbabilityMeasure ν) ↦ ?_⟩
    have hν_eq : ν = μ := (eq_dirac_zero_dim_zero ν).trans hμ_dirac.symm
    change ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 μ (D j) ^ (2 : ℝ) ≤
      ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 ν (D j) ^ (2 : ℝ)
    rw [hν_eq]
  have hgram : dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0 := by
    have hG : barycentricGramMatrix μ D = 0 := by
      ext j l
      rw [barycentricGramMatrix_apply]
      have hzero : ∀ x : EuclideanSpace ℝ (Fin 0),
          inner ℝ (brenierMap μ (D j) x - x) (brenierMap μ (D l) x - x) = 0 := by
        intro x
        have hx : brenierMap μ (D j) x - x = 0 := by ext i; exact Fin.elim0 i
        rw [hx, inner_zero_left]
      simp_rw [hzero, integral_zero]
      rfl
    rw [hG, Matrix.zero_mulVec, dotProduct_zero]
  exact iff_of_true hbary hgram

/-- **Unconditional barycentric coding characterization for a single-atom dictionary (`m = 1`).**
When `m = 1` and `μ` is an absolutely continuous probability measure with finite second moment,
every simplex weight vector `w : Fin 1 → ℝ` satisfies `w 0 = 1`, and both
`IsWassersteinBarycenter D w μ` and `dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0` are
equivalent to `μ = D 0`, without any support, density-bound, or Hölder regularity assumptions. -/
theorem isWassersteinBarycenter_iff_quadraticForm_eq_zero_of_one_atom
    (d : ℕ)
    (D : Fin 1 → Measure (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ]
    (hμac : μ ≪ volume)
    (hμ2 : HasFiniteMoment 2 μ)
    (hD : IsProbabilityMeasure (D 0) ∧ HasFiniteMoment 2 (D 0))
    {w : Fin 1 → ℝ} (hw : IsSimplexWeight w) :
    IsWassersteinBarycenter D w μ ↔
      dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0 := by
  have hw0 : w 0 = 1 := by
    simpa [Fin.sum_univ_one] using hw.sum_eq_one
  have hD_all : ∀ j : Fin 1, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j) :=
    Fin.forall_fin_one.2 hD
  have hbary_iff : IsWassersteinBarycenter D w μ ↔ μ = D 0 :=
    isWassersteinBarycenter_single hD_all hw (j₀ := 0) hw0
  have hquad_eq : dotProduct w ((barycentricGramMatrix μ D).mulVec w) =
      (wassersteinEDist 2 μ (D 0)).toReal ^ 2 := by
    rw [dotProduct_mulVec_barycentricGramMatrix_eq hμac hμ2 hD_all w]
    simp only [Fin.sum_univ_one, hw0, one_smul]
    exact integral_norm_brenierMap_sub_sq hμac hμ2 hD.1 hD.2
  have hquad_iff : dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0 ↔ μ = D 0 := by
    rw [hquad_eq, sq_eq_zero_iff]
    have hDj := hD.1
    have hfin : wassersteinEDist 2 μ (D 0) ≠ ∞ :=
      (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist hμ2).1 hD.2
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left hfin]
    exact ⟨fun h0 ↦ eq_of_wassersteinEDist_eq_zero two_ne_zero μ (D 0) h0,
      fun heq ↦ heq ▸ wassersteinEDist_self 2 μ⟩
  exact hbary_iff.trans hquad_iff.symm

end BaseRegimes

/-! ### 2. Discrete Sharpness Witness in $\mathbb{R}^2$ -/

section SharpnessWitness

private noncomputable def twoPointLaw {E : Type*} [MeasurableSpace E] (a b : E) : Measure E :=
  ENNReal.ofReal (1 / 2) • Measure.dirac a + ENNReal.ofReal (1 / 2) • Measure.dirac b

private theorem ofReal_half_mul_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (1 / 2) * ENNReal.ofReal a + ENNReal.ofReal (1 / 2) * ENNReal.ofReal b =
      ENNReal.ofReal ((1 / 2) * a + (1 / 2) * b) := by
  rw [← ENNReal.ofReal_mul (p := 1 / 2) (by norm_num),
    ← ENNReal.ofReal_mul (p := 1 / 2) (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

private theorem not_half_mul_add_le_two_of_gt {a : ℝ} {b : ℝ≥0∞}
    (ha : 2 < a) (hb : ENNReal.ofReal 2 ≤ b)
    (hle : ENNReal.ofReal (1 / 2) * ENNReal.ofReal a + ENNReal.ofReal (1 / 2) * b ≤
      ENNReal.ofReal 2) : False := by
  have h1 : ENNReal.ofReal (1 / 2) * ENNReal.ofReal a +
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal 2 ≤ ENNReal.ofReal 2 :=
    (add_le_add_right (mul_le_mul_right hb _) _).trans hle
  have h2 : ENNReal.ofReal 2 < ENNReal.ofReal (1 / 2) * ENNReal.ofReal a +
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal 2 := by
    rw [ofReal_half_mul_add (by linarith) (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  exact h2.not_ge h1

private theorem isProbabilityMeasure_twoPointLaw {E : Type*} [MeasurableSpace E] (a b : E) :
    IsProbabilityMeasure (twoPointLaw a b) := by
  refine ⟨?_⟩
  rw [twoPointLaw, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem twoPointLaw_compl_eq_zero {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (a b : E) :
    twoPointLaw a b ({a, b} : Set E)ᶜ = 0 := by
  have hs : MeasurableSet ({a, b} : Set E)ᶜ :=
    ((measurableSet_singleton a).union (measurableSet_singleton b)).compl
  have ha : a ∉ ({a, b} : Set E)ᶜ := by simp
  have hb : b ∉ ({a, b} : Set E)ᶜ := by simp
  rw [twoPointLaw, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' a hs, Measure.dirac_apply' b hs,
    Set.indicator_of_notMem ha, Set.indicator_of_notMem hb]
  simp

private theorem hasFiniteMoment_twoPointLaw (a b : EuclideanSpace ℝ (Fin 2)) :
    HasFiniteMoment 2 (twoPointLaw a b) := by
  have := isProbabilityMeasure_twoPointLaw a b
  refine hasFiniteMoment_of_ae_mem_finset (s := {a, b}) a (ae_iff.2 ?_)
  have hset :
      {y : EuclideanSpace ℝ (Fin 2) | ¬ y ∈ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))} =
        ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
    ext y
    simp
  rw [hset]
  exact twoPointLaw_compl_eq_zero a b

private theorem hasLaw_twoPointLaw {E : Type*} [MeasurableSpace E]
    (a b : E) {T : E → E} (hT : Measurable T) :
    HasLaw T (twoPointLaw (T a) (T b)) (twoPointLaw a b) := by
  refine ⟨hT.aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hT hs, twoPointLaw, twoPointLaw, add_apply, add_apply,
    smul_apply, smul_apply, smul_apply, smul_apply,
    Measure.dirac_apply' a (hT hs), Measure.dirac_apply' b (hT hs),
    Measure.dirac_apply' (T a) hs, Measure.dirac_apply' (T b) hs]
  rfl

private theorem lintegral_twoPointLaw {E : Type*} [MeasurableSpace E]
    (a b : E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂twoPointLaw a b =
      ENNReal.ofReal (1 / 2) * f a + ENNReal.ofReal (1 / 2) * f b := by
  rw [twoPointLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' a hf, lintegral_dirac' b hf, smul_eq_mul, smul_eq_mul]

private theorem integral_twoPointLaw {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (a b : E) (f : E → ℝ) :
    ∫ x, f x ∂twoPointLaw a b = (1 / 2 : ℝ) * f a + (1 / 2 : ℝ) * f b := by
  have ha : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hb : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [twoPointLaw, integral_add_measure ha hb, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num)]
  rfl

private theorem norm_sub_sq_r2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private theorem inner_r2 (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private theorem transportCost_twoPointLaw_ge {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {a₀ a₁ b₀ b₁ : E} {c : E × E → ℝ≥0∞} {m : ℝ≥0∞}
    (hm : ∀ x ∈ ({a₀, a₁} : Set E), ∀ y ∈ ({b₀, b₁} : Set E), m ≤ c (x, y)) :
    m ≤ transportCost c (twoPointLaw a₀ a₁) (twoPointLaw b₀ b₁) := by
  have := isProbabilityMeasure_twoPointLaw a₀ a₁
  refine le_transportCost fun π hπ ↦ ?_
  have hA : MeasurableSet ({a₀, a₁} : Set E) :=
    (measurableSet_singleton a₀).union (measurableSet_singleton a₁)
  have hB : MeasurableSet ({b₀, b₁} : Set E) :=
    (measurableSet_singleton b₀).union (measurableSet_singleton b₁)
  have hfst : ∀ᵐ z ∂π, z.1 ∈ ({a₀, a₁} : Set E) := by
    rw [ae_iff]
    have hpre : {z : E × E | ¬ z.1 ∈ ({a₀, a₁} : Set E)} = Prod.fst ⁻¹' ({a₀, a₁} : Set E)ᶜ := rfl
    rw [hpre, ← Measure.fst_apply hA.compl, hπ.fst_eq, twoPointLaw_compl_eq_zero]
  have hsnd : ∀ᵐ z ∂π, z.2 ∈ ({b₀, b₁} : Set E) := by
    rw [ae_iff]
    have hpre : {z : E × E | ¬ z.2 ∈ ({b₀, b₁} : Set E)} = Prod.snd ⁻¹' ({b₀, b₁} : Set E)ᶜ := rfl
    rw [hpre, ← Measure.snd_apply hB.compl, hπ.snd_eq, twoPointLaw_compl_eq_zero]
  have hae : ∀ᵐ z ∂π, m ≤ c z := by
    filter_upwards [hfst, hsnd] with z hz1 hz2
    exact hm z.1 hz1 z.2 hz2
  calc m = m * π Set.univ := by rw [← hπ.measure_univ_left, measure_univ, mul_one]
    _ = ∫⁻ _, m ∂π := (lintegral_const m).symm
    _ ≤ ∫⁻ z, c z ∂π := lintegral_mono_ae hae

private theorem brenierMap_twoPointLaw_eq
    {x₀ x₁ y₀ y₁ : EuclideanSpace ℝ (Fin 2)}
    (hx_ne : x₀ 0 ≠ x₁ 0)
    (h00 : ‖x₀ - y₀‖ ^ 2 = 4) (h11 : ‖x₁ - y₁‖ ^ 2 = 4)
    (h01 : 4 < ‖x₀ - y₁‖ ^ 2) (h10 : 4 < ‖x₁ - y₀‖ ^ 2) :
    brenierMap (twoPointLaw x₀ x₁) (twoPointLaw y₀ y₁) x₀ = y₀ ∧
      brenierMap (twoPointLaw x₀ x₁) (twoPointLaw y₀ y₁) x₁ = y₁ ∧
      transportCost (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) (twoPointLaw x₀ x₁) (twoPointLaw y₀ y₁) =
          ENNReal.ofReal 2 ∧
      IsKantorovichOptimalTransportMap
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (twoPointLaw x₀ x₁) (twoPointLaw y₀ y₁)
        (brenierMap (twoPointLaw x₀ x₁) (twoPointLaw y₀ y₁)) := by
  let μ := twoPointLaw x₀ x₁
  let ν := twoPointLaw y₀ y₁
  let c : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
  -- Step 1: Lower-bound every transport coupling by `2` and attain it via the deterministic map.
  have hc_ge_two (x y : EuclideanSpace ℝ (Fin 2)) (hx : x = x₀ ∨ x = x₁) (hy : y = y₀ ∨ y = y₁) :
      ENNReal.ofReal 2 ≤ c (x, y) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> linarith
  have hcost_ge : ENNReal.ofReal 2 ≤ transportCost c μ ν :=
    transportCost_twoPointLaw_ge fun x hx y hy ↦ hc_ge_two x y hx hy
  let T₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ if x 0 = x₀ 0 then y₀ else y₁
  have hT₀_meas : Measurable T₀ :=
    Measurable.ite (measurableSet_eq_fun (PiLp.continuous_apply 2 _ 0).measurable measurable_const)
      measurable_const measurable_const
  have hT₀_val₀ : T₀ x₀ = y₀ := ite_eq_left rfl
  have hT₀_val₁ : T₀ x₁ = y₁ := ite_eq_right hx_ne.symm
  have hT₀_law : HasLaw T₀ ν μ := by
    have hlaw := hasLaw_twoPointLaw x₀ x₁ hT₀_meas
    rwa [hT₀_val₀, hT₀_val₁] at hlaw
  have hT₀_cost : transportMapCost c μ T₀ = ENNReal.ofReal 2 := by
    rw [transportMapCost_def,
      lintegral_twoPointLaw x₀ x₁ (f := fun x ↦ c (x, T₀ x)) (by fun_prop),
      hT₀_val₀, hT₀_val₁]
    simp only [c, h00, h11]
    rw [ofReal_half_mul_add (by norm_num) (by norm_num)]
    congr 1
    norm_num
  have hle_cost : transportCost c μ ν ≤ transportMapCost c μ T₀ := by
    rw [transportMapCost_def]
    exact transportCost_le_lintegral_of_hasLaw hT₀_law c
  have hcost_eq : transportCost c μ ν = ENNReal.ofReal 2 :=
    le_antisymm (hle_cost.trans_eq hT₀_cost) hcost_ge
  -- Step 2: Constrain `brenierMap μ ν` on `{x₀, x₁}` into `{y₀, y₁}` via pushforward support.
  have hT₀_opt : IsKantorovichOptimalTransportMap c μ ν T₀ :=
    ⟨hT₀_law, hT₀_cost.trans hcost_eq.symm⟩
  have hb_opt : IsKantorovichOptimalTransportMap c μ ν (brenierMap μ ν) :=
    isKantorovichOptimalTransportMap_brenierMap_of_exists ⟨T₀, hT₀_meas, hT₀_opt⟩
  have hb_meas : Measurable (brenierMap μ ν) := measurable_brenierMap μ ν
  have hb_mem (x : EuclideanSpace ℝ (Fin 2)) (hx : x = x₀ ∨ x = x₁) :
      brenierMap μ ν x = y₀ ∨ brenierMap μ ν x = y₁ := by
    have hB : MeasurableSet ({y₀, y₁} : Set (EuclideanSpace ℝ (Fin 2))) :=
      (measurableSet_singleton y₀).union (measurableSet_singleton y₁)
    have hmap_zero : μ (brenierMap μ ν ⁻¹' ({y₀, y₁} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 := by
      rw [← Measure.map_apply hb_meas hB.compl, hb_opt.map_eq, twoPointLaw_compl_eq_zero]
    by_contra hnot
    have hx_mem : x ∈ brenierMap μ ν ⁻¹' ({y₀, y₁} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
      simpa [Set.mem_preimage, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        using hnot
    have hpre :
        MeasurableSet (brenierMap μ ν ⁻¹' ({y₀, y₁} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) :=
      hb_meas hB.compl
    have hpos :
        (0 : ℝ≥0∞) < μ (brenierMap μ ν ⁻¹' ({y₀, y₁} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) := by
      dsimp only [μ, twoPointLaw] at hpre hx_mem ⊢
      rcases hx with rfl | rfl
      · rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' x hpre,
          Set.indicator_of_mem hx_mem, Pi.one_apply, smul_eq_mul, mul_one]
        exact add_pos_of_pos_of_nonneg (ENNReal.ofReal_pos.2 (by norm_num)) bot_le
      · rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' x hpre,
          Set.indicator_of_mem hx_mem, Pi.one_apply, smul_eq_mul, smul_eq_mul, mul_one]
        exact (ENNReal.ofReal_pos.2 (by norm_num : (0 : ℝ) < 1 / 2)).trans_le le_add_self
    exact hpos.ne' hmap_zero
  -- Step 3: Rule out cross-assignments using strict excess cost.
  have hb_cost : ENNReal.ofReal (1 / 2) * c (x₀, brenierMap μ ν x₀) +
      ENNReal.ofReal (1 / 2) * c (x₁, brenierMap μ ν x₁) = ENNReal.ofReal 2 := by
    rw [← lintegral_twoPointLaw x₀ x₁ (f := fun x ↦ c (x, brenierMap μ ν x)) (by fun_prop),
      ← transportMapCost_def, hb_opt.transportMapCost_eq, hcost_eq]
  have hb0_mem := hb_mem x₀ (Or.inl rfl)
  have hb1_mem := hb_mem x₁ (Or.inr rfl)
  have hb0 : brenierMap μ ν x₀ = y₀ := by
    rcases hb0_mem with h | h
    · exact h
    · exact False.elim <| not_half_mul_add_le_two_of_gt (a := ‖x₀ - y₁‖ ^ 2 / 2)
        (b := c (x₁, brenierMap μ ν x₁)) (by linarith)
        (hc_ge_two x₁ (brenierMap μ ν x₁) (Or.inr rfl) hb1_mem) (by simpa only [h] using hb_cost.le)
  have hb1 : brenierMap μ ν x₁ = y₁ := by
    rcases hb1_mem with h | h
    · exact False.elim <| not_half_mul_add_le_two_of_gt (a := ‖x₁ - y₀‖ ^ 2 / 2)
        (b := c (x₀, brenierMap μ ν x₀)) (by linarith)
        (hc_ge_two x₀ (brenierMap μ ν x₀) (Or.inl rfl) hb0_mem)
        (by simpa only [h, add_comm] using hb_cost.le)
    · exact h
  exact ⟨hb0, hb1, hcost_eq, hb_opt⟩

private theorem wassersteinEDist_sq_eq_two_mul_transportCost
    (σ₁ σ₂ : Measure (EuclideanSpace ℝ (Fin 2))) :
    wassersteinEDist 2 σ₁ σ₂ ^ (2 : ℝ) =
      ENNReal.ofReal 2 *
        transportCost (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) σ₁ σ₂ := by
  have h := wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero ENNReal.ofNat_ne_top
    (μ := σ₁) (ν := σ₂)
  simp only [ENNReal.toReal_ofNat] at h
  rw [h, ← transportCost_const_mul (a := ENNReal.ofReal 2)
    (ENNReal.ofReal_pos.2 zero_lt_two).ne' ENNReal.ofReal_ne_top]
  refine transportCost_congr fun π _ ↦ .of_forall fun z ↦ ?_
  dsimp only
  rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
    Real.rpow_two, ← ENNReal.ofReal_mul (p := 2) zero_le_two]
  congr 1
  ring

private theorem wassersteinEDist_twoPointLaw_le
    {z₀ z₁ w₀ w₁ : EuclideanSpace ℝ (Fin 2)}
    (hz_ne : z₀ 1 ≠ z₁ 1)
    (hd0 : ‖z₀ - w₀‖ ^ 2 = 1 / 4) (hd1 : ‖z₁ - w₁‖ ^ 2 = 1 / 4) :
    wassersteinEDist 2 (twoPointLaw z₀ z₁) (twoPointLaw w₀ w₁) ^ (2 : ℝ) ≤
      ENNReal.ofReal (1 / 4) := by
  let c : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
  let S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ if z 1 = z₀ 1 then w₀ else w₁
  have hS_meas : Measurable S :=
    Measurable.ite (measurableSet_eq_fun (PiLp.continuous_apply 2 _ 1).measurable measurable_const)
      measurable_const measurable_const
  have hS_val₀ : S z₀ = w₀ := ite_eq_left rfl
  have hS_val₁ : S z₁ = w₁ := ite_eq_right hz_ne.symm
  have hS_law : HasLaw S (twoPointLaw w₀ w₁) (twoPointLaw z₀ z₁) := by
    have hlaw := hasLaw_twoPointLaw z₀ z₁ hS_meas
    rwa [hS_val₀, hS_val₁] at hlaw
  rw [wassersteinEDist_sq_eq_two_mul_transportCost]
  have hle := transportCost_le_lintegral_of_hasLaw hS_law c
  rw [lintegral_twoPointLaw z₀ z₁ (f := fun x ↦ c (x, S x)) (by fun_prop),
    hS_val₀, hS_val₁] at hle
  calc ENNReal.ofReal 2 * transportCost c (twoPointLaw z₀ z₁) (twoPointLaw w₀ w₁)
      ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * c (z₀, w₀) +
          ENNReal.ofReal (1 / 2) * c (z₁, w₁)) :=
        mul_le_mul_right hle (ENNReal.ofReal 2)
    _ = ENNReal.ofReal (1 / 4) := by
        simp only [c, hd0, hd1]
        rw [ofReal_half_mul_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_mul (p := 2) (by norm_num)]
        congr 1
        norm_num

/-- **Sharpness of regularity and absolute continuity.** There exist a dictionary
`D : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2))`, a discrete probability measure `μ` with finite
second moment (failing absolute continuity), and a simplex weight vector `w : Fin 2 → ℝ` such that
each pair `(μ, D j)` admits a genuine quadratic Kantorovich optimal transport map realized by
`brenierMap μ (D j)`, the barycentric Gram matrix `barycentricGramMatrix μ D` is nonzero and
satisfies `dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0`, yet `μ` is not a quadratic
Wasserstein barycenter of `D` with weights `w`. -/
theorem exists_not_isWassersteinBarycenter_of_quadraticForm_eq_zero_without_ac :
    ∃ (D : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2)))
      (μ : Measure (EuclideanSpace ℝ (Fin 2)))
      (w : Fin 2 → ℝ),
      IsSimplexWeight w ∧
      IsProbabilityMeasure μ ∧
      HasFiniteMoment 2 μ ∧
      (∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j)) ∧
      (∀ j, IsKantorovichOptimalTransportMap
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        μ (D j) (brenierMap μ (D j))) ∧
      barycentricGramMatrix μ D ≠ 0 ∧
      dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0 ∧
      ¬ IsWassersteinBarycenter D w μ := by
  -- Step 1: Define the two-point discrete measures and equal simplex weights in `ℝ^2`.
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[-(1 / 2), 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
  let y₀₀ : EuclideanSpace ℝ (Fin 2) := !₂[-(1 / 2), 2]
  let y₀₁ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, -2]
  let y₁₀ : EuclideanSpace ℝ (Fin 2) := !₂[-(1 / 2), -2]
  let y₁₁ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 2]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := twoPointLaw x₀ x₁
  let D : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2)) :=
    ![twoPointLaw y₀₀ y₀₁, twoPointLaw y₁₀ y₁₁]
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hw : IsSimplexWeight w := by
    refine isSimplexWeight_iff.2 ⟨Fin.forall_fin_two.2 ⟨by norm_num [w], by norm_num [w]⟩, ?_⟩
    simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hμprob : IsProbabilityMeasure μ := isProbabilityMeasure_twoPointLaw x₀ x₁
  have hμ2 : HasFiniteMoment 2 μ := hasFiniteMoment_twoPointLaw x₀ x₁
  have hD : ∀ j, IsProbabilityMeasure (D j) ∧ HasFiniteMoment 2 (D j) :=
    Fin.forall_fin_two.2
      ⟨⟨isProbabilityMeasure_twoPointLaw y₀₀ y₀₁, hasFiniteMoment_twoPointLaw y₀₀ y₀₁⟩,
       ⟨isProbabilityMeasure_twoPointLaw y₁₀ y₁₁, hasFiniteMoment_twoPointLaw y₁₀ y₁₁⟩⟩
  -- Step 2: Identify the unique Brenier optimal maps and evaluate the barycentric Gram matrix.
  have hx_ne : x₀ 0 ≠ x₁ 0 := by norm_num [x₀, x₁]
  have hb0 := brenierMap_twoPointLaw_eq (x₀ := x₀) (x₁ := x₁) (y₀ := y₀₀) (y₁ := y₀₁) hx_ne
    (by rw [norm_sub_sq_r2]; norm_num [x₀, y₀₀])
    (by rw [norm_sub_sq_r2]; norm_num [x₁, y₀₁])
    (by rw [norm_sub_sq_r2]; norm_num [x₀, y₀₁])
    (by rw [norm_sub_sq_r2]; norm_num [x₁, y₀₀])
  have hb1 := brenierMap_twoPointLaw_eq (x₀ := x₀) (x₁ := x₁) (y₀ := y₁₀) (y₁ := y₁₁) hx_ne
    (by rw [norm_sub_sq_r2]; norm_num [x₀, y₁₀])
    (by rw [norm_sub_sq_r2]; norm_num [x₁, y₁₁])
    (by rw [norm_sub_sq_r2]; norm_num [x₀, y₁₁])
    (by rw [norm_sub_sq_r2]; norm_num [x₁, y₁₀])
  have hopt : ∀ j, IsKantorovichOptimalTransportMap
      (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      μ (D j) (brenierMap μ (D j)) :=
    Fin.forall_fin_two.2 ⟨hb0.2.2.2, hb1.2.2.2⟩
  have hT0_x0 : brenierMap μ (D 0) x₀ = y₀₀ := hb0.1
  have hT0_x1 : brenierMap μ (D 0) x₁ = y₀₁ := hb0.2.1
  have hT1_x0 : brenierMap μ (D 1) x₀ = y₁₀ := hb1.1
  have hT1_x1 : brenierMap μ (D 1) x₁ = y₁₁ := hb1.2.1
  have hG00 : barycentricGramMatrix μ D 0 0 = 4 := by
    rw [barycentricGramMatrix_apply, integral_twoPointLaw x₀ x₁]
    simp_rw [inner_r2]
    rw [hT0_x0, hT0_x1]
    simp only [PiLp.sub_apply, x₀, x₁, y₀₀, y₀₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hG01 : barycentricGramMatrix μ D 0 1 = -4 := by
    rw [barycentricGramMatrix_apply, integral_twoPointLaw x₀ x₁]
    simp_rw [inner_r2]
    rw [hT0_x0, hT0_x1, hT1_x0, hT1_x1]
    simp only [PiLp.sub_apply, x₀, x₁, y₀₀, y₀₁, y₁₀, y₁₁, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hG10 : barycentricGramMatrix μ D 1 0 = -4 := by
    rw [← Matrix.transpose_apply (barycentricGramMatrix μ D) 0 1,
      barycentricGramMatrix_isSymm μ D, hG01]
  have hG11 : barycentricGramMatrix μ D 1 1 = 4 := by
    rw [barycentricGramMatrix_apply, integral_twoPointLaw x₀ x₁]
    simp_rw [inner_r2]
    rw [hT1_x0, hT1_x1]
    simp only [PiLp.sub_apply, x₀, x₁, y₁₀, y₁₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hG_ne : barycentricGramMatrix μ D ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [hG00, Matrix.zero_apply] at h00
    norm_num at h00
  have hquad : dotProduct w ((barycentricGramMatrix μ D).mulVec w) = 0 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, w, hG00, hG01, hG10, hG11]
    norm_num
  -- Step 3: Show `μ` is strictly beaten by the competitor `ν = (1/2) δ_(0,2) + (1/2) δ_(0,-2)`.
  refine ⟨D, μ, w, hw, hμprob, hμ2, hD, hopt, hG_ne, hquad, fun hbary ↦ ?_⟩
  let z₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
  let z₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, -2]
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := twoPointLaw z₀ z₁
  have hνprob : IsProbabilityMeasure ν := isProbabilityMeasure_twoPointLaw z₀ z₁
  have hmin := hbary.isMinOn hνprob
  let c : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
  have hWμ0 : wassersteinEDist 2 μ (D 0) ^ (2 : ℝ) = ENNReal.ofReal 4 := by
    rw [wassersteinEDist_sq_eq_two_mul_transportCost]
    change ENNReal.ofReal 2 * transportCost c μ (twoPointLaw y₀₀ y₀₁) = ENNReal.ofReal 4
    rw [hb0.2.2.1, ← ENNReal.ofReal_mul (p := 2) (by norm_num)]
    norm_num
  have hWμ1 : wassersteinEDist 2 μ (D 1) ^ (2 : ℝ) = ENNReal.ofReal 4 := by
    rw [wassersteinEDist_sq_eq_two_mul_transportCost]
    change ENNReal.ofReal 2 * transportCost c μ (twoPointLaw y₁₀ y₁₁) = ENNReal.ofReal 4
    rw [hb1.2.2.1, ← ENNReal.ofReal_mul (p := 2) (by norm_num)]
    norm_num
  have hz_ne : z₀ 1 ≠ z₁ 1 := by norm_num [z₀, z₁]
  have hWν0 : wassersteinEDist 2 ν (D 0) ^ (2 : ℝ) ≤ ENNReal.ofReal (1 / 4) := by
    change wassersteinEDist 2 (twoPointLaw z₀ z₁) (twoPointLaw y₀₀ y₀₁) ^ (2 : ℝ) ≤
      ENNReal.ofReal (1 / 4)
    exact wassersteinEDist_twoPointLaw_le hz_ne
      (by rw [norm_sub_sq_r2]; norm_num [z₀, y₀₀])
      (by rw [norm_sub_sq_r2]; norm_num [z₁, y₀₁])
  have hWν1 : wassersteinEDist 2 ν (D 1) ^ (2 : ℝ) ≤ ENNReal.ofReal (1 / 4) := by
    have hcomm : D 1 = twoPointLaw y₁₁ y₁₀ := add_comm _ _
    rw [hcomm]
    exact wassersteinEDist_twoPointLaw_le hz_ne
      (by rw [norm_sub_sq_r2]; norm_num [z₀, y₁₁])
      (by rw [norm_sub_sq_r2]; norm_num [z₁, y₁₀])
  have h_lhs :
      (∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 μ (D j) ^ (2 : ℝ)) = ENNReal.ofReal 4 := by
    rw [Fin.sum_univ_two]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, hWμ0, hWμ1]
    rw [ofReal_half_mul_add (by norm_num) (by norm_num)]
    congr 1
    norm_num
  have h_rhs :
      (∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 ν (D j) ^ (2 : ℝ)) ≤
        ENNReal.ofReal (1 / 4) := by
    rw [Fin.sum_univ_two]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc ENNReal.ofReal (1 / 2) * wassersteinEDist 2 ν (D 0) ^ (2 : ℝ) +
          ENNReal.ofReal (1 / 2) * wassersteinEDist 2 ν (D 1) ^ (2 : ℝ)
        ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 4) +
            ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 4) := by
          gcongr
      _ = ENNReal.ofReal (1 / 4) := by
          rw [ofReal_half_mul_add (by norm_num) (by norm_num)]
          congr 1
          norm_num
  have h_absurd : ENNReal.ofReal 4 ≤ ENNReal.ofReal (1 / 4) := by
    calc ENNReal.ofReal 4
        = ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 μ (D j) ^ (2 : ℝ) := h_lhs.symm
      _ ≤ ∑ j, ENNReal.ofReal (w j) * wassersteinEDist 2 ν (D j) ^ (2 : ℝ) := hmin
      _ ≤ ENNReal.ofReal (1 / 4) := h_rhs
  exact absurd ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h_absurd) (by norm_num)

end SharpnessWitness

end PaperLib.MeasureTheory
