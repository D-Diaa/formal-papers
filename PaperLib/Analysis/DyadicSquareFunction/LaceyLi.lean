module

public import PaperLib.Analysis.DyadicSquareFunction.Orthogonality
import PaperLib.Analysis.DyadicSquareFunction.SparseDomination
import PaperLib.Analysis.DyadicSquareFunction.SparseTwoWeight

/-!
# The Lacey–Li Quantitative Two-Weight Estimate for the Dyadic Square Function

This module proves the Lacey–Li quantitative two-weight upper bound for the dyadic square function
(`Lacey--Li 2016, Theorem 1.2`) unconditionally from standard Lean axioms, together with
characteristic positivity bounds and weighted $L^p$ interfaces on $\mathbb{R}^d$ (`Fin d → ℝ`) and
$\mathbb{R}$.

## Mathematical statement

Let $d \ge 1$, $1 < p < \infty$, and let $Q_0$ be either $\mathbb{R}^d$ or a dyadic cube in
$\mathbb{R}^d$, with $\mathcal{D}(Q_0)$ (`MeasureTheory.dyadicSubcubes Q₀`) the family of dyadic
subcubes of $Q_0$. For weights $w, \sigma$ on $Q_0$ relative to $\mathcal{D}(Q_0)$ and any
$f \in L^p(Q_0, \sigma)$,

$$\|S_{Q_0}(f \sigma)\|_{L^p(Q_0, w)} \le C_{p, d} \, [w, \sigma]_{A_p, \mathcal{D}(Q_0)}^{1 / p}
  \Phi_p\bigl([w]_{A_\infty, \mathcal{D}(Q_0)}, [\sigma]_{A_\infty, \mathcal{D}(Q_0)}\bigr)
  \|f\|_{L^p(Q_0, \sigma)},$$

where $\Phi_p(u, v) = v^{1 / p}$ for $1 < p \le 2$ and
$\Phi_p(u, v) = u^{1 / 2 - 1 / p} + v^{1 / p}$ for $p > 2$.

## Main declarations

* `MeasureTheory.allHalfOpenCubes`, `MeasureTheory.allHalfOpenCubes_def`,
  `MeasureTheory.mem_allHalfOpenCubes_iff`, `MeasureTheory.exists_mem_allHalfOpenCubes`,
  `MeasureTheory.exists_notMem_allHalfOpenCubes`,
  `MeasureTheory.dyadicSubcubes_subset_allHalfOpenCubes`,
  `MeasureTheory.dyadicSubcubes_nonempty`.
* `MeasureTheory.integrableOn_mul_of_memWeightedLp`,
  `MeasureTheory.isLocallyCubeIntegrable_mul_of_memWeightedLp`,
  `MeasureTheory.eDyadicSquareFunction_eq_zero_of_ae_eq_zero`.
* `MeasureTheory.zero_lt_eRealJointApChar_dyadicSubcubes`,
  `MeasureTheory.one_le_eRealFujiiWilsonChar_dyadicSubcubes`,
  `MeasureTheory.zero_lt_eRealJointApChar_allHalfOpenCubes`,
  `MeasureTheory.one_le_eRealFujiiWilsonChar_allHalfOpenCubes`: strict positivity and `1 ≤` lower
  bounds for dyadic and Euclidean cube two-weight characteristics.
* `MeasureTheory.laceyLi_dyadicSquareFunction_twoWeight_bound`: Lacey–Li quantitative two-weight
  estimate for the dyadic square function (`Lacey--Li 2016, Theorem 1.2`).
* `MeasureTheory.eWeightedLpNorm_dyadicSquareFunction_twoWeight_bound`,
  `MeasureTheory.eWeightedLpNorm_dyadicSquareFunction_allHalfOpenCubes_bound`,
  `MeasureTheory.eWeightedLpNorm_dyadicSquareFunction_twoWeight_ofReal_bound`,
  `MeasureTheory.memWeightedLp_dyadicSquareFunction_twoWeight`,
  `MeasureTheory.weightedLpNorm_dyadicSquareFunction_twoWeight_le`,
  `MeasureTheory.eWeightedLpNorm_dyadicSquareFunction1D_twoWeight_bound`:
  weighted $L^p$ interfaces in `ℝ≥0∞`, real-valued, Euclidean-cube, and 1D forms.
-/

@[expose] public section

open Filter MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal Topology

namespace MeasureTheory

/-! ### 1. Cube Families, Weighted Integrability, and Characteristic Bounds (under standard Lean
  axioms) -/

section CharacteristicBounds

variable {d : ℕ}

/-- The family of all non-degenerate axis-aligned half-open cubes in $\mathbb{R}^d$. -/
def allHalfOpenCubes (d : ℕ) : Set (Set (Fin d → ℝ)) := {Q | IsHalfOpenCube Q}

theorem allHalfOpenCubes_def (d : ℕ) : allHalfOpenCubes d = {Q | IsHalfOpenCube Q} := rfl

@[simp, grind =]
theorem mem_allHalfOpenCubes_iff {Q : Set (Fin d → ℝ)} :
    Q ∈ allHalfOpenCubes d ↔ IsHalfOpenCube Q := Iff.rfl

/-- Positive witness: `allHalfOpenCubes d` is nonempty in every dimension $d$. -/
theorem exists_mem_allHalfOpenCubes (d : ℕ) : ∃ Q : Set (Fin d → ℝ), Q ∈ allHalfOpenCubes d :=
  exists_isHalfOpenCube d

/-- Negative witness: not every subset of $\mathbb{R}^d$ belongs to `allHalfOpenCubes d`. -/
theorem exists_notMem_allHalfOpenCubes (d : ℕ) : ∃ Q : Set (Fin d → ℝ), Q ∉ allHalfOpenCubes d :=
  exists_not_isHalfOpenCube d

/-- Every dyadic subcube of $Q_0$ belongs to `allHalfOpenCubes d`. -/
theorem dyadicSubcubes_subset_allHalfOpenCubes (Q₀ : Set (Fin d → ℝ)) :
    dyadicSubcubes Q₀ ⊆ allHalfOpenCubes d :=
  fun _ hQ ↦ mem_allHalfOpenCubes_iff.mpr (mem_dyadicSubcubes_iff.mp hQ).1.isHalfOpenCube

/-- If $Q_0 = \mathbb{R}^d$ or $Q_0$ is a dyadic cube, then `dyadicSubcubes Q₀` is nonempty. -/
theorem dyadicSubcubes_nonempty {Q₀ : Set (Fin d → ℝ)} (hQ₀ : Q₀ = Set.univ ∨ IsDyadicCube Q₀) :
    (dyadicSubcubes Q₀).Nonempty := by
  rcases hQ₀ with rfl | hdy
  · exact ⟨TauCeti.dyadicCube 0 0, ⟨0, 0, rfl⟩, subset_univ _⟩
  · exact ⟨Q₀, hdy, Subset.rfl⟩

/-- If $\sigma$ is integrable and a.e. positive on $Q \subseteq Q_0$ and $f \in L^p(Q_0, \sigma)$
with $1 < p$, then $f \cdot \sigma$ is Lebesgue integrable on $Q$. -/
theorem integrableOn_mul_of_memWeightedLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Q₀ Q : Set X} (hQQ₀ : Q ⊆ Q₀) {σ f : X → ℝ} {p : ℝ} (hp : 1 < p)
    (hσ_pos : ∀ᵐ x ∂μ.restrict Q₀, 0 < σ x) (hσ_int : IntegrableOn σ Q μ)
    (hf : MemWeightedLp μ Q₀ σ p f) :
    IntegrableOn (fun x ↦ f x * σ x) Q μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set q : ℝ := p / (p - 1)
  have hconj : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨hp, by dsimp [q]; field_simp [hp1.ne']; ring⟩
  have hq0 : 0 < q := hconj.symm.pos
  have hf_meas : AEStronglyMeasurable f (μ.restrict Q) :=
    hf.1.mono_measure (Measure.restrict_mono hQQ₀ le_rfl)
  have hσ_nn : ∀ᵐ x ∂μ.restrict Q, 0 ≤ σ x :=
    (ae_restrict_of_ae_restrict_of_subset hQQ₀ hσ_pos).mono fun _ hx ↦ hx.le
  refine ⟨hf_meas.mul hσ_int.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have hae : ∀ᵐ x ∂μ.restrict Q,
      ‖f x * σ x‖ₑ =
        (ENNReal.ofReal (|f x| ^ p) * ENNReal.ofReal (σ x)) ^ (1 / p) *
          (ENNReal.ofReal (σ x)) ^ (1 / q) := by
    filter_upwards [hσ_nn] with x hx
    have hpow : ENNReal.ofReal (|f x| ^ p) ^ (1 / p) = ENNReal.ofReal (|f x|) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (one_div_nonneg.mpr hp0.le), ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne',
        Real.rpow_one]
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hx,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), hpow, mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.mpr hp0.le) (one_div_nonneg.mpr hq0.le),
      one_div p, one_div q, hconj.inv_add_inv_eq_one, ENNReal.rpow_one,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
  rw [lintegral_congr_ae hae]
  have hfg := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict Q) hconj
    (((hf_meas.norm.aemeasurable.pow_const p).ennreal_ofReal.mul
      hσ_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal).pow_const (1 / p))
    (hσ_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal.pow_const (1 / q))
  refine hfg.trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · have heq : (∫⁻ x in Q,
        ((ENNReal.ofReal (|f x| ^ p) * ENNReal.ofReal (σ x)) ^ (1 / p)) ^ p ∂μ) ^ (1 / p) =
        eWeightedLpNorm μ Q σ p f := by
      rw [eWeightedLpNorm_apply]; congr 1
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    exact heq.trans_lt ((eWeightedLpNorm_mono_set hQQ₀ σ hp0.le f).trans_lt hf.2)
  · have heq : ∫⁻ x in Q, ((ENNReal.ofReal (σ x)) ^ (1 / q)) ^ q ∂μ =
        ∫⁻ x in Q, ENNReal.ofReal (σ x) ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    rw [heq]
    have hfin : ∫⁻ x in Q, ENNReal.ofReal (σ x) ∂μ < ⊤ := by
      refine (lintegral_mono fun x ↦ ?_).trans_lt hσ_int.2
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hfin.ne

/-- If $\sigma$ is a weight on $Q_0 \subseteq \mathbb{R}^d$ relative to `allHalfOpenCubes d` and
$f \in L^p(Q_0, \sigma)$ ($1 < p$), then $f \cdot \sigma$ is locally cube-integrable on $Q_0$. -/
theorem isLocallyCubeIntegrable_mul_of_memWeightedLp {Q₀ : Set (Fin d → ℝ)} {σ f : (Fin d → ℝ) → ℝ}
    {p : ℝ} (hp : 1 < p) (hσ : IsWeightOn volume (allHalfOpenCubes d) Q₀ σ)
    (hf : MemWeightedLp volume Q₀ σ p f) :
    IsLocallyCubeIntegrable Q₀ (fun x ↦ f x * σ x) :=
  fun _ hQ hQQ₀ ↦ integrableOn_mul_of_memWeightedLp hQQ₀ hp hσ.ae_pos
    (hσ.integrableOn hQ hQQ₀) hf

/-- If $g = 0$ Lebesgue-a.e. on $Q_0$, then `eDyadicSquareFunction Q₀ g` vanishes everywhere. -/
theorem eDyadicSquareFunction_eq_zero_of_ae_eq_zero {Q₀ : Set (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
    (hg : g =ᵐ[volume.restrict Q₀] 0) (x : Fin d → ℝ) :
    eDyadicSquareFunction Q₀ g x = 0 := by
  classical
  rw [eDyadicSquareFunction_def]
  have hterm : ∀ p : ℤ × (Fin d → ℤ),
      (if TauCeti.dyadicCube p.1 p.2 ⊆ Q₀ then ENNReal.ofReal ((dyadicDiff p.1 p.2 g x) ^ 2)
        else 0) = 0 := fun p ↦ by
    split_ifs with hp
    · have hdiff : dyadicDiff p.1 p.2 g x = 0 := by
        have havg_parent : ⨍ y in TauCeti.dyadicCube p.1 p.2, g y ∂volume = 0 := by
          rw [setAverage_eq, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hp hg)]
          simp
        have havg_child : ∀ ε : Fin d → Bool,
            ⨍ y in dyadicChildCube p.1 p.2 ε, g y ∂volume = 0 := fun ε ↦ by
          have hsub : dyadicChildCube p.1 p.2 ε ⊆ Q₀ :=
            (iUnion_dyadicChildCube p.1 p.2 ▸ Set.subset_iUnion _ ε).trans hp
          rw [setAverage_eq, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hg)]
          simp
        rw [dyadicDiff_def, havg_parent, Set.indicator_zero, sub_zero]
        exact Finset.sum_eq_zero fun ε _ ↦ by rw [havg_child ε, Set.indicator_zero]
      simp [hdiff]
    · rfl
  simp [hterm]

private lemma setLIntegral_ofReal_weight_pos_and_ne_top {Q₀ Q : Set (Fin d → ℝ)}
    {ℬ : Set (Set (Fin d → ℝ))} {σ : (Fin d → ℝ) → ℝ}
    (hσ : IsWeightOn volume ℬ Q₀ σ) (hQℬ : Q ∈ ℬ) (hQQ₀ : Q ⊆ Q₀) (hQ : IsHalfOpenCube Q) :
    ∫⁻ x in Q, ENNReal.ofReal (σ x) ∂volume ≠ 0 ∧
      ∫⁻ x in Q, ENNReal.ofReal (σ x) ∂volume ≠ ⊤ := by
  have hint : IntegrableOn σ Q volume := hσ.integrableOn hQℬ hQQ₀
  have hpos_Q : ∀ᵐ x ∂volume.restrict Q, 0 < σ x :=
    ae_restrict_of_ae_restrict_of_subset hQQ₀ hσ.ae_pos
  have hnn_Q : ∀ᵐ x ∂volume.restrict Q, 0 ≤ σ x := hpos_Q.mono fun _ hx ↦ hx.le
  have heq : ∫⁻ x in Q, ENNReal.ofReal (σ x) ∂volume = ENNReal.ofReal (∫ x in Q, σ x ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hint hnn_Q).symm
  refine ⟨?_, heq ▸ ENNReal.ofReal_ne_top⟩
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (σ x)) (volume.restrict Q) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hint.aestronglyMeasurable.aemeasurable
  have hpos : 0 < ∫⁻ x in Q, ENNReal.ofReal (σ x) ∂volume := by
    rw [lintegral_congr_ae hmeas.ae_eq_mk, lintegral_pos_iff_support hmeas.measurable_mk]
    have hae_univ : Function.support hmeas.mk =ᵐ[volume.restrict Q] Set.univ := by
      filter_upwards [hpos_Q, hmeas.ae_eq_mk] with x hx hmk
      simp [← hmk, (ENNReal.ofReal_pos.mpr hx).ne']
    rw [measure_congr hae_univ, Measure.restrict_apply_univ]
    exact hQ.volume_pos
  exact hpos.ne'

private lemma zero_lt_setLAverage_ofReal_weight {Q₀ Q : Set (Fin d → ℝ)}
    {ℬ : Set (Set (Fin d → ℝ))} {σ : (Fin d → ℝ) → ℝ}
    (hσ : IsWeightOn volume ℬ Q₀ σ) (hQℬ : Q ∈ ℬ) (hQQ₀ : Q ⊆ Q₀) (hQ : IsHalfOpenCube Q) :
    0 < ⨍⁻ x in Q, ENNReal.ofReal (σ x) ∂volume := by
  obtain ⟨h0, -⟩ := setLIntegral_ofReal_weight_pos_and_ne_top hσ hQℬ hQQ₀ hQ
  rw [setLAverage_eq, ENNReal.div_pos_iff]
  exact ⟨h0, hQ.volume_ne_top⟩

private lemma setLAverage_ofReal_weight_ne_top {Q₀ Q : Set (Fin d → ℝ)}
    {ℬ : Set (Set (Fin d → ℝ))} {σ : (Fin d → ℝ) → ℝ}
    (hσ : IsWeightOn volume ℬ Q₀ σ) (hQℬ : Q ∈ ℬ) (hQQ₀ : Q ⊆ Q₀) (hQ : IsHalfOpenCube Q) :
    (⨍⁻ x in Q, ENNReal.ofReal (σ x) ∂volume) ≠ ⊤ := by
  obtain ⟨-, htop⟩ := setLIntegral_ofReal_weight_pos_and_ne_top hσ hQℬ hQQ₀ hQ
  rw [setLAverage_eq]
  exact ENNReal.div_ne_top htop hQ.volume_pos.ne'

/-- For weights $w, \sigma$ on $Q_0$ (`Q₀ = Set.univ ∨ IsDyadicCube Q₀`) relative to
`dyadicSubcubes Q₀`, the joint $A_p$ characteristic `[w, σ]_{A_p, 𝒟(Q₀)}` is strictly positive. -/
theorem zero_lt_eRealJointApChar_dyadicSubcubes {Q₀ : Set (Fin d → ℝ)}
    (hQ₀ : Q₀ = Set.univ ∨ IsDyadicCube Q₀) {w σ : (Fin d → ℝ) → ℝ}
    (hw : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ w)
    (hσ : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ) (p : ℝ) :
    0 < eRealJointApChar volume (dyadicSubcubes Q₀) w σ p := by
  obtain ⟨Q, hQ⟩ := dyadicSubcubes_nonempty hQ₀
  have hQQ₀ : Q ⊆ Q₀ := hQ.2
  have hQcube : IsHalfOpenCube Q := hQ.1.isHalfOpenCube
  have hw_pos := zero_lt_setLAverage_ofReal_weight hw hQ hQQ₀ hQcube
  have hσ_pos := zero_lt_setLAverage_ofReal_weight hσ hQ hQQ₀ hQcube
  have hσ_top := setLAverage_ofReal_weight_ne_top hσ hQ hQQ₀ hQcube
  have hterm_pos : 0 < eRealJointApTerm volume Q w σ p := by
    rw [eRealJointApTerm_apply, eJointApTerm_apply]
    exact ENNReal.mul_pos hw_pos.ne' (ENNReal.rpow_pos hσ_pos hσ_top).ne'
  exact hterm_pos.trans_le <|
    le_iSup₂ (f := fun R (_ : R ∈ dyadicSubcubes Q₀) ↦ eRealJointApTerm volume R w σ p) Q hQ

/-- For any weight $\sigma$ on $Q_0$ (`Q₀ = Set.univ ∨ IsDyadicCube Q₀`) relative to
`dyadicSubcubes Q₀`, the Fujii–Wilson $A_\infty$ characteristic satisfies
`1 ≤ [σ]_{A_∞, 𝒟(Q₀)}`. -/
theorem one_le_eRealFujiiWilsonChar_dyadicSubcubes {Q₀ : Set (Fin d → ℝ)}
    (hQ₀ : Q₀ = Set.univ ∨ IsDyadicCube Q₀) {σ : (Fin d → ℝ) → ℝ}
    (hσ : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ) :
    1 ≤ eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ := by
  obtain ⟨Q, hQ⟩ := dyadicSubcubes_nonempty hQ₀
  have hQcube : IsHalfOpenCube Q := hQ.1.isHalfOpenCube
  obtain ⟨h0, htop⟩ := setLIntegral_ofReal_weight_pos_and_ne_top hσ hQ hQ.2 hQcube
  exact one_le_eRealFujiiWilsonChar hQ hQcube.measurableSet.nullMeasurableSet hQcube.volume_ne_top
    h0 htop

/-- For weights $w, \sigma$ on $Q_0$ (`Q₀ = Set.univ ∨ IsDyadicCube Q₀`) relative to
`allHalfOpenCubes d`, the joint $A_p$ characteristic over `allHalfOpenCubes d` is strictly
positive. -/
theorem zero_lt_eRealJointApChar_allHalfOpenCubes {Q₀ : Set (Fin d → ℝ)}
    (hQ₀ : Q₀ = Set.univ ∨ IsDyadicCube Q₀) {w σ : (Fin d → ℝ) → ℝ}
    (hw : IsWeightOn volume (allHalfOpenCubes d) Q₀ w)
    (hσ : IsWeightOn volume (allHalfOpenCubes d) Q₀ σ) (p : ℝ) :
    0 < eRealJointApChar volume (allHalfOpenCubes d) w σ p :=
  (zero_lt_eRealJointApChar_dyadicSubcubes hQ₀
    (hw.mono_family (dyadicSubcubes_subset_allHalfOpenCubes Q₀))
    (hσ.mono_family (dyadicSubcubes_subset_allHalfOpenCubes Q₀)) p).trans_le
    (eRealJointApChar_mono_family (dyadicSubcubes_subset_allHalfOpenCubes Q₀) w σ p)

/-- For any weight $\sigma$ on $Q_0$ (`Q₀ = Set.univ ∨ IsDyadicCube Q₀`) relative to
`allHalfOpenCubes d`, the Fujii–Wilson $A_\infty$ characteristic over `allHalfOpenCubes d`
satisfies `1 ≤ [σ]_{A_∞, 𝒬}`. -/
theorem one_le_eRealFujiiWilsonChar_allHalfOpenCubes {Q₀ : Set (Fin d → ℝ)}
    (hQ₀ : Q₀ = Set.univ ∨ IsDyadicCube Q₀) {σ : (Fin d → ℝ) → ℝ}
    (hσ : IsWeightOn volume (allHalfOpenCubes d) Q₀ σ) :
    1 ≤ eRealFujiiWilsonChar volume (allHalfOpenCubes d) σ :=
  (one_le_eRealFujiiWilsonChar_dyadicSubcubes hQ₀
    (hσ.mono_family (dyadicSubcubes_subset_allHalfOpenCubes Q₀))).trans
    (eRealFujiiWilsonChar_mono_family (dyadicSubcubes_subset_allHalfOpenCubes Q₀) σ)

end CharacteristicBounds

/-! ### 2. The Lacey–Li Quantitative Two-Weight Theorem and Weighted $L^p$ Corollaries -/

private def dyadicBoxFinset (d n : ℕ) : Finset (ℤ × (Fin d → ℤ)) :=
  (Finset.Icc (-(n : ℤ)) n) ×ˢ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) n)

private lemma dyadicBoxFinset_mono (d : ℕ) : Monotone (dyadicBoxFinset d) := by
  intro m n hmn q hq
  have hsub : Finset.Icc (-(m : ℤ)) m ⊆ Finset.Icc (-(n : ℤ)) n := fun z hz ↦ by
    rw [Finset.mem_Icc] at hz ⊢; omega
  obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
  exact Finset.mem_product.mpr ⟨hsub hq1,
    Fintype.mem_piFinset.mpr fun i ↦ hsub (Fintype.mem_piFinset.mp hq2 i)⟩

private lemma exists_subset_dyadicBoxFinset {d : ℕ} (t : Finset (ℤ × (Fin d → ℤ))) :
    ∃ n : ℕ, t ⊆ dyadicBoxFinset d n := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | insert q s _ ih =>
    obtain ⟨n₀, hn₀⟩ := ih
    let n₁ : ℕ := max n₀ (max q.1.natAbs (Finset.univ.sup fun i : Fin d ↦ (q.2 i).natAbs))
    refine ⟨n₁, Finset.insert_subset_iff.mpr
      ⟨?_, hn₀.trans (dyadicBoxFinset_mono d (le_max_left _ _))⟩⟩
    have h1 : q.1.natAbs ≤ n₁ := le_trans (le_max_left _ _) (le_max_right _ _)
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    have hi : (q.2 i).natAbs ≤ n₁ :=
      le_trans (Finset.le_sup (f := fun j : Fin d ↦ (q.2 j).natAbs) (Finset.mem_univ i))
        (le_trans (le_max_right _ _) (le_max_right _ _))
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma dyadicCube_le_of_subset_ll {d : ℕ} [NeZero d] {k₁ k₂ : ℤ} {m₁ m₂ : Fin d → ℤ}
    (h : TauCeti.dyadicCube k₁ m₁ ⊆ TauCeti.dyadicCube k₂ m₂) : k₁ ≤ k₂ := by
  have hvol := measure_mono (μ := volume) h
  rw [TauCeti.volume_dyadicCube, TauCeti.volume_dyadicCube, Fintype.card_fin] at hvol
  by_contra hlt
  exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol)
    (pow_lt_pow_left₀ (zpow_lt_zpow_right₀ one_lt_two (by omega)) (by positivity) (NeZero.ne d))

private lemma ofReal_setAverage_abs_eq_setLAverage {d : ℕ} (k : ℤ) (m : Fin d → ℤ)
    {g : (Fin d → ℝ) → ℝ} (hg : IntegrableOn g (TauCeti.dyadicCube k m) volume) :
    ENNReal.ofReal (⨍ y in TauCeti.dyadicCube k m, |g y| ∂volume) =
      ⨍⁻ y in TauCeti.dyadicCube k m, ENNReal.ofReal |g y| ∂volume := by
  set S := TauCeti.dyadicCube k m
  have hvol_pos : 0 < volume.real S := by
    rw [measureReal_def, TauCeti.volume_dyadicCube, Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hg_abs : Integrable (fun y ↦ |g y|) (volume.restrict S) := by
    simpa only [Real.norm_eq_abs] using hg.norm
  rw [setAverage_eq, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hvol_pos.le),
    ENNReal.ofReal_inv_of_pos hvol_pos,
    ofReal_integral_eq_lintegral_ofReal hg_abs (.of_forall fun _ ↦ abs_nonneg _),
    measureReal_def, ENNReal.ofReal_toReal (TauCeti.volume_dyadicCube_ne_top k m),
    setLAverage_eq, ENNReal.div_eq_inv_mul]

private lemma setLIntegral_finite_dyadicSquareFunction_le {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p)
    {C_sp : ℝ≥0∞}
    (hsp_bound : ∀ (Q₀ : Set (Fin d → ℝ)) (K : ℤ) (M : Fin d → ℤ),
      TauCeti.dyadicCube K M ⊆ Q₀ →
      ∀ (𝒮 : Finset (ℤ × (Fin d → ℤ))) (E : (ℤ × (Fin d → ℤ)) → Set (Fin d → ℝ)),
        (∀ s ∈ 𝒮, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube K M) →
        (∀ s ∈ 𝒮, MeasurableSet (E s)) →
        (∀ s ∈ 𝒮, E s ⊆ TauCeti.dyadicCube s.1 s.2) →
        (𝒮 : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint E →
        (∀ s ∈ 𝒮, volume (TauCeti.dyadicCube s.1 s.2) ≤ 2 * volume (E s)) →
        ∀ (w σ f : (Fin d → ℝ) → ℝ),
          IsWeightOn volume (dyadicSubcubes Q₀) Q₀ w →
          IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ →
          MemWeightedLp volume (TauCeti.dyadicCube K M) σ p f →
          (∫⁻ x in TauCeti.dyadicCube K M,
              (eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x) ^ p *
                ENNReal.ofReal (w x) ∂volume) ^ (1 / p) ≤
            C_sp * (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) *
              (if p ≤ 2 then
                (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)
              else
                (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) +
                  (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)) *
              eWeightedLpNorm volume (TauCeti.dyadicCube K M) σ p f)
    {Q₀ : Set (Fin d → ℝ)} (hQ₀ : Q₀ = Set.univ ∨ IsDyadicCube Q₀)
    {w σ f : (Fin d → ℝ) → ℝ}
    (hw : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ w)
    (hσ : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ)
    (hf : MemWeightedLp volume Q₀ σ p f)
    (F' : Finset (ℤ × (Fin d → ℤ)))
    (hF'_sub : ∀ q ∈ F', TauCeti.dyadicCube q.1 q.2 ⊆ Q₀) :
    (∫⁻ x in Q₀,
        (∑ q ∈ F', ENNReal.ofReal ((dyadicDiff q.1 q.2 (fun y ↦ f y * σ y) x) ^ 2)) ^ (p / 2) *
          ENNReal.ofReal (w x) ∂volume) ≤
      (ENNReal.ofReal ((128 * (4 : ℝ) ^ d) ^ (1 / 2 : ℝ)) * C_sp *
          (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) *
          (if p ≤ 2 then
            (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)
          else
            (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) +
              (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)) *
          eWeightedLpNorm volume Q₀ σ p f) ^ p := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_half : 0 < p / 2 := half_pos hp0
  let g : (Fin d → ℝ) → ℝ := fun y ↦ f y * σ y
  let C_dom : ℝ := (128 * (4 : ℝ) ^ d) ^ (1 / 2 : ℝ)
  let Φ : ℝ≥0∞ :=
    if p ≤ 2 then (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)
    else (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) +
      (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)
  let B : ℝ≥0∞ := ENNReal.ofReal C_dom * C_sp *
    (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) * Φ
  rcases F'.eq_empty_or_nonempty with h_emp | hne
  · rw [h_emp]
    have h0 : ∫⁻ x in Q₀,
        (∑ q ∈ (∅ : Finset (ℤ × (Fin d → ℤ))),
            ENNReal.ofReal ((dyadicDiff q.1 q.2 g x) ^ 2)) ^ (p / 2) *
          ENNReal.ofReal (w x) ∂volume = 0 := by
      refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
      rw [Finset.sum_empty, ENNReal.zero_rpow_of_pos hp_half, zero_mul]
    rw [h0]; exact zero_le
  let K : ℤ := F'.sup' hne Prod.fst
  let Kmin : ℤ := F'.inf' hne Prod.fst
  let N : ℕ := (K - Kmin).toNat
  let pt : (ℤ × (Fin d → ℤ)) → (Fin d → ℝ) := fun q ↦ fun i ↦ (q.2 i : ℝ) * (2 : ℝ) ^ q.1
  have hpt_mem : ∀ q : ℤ × (Fin d → ℤ), pt q ∈ TauCeti.dyadicCube q.1 q.2 := fun q ↦ by
    rw [TauCeti.mem_dyadicCube]; ext i
    rw [TauCeti.dyadicIndex_apply, mul_div_cancel_right₀ _ (zpow_ne_zero q.1 two_ne_zero),
      Int.floor_intCast]
  let anc : (ℤ × (Fin d → ℤ)) → (Fin d → ℤ) := fun q ↦ TauCeti.dyadicIndex K (pt q)
  let Mset : Finset (Fin d → ℤ) := F'.image anc
  have hq_anc : ∀ q ∈ F', TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube K (anc q) :=
    fun q hq ↦ TauCeti.dyadicCube_subset_dyadicCube (Finset.le_sup' Prod.fst hq) (hpt_mem q)
  have hKM_Q₀ : ∀ M ∈ Mset, TauCeti.dyadicCube K M ⊆ Q₀ := by
    intro M hM
    obtain ⟨q, hqF', rfl⟩ := Finset.mem_image.mp hM
    rcases hQ₀ with rfl | ⟨K₀, M₀, rfl⟩
    · exact subset_univ _
    · have hKK₀ : K ≤ K₀ := Finset.sup'_le hne Prod.fst fun q' hq' ↦
        dyadicCube_le_of_subset_ll (hF'_sub q' hq')
      exact (TauCeti.dyadicCube_subset_or_disjoint hKK₀ (anc q) M₀).resolve_right fun hd ↦
        Set.disjoint_left.mp hd (hq_anc q hqF' (hpt_mem q)) (hF'_sub q hqF' (hpt_mem q))
  have hM_disj : (Mset : Set (Fin d → ℤ)).PairwiseDisjoint (fun M ↦ TauCeti.dyadicCube K M) :=
    fun _ _ _ _ hne ↦ TauCeti.disjoint_dyadicCube.mpr hne
  let F_M : (Fin d → ℤ) → Finset (ℤ × (Fin d → ℤ)) := fun M ↦ F'.filter fun q ↦ anc q = M
  have hF'_part : F' = Mset.biUnion F_M := by
    ext q; simp only [F_M, Mset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun hq ↦ ⟨anc q, ⟨q, hq, rfl⟩, hq, rfl⟩, fun ⟨_, _, hq, _⟩ ↦ hq⟩
  have hF_M_disj : (Mset : Set (Fin d → ℤ)).PairwiseDisjoint F_M :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  let U : Set (Fin d → ℝ) := ⋃ M ∈ Mset, TauCeti.dyadicCube K M
  have hU_meas : MeasurableSet U :=
    MeasurableSet.biUnion (Finset.countable_toSet _) fun M _ ↦ TauCeti.measurableSet_dyadicCube K M
  have hU_sub : U ⊆ Q₀ := Set.iUnion₂_subset fun M hM ↦ hKM_Q₀ M hM
  have hlin_split :
      (∫⁻ x in Q₀,
          (∑ q ∈ F', ENNReal.ofReal ((dyadicDiff q.1 q.2 g x) ^ 2)) ^ (p / 2) *
            ENNReal.ofReal (w x) ∂volume) =
        ∑ M ∈ Mset, ∫⁻ x in TauCeti.dyadicCube K M,
          (∑ q ∈ F_M M, ENNReal.ofReal ((dyadicDiff q.1 q.2 g x) ^ 2)) ^ (p / 2) *
            ENNReal.ofReal (w x) ∂volume := by
    let Φ_all : (Fin d → ℝ) → ℝ≥0∞ := fun x ↦
      (∑ q ∈ F', ENNReal.ofReal ((dyadicDiff q.1 q.2 g x) ^ 2)) ^ (p / 2) * ENNReal.ofReal (w x)
    have hind_U : Φ_all = U.indicator Φ_all := funext fun x ↦ by
      by_cases hxU : x ∈ U
      · exact (Set.indicator_of_mem hxU _).symm
      · have hex : ∀ M ∈ Mset, x ∉ TauCeti.dyadicCube K M := fun M hM hxM ↦
          hxU (Set.mem_iUnion₂.mpr ⟨M, hM, hxM⟩)
        have hsum0 : (∑ q ∈ F', ENNReal.ofReal ((dyadicDiff q.1 q.2 g x) ^ 2)) = 0 := by
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          have hx_not : x ∉ TauCeti.dyadicCube q.1 q.2 := fun hxq ↦
            hex (anc q) (Finset.mem_image_of_mem _ hq) (hq_anc q hq hxq)
          simp [dyadicDiff_of_notMem hx_not]
        dsimp only [Φ_all]
        rw [Set.indicator_of_notMem hxU, hsum0, ENNReal.zero_rpow_of_pos hp_half, zero_mul]
    calc ∫⁻ x in Q₀, Φ_all x ∂volume
        = ∫⁻ x in Q₀, U.indicator Φ_all x ∂volume := by rw [← hind_U]
      _ = ∫⁻ x in U, Φ_all x ∂volume := by
          rw [lintegral_indicator hU_meas, Measure.restrict_restrict_of_subset hU_sub]
      _ = ∑ M ∈ Mset, ∫⁻ x in TauCeti.dyadicCube K M, Φ_all x ∂volume :=
          lintegral_biUnion_finset hM_disj (fun M _ ↦ TauCeti.measurableSet_dyadicCube K M) Φ_all
      _ = ∑ M ∈ Mset, ∫⁻ x in TauCeti.dyadicCube K M,
            (∑ q ∈ F_M M, ENNReal.ofReal ((dyadicDiff q.1 q.2 g x) ^ 2)) ^ (p / 2) *
              ENNReal.ofReal (w x) ∂volume := by
          refine Finset.sum_congr rfl fun M₀ hM₀ ↦
            setLIntegral_congr_fun (TauCeti.measurableSet_dyadicCube K M₀) fun x hxM₀ ↦ ?_
          dsimp only [Φ_all]
          congr 2
          conv_lhs => rw [hF'_part]
          rw [Finset.sum_biUnion hF_M_disj, Finset.sum_eq_single M₀]
          · intro M hM hne
            refine Finset.sum_eq_zero fun q hq ↦ ?_
            obtain ⟨hqF', hanc_eq⟩ := Finset.mem_filter.mp hq
            have hx_not : x ∉ TauCeti.dyadicCube q.1 q.2 := fun hxq ↦
              Set.disjoint_left.mp (hM_disj hM hM₀ hne) (hanc_eq ▸ hq_anc q hqF' hxq) hxM₀
            simp [dyadicDiff_of_notMem hx_not]
          · exact fun habs ↦ (habs hM₀).elim
  have hM_bound : ∀ M ∈ Mset,
      (∫⁻ x in TauCeti.dyadicCube K M,
          (∑ q ∈ F_M M, ENNReal.ofReal ((dyadicDiff q.1 q.2 g x) ^ 2)) ^ (p / 2) *
            ENNReal.ofReal (w x) ∂volume) ≤
        B ^ p * ∫⁻ y in TauCeti.dyadicCube K M,
          ENNReal.ofReal (|f y| ^ p) * ENNReal.ofReal (σ y) ∂volume := by
    intro M hM
    have hKM := hKM_Q₀ M hM
    have hg_M : IntegrableOn g (TauCeti.dyadicCube K M) volume :=
      integrableOn_mul_of_memWeightedLp hKM hp hσ.2.1 (hσ.2.2 _ ⟨⟨K, M, rfl⟩, hKM⟩ hKM) hf
    obtain ⟨𝒮, E, h𝒮, hE_meas, hE_sub, hE_disj, hE_sparse, hdom⟩ :=
      exists_sparse_domination_dyadicSquareFunction_cube K M N hg_M
    have hFM_tree : ∀ q ∈ F_M M,
        K - (N : ℤ) ≤ q.1 ∧ TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube K M := by
      intro q hq
      obtain ⟨hqF', hanc_eq⟩ := Finset.mem_filter.mp hq
      have hq_lo : Kmin ≤ q.1 := Finset.inf'_le Prod.fst hqF'
      have hq_hi : q.1 ≤ K := Finset.le_sup' Prod.fst hqF'
      refine ⟨?_, hanc_eq ▸ hq_anc q hqF'⟩
      dsimp only [N]
      omega
    have hpt_dom : ∀ x : Fin d → ℝ,
        (∑ q ∈ F_M M, ENNReal.ofReal ((dyadicDiff q.1 q.2 g x) ^ 2)) ^ (p / 2) ≤
          (ENNReal.ofReal C_dom) ^ p *
            (eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x) ^ p := by
      intro x
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      have h1 : ENNReal.ofReal (∑ q ∈ F_M M, (dyadicDiff q.1 q.2 g x) ^ 2) ≤
          ENNReal.ofReal (128 * (4 : ℝ) ^ d) *
            (eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x) ^ (2 : ℝ) := by
        refine (ENNReal.ofReal_le_ofReal (hdom (F_M M) hFM_tree x)).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity), eSparseSquareFunctionFinset_def,
          ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
          ENNReal.ofReal_sum_of_nonneg fun s _ ↦ mul_nonneg (sq_nonneg _)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
        congr 1
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have havg_nn : 0 ≤ ⨍ y in TauCeti.dyadicCube s.1 s.2, |g y| ∂volume := by
          rw [setAverage_eq, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
            (integral_nonneg fun _ ↦ abs_nonneg _)
        rw [← ofReal_setAverage_abs_eq_setLAverage s.1 s.2 (hg_M.mono_set (h𝒮 s hs)),
          ENNReal.ofReal_rpow_of_nonneg havg_nn zero_le_two, Real.rpow_two]
        by_cases hxs : x ∈ TauCeti.dyadicCube s.1 s.2 <;> simp [g, hxs]
      refine (ENNReal.rpow_le_rpow h1 hp_half.le).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_half.le, ← ENNReal.rpow_mul,
        mul_div_cancel₀ _ two_ne_zero]
      congr 1
      dsimp only [C_dom]
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * p = p / 2 by ring]
    have hf_M : MemWeightedLp volume (TauCeti.dyadicCube K M) σ p f :=
      ⟨hf.1.mono_measure (Measure.restrict_mono hKM le_rfl),
        (eWeightedLpNorm_mono_set hKM σ hp0.le f).trans_lt hf.2⟩
    have hsp := hsp_bound Q₀ K M hKM 𝒮 E h𝒮 hE_meas hE_sub hE_disj hE_sparse w σ f hw hσ hf_M
    have hsp_p : (∫⁻ x in TauCeti.dyadicCube K M,
          (eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x) ^ p *
            ENNReal.ofReal (w x) ∂volume) ≤
        (C_sp * (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) * Φ) ^ p *
          ∫⁻ y in TauCeti.dyadicCube K M,
            ENNReal.ofReal (|f y| ^ p) * ENNReal.ofReal (σ y) ∂volume := by
      have hrp := ENNReal.rpow_le_rpow hsp hp0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le, eWeightedLpNorm_rpow volume _ σ hp0.ne' f] at hrp
    calc ∫⁻ x in TauCeti.dyadicCube K M,
            (∑ q ∈ F_M M, ENNReal.ofReal ((dyadicDiff q.1 q.2 g x) ^ 2)) ^ (p / 2) *
              ENNReal.ofReal (w x) ∂volume
        ≤ ∫⁻ x in TauCeti.dyadicCube K M,
            (ENNReal.ofReal C_dom) ^ p *
              ((eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x) ^ p *
                ENNReal.ofReal (w x)) ∂volume :=
          lintegral_mono fun x ↦ by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hpt_dom x) zero_le
      _ = (ENNReal.ofReal C_dom) ^ p * ∫⁻ x in TauCeti.dyadicCube K M,
            (eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x) ^ p *
              ENNReal.ofReal (w x) ∂volume :=
          lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top).ne
      _ ≤ (ENNReal.ofReal C_dom) ^ p *
            ((C_sp * (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) * Φ) ^ p *
              ∫⁻ y in TauCeti.dyadicCube K M,
                ENNReal.ofReal (|f y| ^ p) * ENNReal.ofReal (σ y) ∂volume) :=
          mul_le_mul_of_nonneg_left hsp_p zero_le
      _ = B ^ p * ∫⁻ y in TauCeti.dyadicCube K M,
            ENNReal.ofReal (|f y| ^ p) * ENNReal.ofReal (σ y) ∂volume := by
          rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          congr 2; simp only [B, mul_assoc]
  rw [hlin_split]
  calc ∑ M ∈ Mset, ∫⁻ x in TauCeti.dyadicCube K M,
          (∑ q ∈ F_M M, ENNReal.ofReal ((dyadicDiff q.1 q.2 g x) ^ 2)) ^ (p / 2) *
            ENNReal.ofReal (w x) ∂volume
      ≤ B ^ p * ∑ M ∈ Mset, ∫⁻ y in TauCeti.dyadicCube K M,
          ENNReal.ofReal (|f y| ^ p) * ENNReal.ofReal (σ y) ∂volume :=
        (Finset.sum_le_sum hM_bound).trans_eq (Finset.mul_sum _ _ _).symm
    _ = B ^ p * ∫⁻ y in U,
          ENNReal.ofReal (|f y| ^ p) * ENNReal.ofReal (σ y) ∂volume := by
        rw [← lintegral_biUnion_finset hM_disj (fun M _ ↦ TauCeti.measurableSet_dyadicCube K M)
          (fun y ↦ ENNReal.ofReal (|f y| ^ p) * ENNReal.ofReal (σ y))]
    _ ≤ B ^ p * ∫⁻ y in Q₀, ENNReal.ofReal (|f y| ^ p) * ENNReal.ofReal (σ y) ∂volume :=
        mul_le_mul_of_nonneg_left (lintegral_mono_set hU_sub) zero_le
    _ = (B * eWeightedLpNorm volume Q₀ σ p f) ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg B (eWeightedLpNorm volume Q₀ σ p f) hp0.le,
          eWeightedLpNorm_rpow volume Q₀ σ hp0.ne' f]

/-- **Lacey–Li Quantitative Two-Weight Estimate for the Dyadic Square Function**
(`Lacey--Li 2016, Math. Z. 284 (2016), no. 3-4, 1211--1222, Theorem 1.2`):
for every positive dimension $d \ne 0$ and exponent $1 < p < \infty$, there exists a finite
strictly positive constant $C = C_{p, d} \in (0, \infty)$ such that for every domain
$Q_0 \subseteq \mathbb{R}^d$ that is either $\mathbb{R}^d$ or a dyadic cube, every pair of weights
$w, \sigma$ on $Q_0$ relative to $\mathcal{D}(Q_0)$ (`dyadicSubcubes Q₀`), and every
$f \in L^p(Q_0, \sigma)$,

$$\left(\int_{Q_0} \widetilde{S}_{Q_0}(f \sigma)(x)^p \, w(x) \, dx\right)^{1 / p}
  \le C \, [w, \sigma]_{A_p, \mathcal{D}(Q_0)}^{1 / p}
    \Phi_p\bigl([w]_{A_\infty, \mathcal{D}(Q_0)}, [\sigma]_{A_\infty, \mathcal{D}(Q_0)}\bigr)
    \|f\|_{L^p(Q_0, \sigma)}^{\mathrm{e}},$$

where $\Phi_p(u, v) = v^{1 / p}$ for $1 < p \le 2$ and
$\Phi_p(u, v) = u^{1 / 2 - 1 / p} + v^{1 / p}$ for $2 < p$.
-/
theorem laceyLi_dyadicSquareFunction_twoWeight_bound {d : ℕ} (hd : d ≠ 0) {p : ℝ}
    (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ (Q₀ : Set (Fin d → ℝ)), (Q₀ = Set.univ ∨ IsDyadicCube Q₀) →
        ∀ (w σ f : (Fin d → ℝ) → ℝ),
          IsWeightOn volume (dyadicSubcubes Q₀) Q₀ w →
          IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ →
          MemWeightedLp volume Q₀ σ p f →
          (∫⁻ x in Q₀,
              (eDyadicSquareFunction Q₀ (fun y ↦ f y * σ y) x) ^ p *
                ENNReal.ofReal (w x) ∂volume) ^ (1 / p) ≤
            C * (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) *
              (if p ≤ 2 then
                (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)
              else
                (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) +
                  (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)) *
              eWeightedLpNorm volume Q₀ σ p f := by
  classical
  have : NeZero d := ⟨hd⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_half : 0 < p / 2 := half_pos hp0
  obtain ⟨C_sp, hCsp0, hCsptop, hsp_bound⟩ := sparseSquareFunction_twoWeight_bound (d := d) hp
  let C_dom : ℝ := (128 * (4 : ℝ) ^ d) ^ (1 / 2 : ℝ)
  have hCdom_pos : 0 < C_dom := by dsimp [C_dom]; positivity
  refine ⟨ENNReal.ofReal C_dom * C_sp,
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hCdom_pos).ne' hCsp0.ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCsptop,
    fun Q₀ hQ₀ w σ f hw hσ hf ↦ ?_⟩
  let g : (Fin d → ℝ) → ℝ := fun y ↦ f y * σ y
  let term : (ℤ × (Fin d → ℤ)) → (Fin d → ℝ) → ℝ≥0∞ := fun q x ↦
    if TauCeti.dyadicCube q.1 q.2 ⊆ Q₀ then ENNReal.ofReal ((dyadicDiff q.1 q.2 g x) ^ 2) else 0
  let seq : ℕ → (Fin d → ℝ) → ℝ≥0∞ := fun n x ↦
    (∑ q ∈ dyadicBoxFinset d n, term q x) ^ (p / 2) * ENNReal.ofReal (w x)
  have hterm_meas : ∀ q, Measurable (term q) := fun q ↦ by
    dsimp only [term]
    split_ifs
    · exact ENNReal.measurable_ofReal.comp ((measurable_dyadicDiff q.1 q.2 g).pow_const 2)
    · exact measurable_const
  have hseq_aem : ∀ n, AEMeasurable (seq n) (volume.restrict Q₀) := fun n ↦
    (((dyadicBoxFinset d n).measurable_sum fun q _ ↦ hterm_meas q).pow_const
      (p / 2)).aemeasurable.mul hw.1.aemeasurable.ennreal_ofReal
  have hseq_mono : Monotone seq := fun m n hmn x ↦
    mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (dyadicBoxFinset_mono d hmn)) hp_half.le) zero_le
  have hpointwise : ∀ x : Fin d → ℝ,
      (eDyadicSquareFunction Q₀ g x) ^ p * ENNReal.ofReal (w x) = ⨆ n : ℕ, seq n x := fun x ↦ by
    rw [eDyadicSquareFunction_def, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * p = p / 2 by ring,
      tsum_eq_iSup_sum' (dyadicBoxFinset d) exists_subset_dyadicBoxFinset,
      ENNReal.iSup_rpow_of_pos hp_half, ENNReal.iSup_mul]
  have hint_le : (∫⁻ x in Q₀, (eDyadicSquareFunction Q₀ g x) ^ p * ENNReal.ofReal (w x) ∂volume) ≤
      (ENNReal.ofReal C_dom * C_sp *
          (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) *
          (if p ≤ 2 then
            (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)
          else
            (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) +
              (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)) *
          eWeightedLpNorm volume Q₀ σ p f) ^ p := by
    simp_rw [hpointwise]
    rw [lintegral_iSup' hseq_aem (.of_forall fun x m n hmn ↦ hseq_mono hmn x)]
    refine iSup_le fun n ↦ ?_
    have hfilt : ∫⁻ x in Q₀, seq n x ∂volume =
        ∫⁻ x in Q₀, (∑ q ∈ (dyadicBoxFinset d n).filter
          (fun q ↦ TauCeti.dyadicCube q.1 q.2 ⊆ Q₀),
            ENNReal.ofReal ((dyadicDiff q.1 q.2 g x) ^ 2)) ^ (p / 2) *
          ENNReal.ofReal (w x) ∂volume :=
      lintegral_congr fun x ↦ by dsimp only [seq, term]; rw [Finset.sum_filter]
    rw [hfilt]
    exact setLIntegral_finite_dyadicSquareFunction_le hp hsp_bound hQ₀ hw hσ hf _
      fun _ hq ↦ (Finset.mem_filter.mp hq).2
  refine (ENNReal.rpow_le_rpow hint_le (one_div_pos.mpr hp0).le).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- Extended weighted $L^p$ norm form of the Lacey–Li two-weight bound on `dyadicSquareFunction`. -/
theorem eWeightedLpNorm_dyadicSquareFunction_twoWeight_bound {d : ℕ} (hd : d ≠ 0) {p : ℝ}
    (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ (Q₀ : Set (Fin d → ℝ)), (Q₀ = Set.univ ∨ IsDyadicCube Q₀) →
        ∀ (w σ f : (Fin d → ℝ) → ℝ),
          IsWeightOn volume (dyadicSubcubes Q₀) Q₀ w →
          IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ →
          MemWeightedLp volume Q₀ σ p f →
          eWeightedLpNorm volume Q₀ w p (dyadicSquareFunction Q₀ (fun y ↦ f y * σ y)) ≤
            C * (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) *
              (if p ≤ 2 then
                (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)
              else
                (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) +
                  (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)) *
              eWeightedLpNorm volume Q₀ σ p f := by
  obtain ⟨C, hC0, hCtop, hbound⟩ := laceyLi_dyadicSquareFunction_twoWeight_bound hd hp
  refine ⟨C, hC0, hCtop, fun Q₀ hQ₀ w σ f hw hσ hf ↦ ?_⟩
  exact (eWeightedLpNorm_dyadicSquareFunction_le_lintegral w (fun y ↦ f y * σ y)
    (zero_lt_one.trans hp)).trans (hbound Q₀ hQ₀ w σ f hw hσ hf)

/-- Lacey–Li two-weight bound with characteristics taken over all axis-aligned half-open cubes
`allHalfOpenCubes d` in $\mathbb{R}^d$. -/
theorem eWeightedLpNorm_dyadicSquareFunction_allHalfOpenCubes_bound {d : ℕ} (hd : d ≠ 0) {p : ℝ}
    (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ (Q₀ : Set (Fin d → ℝ)), (Q₀ = Set.univ ∨ IsDyadicCube Q₀) →
        ∀ (w σ f : (Fin d → ℝ) → ℝ),
          IsWeightOn volume (allHalfOpenCubes d) Q₀ w →
          IsWeightOn volume (allHalfOpenCubes d) Q₀ σ →
          MemWeightedLp volume Q₀ σ p f →
          eWeightedLpNorm volume Q₀ w p (dyadicSquareFunction Q₀ (fun y ↦ f y * σ y)) ≤
            C * (eRealJointApChar volume (allHalfOpenCubes d) w σ p) ^ (1 / p) *
              (if p ≤ 2 then
                (eRealFujiiWilsonChar volume (allHalfOpenCubes d) σ) ^ (1 / p)
              else
                (eRealFujiiWilsonChar volume (allHalfOpenCubes d) w) ^ (1 / 2 - 1 / p) +
                  (eRealFujiiWilsonChar volume (allHalfOpenCubes d) σ) ^ (1 / p)) *
              eWeightedLpNorm volume Q₀ σ p f := by
  obtain ⟨C, hC0, hCtop, hbound⟩ := eWeightedLpNorm_dyadicSquareFunction_twoWeight_bound hd hp
  refine ⟨C, hC0, hCtop, fun Q₀ hQ₀ w σ f hw hσ hf ↦ ?_⟩
  have hsub := dyadicSubcubes_subset_allHalfOpenCubes Q₀
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h1p_nn : 0 ≤ 1 / p := (one_div_pos.mpr hp_pos).le
  have hap_mono :
      (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) ≤
        (eRealJointApChar volume (allHalfOpenCubes d) w σ p) ^ (1 / p) :=
    ENNReal.rpow_le_rpow (eRealJointApChar_mono_family hsub w σ p) h1p_nn
  have hfw_mono :
      (if p ≤ 2 then
          (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)
        else
          (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) +
            (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)) ≤
      (if p ≤ 2 then
          (eRealFujiiWilsonChar volume (allHalfOpenCubes d) σ) ^ (1 / p)
        else
          (eRealFujiiWilsonChar volume (allHalfOpenCubes d) w) ^ (1 / 2 - 1 / p) +
            (eRealFujiiWilsonChar volume (allHalfOpenCubes d) σ) ^ (1 / p)) := by
    split_ifs with hp2
    · exact ENNReal.rpow_le_rpow (eRealFujiiWilsonChar_mono_family hsub σ) h1p_nn
    · have hp_gt2 : 2 < p := lt_of_not_ge hp2
      have hexp_nn : 0 ≤ 1 / 2 - 1 / p :=
        sub_nonneg.mpr (one_div_le_one_div_of_le two_pos hp_gt2.le)
      exact add_le_add
        (ENNReal.rpow_le_rpow (eRealFujiiWilsonChar_mono_family hsub w) hexp_nn)
        (ENNReal.rpow_le_rpow (eRealFujiiWilsonChar_mono_family hsub σ) h1p_nn)
  refine (hbound Q₀ hQ₀ w σ f (hw.mono_family hsub) (hσ.mono_family hsub) hf).trans ?_
  gcongr

/-- Real-constant / finite-characteristic form of the Lacey–Li two-weight bound on
`dyadicSubcubes Q₀` using real-valued characteristics `jointApChar` and `fujiiWilsonChar`. -/
theorem eWeightedLpNorm_dyadicSquareFunction_twoWeight_ofReal_bound {d : ℕ} (hd : d ≠ 0) {p : ℝ}
    (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q₀ : Set (Fin d → ℝ)), (Q₀ = Set.univ ∨ IsDyadicCube Q₀) →
        ∀ (w σ f : (Fin d → ℝ) → ℝ),
          IsWeightOn volume (dyadicSubcubes Q₀) Q₀ w →
          IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ →
          eRealJointApChar volume (dyadicSubcubes Q₀) w σ p < ⊤ →
          eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ < ⊤ →
          (2 < p → eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w < ⊤) →
          MemWeightedLp volume Q₀ σ p f →
          eWeightedLpNorm volume Q₀ w p (dyadicSquareFunction Q₀ (fun y ↦ f y * σ y)) ≤
            ENNReal.ofReal
              (C * (jointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) *
                (if p ≤ 2 then
                  (fujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)
                else
                  (fujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) +
                    (fujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p))) *
              eWeightedLpNorm volume Q₀ σ p f := by
  obtain ⟨Ce, hCe0, hCetop, hbound⟩ := eWeightedLpNorm_dyadicSquareFunction_twoWeight_bound hd hp
  refine ⟨Ce.toReal, ENNReal.toReal_pos hCe0.ne' hCetop,
    fun Q₀ hQ₀ w σ f hw hσ hap hfwσ hfww hf ↦ ?_⟩
  refine (hbound Q₀ hQ₀ w σ f hw hσ hf).trans ?_
  have hCe_eq : ENNReal.ofReal Ce.toReal = Ce := ENNReal.ofReal_toReal hCetop
  have hap_eq :
      ENNReal.ofReal ((jointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p)) =
        (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) := by
    rw [jointApChar_apply, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (one_div_pos.mpr (zero_lt_one.trans hp)).le, ENNReal.ofReal_toReal hap.ne]
  have hfwσ_eq :
      ENNReal.ofReal ((fujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)) =
        (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p) := by
    rw [fujiiWilsonChar_apply, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (one_div_pos.mpr (zero_lt_one.trans hp)).le, ENNReal.ofReal_toReal hfwσ.ne]
  have hCe_nn : 0 ≤ Ce.toReal := ENNReal.toReal_nonneg
  have hap_nn : 0 ≤ (jointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) := by
    rw [jointApChar_apply]; exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine le_of_eq ?_
  congr 1
  split_ifs with hp2
  · rw [ENNReal.ofReal_mul (mul_nonneg hCe_nn hap_nn), ENNReal.ofReal_mul hCe_nn,
      hCe_eq, hap_eq, hfwσ_eq]
  · have hp_gt2 : 2 < p := lt_of_not_ge hp2
    have hexp_nn : 0 ≤ 1 / 2 - 1 / p :=
      sub_nonneg.mpr (one_div_le_one_div_of_le two_pos hp_gt2.le)
    have hfww_eq :
        ENNReal.ofReal ((fujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p)) =
          (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) := by
      rw [fujiiWilsonChar_apply, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hexp_nn,
        ENNReal.ofReal_toReal (hfww hp_gt2).ne]
    have hfww_nn : 0 ≤ (fujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) := by
      rw [fujiiWilsonChar_apply]; exact Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hfwσ_nn : 0 ≤ (fujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p) := by
      rw [fujiiWilsonChar_apply]; exact Real.rpow_nonneg ENNReal.toReal_nonneg _
    rw [ENNReal.ofReal_mul (mul_nonneg hCe_nn hap_nn), ENNReal.ofReal_mul hCe_nn,
      ENNReal.ofReal_add hfww_nn hfwσ_nn, hCe_eq, hap_eq, hfww_eq, hfwσ_eq]

/-- Under finite joint $A_p$ and Fujii–Wilson $A_\infty$ characteristics, `dyadicSquareFunction`
maps $L^p(Q_0, \sigma)$ into $L^p(Q_0, w)$. -/
theorem memWeightedLp_dyadicSquareFunction_twoWeight {d : ℕ} (hd : d ≠ 0) {p : ℝ} (hp : 1 < p)
    {Q₀ : Set (Fin d → ℝ)} (hQ₀ : Q₀ = Set.univ ∨ IsDyadicCube Q₀)
    {w σ f : (Fin d → ℝ) → ℝ}
    (hw : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ w)
    (hσ : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ)
    (hap : eRealJointApChar volume (dyadicSubcubes Q₀) w σ p < ⊤)
    (hfwσ : eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ < ⊤)
    (hfww : 2 < p → eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w < ⊤)
    (hf : MemWeightedLp volume Q₀ σ p f) :
    MemWeightedLp volume Q₀ w p (dyadicSquareFunction Q₀ (fun y ↦ f y * σ y)) := by
  obtain ⟨C, -, hbound⟩ := eWeightedLpNorm_dyadicSquareFunction_twoWeight_ofReal_bound hd hp
  refine ⟨(measurable_dyadicSquareFunction Q₀ _).aestronglyMeasurable, ?_⟩
  refine (hbound Q₀ hQ₀ w σ f hw hσ hap hfwσ hfww hf).trans_lt ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2

/-- Real-valued norm inequality `weightedLpNorm ... ≤ C * ... * weightedLpNorm ...` under finite
joint $A_p$ and Fujii–Wilson $A_\infty$ characteristics. -/
theorem weightedLpNorm_dyadicSquareFunction_twoWeight_le {d : ℕ} (hd : d ≠ 0) {p : ℝ}
    (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q₀ : Set (Fin d → ℝ)), (Q₀ = Set.univ ∨ IsDyadicCube Q₀) →
        ∀ (w σ f : (Fin d → ℝ) → ℝ),
          IsWeightOn volume (dyadicSubcubes Q₀) Q₀ w →
          IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ →
          eRealJointApChar volume (dyadicSubcubes Q₀) w σ p < ⊤ →
          eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ < ⊤ →
          (2 < p → eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w < ⊤) →
          MemWeightedLp volume Q₀ σ p f →
          weightedLpNorm volume Q₀ w p (dyadicSquareFunction Q₀ (fun y ↦ f y * σ y)) ≤
            C * (jointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) *
              (if p ≤ 2 then
                (fujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)
              else
                (fujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) +
                  (fujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)) *
              weightedLpNorm volume Q₀ σ p f := by
  obtain ⟨C, hC0, hbound⟩ := eWeightedLpNorm_dyadicSquareFunction_twoWeight_ofReal_bound hd hp
  refine ⟨C, hC0, fun Q₀ hQ₀ w σ f hw hσ hap hfwσ hfww hf ↦ ?_⟩
  have hle := hbound Q₀ hQ₀ w σ f hw hσ hap hfwσ hfww hf
  have hrhs_fin :
      ENNReal.ofReal
          (C * (jointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) *
            (if p ≤ 2 then
              (fujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)
            else
              (fujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) +
                (fujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p))) *
          eWeightedLpNorm volume Q₀ σ p f ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.ne
  have hK_nn : 0 ≤ C * (jointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) *
      (if p ≤ 2 then
        (fujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)
      else
        (fujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) +
          (fujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)) := by
    rw [jointApChar_apply, fujiiWilsonChar_apply, fujiiWilsonChar_apply]
    refine mul_nonneg (mul_nonneg hC0.le (Real.rpow_nonneg ENNReal.toReal_nonneg _)) ?_
    split_ifs
    · exact Real.rpow_nonneg ENNReal.toReal_nonneg _
    · exact add_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have htr := ENNReal.toReal_mono hrhs_fin hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK_nn, ← weightedLpNorm_apply,
    ← weightedLpNorm_apply] at htr

private lemma image_preimage_funUnique_dyadicSubintervals1D (Q₀ : Set ℝ) :
    ((fun I : Set ℝ ↦ (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' I) '' dyadicSubintervals1D Q₀) =
      dyadicSubcubes ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Q₀) := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hfun : (fun v : Fin 1 → ℝ ↦ v 0) = ⇑e := (MeasurableEquiv.funUnique_apply (Fin 1) ℝ).symm
  ext Q
  simp only [Set.mem_image, mem_dyadicSubintervals1D_iff, mem_dyadicSubcubes_iff]
  constructor
  · rintro ⟨I, ⟨⟨k, m, rfl⟩, hIQ₀⟩, rfl⟩
    refine ⟨⟨-k, fun _ ↦ m, ?_⟩, Set.preimage_mono hIQ₀⟩
    ext v
    rw [TauCeti.dyadicCube_eq_pi, Set.mem_univ_pi, Fin.forall_fin_one, ← hfun, Set.mem_preimage,
      dyadicInterval1D_def]
  · rintro ⟨⟨k, m, rfl⟩, hQQ₀⟩
    have hpre : TauCeti.dyadicCube k m = e ⁻¹' dyadicInterval1D (-k) (m 0) := by
      ext v
      rw [TauCeti.dyadicCube_eq_pi, Set.mem_univ_pi, Fin.forall_fin_one, ← hfun, Set.mem_preimage,
        dyadicInterval1D_def, neg_neg]
    refine ⟨dyadicInterval1D (-k) (m 0), ⟨⟨-k, m 0, rfl⟩, ?_⟩, hpre.symm⟩
    exact e.surjective.preimage_subset_preimage_iff.mp (hpre ▸ hQQ₀)

/-- One-dimensional Lacey–Li two-weight bound on $\mathbb{R}$ for `dyadicSquareFunction1D` over
`dyadicSubintervals1D Q₀` (`Q₀ = Set.univ ∨ IsDyadicInterval1D Q₀`). -/
theorem eWeightedLpNorm_dyadicSquareFunction1D_twoWeight_bound {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ (Q₀ : Set ℝ), (Q₀ = Set.univ ∨ IsDyadicInterval1D Q₀) →
        ∀ (w σ f : ℝ → ℝ),
          IsWeightOn volume (dyadicSubintervals1D Q₀) Q₀ w →
          IsWeightOn volume (dyadicSubintervals1D Q₀) Q₀ σ →
          MemWeightedLp volume Q₀ σ p f →
          eWeightedLpNorm volume Q₀ w p (dyadicSquareFunction1D Q₀ (fun y ↦ f y * σ y)) ≤
            C * (eRealJointApChar volume (dyadicSubintervals1D Q₀) w σ p) ^ (1 / p) *
              (if p ≤ 2 then
                (eRealFujiiWilsonChar volume (dyadicSubintervals1D Q₀) σ) ^ (1 / p)
              else
                (eRealFujiiWilsonChar volume (dyadicSubintervals1D Q₀) w) ^ (1 / 2 - 1 / p) +
                  (eRealFujiiWilsonChar volume (dyadicSubintervals1D Q₀) σ) ^ (1 / p)) *
              eWeightedLpNorm volume Q₀ σ p f := by
  obtain ⟨C, hC0, hCtop, hbound⟩ :=
    eWeightedLpNorm_dyadicSquareFunction_twoWeight_bound (d := 1) one_ne_zero hp
  refine ⟨C, hC0, hCtop, fun Q₀ hQ₀ w σ f hw hσ hf ↦ ?_⟩
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hfun : (fun v : Fin 1 → ℝ ↦ v 0) = ⇑e := (MeasurableEquiv.funUnique_apply (Fin 1) ℝ).symm
  have hfam := image_preimage_funUnique_dyadicSubintervals1D Q₀
  have hQ₀' : e ⁻¹' Q₀ = Set.univ ∨ IsDyadicCube (e ⁻¹' Q₀) := by
    rcases hQ₀ with rfl | ⟨k, m, rfl⟩
    · exact Or.inl Set.preimage_univ
    · refine Or.inr ⟨-k, fun _ ↦ m, ?_⟩
      ext v
      rw [TauCeti.dyadicCube_eq_pi, Set.mem_univ_pi, Fin.forall_fin_one, ← hfun, Set.mem_preimage,
        dyadicInterval1D_def]
  have hw' : IsWeightOn volume (dyadicSubcubes (e ⁻¹' Q₀)) (e ⁻¹' Q₀) (w ∘ e) :=
    hfam ▸ (isWeightOn_comp_measurableEquiv_iff hmp).mpr hw
  have hσ' : IsWeightOn volume (dyadicSubcubes (e ⁻¹' Q₀)) (e ⁻¹' Q₀) (σ ∘ e) :=
    hfam ▸ (isWeightOn_comp_measurableEquiv_iff hmp).mpr hσ
  have hf' : MemWeightedLp volume (e ⁻¹' Q₀) (σ ∘ e) p (f ∘ e) :=
    (memWeightedLp_comp_measurableEquiv_iff hmp).mpr hf
  have hsf_eq : dyadicSquareFunction (e ⁻¹' Q₀) (fun v ↦ (f ∘ e) v * (σ ∘ e) v) =
      (dyadicSquareFunction1D Q₀ (fun y ↦ f y * σ y)) ∘ e := by
    ext v
    rw [← hfun]
    exact dyadicSquareFunction_fin_one_eq_dyadicSquareFunction1D Q₀ (fun y ↦ f y * σ y) v
  have hstep := hbound (e ⁻¹' Q₀) hQ₀' (w ∘ e) (σ ∘ e) (f ∘ e) hw' hσ' hf'
  rw [hsf_eq, eWeightedLpNorm_comp_measurableEquiv hmp,
    eWeightedLpNorm_comp_measurableEquiv hmp,
    ← hfam, eRealJointApChar_comp_measurableEquiv hmp,
    eRealFujiiWilsonChar_comp_measurableEquiv hmp,
    eRealFujiiWilsonChar_comp_measurableEquiv hmp] at hstep
  exact hstep

end MeasureTheory
