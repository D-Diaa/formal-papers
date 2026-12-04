module

public import PaperLib.Analysis.DyadicSquareFunction.Carleson

/-!
# Finite Dyadic Sparse Square Operators, Principal Stopping Trees, and the $1 < p \le 2$ Bound

This module defines the finite dyadic sparse square function operator on $\mathbb{R}^d$ (`Fin d →
ℝ`), proves the real-valued weighted Carleson embedding bridge and principal stopping-tree
decomposition on finite dyadic cube families, and establishes the quantitative two-weight bound in
the subquadratic and quadratic regime $1 < p \le 2$ under standard Lean axioms.

## Main declarations

* `MeasureTheory.eSparseSquareFunctionFinset`, `MeasureTheory.eSparseSquareFunctionFinset_def`,
  `MeasureTheory.eSparseSquareFunctionFinset_zero`,
  `MeasureTheory.measurable_eSparseSquareFunctionFinset`.
* `MeasureTheory.sum_weightMeasure_dyadicCarleson_rpow_le`: real-valued weighted Carleson
  embedding on finite dyadic subfamilies with packing constant $\Lambda$.
* `MeasureTheory.exists_dyadicPrincipalStopping_finset`: $\frac{1}{2}$-weight-sparse principal
  stopping tree and minimal stopping-ancestor map on any finite dyadic subfamily.
* `MeasureTheory.sum_weightMeasure_le_mul_fujiiWilsonChar`,
  `MeasureTheory.sum_measureReal_dyadicSparse_le`,
  `MeasureTheory.sum_measureReal_dyadicSparse_of_average_ge_le`: real-valued Fujii–Wilson weight
  packing, $\frac{1}{2}$-sparse volume packing, and high-weight-average level-set volume decay.
* `MeasureTheory.sparseSquareFunction_twoWeight_bound_le_two`: quantitative two-weight sparse
  square function bound for $1 < p \le 2$.
-/

public section

open Filter MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal Topology

namespace MeasureTheory

/-! ### 1. Finite Dyadic Sparse Square Function Operator and Basic Properties -/

section SparseOperator

variable {d : ℕ}

/-- Finite dyadic sparse square function operator over a finite index set `𝒮` of dyadic cubes in
$\mathbb{R}^d$:
$$\mathcal{A}_{\mathcal{S}}^{(2)}(u)(x)
  = \left(\sum_{s \in \mathcal{S}}
    \left(\fint_{Q(s)} u(y) \, dy\right)^2 \mathbf{1}_{Q(s)}(x)\right)^{1 / 2}.$$ -/
noncomputable def eSparseSquareFunctionFinset (𝒮 : Finset (ℤ × (Fin d → ℤ)))
    (u : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) : ℝ≥0∞ :=
  (∑ s ∈ 𝒮, (⨍⁻ y in TauCeti.dyadicCube s.1 s.2, u y ∂volume) ^ (2 : ℝ) *
    (TauCeti.dyadicCube s.1 s.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ^ (1 / 2 : ℝ)

/-- Definitional formula for `eSparseSquareFunctionFinset`. -/
theorem eSparseSquareFunctionFinset_def (𝒮 : Finset (ℤ × (Fin d → ℤ)))
    (u : (Fin d → ℝ) → ℝ≥0∞) (x : Fin d → ℝ) :
    eSparseSquareFunctionFinset 𝒮 u x =
      (∑ s ∈ 𝒮, (⨍⁻ y in TauCeti.dyadicCube s.1 s.2, u y ∂volume) ^ (2 : ℝ) *
        (TauCeti.dyadicCube s.1 s.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ^ (1 / 2 : ℝ) := by
  unfold eSparseSquareFunctionFinset; rfl

/-- Base-case witness: `eSparseSquareFunctionFinset` of the zero function vanishes identically. -/
@[simp]
theorem eSparseSquareFunctionFinset_zero (𝒮 : Finset (ℤ × (Fin d → ℤ))) (x : Fin d → ℝ) :
    eSparseSquareFunctionFinset 𝒮 0 x = 0 := by
  rw [eSparseSquareFunctionFinset_def]
  have h0 : (∑ s ∈ 𝒮,
      (⨍⁻ y in TauCeti.dyadicCube s.1 s.2, (0 : (Fin d → ℝ) → ℝ≥0∞) y ∂volume) ^ (2 : ℝ) *
        (TauCeti.dyadicCube s.1 s.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp [ENNReal.zero_rpow_of_pos two_pos]
  rw [h0, ENNReal.zero_rpow_of_pos (by norm_num)]

/-- Borel measurability of `eSparseSquareFunctionFinset`. -/
@[fun_prop]
theorem measurable_eSparseSquareFunctionFinset (𝒮 : Finset (ℤ × (Fin d → ℤ)))
    (u : (Fin d → ℝ) → ℝ≥0∞) :
    Measurable (eSparseSquareFunctionFinset 𝒮 u) := by
  rw [show eSparseSquareFunctionFinset 𝒮 u = _ from funext (eSparseSquareFunctionFinset_def 𝒮 u)]
  refine (𝒮.measurable_sum fun s _ ↦ ?_).pow_const (1 / 2 : ℝ)
  exact measurable_const.mul
    (measurable_const.indicator (TauCeti.measurableSet_dyadicCube s.1 s.2))

end SparseOperator

/-! ### 2. Real Weighted Cube Averages and Weighted Carleson Embedding Bridge -/

section WeightedCubeBridge

variable {d : ℕ}

private lemma dyadicCube_le_of_subset_op [NeZero d] {j k : ℤ} {m₁ m₂ : Fin d → ℤ}
    (hsub : TauCeti.dyadicCube j m₁ ⊆ TauCeti.dyadicCube k m₂) : j ≤ k := by
  have hvol := measure_mono (μ := volume) hsub
  rw [TauCeti.volume_dyadicCube, TauCeti.volume_dyadicCube, Fintype.card_fin] at hvol
  by_contra hlt
  exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol)
    (pow_lt_pow_left₀ (zpow_lt_zpow_right₀ one_lt_two (by omega)) (by positivity) (NeZero.ne d))

private lemma dyadicCube_ssubset_iff_lt_op [NeZero d] {j k : ℤ} {m₁ m₂ : Fin d → ℤ}
    (hsub : TauCeti.dyadicCube j m₁ ⊆ TauCeti.dyadicCube k m₂) :
    (TauCeti.dyadicCube j m₁ ⊂ TauCeti.dyadicCube k m₂) ↔ j < k := by
  refine ⟨fun hss ↦ lt_of_le_of_ne (dyadicCube_le_of_subset_op hsub) fun hjk ↦ hss.2 ?_,
    fun hlt ↦ ⟨hsub, fun hrev ↦ ?_⟩⟩
  · subst hjk
    obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty j m₁
    have hm : m₁ = m₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne) hx (hsub hx)
    rw [hm]
  · have := (dyadicCube_inj (Subset.antisymm hsub hrev)).1; omega

private lemma exists_maximal_in_finset_op [NeZero d] {U : Finset (ℤ × (Fin d → ℤ))}
    {q : ℤ × (Fin d → ℤ)} (hq : q ∈ U) :
    ∃ r ∈ U, TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube r.1 r.2 ∧
      ∀ r' ∈ U, TauCeti.dyadicCube r.1 r.2 ⊆ TauCeti.dyadicCube r'.1 r'.2 → r' = r := by
  classical
  let S := U.filter fun r ↦ TauCeti.dyadicCube q.1 q.2 ⊆ TauCeti.dyadicCube r.1 r.2
  have hSne : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, Subset.rfl⟩⟩
  obtain ⟨r, hrS, hmax⟩ := S.exists_maximalFor Prod.fst hSne
  obtain ⟨hrU, hqr⟩ := Finset.mem_filter.mp hrS
  refine ⟨r, hrU, hqr, fun r' hr'U hrr' ↦ ?_⟩
  have hr'S : r' ∈ S := Finset.mem_filter.mpr ⟨hr'U, hqr.trans hrr'⟩
  have hk : r.1 = r'.1 := le_antisymm (dyadicCube_le_of_subset_op hrr')
    (hmax hr'S (dyadicCube_le_of_subset_op hrr'))
  obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty r.1 r.2
  have hm : r.2 = r'.2 := by
    by_contra hne
    exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne) hx (hk ▸ hrr' hx)
  exact Prod.ext hk.symm hm.symm

private lemma vol_real_dyadicCube_pos_op (s : ℤ × (Fin d → ℤ)) :
    0 < volume.real (TauCeti.dyadicCube s.1 s.2) := by
  rw [measureReal_def, TauCeti.volume_dyadicCube, Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]
  positivity

private noncomputable def wCubeAvg (ν : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) : ℝ :=
  weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) /
    volume.real (TauCeti.dyadicCube s.1 s.2)

private noncomputable def wAvg (ν g : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) : ℝ :=
  (weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2))⁻¹ *
    ∫ x in TauCeti.dyadicCube s.1 s.2, g x ∂volume

private lemma eWeightMeasure_pos_and_ne_top_op {Q₀ : Set (Fin d → ℝ)}
    {ν : (Fin d → ℝ) → ℝ} (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν)
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) :
    0 < eWeightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) ∧
      eWeightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) ≠ ⊤ := by
  set S := TauCeti.dyadicCube s.1 s.2
  have hS_mem : S ∈ dyadicSubcubes Q₀ := ⟨⟨s.1, s.2, rfl⟩, hs⟩
  have hint : IntegrableOn ν S volume := hν.integrableOn hS_mem hs
  have hpos_ae : ∀ᵐ x ∂volume.restrict S, 0 < ν x :=
    ae_restrict_of_ae_restrict_of_subset hs hν.ae_pos
  have hfin : eWeightMeasure volume ν S ≠ ⊤ := by
    rw [eWeightMeasure_eq_ofReal_weightMeasure hint (hpos_ae.mono fun _ hx ↦ hx.le)]
    exact ENNReal.ofReal_ne_top
  refine ⟨pos_iff_ne_zero.mpr fun h0 ↦ ?_, hfin⟩
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (ν x)) (volume.restrict S) :=
    hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [eWeightMeasure_apply] at h0
  have : NeZero (volume.restrict S) :=
    ⟨by simpa [Measure.restrict_eq_zero] using (TauCeti.volume_dyadicCube_pos s.1 s.2).ne'⟩
  obtain ⟨_, hx0, hxpos⟩ := (((lintegral_eq_zero_iff' hmeas).mp h0).and hpos_ae).exists
  exact (ENNReal.ofReal_pos.mpr hxpos).ne' hx0

private lemma ofReal_weightMeasure_eq_op {Q₀ : Set (Fin d → ℝ)}
    {ν : (Fin d → ℝ) → ℝ} (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν)
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) :
    ENNReal.ofReal (weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2)) =
      eWeightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) :=
  (eWeightMeasure_eq_ofReal_weightMeasure (hν.integrableOn ⟨⟨s.1, s.2, rfl⟩, hs⟩ hs)
    ((ae_restrict_of_ae_restrict_of_subset hs hν.ae_pos).mono fun _ hx ↦ hx.le)).symm

private lemma weightMeasure_pos_op {Q₀ : Set (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν)
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) :
    0 < weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) := by
  obtain ⟨h0, -⟩ := eWeightMeasure_pos_and_ne_top_op hν hs
  rw [← ofReal_weightMeasure_eq_op hν hs] at h0
  exact ENNReal.ofReal_pos.mp h0

private lemma wCubeAvg_pos_op {Q₀ : Set (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν)
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) :
    0 < wCubeAvg ν s :=
  div_pos (weightMeasure_pos_op hν hs) (vol_real_dyadicCube_pos_op s)

private lemma wCubeAvg_mul_vol_op (ν : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) :
    wCubeAvg ν s * volume.real (TauCeti.dyadicCube s.1 s.2) =
      weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) :=
  div_mul_cancel₀ _ (vol_real_dyadicCube_pos_op s).ne'

private lemma weightMeasure_mul_wAvg_op {Q₀ : Set (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν) (g : (Fin d → ℝ) → ℝ)
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) :
    weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) * wAvg ν g s =
      ∫ x in TauCeti.dyadicCube s.1 s.2, g x ∂volume :=
  mul_inv_cancel_left₀ (weightMeasure_pos_op hν hs).ne' _

private lemma wAvg_nonneg_op {Q₀ : Set (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν) {g : (Fin d → ℝ) → ℝ}
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀)
    (hg : ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube s.1 s.2), 0 ≤ g x) :
    0 ≤ wAvg ν g s :=
  mul_nonneg (inv_nonneg.mpr (weightMeasure_pos_op hν hs).le) (integral_nonneg_of_ae hg)

private lemma ofReal_wCubeAvg_eq_setLAverage_op {Q₀ : Set (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν)
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) :
    ENNReal.ofReal (wCubeAvg ν s) =
      ⨍⁻ x in TauCeti.dyadicCube s.1 s.2, ENNReal.ofReal (ν x) ∂volume := by
  rw [wCubeAvg, div_eq_mul_inv, ENNReal.ofReal_mul (weightMeasure_pos_op hν hs).le,
    ofReal_weightMeasure_eq_op hν hs, eWeightMeasure_apply,
    ENNReal.ofReal_inv_of_pos (vol_real_dyadicCube_pos_op s), measureReal_def,
    ENNReal.ofReal_toReal (TauCeti.volume_dyadicCube_ne_top s.1 s.2),
    setLAverage_eq, ENNReal.div_eq_inv_mul, mul_comm]

private lemma wCubeAvg_ap_le_jointApChar_op {Q₀ : Set (Fin d → ℝ)} {w σ : (Fin d → ℝ) → ℝ}
    (hw : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ w)
    (hσ : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ) {p : ℝ}
    (hap : eRealJointApChar volume (dyadicSubcubes Q₀) w σ p < ⊤)
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) :
    wCubeAvg w s * (wCubeAvg σ s) ^ (p - 1) ≤
      jointApChar volume (dyadicSubcubes Q₀) w σ p := by
  have hS_mem : TauCeti.dyadicCube s.1 s.2 ∈ dyadicSubcubes Q₀ := ⟨⟨s.1, s.2, rfl⟩, hs⟩
  have hle : eRealJointApTerm volume (TauCeti.dyadicCube s.1 s.2) w σ p ≤
      eRealJointApChar volume (dyadicSubcubes Q₀) w σ p :=
    le_iSup₂ (f := fun Q (_ : Q ∈ dyadicSubcubes Q₀) ↦ eRealJointApTerm volume Q w σ p) _ hS_mem
  have heq : ENNReal.ofReal (wCubeAvg w s * (wCubeAvg σ s) ^ (p - 1)) =
      eRealJointApTerm volume (TauCeti.dyadicCube s.1 s.2) w σ p := by
    rw [ENNReal.ofReal_mul (wCubeAvg_pos_op hw hs).le,
      ← ENNReal.ofReal_rpow_of_pos (wCubeAvg_pos_op hσ hs),
      ofReal_wCubeAvg_eq_setLAverage_op hw hs, ofReal_wCubeAvg_eq_setLAverage_op hσ hs,
      eRealJointApTerm_apply, eJointApTerm_apply]
  rw [← heq] at hle
  have htr := ENNReal.toReal_mono hap.ne hle
  rwa [ENNReal.toReal_ofReal (by positivity [wCubeAvg_pos_op hw hs, wCubeAvg_pos_op hσ hs]),
    ← jointApChar_apply] at htr

private lemma integrableOn_mul_of_lintegral_rpow_lt_top_op {Q₀ : Set (Fin d → ℝ)}
    {K : ℤ} {M : Fin d → ℤ} (hKM : TauCeti.dyadicCube K M ⊆ Q₀)
    {ν h : (Fin d → ℝ) → ℝ} {q : ℝ} (hq : 1 < q)
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν)
    (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x)
    (hlp : ∫⁻ x in TauCeti.dyadicCube K M,
      ENNReal.ofReal (h x ^ q) * ENNReal.ofReal (ν x) ∂volume < ⊤) :
    IntegrableOn (fun x ↦ h x * ν x) (TauCeti.dyadicCube K M) volume := by
  set Q := TauCeti.dyadicCube K M
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  set q' : ℝ := q / (q - 1)
  have hconj : q.HolderConjugate q' :=
    Real.holderConjugate_iff.mpr ⟨hq, by dsimp [q']; field_simp [hq1.ne']; ring⟩
  have hq'0 : 0 < q' := hconj.symm.pos
  have hν_int : IntegrableOn ν Q volume := hν.integrableOn ⟨⟨K, M, rfl⟩, hKM⟩ hKM
  have hν_nn : ∀ᵐ x ∂volume.restrict Q, 0 ≤ ν x :=
    (ae_restrict_of_ae_restrict_of_subset hKM hν.ae_pos).mono fun _ hx ↦ hx.le
  refine ⟨hh_meas.aestronglyMeasurable.mul hν_int.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have hae : ∀ᵐ x ∂volume.restrict Q,
      ‖h x * ν x‖ₑ =
        (ENNReal.ofReal (h x ^ q) * ENNReal.ofReal (ν x)) ^ (1 / q) *
          (ENNReal.ofReal (ν x)) ^ (1 / q') := by
    filter_upwards [hν_nn] with x hx
    have hpow : ENNReal.ofReal (h x ^ q) ^ (1 / q) = ENNReal.ofReal (h x) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hh_nn x) _)
        (one_div_nonneg.mpr hq0.le), ← Real.rpow_mul (hh_nn x),
        mul_one_div_cancel hq0.ne', Real.rpow_one]
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hh_nn x) hx),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le), hpow, mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.mpr hq0.le) (one_div_nonneg.mpr hq'0.le),
      one_div q, one_div q', hconj.inv_add_inv_eq_one, ENNReal.rpow_one,
      ← ENNReal.ofReal_mul (hh_nn x)]
  rw [lintegral_congr_ae hae]
  have hfg := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Q) hconj
    ((((hh_meas.pow_const q).ennreal_ofReal.aemeasurable).mul
      hν_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal).pow_const (1 / q))
    (hν_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal.pow_const (1 / q'))
  refine hfg.trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · have heq : ∫⁻ a in Q,
        (((fun x ↦ ENNReal.ofReal (h x ^ q)) * fun x ↦ ENNReal.ofReal (ν x)) a ^ (1 / q)) ^ q
          ∂volume =
        ∫⁻ x in Q, ENNReal.ofReal (h x ^ q) * ENNReal.ofReal (ν x) ∂volume :=
      lintegral_congr fun _ ↦ by
        dsimp only [Pi.mul_apply]
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    rw [heq]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hlp.ne
  · have heq : ∫⁻ x in Q, ((ENNReal.ofReal (ν x)) ^ (1 / q')) ^ q' ∂volume =
        eWeightMeasure volume ν Q :=
      lintegral_congr fun _ ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'0.ne', ENNReal.rpow_one]
    rw [heq]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq'0.le)
      (eWeightMeasure_pos_and_ne_top_op hν (s := (K, M)) hKM).2

/-- **Real-Valued Weighted Dyadic Carleson Embedding**: if `𝒯` is a finite collection of dyadic
subcubes of $Q_{\mathrm{top}} = Q(K, M) \subseteq Q_0$ satisfying the weighted packing
bound $\sum_{s \in H} \nu(Q(s)) \le \Lambda \, \nu(Q(r))$ for every $r \in \mathcal{T}$ and every
subfamily $H \subseteq \mathcal{T}$ of subcubes of $Q(r)$, then for every $1 < q < \infty$ and
every nonnegative Borel measurable $h : \mathbb{R}^d \to \mathbb{R}$ in $L^q(Q_{\mathrm{top}},
\nu)$,
$$\sum_{s \in \mathcal{T}} \nu(Q(s))
    \left(\frac{1}{\nu(Q(s))} \int_{Q(s)} h(y) \nu(y) \, dy\right)^q
  \le \Lambda \, \frac{q \cdot 2^q}{q - 1}
    \int_{Q_{\mathrm{top}}} h(x)^q \nu(x) \, dx.$$ -/
theorem sum_weightMeasure_dyadicCarleson_rpow_le {Q₀ : Set (Fin d → ℝ)}
    {K : ℤ} {M : Fin d → ℤ} (hKM : TauCeti.dyadicCube K M ⊆ Q₀)
    {ν h : (Fin d → ℝ) → ℝ} {q : ℝ} (hq : 1 < q)
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν)
    (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x)
    (hlp : ∫⁻ x in TauCeti.dyadicCube K M,
      ENNReal.ofReal (h x ^ q) * ENNReal.ofReal (ν x) ∂volume < ⊤)
    {𝒯 : Finset (ℤ × (Fin d → ℤ))}
    (h𝒯 : ∀ s ∈ 𝒯, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube K M)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hpack : ∀ r ∈ 𝒯, ∀ H ⊆ 𝒯,
      (∀ s ∈ H, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube r.1 r.2) →
      (∑ s ∈ H, weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2)) ≤
        Λ * weightMeasure volume ν (TauCeti.dyadicCube r.1 r.2)) :
    (∑ s ∈ 𝒯, weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) *
        ((weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2))⁻¹ *
          ∫ y in TauCeti.dyadicCube s.1 s.2, h y * ν y ∂volume) ^ q) ≤
      Λ * (q * 2 ^ q / (q - 1)) *
        (∫⁻ x in TauCeti.dyadicCube K M,
          ENNReal.ofReal (h x ^ q) * ENNReal.ofReal (ν x) ∂volume).toReal := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  set Qtop := TauCeti.dyadicCube K M
  have hν_int : IntegrableOn ν Qtop volume := hν.integrableOn ⟨⟨K, M, rfl⟩, hKM⟩ hKM
  have hν_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (ν x)) (volume.restrict Qtop) :=
    hν_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hhν_int : IntegrableOn (fun y ↦ h y * ν y) Qtop volume :=
    integrableOn_mul_of_lintegral_rpow_lt_top_op hKM hq hν hh_meas hh_nn hlp
  let μν : Measure (Fin d → ℝ) :=
    (volume.restrict Qtop).withDensity (fun x ↦ ENNReal.ofReal (ν x))
  let u : (Fin d → ℝ) → ℝ≥0∞ := Qtop.indicator fun x ↦ ENNReal.ofReal (h x)
  have hu_meas : Measurable u :=
    hh_meas.ennreal_ofReal.indicator (TauCeti.measurableSet_dyadicCube K M)
  have hμν_cube : ∀ s ∈ 𝒯,
      μν (TauCeti.dyadicCube s.1 s.2) =
        ENNReal.ofReal (weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2)) := by
    intro s hs
    dsimp only [μν]
    rw [withDensity_apply _ (TauCeti.measurableSet_dyadicCube s.1 s.2),
      Measure.restrict_restrict_of_subset (h𝒯 s hs), ← eWeightMeasure_apply,
      ofReal_weightMeasure_eq_op hν ((h𝒯 s hs).trans hKM)]
  have hpack_enn : ∀ r ∈ 𝒯, ∀ H ⊆ 𝒯,
      (∀ s ∈ H, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube r.1 r.2) →
      ∑ s ∈ H, μν (TauCeti.dyadicCube s.1 s.2) ≤
        ENNReal.ofReal Λ * μν (TauCeti.dyadicCube r.1 r.2) := by
    intro r hr H hH hHr
    rw [Finset.sum_congr rfl fun s hs ↦ hμν_cube s (hH hs), hμν_cube r hr,
      ← ENNReal.ofReal_sum_of_nonneg fun s hs ↦
        (weightMeasure_pos_op hν ((h𝒯 s (hH hs)).trans hKM)).le,
      ← ENNReal.ofReal_mul hΛ]
    exact ENNReal.ofReal_le_ofReal (hpack r hr H hH hHr)
  have hcarl := sum_dyadicCarleson_rpow_le μν 𝒯 hpack_enn hu_meas.aemeasurable hq
  have havg_eq : ∀ s ∈ 𝒯,
      ⨍⁻ y in TauCeti.dyadicCube s.1 s.2, u y ∂μν =
        ENNReal.ofReal (wAvg ν (fun y ↦ h y * ν y) s) := by
    intro s hs
    set S := TauCeti.dyadicCube s.1 s.2
    have hS_sub : S ⊆ Qtop := h𝒯 s hs
    have hS_Q₀ : S ⊆ Q₀ := hS_sub.trans hKM
    have hν_nn_S : ∀ᵐ y ∂volume.restrict S, 0 ≤ ν y :=
      (ae_restrict_of_ae_restrict_of_subset hS_Q₀ hν.ae_pos).mono fun _ hy ↦ hy.le
    have hlin_S : ∫⁻ y in S, u y ∂μν =
        ENNReal.ofReal (∫ y in S, (h y * ν y) ∂volume) := by
      dsimp only [μν]
      rw [restrict_withDensity (TauCeti.measurableSet_dyadicCube s.1 s.2),
        Measure.restrict_restrict_of_subset hS_sub,
        lintegral_withDensity_eq_lintegral_mul_non_measurable₀ (volume.restrict S)
          (hν_aem.mono_measure (Measure.restrict_mono hS_sub le_rfl))
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
        ofReal_integral_eq_lintegral_ofReal (hhν_int.mono_set hS_sub)
          (hν_nn_S.mono fun y hy ↦ mul_nonneg (hh_nn y) hy)]
      refine lintegral_congr_ae
        ((ae_restrict_mem (TauCeti.measurableSet_dyadicCube s.1 s.2)).mono fun y hy ↦ ?_)
      simp only [Pi.mul_apply, u, Set.indicator_of_mem (hS_sub hy)]
      rw [ENNReal.ofReal_mul (hh_nn y), mul_comm]
    rw [setLAverage_eq, hlin_S, hμν_cube s hs, ENNReal.div_eq_inv_mul,
      ← ENNReal.ofReal_inv_of_pos (weightMeasure_pos_op hν hS_Q₀),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (weightMeasure_pos_op hν hS_Q₀).le), ← wAvg]
  have hlhs_eq : ENNReal.ofReal (∑ s ∈ 𝒯,
        weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) *
          (wAvg ν (fun y ↦ h y * ν y) s) ^ q) =
      ∑ s ∈ 𝒯, μν (TauCeti.dyadicCube s.1 s.2) *
        (⨍⁻ y in TauCeti.dyadicCube s.1 s.2, u y ∂μν) ^ q := by
    have hnn : ∀ s ∈ 𝒯, 0 ≤ wAvg ν (fun y ↦ h y * ν y) s := fun s hs ↦
      wAvg_nonneg_op hν ((h𝒯 s hs).trans hKM)
        ((ae_restrict_of_ae_restrict_of_subset ((h𝒯 s hs).trans hKM) hν.ae_pos).mono
          fun y hy ↦ mul_nonneg (hh_nn y) hy.le)
    rw [ENNReal.ofReal_sum_of_nonneg fun s hs ↦
      mul_nonneg (weightMeasure_pos_op hν ((h𝒯 s hs).trans hKM)).le (Real.rpow_nonneg (hnn s hs) _)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [ENNReal.ofReal_mul (weightMeasure_pos_op hν ((h𝒯 s hs).trans hKM)).le,
      ← ENNReal.ofReal_rpow_of_nonneg (hnn s hs) hq0.le, hμν_cube s hs, havg_eq s hs]
  have hrhs_int : ∫⁻ x, u x ^ q ∂μν =
      ∫⁻ x in Qtop, ENNReal.ofReal (h x ^ q) * ENNReal.ofReal (ν x) ∂volume := by
    dsimp only [μν]
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ (volume.restrict Qtop) hν_aem
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine lintegral_congr_ae ((ae_restrict_mem (TauCeti.measurableSet_dyadicCube K M)).mono
      fun x hx ↦ ?_)
    simp only [Pi.mul_apply, u, Qtop, Set.indicator_of_mem hx]
    rw [← ENNReal.ofReal_rpow_of_nonneg (hh_nn x) hq0.le, mul_comm]
  rw [← hlhs_eq, hrhs_int] at hcarl
  have hrhs_fin : ENNReal.ofReal Λ * ENNReal.ofReal (q * 2 ^ q / (q - 1)) *
      (∫⁻ x in Qtop, ENNReal.ofReal (h x ^ q) * ENNReal.ofReal (ν x) ∂volume) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hlp.ne
  have htr := ENNReal.toReal_mono hrhs_fin hcarl
  have hlhs_nn : 0 ≤ ∑ s ∈ 𝒯, weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) *
      (wAvg ν (fun y ↦ h y * ν y) s) ^ q := by
    refine Finset.sum_nonneg fun s hs ↦
      mul_nonneg (weightMeasure_pos_op hν ((h𝒯 s hs).trans hKM)).le (Real.rpow_nonneg ?_ _)
    exact wAvg_nonneg_op hν ((h𝒯 s hs).trans hKM)
      ((ae_restrict_of_ae_restrict_of_subset ((h𝒯 s hs).trans hKM) hν.ae_pos).mono
        fun y hy ↦ mul_nonneg (hh_nn y) hy.le)
  rw [ENNReal.toReal_ofReal hlhs_nn, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hΛ, ENNReal.toReal_ofReal (by positivity)] at htr
  exact htr

end WeightedCubeBridge

/-! ### 3. Two-Weight Sparse Bound in the Regime $1 < p \le 2$ -/

section LeTwo

variable {d : ℕ}

private lemma sum_rpow_le_of_pos_le_one {α : Type*} (s : Finset α) (f : α → ℝ≥0∞)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ a ∈ s, f a) ^ r ≤ ∑ a ∈ s, (f a) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hr0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1).trans (add_le_add le_rfl ih)

private lemma zero_lt_rhs_chars_op {Q₀ : Set (Fin d → ℝ)} {K : ℤ} {M : Fin d → ℤ}
    (hKM : TauCeti.dyadicCube K M ⊆ Q₀) {w σ : (Fin d → ℝ) → ℝ}
    (hw : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ w)
    (hσ : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ) (p : ℝ) :
    0 < eRealJointApChar volume (dyadicSubcubes Q₀) w σ p ∧
      1 ≤ eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ ∧
      1 ≤ eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w := by
  set Q := TauCeti.dyadicCube K M
  have hQ_mem : Q ∈ dyadicSubcubes Q₀ := ⟨⟨K, M, rfl⟩, hKM⟩
  obtain ⟨hw0, hwtop⟩ := eWeightMeasure_pos_and_ne_top_op hw (s := (K, M)) hKM
  obtain ⟨hσ0, hσtop⟩ := eWeightMeasure_pos_and_ne_top_op hσ (s := (K, M)) hKM
  have hQvol0 := (TauCeti.volume_dyadicCube_pos K M).ne'
  have hQvoltop := TauCeti.volume_dyadicCube_ne_top K M
  have hw_avg0 : 0 < ⨍⁻ x in Q, ENNReal.ofReal (w x) ∂volume := by
    rw [setLAverage_eq, ENNReal.div_pos_iff]; exact ⟨hw0.ne', hQvoltop⟩
  have hσ_avg0 : 0 < ⨍⁻ x in Q, ENNReal.ofReal (σ x) ∂volume := by
    rw [setLAverage_eq, ENNReal.div_pos_iff]; exact ⟨hσ0.ne', hQvoltop⟩
  have hσ_avgtop : (⨍⁻ x in Q, ENNReal.ofReal (σ x) ∂volume) ≠ ⊤ := by
    rw [setLAverage_eq]; exact ENNReal.div_ne_top hσtop hQvol0
  have hap_pos : 0 < eRealJointApChar volume (dyadicSubcubes Q₀) w σ p := by
    refine (ENNReal.mul_pos hw_avg0.ne'
      (ENNReal.rpow_pos (p := p - 1) hσ_avg0 hσ_avgtop).ne').trans_le ?_
    rw [← eJointApTerm_apply, ← eRealJointApTerm_apply]
    exact le_iSup₂
      (f := fun R (_ : R ∈ dyadicSubcubes Q₀) ↦ eRealJointApTerm volume R w σ p) Q hQ_mem
  have hQm : NullMeasurableSet Q volume :=
    (TauCeti.measurableSet_dyadicCube K M).nullMeasurableSet
  exact ⟨hap_pos,
    one_le_eRealFujiiWilsonChar hQ_mem hQm hQvoltop hσ0.ne' hσtop,
    one_le_eRealFujiiWilsonChar hQ_mem hQm hQvoltop hw0.ne' hwtop⟩

private lemma eSparseSquareFunctionFinset_eq_zero_of_lp_zero_op
    {Q₀ : Set (Fin d → ℝ)} {K : ℤ} {M : Fin d → ℤ} (hKM : TauCeti.dyadicCube K M ⊆ Q₀)
    {𝒮 : Finset (ℤ × (Fin d → ℤ))}
    (h𝒮 : ∀ s ∈ 𝒮, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube K M)
    {σ f : (Fin d → ℝ) → ℝ} {p : ℝ} (hp0 : 0 < p)
    (hσ : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ)
    (hf : MemWeightedLp volume (TauCeti.dyadicCube K M) σ p f)
    (hf0 : eWeightedLpNorm volume (TauCeti.dyadicCube K M) σ p f = 0) (x : Fin d → ℝ) :
    eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x = 0 := by
  have hσ_pos : ∀ᵐ y ∂volume.restrict (TauCeti.dyadicCube K M), 0 < σ y :=
    ae_restrict_of_ae_restrict_of_subset hKM hσ.ae_pos
  have hσ_meas : AEMeasurable (fun y ↦ ENNReal.ofReal (σ y))
      (volume.restrict (TauCeti.dyadicCube K M)) :=
    (hσ.integrableOn ⟨⟨K, M, rfl⟩, hKM⟩ hKM).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hf_meas : AEMeasurable (fun y ↦ ENNReal.ofReal (|f y| ^ p))
      (volume.restrict (TauCeti.dyadicCube K M)) :=
    (hf.1.norm.aemeasurable.pow_const p).ennreal_ofReal
  have hlin0 : ∫⁻ y in TauCeti.dyadicCube K M,
      ENNReal.ofReal (|f y| ^ p) * ENNReal.ofReal (σ y) ∂volume = 0 := by
    rw [← eWeightedLpNorm_rpow volume _ σ hp0.ne' f, hf0, ENNReal.zero_rpow_of_pos hp0]
  have hae_prod0 := (lintegral_eq_zero_iff' (hf_meas.mul hσ_meas)).mp hlin0
  have hae_fσ0 : (fun y ↦ ENNReal.ofReal |f y * σ y|) =ᵐ[volume.restrict
      (TauCeti.dyadicCube K M)] 0 := by
    filter_upwards [hae_prod0, hσ_pos] with y hy0 hyσ
    dsimp only [Pi.mul_apply, Pi.zero_apply] at hy0
    have hfy0 : f y = 0 := by
      rcases mul_eq_zero.mp hy0 with hfp | hσ0
      · by_contra hne
        exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hne) p)).ne' hfp
      · exact ((ENNReal.ofReal_pos.mpr hyσ).ne' hσ0).elim
    simp [hfy0]
  rw [eSparseSquareFunctionFinset_def]
  have hsum0 : (∑ s ∈ 𝒮,
      (⨍⁻ y in TauCeti.dyadicCube s.1 s.2, ENNReal.ofReal |f y * σ y| ∂volume) ^ (2 : ℝ) *
        (TauCeti.dyadicCube s.1 s.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have havg0 : ⨍⁻ y in TauCeti.dyadicCube s.1 s.2,
        ENNReal.ofReal |f y * σ y| ∂volume = 0 := by
      rw [setLAverage_eq,
        lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset (h𝒮 s hs) hae_fσ0)]
      simp
    rw [havg0, ENNReal.zero_rpow_of_pos two_pos, zero_mul]
  rw [hsum0, ENNReal.zero_rpow_of_pos (by norm_num)]

private lemma setLAverage_ofReal_abs_mul_eq_op {Q₀ : Set (Fin d → ℝ)} {K : ℤ} {M : Fin d → ℤ}
    (hKM : TauCeti.dyadicCube K M ⊆ Q₀) {σ f f₀ : (Fin d → ℝ) → ℝ} {p : ℝ} (hp : 1 < p)
    (hσ : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ)
    (hf₀_meas : Measurable f₀)
    (hf_eq : f =ᵐ[volume.restrict (TauCeti.dyadicCube K M)] f₀)
    (hlp : ∫⁻ x in TauCeti.dyadicCube K M,
      ENNReal.ofReal (|f₀ x| ^ p) * ENNReal.ofReal (σ x) ∂volume < ⊤)
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube K M) :
    ⨍⁻ y in TauCeti.dyadicCube s.1 s.2, ENNReal.ofReal |f y * σ y| ∂volume =
      ENNReal.ofReal (wCubeAvg σ s * wAvg σ (fun y ↦ |f₀ y| * σ y) s) := by
  set S := TauCeti.dyadicCube s.1 s.2
  have hS_Q₀ : S ⊆ Q₀ := hs.trans hKM
  have hσ_pos_S : ∀ᵐ y ∂volume.restrict S, 0 < σ y :=
    ae_restrict_of_ae_restrict_of_subset hS_Q₀ hσ.ae_pos
  have hf_eq_S : f =ᵐ[volume.restrict S] f₀ := ae_restrict_of_ae_restrict_of_subset hs hf_eq
  have hint : IntegrableOn (fun y ↦ |f₀ y| * σ y) S volume :=
    (integrableOn_mul_of_lintegral_rpow_lt_top_op hKM hp hσ hf₀_meas.norm
      (fun _ ↦ abs_nonneg _) hlp).mono_set hs
  have hlin : ∫⁻ y in S, ENNReal.ofReal |f y * σ y| ∂volume =
      ENNReal.ofReal (∫ y in S, (|f₀ y| * σ y) ∂volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (hσ_pos_S.mono fun y hy ↦ mul_nonneg (abs_nonneg _) hy.le)]
    refine lintegral_congr_ae ((hf_eq_S.and hσ_pos_S).mono fun y ⟨hfy, hσy⟩ ↦ ?_)
    dsimp only
    rw [hfy, abs_mul, abs_of_pos hσy]
  have hrhs_eq : wCubeAvg σ s * wAvg σ (fun y ↦ |f₀ y| * σ y) s =
      (volume.real S)⁻¹ * ∫ y in S, (|f₀ y| * σ y) ∂volume := by
    rw [wCubeAvg, div_eq_mul_inv, mul_right_comm, weightMeasure_mul_wAvg_op hσ _ hS_Q₀, mul_comm]
  rw [setLAverage_eq, hlin, hrhs_eq, ENNReal.div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr (vol_real_dyadicCube_pos_op s).le),
    ENNReal.ofReal_inv_of_pos (vol_real_dyadicCube_pos_op s), measureReal_def,
    ENNReal.ofReal_toReal (TauCeti.volume_dyadicCube_ne_top s.1 s.2)]

private lemma lintegral_finset_sum_ae_op {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : Measure α} {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Sparse Square Function Two-Weight Bound for $1 < p \le 2$**: on any top dyadic cube
$Q_{\mathrm{top}} = Q(K, M) \subseteq Q_0$ and any finite $\frac{1}{2}$-Lebesgue-sparse family
$\mathcal{S}$ of dyadic subcubes of $Q_{\mathrm{top}}$,
$$\|\mathcal{A}_{\mathcal{S}}^{(2)}(|f \sigma|)\|_{L^p(Q_{\mathrm{top}}, w)}
  \le \left(\frac{2 p \cdot 2^p}{p - 1}\right)^{1 / p}
    [w, \sigma]_{A_p, \mathcal{D}(Q_0)}^{1 / p}
    [\sigma]_{A_\infty, \mathcal{D}(Q_0)}^{1 / p}
    \|f\|_{L^p(Q_{\mathrm{top}}, \sigma)}^{\mathrm{e}}.$$ -/
theorem sparseSquareFunction_twoWeight_bound_le_two {p : ℝ} (hp : 1 < p)
    (hp2 : p ≤ 2) {Q₀ : Set (Fin d → ℝ)} {K : ℤ} {M : Fin d → ℤ}
    (hKM : TauCeti.dyadicCube K M ⊆ Q₀)
    {𝒮 : Finset (ℤ × (Fin d → ℤ))} {E : (ℤ × (Fin d → ℤ)) → Set (Fin d → ℝ)}
    (h𝒮 : ∀ s ∈ 𝒮, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube K M)
    (hE_meas : ∀ s ∈ 𝒮, MeasurableSet (E s))
    (hE_sub : ∀ s ∈ 𝒮, E s ⊆ TauCeti.dyadicCube s.1 s.2)
    (hE_disj : (𝒮 : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint E)
    (hE_sparse : ∀ s ∈ 𝒮, volume (TauCeti.dyadicCube s.1 s.2) ≤ 2 * volume (E s))
    {w σ f : (Fin d → ℝ) → ℝ}
    (hw : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ w)
    (hσ : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ)
    (hf : MemWeightedLp volume (TauCeti.dyadicCube K M) σ p f) :
    (∫⁻ x in TauCeti.dyadicCube K M,
        (eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x) ^ p *
          ENNReal.ofReal (w x) ∂volume) ^ (1 / p) ≤
      ENNReal.ofReal ((2 * p * 2 ^ p / (p - 1)) ^ (1 / p)) *
        (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) *
        (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p) *
        eWeightedLpNorm volume (TauCeti.dyadicCube K M) σ p f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1p_pos : 0 < 1 / p := one_div_pos.mpr hp0
  set Qtop := TauCeti.dyadicCube K M
  rcases eq_or_lt_of_le (zero_le : 0 ≤ eWeightedLpNorm volume Qtop σ p f) with hf0 | hf_pos
  · have hz := eSparseSquareFunctionFinset_eq_zero_of_lp_zero_op hKM h𝒮 hp0 hσ hf hf0.symm
    have h0_int : ∫⁻ x in Qtop,
        (eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x) ^ p *
          ENNReal.ofReal (w x) ∂volume = 0 := by
      refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
      rw [hz x, ENNReal.zero_rpow_of_pos hp0, zero_mul]
    rw [h0_int, ENNReal.zero_rpow_of_pos h1p_pos]
    exact zero_le
  obtain ⟨hap_pos, hfwσ_one, -⟩ := zero_lt_rhs_chars_op hKM hw hσ p
  have hC_pos : 0 < ENNReal.ofReal ((2 * p * 2 ^ p / (p - 1)) ^ (1 / p)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hfwσ_rpow_pos : 0 < (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p) :=
    zero_lt_one.trans_le (ENNReal.one_rpow (1 / p) ▸ ENNReal.rpow_le_rpow hfwσ_one h1p_pos.le)
  by_cases hfin_chars :
      eRealJointApChar volume (dyadicSubcubes Q₀) w σ p = ⊤ ∨
        eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ = ⊤
  · have hrhs_top :
        ENNReal.ofReal ((2 * p * 2 ^ p / (p - 1)) ^ (1 / p)) *
          (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) *
          (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p) *
          eWeightedLpNorm volume Qtop σ p f = ⊤ := by
      rcases hfin_chars with hap_top | hfw_top
      · rw [hap_top, ENNReal.top_rpow_of_pos h1p_pos, ENNReal.mul_top hC_pos.ne',
          ENNReal.top_mul hfwσ_rpow_pos.ne', ENNReal.top_mul hf_pos.ne']
      · have hap_rpow_pos :
            0 < (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) := by
          by_cases h : eRealJointApChar volume (dyadicSubcubes Q₀) w σ p = ⊤
          · rw [h, ENNReal.top_rpow_of_pos h1p_pos]; exact ENNReal.zero_lt_top
          · exact ENNReal.rpow_pos hap_pos h
        rw [hfw_top, ENNReal.top_rpow_of_pos h1p_pos,
          ENNReal.mul_top (ENNReal.mul_pos hC_pos.ne' hap_rpow_pos.ne').ne',
          ENNReal.top_mul hf_pos.ne']
    rw [hrhs_top]; exact le_top
  push Not at hfin_chars
  obtain ⟨hap_ne, hfwσ_ne⟩ := hfin_chars
  have hap_lt : eRealJointApChar volume (dyadicSubcubes Q₀) w σ p < ⊤ := hap_ne.lt_top
  have hfwσ_lt : eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ < ⊤ := hfwσ_ne.lt_top
  let f₀ : (Fin d → ℝ) → ℝ := hf.1.mk f
  have hf₀_meas : Measurable f₀ := hf.1.measurable_mk
  have hf_eq : f =ᵐ[volume.restrict Qtop] f₀ := hf.1.ae_eq_mk
  have hlp_eq : ∫⁻ x in Qtop, ENNReal.ofReal (|f₀ x| ^ p) * ENNReal.ofReal (σ x) ∂volume =
      eWeightedLpNorm volume Qtop σ p f ^ p := by
    rw [eWeightedLpNorm_rpow volume Qtop σ hp0.ne' f]
    exact lintegral_congr_ae (hf_eq.mono fun x hx ↦ by dsimp only; rw [hx])
  have hlp_lt : ∫⁻ x in Qtop, ENNReal.ofReal (|f₀ x| ^ p) * ENNReal.ofReal (σ x) ∂volume < ⊤ := by
    rw [hlp_eq]; exact ENNReal.rpow_lt_top_of_nonneg hp0.le hf.2.ne
  let cTerm : (ℤ × (Fin d → ℤ)) → ℝ := fun s ↦
    (wCubeAvg σ s * wAvg σ (fun y ↦ |f₀ y| * σ y) s) ^ p
  have hcTerm_nn : ∀ s ∈ 𝒮, 0 ≤ cTerm s := fun s hs ↦ by
    refine Real.rpow_nonneg (mul_nonneg (wCubeAvg_pos_op hσ ((h𝒮 s hs).trans hKM)).le ?_) _
    exact wAvg_nonneg_op hσ ((h𝒮 s hs).trans hKM)
      ((ae_restrict_of_ae_restrict_of_subset ((h𝒮 s hs).trans hKM) hσ.ae_pos).mono
        fun y hy ↦ mul_nonneg (abs_nonneg _) hy.le)
  have hpt : ∀ x : Fin d → ℝ,
      (eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x) ^ p ≤
        ∑ s ∈ 𝒮, ENNReal.ofReal (cTerm s) *
          (TauCeti.dyadicCube s.1 s.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    intro x
    rw [eSparseSquareFunctionFinset_def, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * p = p / 2 by ring]
    refine (sum_rpow_le_of_pos_le_one 𝒮 _ (by positivity) (by linarith)).trans ?_
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [setLAverage_ofReal_abs_mul_eq_op hKM hp hσ hf₀_meas hf_eq hlp_lt (h𝒮 s hs)]
    have hnn : 0 ≤ wCubeAvg σ s * wAvg σ (fun y ↦ |f₀ y| * σ y) s :=
      mul_nonneg (wCubeAvg_pos_op hσ ((h𝒮 s hs).trans hKM)).le
        (wAvg_nonneg_op hσ ((h𝒮 s hs).trans hKM)
          ((ae_restrict_of_ae_restrict_of_subset ((h𝒮 s hs).trans hKM) hσ.ae_pos).mono
            fun y hy ↦ mul_nonneg (abs_nonneg _) hy.le))
    by_cases hxs : x ∈ TauCeti.dyadicCube s.1 s.2
    · rw [Set.indicator_of_mem hxs, mul_one, mul_one, ← ENNReal.rpow_mul,
        show (2 : ℝ) * (p / 2) = p by ring, ← ENNReal.ofReal_rpow_of_nonneg hnn hp0.le]
    · rw [Set.indicator_of_notMem hxs, mul_zero, mul_zero,
        ENNReal.zero_rpow_of_pos (by positivity)]
  have hw_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (w x)) (volume.restrict Qtop) :=
    (hw.integrableOn ⟨⟨K, M, rfl⟩, hKM⟩ hKM).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlin_le : ∫⁻ x in Qtop,
        (eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x) ^ p *
          ENNReal.ofReal (w x) ∂volume ≤
      ENNReal.ofReal ((2 * p * 2 ^ p / (p - 1)) *
        jointApChar volume (dyadicSubcubes Q₀) w σ p *
        fujiiWilsonChar volume (dyadicSubcubes Q₀) σ *
        (eWeightedLpNorm volume Qtop σ p f ^ p).toReal) := by
    have hstep1 : ∫⁻ x in Qtop,
          (eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x) ^ p *
            ENNReal.ofReal (w x) ∂volume ≤
        ∑ s ∈ 𝒮, ENNReal.ofReal (cTerm s) *
          eWeightMeasure volume w (TauCeti.dyadicCube s.1 s.2) := by
      calc ∫⁻ x in Qtop,
            (eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x) ^ p *
              ENNReal.ofReal (w x) ∂volume
          ≤ ∫⁻ x in Qtop,
              (∑ s ∈ 𝒮, ENNReal.ofReal (cTerm s) *
                (TauCeti.dyadicCube s.1 s.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) *
              ENNReal.ofReal (w x) ∂volume :=
            lintegral_mono fun x ↦ mul_le_mul_left (hpt x) _
        _ = ∑ s ∈ 𝒮, ∫⁻ x in Qtop, ENNReal.ofReal (cTerm s) *
              (TauCeti.dyadicCube s.1 s.2).indicator
                (fun x ↦ ENNReal.ofReal (w x)) x ∂volume := by
            simp_rw [Finset.sum_mul]
            rw [lintegral_finset_sum_ae_op _ fun s _ ↦
              ((measurable_const.mul (measurable_const.indicator
                (TauCeti.measurableSet_dyadicCube s.1 s.2))).aemeasurable).mul hw_aem]
            refine Finset.sum_congr rfl fun s _ ↦ lintegral_congr fun x ↦ ?_
            by_cases hxs : x ∈ TauCeti.dyadicCube s.1 s.2 <;> simp [hxs]
        _ = ∑ s ∈ 𝒮, ENNReal.ofReal (cTerm s) *
              eWeightMeasure volume w (TauCeti.dyadicCube s.1 s.2) := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [lintegral_const_mul'' _ (hw_aem.indicator
              (TauCeti.measurableSet_dyadicCube s.1 s.2)),
              lintegral_indicator (TauCeti.measurableSet_dyadicCube s.1 s.2),
              Measure.restrict_restrict_of_subset (h𝒮 s hs), eWeightMeasure_apply]
    refine hstep1.trans ?_
    have hsum_eq : (∑ s ∈ 𝒮, ENNReal.ofReal (cTerm s) *
          eWeightMeasure volume w (TauCeti.dyadicCube s.1 s.2)) =
        ENNReal.ofReal (∑ s ∈ 𝒮,
          weightMeasure volume w (TauCeti.dyadicCube s.1 s.2) * cTerm s) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun s hs ↦
        mul_nonneg (weightMeasure_pos_op hw ((h𝒮 s hs).trans hKM)).le (hcTerm_nn s hs)]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [← ofReal_weightMeasure_eq_op hw ((h𝒮 s hs).trans hKM),
        ENNReal.ofReal_mul (weightMeasure_pos_op hw ((h𝒮 s hs).trans hKM)).le, mul_comm]
    rw [hsum_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hap_step : (∑ s ∈ 𝒮,
          weightMeasure volume w (TauCeti.dyadicCube s.1 s.2) * cTerm s) ≤
        jointApChar volume (dyadicSubcubes Q₀) w σ p *
          ∑ s ∈ 𝒮, weightMeasure volume σ (TauCeti.dyadicCube s.1 s.2) *
            (wAvg σ (fun y ↦ |f₀ y| * σ y) s) ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hS_Q₀ := (h𝒮 s hs).trans hKM
      have hnn_avg : 0 ≤ wAvg σ (fun y ↦ |f₀ y| * σ y) s :=
        wAvg_nonneg_op hσ hS_Q₀
          ((ae_restrict_of_ae_restrict_of_subset hS_Q₀ hσ.ae_pos).mono
            fun y hy ↦ mul_nonneg (abs_nonneg _) hy.le)
      have hsplit : weightMeasure volume w (TauCeti.dyadicCube s.1 s.2) * cTerm s =
          (wCubeAvg w s * (wCubeAvg σ s) ^ (p - 1)) *
            (weightMeasure volume σ (TauCeti.dyadicCube s.1 s.2) *
              (wAvg σ (fun y ↦ |f₀ y| * σ y) s) ^ p) := by
        dsimp only [cTerm]
        rw [Real.mul_rpow (wCubeAvg_pos_op hσ hS_Q₀).le hnn_avg,
          ← wCubeAvg_mul_vol_op w s, ← wCubeAvg_mul_vol_op σ s]
        have hp_split : (wCubeAvg σ s) ^ p = (wCubeAvg σ s) ^ (p - 1) * wCubeAvg σ s := by
          conv_lhs => rw [← sub_add_cancel p 1]
          rw [Real.rpow_add (wCubeAvg_pos_op hσ hS_Q₀), Real.rpow_one]
        rw [hp_split]; ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right (wCubeAvg_ap_le_jointApChar_op hw hσ hap_lt hS_Q₀)
        (mul_nonneg (weightMeasure_pos_op hσ hS_Q₀).le (Real.rpow_nonneg hnn_avg _))
    have hpack_σ : ∀ r ∈ 𝒮, ∀ H ⊆ 𝒮,
        (∀ s ∈ H, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube r.1 r.2) →
        (∑ s ∈ H, weightMeasure volume σ (TauCeti.dyadicCube s.1 s.2)) ≤
          2 * fujiiWilsonChar volume (dyadicSubcubes Q₀) σ *
            weightMeasure volume σ (TauCeti.dyadicCube r.1 r.2) := by
      intro r hr H hH hHr
      have hr_Q₀ := (h𝒮 r hr).trans hKM
      have henn := sum_eWeightMeasure_le_mul_eRealFujiiWilsonChar 𝒮
        (fun s hs ↦ (h𝒮 s hs).trans hKM) hE_meas hE_sub hE_disj hE_sparse hσ hr_Q₀ H hH hHr
      have hlhs : ENNReal.ofReal
            (∑ s ∈ H, weightMeasure volume σ (TauCeti.dyadicCube s.1 s.2)) =
          ∑ s ∈ H, eWeightMeasure volume σ (TauCeti.dyadicCube s.1 s.2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun s hs ↦
          (weightMeasure_pos_op hσ ((h𝒮 s (hH hs)).trans hKM)).le]
        exact Finset.sum_congr rfl fun s hs ↦
          ofReal_weightMeasure_eq_op hσ ((h𝒮 s (hH hs)).trans hKM)
      have hrhs_fin : (2 : ℝ≥0∞) * eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ *
          eWeightMeasure volume σ (TauCeti.dyadicCube r.1 r.2) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hfwσ_ne)
          (eWeightMeasure_pos_and_ne_top_op hσ hr_Q₀).2
      rw [← hlhs] at henn
      have htr := ENNReal.toReal_mono hrhs_fin henn
      rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun s hs ↦
          (weightMeasure_pos_op hσ ((h𝒮 s (hH hs)).trans hKM)).le),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← fujiiWilsonChar_apply,
        ← ofReal_weightMeasure_eq_op hσ hr_Q₀,
        ENNReal.toReal_ofReal (weightMeasure_pos_op hσ hr_Q₀).le] at htr
      exact htr
    have hfw_nn : 0 ≤ 2 * fujiiWilsonChar volume (dyadicSubcubes Q₀) σ := by
      rw [fujiiWilsonChar_apply]; positivity
    have hcarl := sum_weightMeasure_dyadicCarleson_rpow_le hKM hp hσ
      (continuous_abs.measurable.comp hf₀_meas) (fun _ ↦ abs_nonneg _) hlp_lt h𝒮 hfw_nn hpack_σ
    change _ ≤ _ * _ * (∫⁻ x in Qtop, ENNReal.ofReal (|f₀ x| ^ p) * ENNReal.ofReal (σ x)
      ∂volume).toReal at hcarl
    rw [hlp_eq] at hcarl
    have hap_nn : 0 ≤ jointApChar volume (dyadicSubcubes Q₀) w σ p := by
      rw [jointApChar_apply]; exact ENNReal.toReal_nonneg
    calc ∑ s ∈ 𝒮, weightMeasure volume w (TauCeti.dyadicCube s.1 s.2) * cTerm s
        ≤ jointApChar volume (dyadicSubcubes Q₀) w σ p *
            ∑ s ∈ 𝒮, weightMeasure volume σ (TauCeti.dyadicCube s.1 s.2) *
              (wAvg σ (fun y ↦ |f₀ y| * σ y) s) ^ p := hap_step
      _ ≤ jointApChar volume (dyadicSubcubes Q₀) w σ p *
            ((2 * fujiiWilsonChar volume (dyadicSubcubes Q₀) σ) * (p * 2 ^ p / (p - 1)) *
              (eWeightedLpNorm volume Qtop σ p f ^ p).toReal) :=
          mul_le_mul_of_nonneg_left hcarl hap_nn
      _ = (2 * p * 2 ^ p / (p - 1)) *
            jointApChar volume (dyadicSubcubes Q₀) w σ p *
            fujiiWilsonChar volume (dyadicSubcubes Q₀) σ *
            (eWeightedLpNorm volume Qtop σ p f ^ p).toReal := by ring
  refine (ENNReal.rpow_le_rpow hlin_le h1p_pos.le).trans_eq ?_
  have hap_nn : 0 ≤ jointApChar volume (dyadicSubcubes Q₀) w σ p := by
    rw [jointApChar_apply]; exact ENNReal.toReal_nonneg
  have hfw_nn : 0 ≤ fujiiWilsonChar volume (dyadicSubcubes Q₀) σ := by
    rw [fujiiWilsonChar_apply]; exact ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg hp0.le hf.2.ne).ne,
    jointApChar_apply, ENNReal.ofReal_toReal hap_ne,
    fujiiWilsonChar_apply, ENNReal.ofReal_toReal hfwσ_ne,
    ENNReal.mul_rpow_of_nonneg _ _ h1p_pos.le,
    ENNReal.mul_rpow_of_nonneg _ _ h1p_pos.le,
    ENNReal.mul_rpow_of_nonneg _ _ h1p_pos.le,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) h1p_pos.le,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

end LeTwo

/-! ### 4. Principal Stopping Trees on Finite Dyadic Subfamilies -/

section PrincipalStopping

variable {d : ℕ}

private noncomputable def pChildren (U : Finset (ℤ × (Fin d → ℤ)))
    (ν g : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) : Finset (ℤ × (Fin d → ℤ)) :=
  @Finset.filter (ℤ × (Fin d → ℤ))
    (fun r ↦ TauCeti.dyadicCube r.1 r.2 ⊂ TauCeti.dyadicCube s.1 s.2 ∧
      2 * wAvg ν g s < wAvg ν g r ∧
      ∀ r' ∈ U, TauCeti.dyadicCube r'.1 r'.2 ⊂ TauCeti.dyadicCube s.1 s.2 →
        2 * wAvg ν g s < wAvg ν g r' →
        TauCeti.dyadicCube r.1 r.2 ⊆ TauCeti.dyadicCube r'.1 r'.2 → r' = r)
    (fun _ ↦ Classical.propDecidable _)
    U

private lemma mem_pChildren_iff {U : Finset (ℤ × (Fin d → ℤ))} {ν g : (Fin d → ℝ) → ℝ}
    {s r : ℤ × (Fin d → ℤ)} :
    r ∈ pChildren U ν g s ↔
      r ∈ U ∧ TauCeti.dyadicCube r.1 r.2 ⊂ TauCeti.dyadicCube s.1 s.2 ∧
        2 * wAvg ν g s < wAvg ν g r ∧
        ∀ r' ∈ U, TauCeti.dyadicCube r'.1 r'.2 ⊂ TauCeti.dyadicCube s.1 s.2 →
          2 * wAvg ν g s < wAvg ν g r' →
          TauCeti.dyadicCube r.1 r.2 ⊆ TauCeti.dyadicCube r'.1 r'.2 → r' = r := by
  unfold pChildren
  exact @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _

private lemma pairwiseDisjoint_pChildren (U : Finset (ℤ × (Fin d → ℤ)))
    (ν g : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) :
    (pChildren U ν g s : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint
      (fun r ↦ TauCeti.dyadicCube r.1 r.2) := by
  intro r₁ hr₁ r₂ hr₂ hne
  obtain ⟨h1U, h1s, h1gt, h1m⟩ := mem_pChildren_iff.mp hr₁
  obtain ⟨h2U, h2s, h2gt, h2m⟩ := mem_pChildren_iff.mp hr₂
  by_cases hle : r₁.1 ≤ r₂.1
  · exact (TauCeti.dyadicCube_subset_or_disjoint hle r₁.2 r₂.2).resolve_left fun hsub ↦
      hne (h1m r₂ h2U h2s h2gt hsub).symm
  · exact ((TauCeti.dyadicCube_subset_or_disjoint (by omega) r₂.2 r₁.2).resolve_left fun hsub ↦
      hne (h2m r₁ h1U h1s h1gt hsub)).symm

private lemma sum_wt_pChildren_le_half {Q₀ : Set (Fin d → ℝ)} {K : ℤ} {M : Fin d → ℤ}
    (hKM : TauCeti.dyadicCube K M ⊆ Q₀) {U : Finset (ℤ × (Fin d → ℤ))}
    (hU : ∀ s ∈ U, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube K M)
    {ν g : (Fin d → ℝ) → ℝ} (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν)
    (hg_int : IntegrableOn g (TauCeti.dyadicCube K M) volume)
    (hg_nn : ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube K M), 0 ≤ g x)
    {s : ℤ × (Fin d → ℤ)} (hs : s ∈ U) :
    (∑ r ∈ pChildren U ν g s, weightMeasure volume ν (TauCeti.dyadicCube r.1 r.2)) ≤
      weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) / 2 := by
  have hs_top := hU s hs
  have hs_Q₀ := hs_top.trans hKM
  have hg_s_nn : ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube s.1 s.2), 0 ≤ g x :=
    ae_restrict_of_ae_restrict_of_subset hs_top hg_nn
  rcases eq_or_lt_of_le (wAvg_nonneg_op hν hs_Q₀ hg_s_nn) with h0 | hpos
  · have hint0 : ∫ x in TauCeti.dyadicCube s.1 s.2, g x ∂volume = 0 := by
      rw [← weightMeasure_mul_wAvg_op hν g hs_Q₀, ← h0, mul_zero]
    have hemp : pChildren U ν g s = ∅ := by
      ext r
      simp only [Finset.notMem_empty, iff_false]
      intro hr
      obtain ⟨hrU, hrs, hgt, -⟩ := mem_pChildren_iff.mp hr
      rw [← h0, mul_zero] at hgt
      have hr_int_le : ∫ x in TauCeti.dyadicCube r.1 r.2, g x ∂volume ≤ 0 := by
        rw [← hint0]
        exact setIntegral_mono_set (hg_int.mono_set hs_top) hg_s_nn hrs.1.eventuallySubset
      have hr_int_nn : 0 ≤ ∫ x in TauCeti.dyadicCube r.1 r.2, g x ∂volume :=
        integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset (hU r hrU) hg_nn)
      have hr_avg0 : wAvg ν g r = 0 := by
        rw [wAvg, le_antisymm hr_int_le hr_int_nn, mul_zero]
      exact lt_irrefl 0 (hr_avg0 ▸ hgt)
    rw [hemp, Finset.sum_empty]
    linarith [weightMeasure_pos_op hν hs_Q₀]
  · set C := pChildren U ν g s
    have hdisj := pairwiseDisjoint_pChildren U ν g s
    have hsub_C : (⋃ r ∈ C, TauCeti.dyadicCube r.1 r.2) ⊆ TauCeti.dyadicCube s.1 s.2 :=
      Set.iUnion₂_subset fun r hr ↦ (mem_pChildren_iff.mp hr).2.1.1
    have hmul : 2 * wAvg ν g s *
          (∑ r ∈ C, weightMeasure volume ν (TauCeti.dyadicCube r.1 r.2)) ≤
        weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) * wAvg ν g s := by
      rw [Finset.mul_sum]
      calc ∑ r ∈ C, 2 * wAvg ν g s * weightMeasure volume ν (TauCeti.dyadicCube r.1 r.2)
          ≤ ∑ r ∈ C, weightMeasure volume ν (TauCeti.dyadicCube r.1 r.2) * wAvg ν g r := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hgt := (mem_pChildren_iff.mp hr).2.2.1
            have hwt_pos := weightMeasure_pos_op hν
              ((hU r (mem_pChildren_iff.mp hr).1).trans hKM)
            nlinarith
        _ = ∑ r ∈ C, ∫ x in TauCeti.dyadicCube r.1 r.2, g x ∂volume :=
            Finset.sum_congr rfl fun r hr ↦
              weightMeasure_mul_wAvg_op hν g ((hU r (mem_pChildren_iff.mp hr).1).trans hKM)
        _ = ∫ x in (⋃ r ∈ C, TauCeti.dyadicCube r.1 r.2), g x ∂volume :=
            (integral_biUnion_finset C (fun r _ ↦ TauCeti.measurableSet_dyadicCube r.1 r.2) hdisj
              fun r hr ↦ hg_int.mono_set (hU r (mem_pChildren_iff.mp hr).1)).symm
        _ ≤ ∫ x in TauCeti.dyadicCube s.1 s.2, g x ∂volume :=
            setIntegral_mono_set (hg_int.mono_set hs_top) hg_s_nn hsub_C.eventuallySubset
        _ = weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) * wAvg ν g s :=
            (weightMeasure_mul_wAvg_op hν g hs_Q₀).symm
    nlinarith

private noncomputable def pGen (U : Finset (ℤ × (Fin d → ℤ))) (ν g : (Fin d → ℝ) → ℝ) :
    ℕ → Finset (ℤ × (Fin d → ℤ))
  | 0 => @Finset.filter (ℤ × (Fin d → ℤ))
      (fun s ↦ ∀ s' ∈ U, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube s'.1 s'.2 → s' = s)
      (fun _ ↦ Classical.propDecidable _) U
  | j + 1 => (pGen U ν g j).biUnion (pChildren U ν g)

private lemma mem_pGen_zero_iff {U : Finset (ℤ × (Fin d → ℤ))} {ν g : (Fin d → ℝ) → ℝ}
    {s : ℤ × (Fin d → ℤ)} :
    s ∈ pGen U ν g 0 ↔
      s ∈ U ∧ ∀ s' ∈ U, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube s'.1 s'.2 → s' = s :=
  @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _

private lemma pGen_chain (U : Finset (ℤ × (Fin d → ℤ))) (ν g : (Fin d → ℝ) → ℝ) :
    ∀ (j : ℕ) {s : ℤ × (Fin d → ℤ)}, s ∈ pGen U ν g j →
      s ∈ U ∧ ∃ C : Finset (ℤ × (Fin d → ℤ)), C ⊆ U ∧ C.card = j ∧
        ∀ u ∈ C, TauCeti.dyadicCube s.1 s.2 ⊂ TauCeti.dyadicCube u.1 u.2
  | 0, s, hs => ⟨(mem_pGen_zero_iff.mp hs).1, ∅, Finset.empty_subset _, rfl, by simp⟩
  | j + 1, s, hs => by
      classical
      obtain ⟨p, hp, hch⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨hpU, C, hCU, hCcard, hCss⟩ := pGen_chain U ν g j hp
      obtain ⟨hsU, hsp_ss, -⟩ := mem_pChildren_iff.mp hch
      have hp_notMem : p ∉ C := fun hpC ↦ (hCss p hpC).2 Subset.rfl
      refine ⟨hsU, insert p C, Finset.insert_subset hpU hCU,
        by rw [Finset.card_insert_of_notMem hp_notMem, hCcard], fun u hu ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huC
      · exact hsp_ss
      · exact hsp_ss.trans (hCss u huC)

private lemma subset_pChild_of_ssubset_pGen [NeZero d] (U : Finset (ℤ × (Fin d → ℤ)))
    (ν g : (Fin d → ℝ) → ℝ) :
    ∀ {j₁ j₂ : ℕ} {s₁ s₂ : ℤ × (Fin d → ℤ)},
      s₁ ∈ pGen U ν g j₁ → s₂ ∈ pGen U ν g j₂ →
      TauCeti.dyadicCube s₁.1 s₁.2 ⊂ TauCeti.dyadicCube s₂.1 s₂.2 →
      ∃ r ∈ pChildren U ν g s₂,
        TauCeti.dyadicCube s₁.1 s₁.2 ⊆ TauCeti.dyadicCube r.1 r.2
  | 0, j₂, s₁, s₂, hs₁, hs₂, hss => by
      have hs₂U := (pGen_chain U ν g j₂ hs₂).1
      have heq := (mem_pGen_zero_iff.mp hs₁).2 s₂ hs₂U hss.1
      exact (hss.2 (heq ▸ Subset.rfl)).elim
  | j₁ + 1, j₂, s₁, s₂, hs₁, hs₂, hss => by
      obtain ⟨p₁, hp₁, hch₁⟩ := Finset.mem_biUnion.mp hs₁
      have hs₁_p₁ := (mem_pChildren_iff.mp hch₁).2.1
      obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty s₁.1 s₁.2
      by_cases hle : s₂.1 ≤ p₁.1
      · have hs₂_p₁ := (TauCeti.dyadicCube_subset_or_disjoint hle s₂.2 p₁.2).resolve_right
          fun hd ↦ Set.disjoint_left.mp hd (hss.1 hx) (hs₁_p₁.1 hx)
        rcases eq_or_lt_of_le hle with heq_k | hlt_k
        · have heq : s₂ = p₁ := by
            have hm : s₂.2 = p₁.2 := by
              by_contra hne
              exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne)
                (hss.1 hx) (heq_k ▸ hs₁_p₁.1 hx)
            exact Prod.ext heq_k hm
          exact ⟨s₁, heq ▸ hch₁, Subset.rfl⟩
        · obtain ⟨r, hr_ch, hs₂_r⟩ := subset_pChild_of_ssubset_pGen U ν g
            hs₂ hp₁ ((dyadicCube_ssubset_iff_lt_op hs₂_p₁).mpr hlt_k)
          have hdisj := pairwiseDisjoint_pChildren U ν g p₁ hch₁ hr_ch
          by_cases hsr : s₁ = r
          · subst hsr; exact (hss.2 hs₂_r).elim
          · exact (Set.disjoint_left.mp (hdisj hsr) hx (hs₂_r (hss.1 hx))).elim
      · have hp₁_s₂ := (TauCeti.dyadicCube_subset_or_disjoint (by omega) p₁.2 s₂.2).resolve_right
          fun hd ↦ Set.disjoint_left.mp hd (hs₁_p₁.1 hx) (hss.1 hx)
        obtain ⟨r, hr_ch, hp₁_r⟩ := subset_pChild_of_ssubset_pGen U ν g
          hp₁ hs₂ ((dyadicCube_ssubset_iff_lt_op hp₁_s₂).mpr (by omega))
        exact ⟨r, hr_ch, hs₁_p₁.1.trans hp₁_r⟩
  termination_by j₁ j₂ _ _ _ _ _ => j₁ + j₂

/-- **Principal Stopping-Tree Decomposition on a Finite Dyadic Subfamily**: for any finite index
set $U$ of dyadic subcubes of $Q_{\mathrm{top}} = Q(K, M) \subseteq Q_0$ ($d \ne 0$), any weight
$\nu$ on $Q_0$ relative to `dyadicSubcubes Q₀`, and any a.e.-nonnegative integrable function $g$
on $Q_{\mathrm{top}}$, there exist a stopping subfamily $\mathcal{F} \subseteq U$ and a minimal
stopping-ancestor map $\pi : \mathbb{Z} \times (\mathrm{Fin}\,d \to \mathbb{Z}) \to \mathbb{Z}
\times (\mathrm{Fin}\,d \to \mathbb{Z})$ such that $\mathcal{F}$ satisfies the Carleson packing
bound $\sum_{F \in H} \nu(Q(F)) \le 2 \, \nu(Q(r))$ and every $s \in U$ has $\pi(s) \in
\mathcal{F}$ minimal above $s$ with $\nu(Q(s))^{-1} \int_{Q(s)} g \le 2 \, \nu(Q(\pi(s)))^{-1}
\int_{Q(\pi(s))} g$. -/
theorem exists_dyadicPrincipalStopping_finset [NeZero d] {Q₀ : Set (Fin d → ℝ)}
    {K : ℤ} {M : Fin d → ℤ} (hKM : TauCeti.dyadicCube K M ⊆ Q₀)
    (U : Finset (ℤ × (Fin d → ℤ)))
    (hU : ∀ s ∈ U, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube K M)
    {ν g : (Fin d → ℝ) → ℝ} (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν)
    (hg_int : IntegrableOn g (TauCeti.dyadicCube K M) volume)
    (hg_nn : ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube K M), 0 ≤ g x) :
    ∃ (ℱ : Finset (ℤ × (Fin d → ℤ))) (π : (ℤ × (Fin d → ℤ)) → (ℤ × (Fin d → ℤ))),
      ℱ ⊆ U ∧
      (∀ r ∈ ℱ, ∀ H ⊆ ℱ,
        (∀ F ∈ H, TauCeti.dyadicCube F.1 F.2 ⊆ TauCeti.dyadicCube r.1 r.2) →
        (∑ F ∈ H, weightMeasure volume ν (TauCeti.dyadicCube F.1 F.2)) ≤
          2 * weightMeasure volume ν (TauCeti.dyadicCube r.1 r.2)) ∧
      ∀ s ∈ U,
        π s ∈ ℱ ∧
        TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube (π s).1 (π s).2 ∧
        (weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2))⁻¹ *
            (∫ x in TauCeti.dyadicCube s.1 s.2, g x ∂volume) ≤
          2 * ((weightMeasure volume ν (TauCeti.dyadicCube (π s).1 (π s).2))⁻¹ *
            ∫ x in TauCeti.dyadicCube (π s).1 (π s).2, g x ∂volume) ∧
        ∀ F ∈ ℱ, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube F.1 F.2 →
          TauCeti.dyadicCube F.1 F.2 ⊆ TauCeti.dyadicCube (π s).1 (π s).2 → F = π s := by
  classical
  let ℱ := (Finset.range (U.card + 1)).biUnion (pGen U ν g)
  have hℱ_sub : ℱ ⊆ U := by
    intro F hF
    obtain ⟨j, -, hFj⟩ := Finset.mem_biUnion.mp hF
    exact (pGen_chain U ν g j hFj).1
  have hℱ_closed : ∀ F ∈ ℱ, pChildren U ν g F ⊆ ℱ := by
    intro F hF r hr
    obtain ⟨j, -, hFj⟩ := Finset.mem_biUnion.mp hF
    obtain ⟨hFU, C, hCU, hCcard, hCss⟩ := pGen_chain U ν g j hFj
    obtain ⟨hrU, hrF_ss, -⟩ := mem_pChildren_iff.mp hr
    have hF_notMem : F ∉ C := fun hFC ↦ (hCss F hFC).2 Subset.rfl
    have hsub_erase : insert F C ⊆ U.erase r := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huC
      · exact Finset.mem_erase.mpr ⟨fun hEq ↦ hrF_ss.2 (hEq ▸ Subset.rfl), hFU⟩
      · exact Finset.mem_erase.mpr
          ⟨fun hEq ↦ (hrF_ss.trans (hCss u huC)).2 (hEq ▸ Subset.rfl), hCU huC⟩
    have hcard_le : j + 1 ≤ U.card := by
      calc j + 1 = (insert F C).card := by rw [Finset.card_insert_of_notMem hF_notMem, hCcard]
        _ ≤ (U.erase r).card := Finset.card_le_card hsub_erase
        _ ≤ U.card := Finset.card_erase_le
    exact Finset.mem_biUnion.mpr ⟨j + 1, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨F, hFj, hr⟩⟩
  let Eν : (ℤ × (Fin d → ℤ)) → Set (Fin d → ℝ) := fun F ↦
    TauCeti.dyadicCube F.1 F.2 \
      ⋃ r ∈ pChildren U ν g F, TauCeti.dyadicCube r.1 r.2
  have hEν_meas : ∀ F ∈ ℱ, MeasurableSet (Eν F) := fun F _ ↦
    (TauCeti.measurableSet_dyadicCube F.1 F.2).diff
      (MeasurableSet.biUnion (Finset.countable_toSet _)
        fun r _ ↦ TauCeti.measurableSet_dyadicCube r.1 r.2)
  have hEν_sub : ∀ F ∈ ℱ, Eν F ⊆ TauCeti.dyadicCube F.1 F.2 := fun _ _ ↦ Set.sdiff_subset
  have hEν_disj : (ℱ : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint Eν := by
    intro F₁ hF₁ F₂ hF₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨j₁, -, hj₁⟩ := Finset.mem_biUnion.mp hF₁
    obtain ⟨j₂, -, hj₂⟩ := Finset.mem_biUnion.mp hF₂
    by_cases hle : F₁.1 ≤ F₂.1
    · have hsub := (TauCeti.dyadicCube_subset_or_disjoint hle F₁.2 F₂.2).resolve_right fun hd ↦
        Set.disjoint_left.mp hd hx₁.1 hx₂.1
      rcases eq_or_lt_of_le hle with heq_k | hlt_k
      · have hm : F₁.2 = F₂.2 := by
          by_contra hm_ne
          exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hm_ne) hx₁.1 (heq_k ▸ hx₂.1)
        exact hne (Prod.ext heq_k hm)
      · obtain ⟨r, hr_ch, hF₁_r⟩ := subset_pChild_of_ssubset_pGen U ν g hj₁ hj₂
          ((dyadicCube_ssubset_iff_lt_op hsub).mpr hlt_k)
        exact hx₂.2 (Set.mem_iUnion₂.mpr ⟨r, hr_ch, hF₁_r hx₁.1⟩)
    · have hsub := (TauCeti.dyadicCube_subset_or_disjoint (by omega) F₂.2 F₁.2).resolve_right
        fun hd ↦ Set.disjoint_left.mp hd hx₂.1 hx₁.1
      obtain ⟨r, hr_ch, hF₂_r⟩ := subset_pChild_of_ssubset_pGen U ν g hj₂ hj₁
        ((dyadicCube_ssubset_iff_lt_op hsub).mpr (by omega))
      exact hx₁.2 (Set.mem_iUnion₂.mpr ⟨r, hr_ch, hF₂_r hx₂.1⟩)
  have hwt_le_Eν : ∀ F ∈ ℱ,
      weightMeasure volume ν (TauCeti.dyadicCube F.1 F.2) ≤ 2 * ∫ x in Eν F, ν x ∂volume := by
    intro F hF
    have hFU := hℱ_sub hF
    have hF_Q₀ := (hU F hFU).trans hKM
    have hνF_int : IntegrableOn ν (TauCeti.dyadicCube F.1 F.2) volume :=
      hν.integrableOn ⟨⟨F.1, F.2, rfl⟩, hF_Q₀⟩ hF_Q₀
    let W := ⋃ r ∈ pChildren U ν g F, TauCeti.dyadicCube r.1 r.2
    have hW_sub : W ⊆ TauCeti.dyadicCube F.1 F.2 :=
      Set.iUnion₂_subset fun r hr ↦ (mem_pChildren_iff.mp hr).2.1.1
    have hW_meas : MeasurableSet W := MeasurableSet.biUnion (Finset.countable_toSet _)
      fun r _ ↦ TauCeti.measurableSet_dyadicCube r.1 r.2
    have hsplit : weightMeasure volume ν (TauCeti.dyadicCube F.1 F.2) =
        (∫ x in Eν F, ν x ∂volume) + ∫ x in W, ν x ∂volume := by
      have hunion : Eν F ∪ W = TauCeti.dyadicCube F.1 F.2 := Set.sdiff_union_of_subset hW_sub
      rw [weightMeasure_apply, ← hunion, setIntegral_union disjoint_sdiff_self_left hW_meas
        (hνF_int.mono_set Set.sdiff_subset) (hνF_int.mono_set hW_sub)]
    have hW_eq : ∫ x in W, ν x ∂volume =
        ∑ r ∈ pChildren U ν g F, weightMeasure volume ν (TauCeti.dyadicCube r.1 r.2) :=
      integral_biUnion_finset _ (fun r _ ↦ TauCeti.measurableSet_dyadicCube r.1 r.2)
        (pairwiseDisjoint_pChildren U ν g F)
        fun r hr ↦ hνF_int.mono_set (mem_pChildren_iff.mp hr).2.1.1
    have hle_half := sum_wt_pChildren_le_half hKM hU hν hg_int hg_nn hFU
    linarith
  have hpack : ∀ r ∈ ℱ, ∀ H ⊆ ℱ,
      (∀ F ∈ H, TauCeti.dyadicCube F.1 F.2 ⊆ TauCeti.dyadicCube r.1 r.2) →
      (∑ F ∈ H, weightMeasure volume ν (TauCeti.dyadicCube F.1 F.2)) ≤
        2 * weightMeasure volume ν (TauCeti.dyadicCube r.1 r.2) := by
    intro r hr H hH hHr
    have hr_Q₀ := (hU r (hℱ_sub hr)).trans hKM
    have hνr_int : IntegrableOn ν (TauCeti.dyadicCube r.1 r.2) volume :=
      hν.integrableOn ⟨⟨r.1, r.2, rfl⟩, hr_Q₀⟩ hr_Q₀
    have hνr_nn : ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube r.1 r.2), 0 ≤ ν x :=
      (ae_restrict_of_ae_restrict_of_subset hr_Q₀ hν.ae_pos).mono fun _ hx ↦ hx.le
    have hH_disj : (H : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint Eν :=
      hEν_disj.subset fun _ hF ↦ hH hF
    have hU_sub : (⋃ F ∈ H, Eν F) ⊆ TauCeti.dyadicCube r.1 r.2 :=
      Set.iUnion₂_subset fun F hF ↦ (hEν_sub F (hH hF)).trans (hHr F hF)
    calc ∑ F ∈ H, weightMeasure volume ν (TauCeti.dyadicCube F.1 F.2)
        ≤ ∑ F ∈ H, 2 * ∫ x in Eν F, ν x ∂volume :=
          Finset.sum_le_sum fun F hF ↦ hwt_le_Eν F (hH hF)
      _ = 2 * ∑ F ∈ H, ∫ x in Eν F, ν x ∂volume := (Finset.mul_sum _ _ _).symm
      _ = 2 * ∫ x in (⋃ F ∈ H, Eν F), ν x ∂volume := by
          rw [integral_biUnion_finset H (fun F hF ↦ hEν_meas F (hH hF)) hH_disj
            fun F hF ↦ hνr_int.mono_set ((hEν_sub F (hH hF)).trans (hHr F hF))]
      _ ≤ 2 * weightMeasure volume ν (TauCeti.dyadicCube r.1 r.2) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hνr_int hνr_nn hU_sub.eventuallySubset) zero_le_two
  have hAnc_ne : ∀ s ∈ U,
      (ℱ.filter fun F ↦ TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube F.1 F.2).Nonempty := by
    intro s hs
    obtain ⟨s₀, hs₀U, hss₀, hs₀max⟩ := exists_maximal_in_finset_op hs
    have hs₀_gen : s₀ ∈ pGen U ν g 0 := mem_pGen_zero_iff.mpr ⟨hs₀U, hs₀max⟩
    have hs₀_ℱ : s₀ ∈ ℱ := Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), hs₀_gen⟩
    exact ⟨s₀, Finset.mem_filter.mpr ⟨hs₀_ℱ, hss₀⟩⟩
  let π : (ℤ × (Fin d → ℤ)) → (ℤ × (Fin d → ℤ)) := fun s ↦
    if hs : s ∈ U then
      Classical.choose ((ℱ.filter fun F ↦
        TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube F.1 F.2).exists_minimalFor Prod.fst
          (hAnc_ne s hs))
    else s
  refine ⟨ℱ, π, hℱ_sub, hpack, fun s hs ↦ ?_⟩
  let Anc := ℱ.filter fun F ↦ TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube F.1 F.2
  have hπ_spec : π s ∈ Anc ∧ ∀ F ∈ Anc, F.1 ≤ (π s).1 → (π s).1 ≤ F.1 := by
    simp only [π, hs, ↓reduceDIte]
    exact Classical.choose_spec (Anc.exists_minimalFor Prod.fst (hAnc_ne s hs))
  obtain ⟨hπ_filt, hπ_min⟩ := hπ_spec
  obtain ⟨hπ_ℱ, hs_π⟩ := Finset.mem_filter.mp hπ_filt
  have hmin_eq : ∀ F ∈ ℱ, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube F.1 F.2 →
      TauCeti.dyadicCube F.1 F.2 ⊆ TauCeti.dyadicCube (π s).1 (π s).2 → F = π s := by
    intro F hF hsF hFπ
    have hle1 : F.1 ≤ (π s).1 := dyadicCube_le_of_subset_op hFπ
    have hle2 : (π s).1 ≤ F.1 := hπ_min F (Finset.mem_filter.mpr ⟨hF, hsF⟩) hle1
    have hk : F.1 = (π s).1 := le_antisymm hle1 hle2
    obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty F.1 F.2
    have hm : F.2 = (π s).2 := by
      by_contra hne
      exact Set.disjoint_left.mp (TauCeti.disjoint_dyadicCube.mpr hne) hx (hk ▸ hFπ hx)
    exact Prod.ext hk hm
  refine ⟨hπ_ℱ, hs_π, ?_, hmin_eq⟩
  change wAvg ν g s ≤ 2 * wAvg ν g (π s)
  by_contra hgt
  push Not at hgt
  have hs_ss_π : TauCeti.dyadicCube s.1 s.2 ⊂ TauCeti.dyadicCube (π s).1 (π s).2 := by
    refine ⟨hs_π, fun hrev ↦ ?_⟩
    have heq := dyadicCube_inj (Subset.antisymm hs_π hrev)
    have hs_eq : s = π s := Prod.ext heq.1 heq.2
    rw [← hs_eq] at hgt
    have hnn := wAvg_nonneg_op hν ((hU s hs).trans hKM)
      (ae_restrict_of_ae_restrict_of_subset (hU s hs) hg_nn)
    linarith
  let Bad := U.filter fun r ↦
    TauCeti.dyadicCube r.1 r.2 ⊂ TauCeti.dyadicCube (π s).1 (π s).2 ∧
      2 * wAvg ν g (π s) < wAvg ν g r
  have hs_Bad : s ∈ Bad := Finset.mem_filter.mpr ⟨hs, hs_ss_π, hgt⟩
  obtain ⟨r, hr_Bad, hsr, hrmax⟩ := exists_maximal_in_finset_op hs_Bad
  obtain ⟨hrU, hr_ss_π, hr_gt⟩ := Finset.mem_filter.mp hr_Bad
  have hr_ch : r ∈ pChildren U ν g (π s) := mem_pChildren_iff.mpr ⟨hrU, hr_ss_π, hr_gt,
    fun r' hr'U hr'ss hr'gt hsub ↦ hrmax r' (Finset.mem_filter.mpr ⟨hr'U, hr'ss, hr'gt⟩) hsub⟩
  have hr_ℱ : r ∈ ℱ := hℱ_closed (π s) hπ_ℱ hr_ch
  have heq := hmin_eq r hr_ℱ hsr hr_ss_π.1
  exact hr_ss_π.2 (heq ▸ Subset.rfl)

end PrincipalStopping

/-! ### 5. Real-Valued Sparse Packing and High-Average Level-Set Volume Decay -/

section SparsePacking

variable {d : ℕ}

private lemma sum_biUnion_le_real_sp {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤
        (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
      exact add_le_add le_rfl
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ hf _)
    exact hunion.trans (add_le_add le_rfl ih)

private lemma vol_real_pos_sp (s : ℤ × (Fin d → ℤ)) :
    0 < volume.real (TauCeti.dyadicCube s.1 s.2) := by
  rw [measureReal_def, TauCeti.volume_dyadicCube, Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]
  positivity

/-- Real-valued Fujii–Wilson weight packing for any $\frac{1}{2}$-Lebesgue-sparse dyadic family
under finite Fujii–Wilson characteristic. -/
theorem sum_weightMeasure_le_mul_fujiiWilsonChar {Q₀ : Set (Fin d → ℝ)}
    {𝒮 : Finset (ℤ × (Fin d → ℤ))} (h𝒮 : ∀ s ∈ 𝒮, TauCeti.dyadicCube s.1 s.2 ⊆ Q₀)
    {E : (ℤ × (Fin d → ℤ)) → Set (Fin d → ℝ)}
    (hE_meas : ∀ s ∈ 𝒮, MeasurableSet (E s))
    (hE_sub : ∀ s ∈ 𝒮, E s ⊆ TauCeti.dyadicCube s.1 s.2)
    (hE_disj : (𝒮 : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint E)
    (hE_sparse : ∀ s ∈ 𝒮, volume (TauCeti.dyadicCube s.1 s.2) ≤ 2 * volume (E s))
    {ν : (Fin d → ℝ) → ℝ} (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν)
    (hfw : eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) ν < ⊤)
    {r : ℤ × (Fin d → ℤ)} (hr : TauCeti.dyadicCube r.1 r.2 ⊆ Q₀)
    (F : Finset (ℤ × (Fin d → ℤ))) (hF_sub : F ⊆ 𝒮)
    (hF_r : ∀ s ∈ F, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube r.1 r.2) :
    (∑ s ∈ F, weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2)) ≤
      2 * fujiiWilsonChar volume (dyadicSubcubes Q₀) ν *
        weightMeasure volume ν (TauCeti.dyadicCube r.1 r.2) := by
  have henn := sum_eWeightMeasure_le_mul_eRealFujiiWilsonChar 𝒮 h𝒮 hE_meas hE_sub hE_disj
    hE_sparse hν hr F hF_sub hF_r
  have hofR : ∀ {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀),
      ENNReal.ofReal (weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2)) =
        eWeightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) := fun {s} hs ↦
    (eWeightMeasure_eq_ofReal_weightMeasure (hν.integrableOn ⟨⟨s.1, s.2, rfl⟩, hs⟩ hs)
      ((ae_restrict_of_ae_restrict_of_subset hs hν.ae_pos).mono fun _ hx ↦ hx.le)).symm
  have hwt_pos : ∀ {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀),
      0 < weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) := fun {s} hs ↦ by
    obtain ⟨h0, -⟩ := eWeightMeasure_pos_and_ne_top_op hν hs
    rwa [← hofR hs, ENNReal.ofReal_pos] at h0
  have hlhs : ENNReal.ofReal (∑ s ∈ F, weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2)) =
      ∑ s ∈ F, eWeightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun s hs ↦ (hwt_pos (h𝒮 s (hF_sub hs))).le]
    exact Finset.sum_congr rfl fun s hs ↦ hofR (h𝒮 s (hF_sub hs))
  have hrhs_fin : (2 : ℝ≥0∞) * eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) ν *
      eWeightMeasure volume ν (TauCeti.dyadicCube r.1 r.2) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hfw.ne)
      (eWeightMeasure_pos_and_ne_top_op hν hr).2
  rw [← hlhs] at henn
  have htr := ENNReal.toReal_mono hrhs_fin henn
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun s hs ↦ (hwt_pos (h𝒮 s (hF_sub hs))).le),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← fujiiWilsonChar_apply,
    ← hofR hr, ENNReal.toReal_ofReal (hwt_pos hr).le] at htr

/-- Real-valued Lebesgue volume packing for any $\frac{1}{2}$-Lebesgue-sparse dyadic family. -/
theorem sum_measureReal_dyadicSparse_le {𝒮 : Finset (ℤ × (Fin d → ℤ))}
    {E : (ℤ × (Fin d → ℤ)) → Set (Fin d → ℝ)}
    (hE_meas : ∀ s ∈ 𝒮, MeasurableSet (E s))
    (hE_sub : ∀ s ∈ 𝒮, E s ⊆ TauCeti.dyadicCube s.1 s.2)
    (hE_disj : (𝒮 : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint E)
    (hE_sparse : ∀ s ∈ 𝒮, volume (TauCeti.dyadicCube s.1 s.2) ≤ 2 * volume (E s))
    (r : ℤ × (Fin d → ℤ)) (F : Finset (ℤ × (Fin d → ℤ))) (hF_sub : F ⊆ 𝒮)
    (hF_r : ∀ s ∈ F, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube r.1 r.2) :
    (∑ s ∈ F, volume.real (TauCeti.dyadicCube s.1 s.2)) ≤
      2 * volume.real (TauCeti.dyadicCube r.1 r.2) := by
  have hterm : ∀ s ∈ F, volume.real (TauCeti.dyadicCube s.1 s.2) ≤ 2 * volume.real (E s) := by
    intro s hs
    have hs𝒮 := hF_sub hs
    have hE_fin : volume (E s) ≠ ⊤ :=
      ((measure_mono (hE_sub s hs𝒮)).trans_lt (TauCeti.volume_dyadicCube_ne_top s.1 s.2).lt_top).ne
    simpa [measureReal_def, ENNReal.toReal_mul] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hE_fin) (hE_sparse s hs𝒮)
  calc ∑ s ∈ F, volume.real (TauCeti.dyadicCube s.1 s.2)
      ≤ 2 * ∑ s ∈ F, volume.real (E s) :=
        (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    _ = 2 * volume.real (⋃ s ∈ F, E s) := by
        rw [measureReal_biUnion_finset (hE_disj.subset fun _ hs ↦ hF_sub hs)
          (fun s hs ↦ hE_meas s (hF_sub hs)) fun s hs ↦
            ((measure_mono (hE_sub s (hF_sub hs))).trans_lt
              (TauCeti.volume_dyadicCube_ne_top s.1 s.2).lt_top).ne]
    _ ≤ 2 * volume.real (TauCeti.dyadicCube r.1 r.2) :=
        mul_le_mul_of_nonneg_left
          (measureReal_mono (Set.iUnion₂_subset fun s hs ↦ (hE_sub s (hF_sub hs)).trans (hF_r s hs))
            (TauCeti.volume_dyadicCube_ne_top r.1 r.2)) zero_le_two

/-- High-weight-average level-set volume decay on a $\frac{1}{2}$-Lebesgue-sparse dyadic family:
if every $s \in V \subseteq \mathcal{S}$ with $Q(s) \subseteq Q(r_0)$ satisfies
$c \, \langle \nu \rangle_{r_0} \le \langle \nu \rangle_s$ ($c > 0$), then
$\sum_{s \in V} |Q(s)| \le (2 / c) \, |Q(r_0)|$. -/
theorem sum_measureReal_dyadicSparse_of_average_ge_le [NeZero d] {Q₀ : Set (Fin d → ℝ)}
    {E : (ℤ × (Fin d → ℤ)) → Set (Fin d → ℝ)} {𝒮 : Finset (ℤ × (Fin d → ℤ))}
    (hE_meas : ∀ s ∈ 𝒮, MeasurableSet (E s))
    (hE_sub : ∀ s ∈ 𝒮, E s ⊆ TauCeti.dyadicCube s.1 s.2)
    (hE_disj : (𝒮 : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint E)
    (hE_sparse : ∀ s ∈ 𝒮, volume (TauCeti.dyadicCube s.1 s.2) ≤ 2 * volume (E s))
    {ν : (Fin d → ℝ) → ℝ} (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν)
    {r₀ : ℤ × (Fin d → ℤ)} (hr₀ : TauCeti.dyadicCube r₀.1 r₀.2 ⊆ Q₀)
    {V : Finset (ℤ × (Fin d → ℤ))} (hV_sub : V ⊆ 𝒮)
    (hV_r₀ : ∀ s ∈ V, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube r₀.1 r₀.2)
    {c : ℝ} (hc : 0 < c)
    (hV_avg : ∀ s ∈ V,
      c * (weightMeasure volume ν (TauCeti.dyadicCube r₀.1 r₀.2) /
          volume.real (TauCeti.dyadicCube r₀.1 r₀.2)) ≤
        weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) /
          volume.real (TauCeti.dyadicCube s.1 s.2)) :
    (∑ s ∈ V, volume.real (TauCeti.dyadicCube s.1 s.2)) ≤
      (2 / c) * volume.real (TauCeti.dyadicCube r₀.1 r₀.2) := by
  classical
  let cAvg := fun s : ℤ × (Fin d → ℤ) ↦
    weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) / volume.real (TauCeti.dyadicCube s.1 s.2)
  have hcAvg_mul : ∀ s, cAvg s * volume.real (TauCeti.dyadicCube s.1 s.2) =
      weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) :=
    fun s ↦ div_mul_cancel₀ _ (vol_real_pos_sp s).ne'
  have hcAvg_pos_r₀ : 0 < cAvg r₀ := by
    obtain ⟨h0, -⟩ := eWeightMeasure_pos_and_ne_top_op hν hr₀
    have hofR := (eWeightMeasure_eq_ofReal_weightMeasure
      (hν.integrableOn ⟨⟨r₀.1, r₀.2, rfl⟩, hr₀⟩ hr₀)
      ((ae_restrict_of_ae_restrict_of_subset hr₀ hν.ae_pos).mono fun _ hx ↦ hx.le)).symm
    rw [← hofR, ENNReal.ofReal_pos] at h0
    exact div_pos h0 (vol_real_pos_sp r₀)
  let Mset := V.filter fun r ↦
    ∀ r' ∈ V, TauCeti.dyadicCube r.1 r.2 ⊆ TauCeti.dyadicCube r'.1 r'.2 → r' = r
  have hcov : V ⊆ Mset.biUnion fun r ↦
      𝒮.filter (fun s ↦ TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube r.1 r.2) := fun s hsV ↦ by
    obtain ⟨r, hrV, hsr, hrmax⟩ := exists_maximal_in_finset_op hsV
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hrV, hrmax⟩,
      Finset.mem_filter.mpr ⟨hV_sub hsV, hsr⟩⟩
  have hM_disj : (Mset : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint
      (fun r ↦ TauCeti.dyadicCube r.1 r.2) := fun r₁ hr₁ r₂ hr₂ hne ↦ by
    obtain ⟨h1V, h1m⟩ := Finset.mem_filter.mp hr₁
    obtain ⟨h2V, h2m⟩ := Finset.mem_filter.mp hr₂
    by_cases hle : r₁.1 ≤ r₂.1
    · exact (TauCeti.dyadicCube_subset_or_disjoint hle r₁.2 r₂.2).resolve_left fun hsub ↦
        hne (h1m r₂ h2V hsub).symm
    · exact ((TauCeti.dyadicCube_subset_or_disjoint (by omega) r₂.2 r₁.2).resolve_left fun hsub ↦
        hne (h2m r₁ h1V hsub)).symm
  have hν_int := hν.integrableOn ⟨⟨r₀.1, r₀.2, rfl⟩, hr₀⟩ hr₀
  have hν_nn := (ae_restrict_of_ae_restrict_of_subset hr₀ hν.ae_pos).mono fun _ hx ↦ hx.le
  have hU_sub : (⋃ r ∈ Mset, TauCeti.dyadicCube r.1 r.2) ⊆ TauCeti.dyadicCube r₀.1 r₀.2 :=
    Set.iUnion₂_subset fun r hr ↦ hV_r₀ r (Finset.mem_filter.mp hr).1
  have hM_vol : c * cAvg r₀ * (∑ r ∈ Mset, volume.real (TauCeti.dyadicCube r.1 r.2)) ≤
      cAvg r₀ * volume.real (TauCeti.dyadicCube r₀.1 r₀.2) := by
    rw [Finset.mul_sum]
    calc ∑ r ∈ Mset, c * cAvg r₀ * volume.real (TauCeti.dyadicCube r.1 r.2)
        ≤ ∑ r ∈ Mset, cAvg r * volume.real (TauCeti.dyadicCube r.1 r.2) :=
          Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right
            (hV_avg r (Finset.mem_filter.mp hr).1) (vol_real_pos_sp r).le
      _ = ∑ r ∈ Mset, weightMeasure volume ν (TauCeti.dyadicCube r.1 r.2) :=
          Finset.sum_congr rfl fun r _ ↦ hcAvg_mul r
      _ = ∫ x in (⋃ r ∈ Mset, TauCeti.dyadicCube r.1 r.2), ν x ∂volume :=
          (integral_biUnion_finset Mset (fun r _ ↦ TauCeti.measurableSet_dyadicCube r.1 r.2)
            hM_disj fun r hr ↦ hν_int.mono_set (hV_r₀ r (Finset.mem_filter.mp hr).1)).symm
      _ ≤ weightMeasure volume ν (TauCeti.dyadicCube r₀.1 r₀.2) :=
          setIntegral_mono_set hν_int hν_nn hU_sub.eventuallySubset
      _ = cAvg r₀ * volume.real (TauCeti.dyadicCube r₀.1 r₀.2) := (hcAvg_mul r₀).symm
  have hM_le : (∑ r ∈ Mset, volume.real (TauCeti.dyadicCube r.1 r.2)) ≤
      c⁻¹ * volume.real (TauCeti.dyadicCube r₀.1 r₀.2) := by
    have hmul_c : c * (∑ r ∈ Mset, volume.real (TauCeti.dyadicCube r.1 r.2)) ≤
        volume.real (TauCeti.dyadicCube r₀.1 r₀.2) := by nlinarith
    rwa [← one_div, mul_comm (1 / c), ← div_eq_mul_one_div, le_div_iff₀' hc]
  calc ∑ s ∈ V, volume.real (TauCeti.dyadicCube s.1 s.2)
      ≤ ∑ r ∈ Mset, ∑ s ∈ 𝒮.filter
          (fun s ↦ TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube r.1 r.2),
          volume.real (TauCeti.dyadicCube s.1 s.2) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcov fun s _ _ ↦ (vol_real_pos_sp s).le).trans
          (sum_biUnion_le_real_sp _ _ fun s ↦ (vol_real_pos_sp s).le)
    _ ≤ 2 * ∑ r ∈ Mset, volume.real (TauCeti.dyadicCube r.1 r.2) :=
        (Finset.sum_le_sum fun r _ ↦ sum_measureReal_dyadicSparse_le hE_meas hE_sub hE_disj
          hE_sparse r _ (Finset.filter_subset _ _) fun _ hs ↦ (Finset.mem_filter.mp hs).2).trans_eq
          (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (c⁻¹ * volume.real (TauCeti.dyadicCube r₀.1 r₀.2)) :=
        mul_le_mul_of_nonneg_left hM_le zero_le_two
    _ = (2 / c) * volume.real (TauCeti.dyadicCube r₀.1 r₀.2) := by ring

end SparsePacking

end MeasureTheory
