module

public import PaperLib.Analysis.DyadicSquareFunction.SparseOperator
import PaperLib.Analysis.DyadicSquareFunction.BilinearShell

/-!
# Quantitative Two-Weight Sparse Square Function Bounds ($2 < p < \infty$ and Full Range)

This module completes the quantitative two-weight $L^p(Q_{\mathrm{top}}, \sigma) \to
L^p(Q_{\mathrm{top}}, w)$ estimate for finite $\frac{1}{2}$-Lebesgue-sparse dyadic square functions
on a top dyadic cube $Q_{\mathrm{top}} = Q(K, M) \subseteq Q_0$ (`Fin d → ℝ`, $d \ne 0$) under
standard Lean axioms:

1. **Superquadratic regime ($2 < p < \infty$)**: proved via $L^{(p / 2)'}(w)$ self-testing of the
   bilinear sparse form, dyadic $A_p$-shell summation of `sum_bilinearSparseShell_le`, and
   square-root subadditivity (`MeasureTheory.sparseSquareFunction_twoWeight_bound_gt_two`).
2. **Unified quantitative bound (`MeasureTheory.sparseSquareFunction_twoWeight_bound`)**: combines
   the $1 < p \le 2$ theorem from `SparseOperator` with the $2 < p < \infty$ theorem to yield the
   exact Lacey–Li characteristic dependence across all $1 < p < \infty$.

## Main declarations

* `MeasureTheory.sparseSquareFunction_twoWeight_bound_gt_two`: quantitative two-weight sparse
  square function bound for $2 < p < \infty$.
* `MeasureTheory.sparseSquareFunction_twoWeight_bound`: unified quantitative two-weight sparse
  square function bound for all $1 < p < \infty$.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace MeasureTheory

section GtTwo

variable {d : ℕ}

private lemma sum_fibers_eq_tw {α β : Type*} [DecidableEq β]
    (V : Finset α) (X : Finset β) (π : α → β) (hπ : ∀ s ∈ V, π s ∈ X) (f : α → ℝ) :
    ∑ s ∈ V, f s = ∑ x ∈ X, ∑ s ∈ V.filter (fun s ↦ π s = x), f s := by
  classical
  have hdisj : (X : Set β).PairwiseDisjoint (fun x ↦ V.filter (fun s ↦ π s = x)) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hunion : X.biUnion (fun x ↦ V.filter (fun s ↦ π s = x)) = V := by
    ext s; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hs, _⟩ ↦ hs, fun hs ↦ ⟨π s, hπ s hs, hs, rfl⟩⟩
  rw [← Finset.sum_biUnion hdisj, hunion]

private lemma vol_real_pos_tw (s : ℤ × (Fin d → ℤ)) :
    0 < volume.real (TauCeti.dyadicCube s.1 s.2) := by
  rw [measureReal_def, TauCeti.volume_dyadicCube, Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]
  positivity

private noncomputable def wt_tw (ν : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) : ℝ :=
  weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2)

private noncomputable def cAvg_tw (ν : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) : ℝ :=
  wt_tw ν s / volume.real (TauCeti.dyadicCube s.1 s.2)

private noncomputable def mAvg_tw (ν g : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) : ℝ :=
  (wt_tw ν s)⁻¹ * ∫ x in TauCeti.dyadicCube s.1 s.2, g x ∂volume

private lemma eWeightMeasure_pos_ne_top_tw {Q₀ : Set (Fin d → ℝ)}
    {ν : (Fin d → ℝ) → ℝ} (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν)
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) :
    0 < eWeightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) ∧
      eWeightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) ≠ ⊤ := by
  set S := TauCeti.dyadicCube s.1 s.2
  have hint : IntegrableOn ν S volume := hν.integrableOn ⟨⟨s.1, s.2, rfl⟩, hs⟩ hs
  have hpos_ae : ∀ᵐ x ∂volume.restrict S, 0 < ν x :=
    ae_restrict_of_ae_restrict_of_subset hs hν.ae_pos
  have hfin : eWeightMeasure volume ν S ≠ ⊤ := by
    rw [eWeightMeasure_eq_ofReal_weightMeasure hint (hpos_ae.mono fun _ hx ↦ hx.le)]
    exact ENNReal.ofReal_ne_top
  refine ⟨pos_iff_ne_zero.mpr fun h0 ↦ ?_, hfin⟩
  have hmeas := hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [eWeightMeasure_apply] at h0
  have : NeZero (volume.restrict S) :=
    ⟨by simpa [Measure.restrict_eq_zero] using (TauCeti.volume_dyadicCube_pos s.1 s.2).ne'⟩
  obtain ⟨_, hx0, hxpos⟩ := (((lintegral_eq_zero_iff' hmeas).mp h0).and hpos_ae).exists
  exact (ENNReal.ofReal_pos.mpr hxpos).ne' hx0

private lemma ofReal_wt_eq_tw {Q₀ : Set (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν)
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) :
    ENNReal.ofReal (wt_tw ν s) = eWeightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) :=
  (eWeightMeasure_eq_ofReal_weightMeasure (hν.integrableOn ⟨⟨s.1, s.2, rfl⟩, hs⟩ hs)
    ((ae_restrict_of_ae_restrict_of_subset hs hν.ae_pos).mono fun _ hx ↦ hx.le)).symm

private lemma wt_pos_tw {Q₀ : Set (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν)
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) :
    0 < wt_tw ν s := by
  obtain ⟨h0, -⟩ := eWeightMeasure_pos_ne_top_tw hν hs
  rw [← ofReal_wt_eq_tw hν hs] at h0
  exact ENNReal.ofReal_pos.mp h0

private lemma cAvg_pos_tw {Q₀ : Set (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν)
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) :
    0 < cAvg_tw ν s := div_pos (wt_pos_tw hν hs) (vol_real_pos_tw s)

private lemma cAvg_mul_vol_tw (ν : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) :
    cAvg_tw ν s * volume.real (TauCeti.dyadicCube s.1 s.2) = wt_tw ν s :=
  div_mul_cancel₀ _ (vol_real_pos_tw s).ne'

private lemma wt_mul_mAvg_tw {Q₀ : Set (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν) (g : (Fin d → ℝ) → ℝ)
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) :
    wt_tw ν s * mAvg_tw ν g s = ∫ x in TauCeti.dyadicCube s.1 s.2, g x ∂volume :=
  mul_inv_cancel_left₀ (wt_pos_tw hν hs).ne' _

private lemma mAvg_nonneg_tw {Q₀ : Set (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν) {g : (Fin d → ℝ) → ℝ}
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀)
    (hg : ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube s.1 s.2), 0 ≤ g x) :
    0 ≤ mAvg_tw ν g s :=
  mul_nonneg (inv_nonneg.mpr (wt_pos_tw hν hs).le) (integral_nonneg_of_ae hg)

private lemma cAvg_ap_le_jointApChar_tw {Q₀ : Set (Fin d → ℝ)} {w σ : (Fin d → ℝ) → ℝ}
    (hw : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ w)
    (hσ : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ) {p : ℝ}
    (hap : eRealJointApChar volume (dyadicSubcubes Q₀) w σ p < ⊤)
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) :
    cAvg_tw w s * (cAvg_tw σ s) ^ (p - 1) ≤ jointApChar volume (dyadicSubcubes Q₀) w σ p := by
  have hS_mem : TauCeti.dyadicCube s.1 s.2 ∈ dyadicSubcubes Q₀ := ⟨⟨s.1, s.2, rfl⟩, hs⟩
  have hle : eRealJointApTerm volume (TauCeti.dyadicCube s.1 s.2) w σ p ≤
      eRealJointApChar volume (dyadicSubcubes Q₀) w σ p :=
    le_iSup₂ (f := fun Q (_ : Q ∈ dyadicSubcubes Q₀) ↦ eRealJointApTerm volume Q w σ p) _ hS_mem
  have hofR : ∀ {ν : (Fin d → ℝ) → ℝ} (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν),
      ENNReal.ofReal (cAvg_tw ν s) =
        ⨍⁻ x in TauCeti.dyadicCube s.1 s.2, ENNReal.ofReal (ν x) ∂volume := fun {ν} hν ↦ by
    rw [cAvg_tw, div_eq_mul_inv, ENNReal.ofReal_mul (wt_pos_tw hν hs).le,
      ofReal_wt_eq_tw hν hs, eWeightMeasure_apply,
      ENNReal.ofReal_inv_of_pos (vol_real_pos_tw s), measureReal_def,
      ENNReal.ofReal_toReal (TauCeti.volume_dyadicCube_ne_top s.1 s.2),
      setLAverage_eq, ENNReal.div_eq_inv_mul, mul_comm]
  have heq : ENNReal.ofReal (cAvg_tw w s * (cAvg_tw σ s) ^ (p - 1)) =
      eRealJointApTerm volume (TauCeti.dyadicCube s.1 s.2) w σ p := by
    rw [ENNReal.ofReal_mul (cAvg_pos_tw hw hs).le,
      ← ENNReal.ofReal_rpow_of_pos (cAvg_pos_tw hσ hs),
      hofR hw, hofR hσ, eRealJointApTerm_apply, eJointApTerm_apply]
  rw [← heq] at hle
  have htr := ENNReal.toReal_mono hap.ne hle
  rwa [ENNReal.toReal_ofReal (by positivity [cAvg_pos_tw hw hs, cAvg_pos_tw hσ hs]),
    ← jointApChar_apply] at htr

private lemma exists_nat_two_pow_le_lt_tw {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ x ∧ x < (2 : ℝ) ^ (k + 1) := by
  classical
  have hnat_lt : ∀ n : ℕ, (n : ℝ) < (2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ k ih =>
      push_cast; rw [pow_succ]; linarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := k)]
  have hex : ∃ n : ℕ, x < (2 : ℝ) ^ n :=
    let ⟨n, hn⟩ := exists_nat_gt x; ⟨n, hn.trans (hnat_lt n)⟩
  let n₀ := Nat.find hex
  have hn₀_spec : x < (2 : ℝ) ^ n₀ := Nat.find_spec hex
  have hn₀_ne : n₀ ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hn₀_spec; linarith
  refine ⟨n₀ - 1, ?_, by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn₀_ne)]⟩
  exact not_lt.mp (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn₀_ne) zero_lt_one))

private lemma sum_geom_le_inv_one_sub_tw {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, r ^ i) ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hid : (1 - r) * ∑ i ∈ Finset.range n, r ^ i = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [← one_div, le_div_iff₀' h1r, hid]; linarith [pow_nonneg hr0 n]

private lemma integrableOn_mul_tw {Q₀ : Set (Fin d → ℝ)} {K : ℤ} {M : Fin d → ℤ}
    (hKM : TauCeti.dyadicCube K M ⊆ Q₀) {ν h : (Fin d → ℝ) → ℝ} {q : ℝ} (hq : 1 < q)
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
      (eWeightMeasure_pos_ne_top_tw hν (s := (K, M)) hKM).2

/-- **Sparse Square Function Two-Weight Bound for $2 < p < \infty$**: on any top dyadic cube
$Q_{\mathrm{top}} = Q(K, M) \subseteq Q_0$ and any finite $\frac{1}{2}$-Lebesgue-sparse family
$\mathcal{S}$ of dyadic subcubes of $Q_{\mathrm{top}}$, there exists $C_p \in (0, \infty)$
depending only on $p$ such that
$$\|\mathcal{A}_{\mathcal{S}}^{(2)}(|f \sigma|)\|_{L^p(Q_{\mathrm{top}}, w)}
  \le C_p \, [w, \sigma]_{A_p, \mathcal{D}(Q_0)}^{1 / p}
    \bigl([w]_{A_\infty, \mathcal{D}(Q_0)}^{1 / 2 - 1 / p} +
      [\sigma]_{A_\infty, \mathcal{D}(Q_0)}^{1 / p}\bigr)
    \|f\|_{L^p(Q_{\mathrm{top}}, \sigma)}^{\mathrm{e}}.$$ -/
theorem sparseSquareFunction_twoWeight_bound_gt_two {d : ℕ} [NeZero d] {p : ℝ} (hp2 : 2 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ (Q₀ : Set (Fin d → ℝ)) (K : ℤ) (M : Fin d → ℤ),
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
              C * (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) *
                ((eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) +
                  (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)) *
                eWeightedLpNorm volume (TauCeti.dyadicCube K M) σ p f := by
  classical
  have hp : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp2_sub : 0 < p - 2 := sub_pos.mpr hp2
  have h1p_pos : 0 < 1 / p := one_div_pos.mpr hp0
  have hexp_w_pos : 0 < 1 / 2 - 1 / p :=
    sub_pos.mpr (one_div_lt_one_div_of_lt two_pos hp2)
  let r : ℝ := p / 2
  let r' : ℝ := p / (p - 2)
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr'1 : 1 < r' := by dsimp [r']; rw [one_lt_div hp2_sub]; linarith
  let Dp : ℝ := 2 * p * 2 ^ p / (p - 1)
  let Dr' : ℝ := 2 * r' * 2 ^ r' / (r' - 1)
  have hDp_pos : 0 < Dp := by
    dsimp [Dp]; have : 0 < p - 1 := by linarith
    positivity
  have hDr'_pos : 0 < Dr' := by
    dsimp [Dr']; have : 0 < r' - 1 := sub_pos.mpr hr'1
    positivity
  have hq2_lt1 : (2 : ℝ) ^ (-(2 / p)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (div_pos two_pos hp0))
  have hqp2_lt1 : (2 : ℝ) ^ (-(p - 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp2_sub)
  let B₀ : ℝ := (200 * max 1 ((2 : ℝ) ^ (p - 3)) + 136 * (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹) *
    Dp ^ (2 / p) * Dr' ^ (1 - 2 / p)
  let B₁ : ℝ := B₀ * (1 - (2 : ℝ) ^ (-(2 / p)))⁻¹
  have hB₀_pos : 0 < B₀ := by
    dsimp [B₀]
    have : 0 < 1 - (2 : ℝ) ^ (-(p - 2)) := sub_pos.mpr hqp2_lt1
    positivity
  have hB₁_pos : 0 < B₁ := mul_pos hB₀_pos (inv_pos.mpr (sub_pos.mpr hq2_lt1))
  let C_real : ℝ := B₁ ^ (1 / 2 : ℝ)
  have hC_real_pos : 0 < C_real := Real.rpow_pos_of_pos hB₁_pos _
  refine ⟨ENNReal.ofReal C_real, ENNReal.ofReal_pos.mpr hC_real_pos, ENNReal.ofReal_ne_top, ?_⟩
  intro Q₀ K M hKM 𝒮 E h𝒮 hE_meas hE_sub hE_disj hE_sparse w σ f hw hσ hf
  set Qtop := TauCeti.dyadicCube K M
  rcases eq_or_lt_of_le (zero_le : 0 ≤ eWeightedLpNorm volume Qtop σ p f) with hf0 | hf_pos
  · have hσ_pos : ∀ᵐ y ∂volume.restrict Qtop, 0 < σ y :=
      ae_restrict_of_ae_restrict_of_subset hKM hσ.ae_pos
    have hσ_meas : AEMeasurable (fun y ↦ ENNReal.ofReal (σ y)) (volume.restrict Qtop) :=
      (hσ.integrableOn ⟨⟨K, M, rfl⟩, hKM⟩ hKM).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hf_meas : AEMeasurable (fun y ↦ ENNReal.ofReal (|f y| ^ p)) (volume.restrict Qtop) :=
      (hf.1.norm.aemeasurable.pow_const p).ennreal_ofReal
    have hlin0 : ∫⁻ y in Qtop, ENNReal.ofReal (|f y| ^ p) * ENNReal.ofReal (σ y) ∂volume = 0 := by
      rw [← eWeightedLpNorm_rpow volume _ σ hp0.ne' f, ← hf0, ENNReal.zero_rpow_of_pos hp0]
    have hae_prod0 := (lintegral_eq_zero_iff' (hf_meas.mul hσ_meas)).mp hlin0
    have hae_fσ0 : (fun y ↦ ENNReal.ofReal |f y * σ y|) =ᵐ[volume.restrict Qtop] 0 := by
      filter_upwards [hae_prod0, hσ_pos] with y hy0 hyσ
      dsimp only [Pi.mul_apply, Pi.zero_apply] at hy0
      have hfy0 : f y = 0 := by
        rcases mul_eq_zero.mp hy0 with hfp | hσ0
        · by_contra hne
          exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hne) p)).ne' hfp
        · exact ((ENNReal.ofReal_pos.mpr hyσ).ne' hσ0).elim
      simp [hfy0]
    have hz : ∀ x, eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x = 0 := by
      intro x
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
    have h0_int : ∫⁻ x in Qtop,
        (eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x) ^ p *
          ENNReal.ofReal (w x) ∂volume = 0 := by
      refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
      rw [hz x, ENNReal.zero_rpow_of_pos hp0, zero_mul]
    rw [h0_int, ENNReal.zero_rpow_of_pos h1p_pos]
    exact zero_le
  have hQ_mem : Qtop ∈ dyadicSubcubes Q₀ := ⟨⟨K, M, rfl⟩, hKM⟩
  obtain ⟨hw0, hwtop⟩ := eWeightMeasure_pos_ne_top_tw hw (s := (K, M)) hKM
  obtain ⟨hσ0, hσtop⟩ := eWeightMeasure_pos_ne_top_tw hσ (s := (K, M)) hKM
  have hQvol0 := (TauCeti.volume_dyadicCube_pos K M).ne'
  have hQvoltop := TauCeti.volume_dyadicCube_ne_top K M
  have hw_avg0 : 0 < ⨍⁻ x in Qtop, ENNReal.ofReal (w x) ∂volume := by
    rw [setLAverage_eq, ENNReal.div_pos_iff]; exact ⟨hw0.ne', hQvoltop⟩
  have hσ_avg0 : 0 < ⨍⁻ x in Qtop, ENNReal.ofReal (σ x) ∂volume := by
    rw [setLAverage_eq, ENNReal.div_pos_iff]; exact ⟨hσ0.ne', hQvoltop⟩
  have hσ_avgtop : (⨍⁻ x in Qtop, ENNReal.ofReal (σ x) ∂volume) ≠ ⊤ := by
    rw [setLAverage_eq]; exact ENNReal.div_ne_top hσtop hQvol0
  have hap_pos : 0 < eRealJointApChar volume (dyadicSubcubes Q₀) w σ p := by
    refine (ENNReal.mul_pos hw_avg0.ne'
      (ENNReal.rpow_pos (p := p - 1) hσ_avg0 hσ_avgtop).ne').trans_le ?_
    rw [← eJointApTerm_apply, ← eRealJointApTerm_apply]
    exact le_iSup₂
      (f := fun R (_ : R ∈ dyadicSubcubes Q₀) ↦ eRealJointApTerm volume R w σ p) Qtop hQ_mem
  have hQm : NullMeasurableSet Qtop volume :=
    (TauCeti.measurableSet_dyadicCube K M).nullMeasurableSet
  have hfwσ_one := one_le_eRealFujiiWilsonChar hQ_mem hQm hQvoltop hσ0.ne' hσtop
  have hC_enn_pos : 0 < ENNReal.ofReal C_real := ENNReal.ofReal_pos.mpr hC_real_pos
  have hsum_fw_pos : 0 < (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) +
      (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p) := by
    have h1 : 0 < (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p) :=
      zero_lt_one.trans_le (ENNReal.one_rpow (1 / p) ▸ ENNReal.rpow_le_rpow hfwσ_one h1p_pos.le)
    exact lt_of_lt_of_le h1 le_add_self
  by_cases hfin_chars :
      eRealJointApChar volume (dyadicSubcubes Q₀) w σ p = ⊤ ∨
        eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ = ⊤ ∨
        eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w = ⊤
  · have hrhs_top :
        ENNReal.ofReal C_real * (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) *
          ((eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) +
            (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)) *
          eWeightedLpNorm volume Qtop σ p f = ⊤ := by
      rcases hfin_chars with hap_top | hfwσ_top | hfww_top
      · rw [hap_top, ENNReal.top_rpow_of_pos h1p_pos, ENNReal.mul_top hC_enn_pos.ne',
          ENNReal.top_mul hsum_fw_pos.ne', ENNReal.top_mul hf_pos.ne']
      · have hap_r_pos : 0 < (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) := by
          by_cases h : eRealJointApChar volume (dyadicSubcubes Q₀) w σ p = ⊤
          · rw [h, ENNReal.top_rpow_of_pos h1p_pos]; exact ENNReal.zero_lt_top
          · exact ENNReal.rpow_pos hap_pos h
        rw [hfwσ_top, ENNReal.top_rpow_of_pos h1p_pos, add_top,
          ENNReal.mul_top (ENNReal.mul_pos hC_enn_pos.ne' hap_r_pos.ne').ne',
          ENNReal.top_mul hf_pos.ne']
      · have hap_r_pos : 0 < (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) := by
          by_cases h : eRealJointApChar volume (dyadicSubcubes Q₀) w σ p = ⊤
          · rw [h, ENNReal.top_rpow_of_pos h1p_pos]; exact ENNReal.zero_lt_top
          · exact ENNReal.rpow_pos hap_pos h
        rw [hfww_top, ENNReal.top_rpow_of_pos hexp_w_pos, top_add,
          ENNReal.mul_top (ENNReal.mul_pos hC_enn_pos.ne' hap_r_pos.ne').ne',
          ENNReal.top_mul hf_pos.ne']
    rw [hrhs_top]; exact le_top
  push Not at hfin_chars
  obtain ⟨hap_ne, hfwσ_ne, hfww_ne⟩ := hfin_chars
  have hap_lt := hap_ne.lt_top
  have hfwσ_lt := hfwσ_ne.lt_top
  have hfww_lt := hfww_ne.lt_top
  let f₀ : (Fin d → ℝ) → ℝ := hf.1.mk f
  have hf₀_meas : Measurable f₀ := hf.1.measurable_mk
  have hf_eq : f =ᵐ[volume.restrict Qtop] f₀ := hf.1.ae_eq_mk
  let h : (Fin d → ℝ) → ℝ := fun x ↦ |f₀ x|
  have hh_meas : Measurable h := continuous_abs.measurable.comp hf₀_meas
  have hh_nn : ∀ x, 0 ≤ h x := fun _ ↦ abs_nonneg _
  have hlp_h_eq : ∫⁻ x in Qtop, ENNReal.ofReal (h x ^ p) * ENNReal.ofReal (σ x) ∂volume =
      eWeightedLpNorm volume Qtop σ p f ^ p := by
    rw [eWeightedLpNorm_rpow volume Qtop σ hp0.ne' f]
    exact lintegral_congr_ae (hf_eq.mono fun x hx ↦ by dsimp only [h]; rw [hx])
  have hlp_h : ∫⁻ x in Qtop, ENNReal.ofReal (h x ^ p) * ENNReal.ofReal (σ x) ∂volume < ⊤ := by
    rw [hlp_h_eq]; exact ENNReal.rpow_lt_top_of_nonneg hp0.le hf.2.ne
  have hhσ_int := integrableOn_mul_tw hKM hp hσ hh_meas hh_nn hlp_h
  let avg_s : (ℤ × (Fin d → ℤ)) → ℝ := fun s ↦ cAvg_tw σ s * mAvg_tw σ (fun y ↦ h y * σ y) s
  have havg_s_nn : ∀ s ∈ 𝒮, 0 ≤ avg_s s := fun s hs ↦
    mul_nonneg (cAvg_pos_tw hσ ((h𝒮 s hs).trans hKM)).le
      (mAvg_nonneg_tw hσ ((h𝒮 s hs).trans hKM)
        (ae_restrict_of_ae_restrict_of_subset (h𝒮 s hs)
          ((ae_restrict_of_ae_restrict_of_subset hKM hσ.ae_pos).mono
            fun y hy ↦ mul_nonneg (hh_nn y) hy.le)))
  have havg_s_enn : ∀ s ∈ 𝒮,
      ⨍⁻ y in TauCeti.dyadicCube s.1 s.2, ENNReal.ofReal |f y * σ y| ∂volume =
        ENNReal.ofReal (avg_s s) := by
    intro s hs
    set S := TauCeti.dyadicCube s.1 s.2
    have hS_Q₀ := (h𝒮 s hs).trans hKM
    have hσ_pos_S := ae_restrict_of_ae_restrict_of_subset hS_Q₀ hσ.ae_pos
    have hf_eq_S := ae_restrict_of_ae_restrict_of_subset (h𝒮 s hs) hf_eq
    have hlin : ∫⁻ y in S, ENNReal.ofReal |f y * σ y| ∂volume =
        ENNReal.ofReal (∫ y in S, (h y * σ y) ∂volume) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hhσ_int.mono_set (h𝒮 s hs))
        (hσ_pos_S.mono fun y hy ↦ mul_nonneg (hh_nn y) hy.le)]
      refine lintegral_congr_ae ((hf_eq_S.and hσ_pos_S).mono fun y ⟨hfy, hσy⟩ ↦ ?_)
      dsimp only [h]; rw [hfy, abs_mul, abs_of_pos hσy]
    have hrhs_eq : avg_s s = (volume.real S)⁻¹ * ∫ y in S, (h y * σ y) ∂volume := by
      dsimp only [avg_s]; rw [cAvg_tw, div_eq_mul_inv, mul_right_comm, wt_mul_mAvg_tw hσ _ hS_Q₀,
        mul_comm]
    rw [setLAverage_eq, hlin, hrhs_eq, ENNReal.div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr (vol_real_pos_tw s).le),
      ENNReal.ofReal_inv_of_pos (vol_real_pos_tw s), measureReal_def,
      ENNReal.ofReal_toReal (TauCeti.volume_dyadicCube_ne_top s.1 s.2)]
  let H : (Fin d → ℝ) → ℝ := fun x ↦
    ∑ s ∈ 𝒮, (avg_s s) ^ 2 * (TauCeti.dyadicCube s.1 s.2).indicator (fun _ ↦ (1 : ℝ)) x
  have hH_nn : ∀ x, 0 ≤ H x := fun x ↦ Finset.sum_nonneg fun s _ ↦
    mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hH_meas : Measurable H := 𝒮.measurable_sum fun s _ ↦
    measurable_const.mul (measurable_const.indicator (TauCeti.measurableSet_dyadicCube s.1 s.2))
  let M_H : ℝ := ∑ s ∈ 𝒮, (avg_s s) ^ 2
  have hH_bdd : ∀ x, H x ≤ M_H := fun x ↦ Finset.sum_le_sum fun s _ ↦ by
    by_cases hx : x ∈ TauCeti.dyadicCube s.1 s.2 <;> simp [hx, sq_nonneg]
  have hsparse_eq_H : ∀ x,
      (eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x) ^ p =
        ENNReal.ofReal (H x ^ r) := by
    intro x
    rw [eSparseSquareFunctionFinset_def, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * p = r by dsimp [r]; ring,
      ← ENNReal.ofReal_rpow_of_nonneg (hH_nn x) hr0.le]
    congr 1
    dsimp only [H]
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ ↦
      mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [havg_s_enn s hs, ENNReal.ofReal_rpow_of_nonneg (havg_s_nn s hs) zero_le_two,
      Real.rpow_two]
    by_cases hxs : x ∈ TauCeti.dyadicCube s.1 s.2 <;> simp [hxs]
  have hw_int : IntegrableOn w Qtop volume := hw.integrableOn hQ_mem hKM
  have hw_nn_top : ∀ᵐ x ∂volume.restrict Qtop, 0 ≤ w x :=
    (ae_restrict_of_ae_restrict_of_subset hKM hw.ae_pos).mono fun _ hx ↦ hx.le
  have hHrw_int : IntegrableOn (fun x ↦ H x ^ r * w x) Qtop volume := by
    refine ⟨((hH_meas.pow_const r).aestronglyMeasurable).mul hw_int.aestronglyMeasurable, ?_⟩
    refine HasFiniteIntegral.mono' (hw_int.norm.2.const_mul (M_H ^ r)) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (hH_nn x) _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hH_nn x) (hH_bdd x) hr0.le) (abs_nonneg _)
  let I : ℝ := ∫ x in Qtop, H x ^ r * w x ∂volume
  have hI_nn : 0 ≤ I :=
    integral_nonneg_of_ae (hw_nn_top.mono fun x hx ↦ mul_nonneg (Real.rpow_nonneg (hH_nn x) _) hx)
  have hlhs_int_eq : ∫⁻ x in Qtop,
      (eSparseSquareFunctionFinset 𝒮 (fun y ↦ ENNReal.ofReal |f y * σ y|) x) ^ p *
        ENNReal.ofReal (w x) ∂volume = ENNReal.ofReal I := by
    rw [ofReal_integral_eq_lintegral_ofReal hHrw_int
      (hw_nn_top.mono fun x hx ↦ mul_nonneg (Real.rpow_nonneg (hH_nn x) _) hx)]
    refine lintegral_congr_ae (hw_nn_top.mono fun x _ ↦ ?_)
    dsimp only
    rw [hsparse_eq_H x, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hH_nn x) _)]
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · rw [hlhs_int_eq, ← hI0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos h1p_pos]
    exact zero_le
  let φ : (Fin d → ℝ) → ℝ := Qtop.indicator fun x ↦ H x ^ (r - 1)
  have hφ_meas : Measurable φ :=
    (hH_meas.pow_const (r - 1)).indicator (TauCeti.measurableSet_dyadicCube K M)
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦
    Set.indicator_nonneg (fun y _ ↦ Real.rpow_nonneg (hH_nn y) _) x
  have hrr'_mul : (r - 1) * r' = r := by dsimp [r, r']; field_simp [hp2_sub.ne']
  have hlp_φ_eq : ∫⁻ x in Qtop, ENNReal.ofReal (φ x ^ r') * ENNReal.ofReal (w x) ∂volume =
      ENNReal.ofReal I := by
    rw [ofReal_integral_eq_lintegral_ofReal hHrw_int
      (hw_nn_top.mono fun x hx ↦ mul_nonneg (Real.rpow_nonneg (hH_nn x) _) hx)]
    refine lintegral_congr_ae
      (((ae_restrict_mem (TauCeti.measurableSet_dyadicCube K M)).and hw_nn_top).mono
        fun x ⟨hxQ, _⟩ ↦ ?_)
    dsimp only [φ]
    rw [Set.indicator_of_mem hxQ, ← Real.rpow_mul (hH_nn x), hrr'_mul,
      ENNReal.ofReal_mul (Real.rpow_nonneg (hH_nn x) _)]
  have hlp_φ : ∫⁻ x in Qtop, ENNReal.ofReal (φ x ^ r') * ENNReal.ofReal (w x) ∂volume < ⊤ := by
    rw [hlp_φ_eq]; exact ENNReal.ofReal_lt_top
  have hφw_int := integrableOn_mul_tw hKM hr'1 hw hφ_meas hφ_nn hlp_φ
  let T : (ℤ × (Fin d → ℤ)) → ℝ := fun s ↦
    volume.real (TauCeti.dyadicCube s.1 s.2) * (cAvg_tw σ s) ^ 2 * cAvg_tw w s *
      (mAvg_tw σ (fun y ↦ h y * σ y) s) ^ 2 * mAvg_tw w (fun y ↦ φ y * w y) s
  have hI_eq_sumT : I = ∑ s ∈ 𝒮, T s := by
    have hHφ_eq : ∀ x ∈ Qtop, H x ^ r * w x =
        ∑ s ∈ 𝒮, (avg_s s) ^ 2 *
          ((TauCeti.dyadicCube s.1 s.2).indicator (fun y ↦ φ y * w y) x) := by
      intro x hxQ
      have hHr : H x ^ r = H x * H x ^ (r - 1) := by
        rcases eq_or_lt_of_le (hH_nn x) with h0 | hpos
        · rw [← h0, Real.zero_rpow hr0.ne', zero_mul]
        · conv_lhs => rw [← add_sub_cancel 1 r]
          rw [Real.rpow_add hpos, Real.rpow_one]
      rw [hHr, show H x ^ (r - 1) = φ x by simp [φ, hxQ]]
      dsimp only [H]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hxs : x ∈ TauCeti.dyadicCube s.1 s.2 <;> simp [hxs, mul_assoc]
    calc I = ∫ x in Qtop, ∑ s ∈ 𝒮, (avg_s s) ^ 2 *
            ((TauCeti.dyadicCube s.1 s.2).indicator (fun y ↦ φ y * w y) x) ∂volume :=
          setIntegral_congr_fun (TauCeti.measurableSet_dyadicCube K M) hHφ_eq
      _ = ∑ s ∈ 𝒮, ∫ x in Qtop, (avg_s s) ^ 2 *
            ((TauCeti.dyadicCube s.1 s.2).indicator (fun y ↦ φ y * w y) x) ∂volume := by
          let g_s : (ℤ × (Fin d → ℤ)) → (Fin d → ℝ) → ℝ := fun s x ↦
            (avg_s s) ^ 2 * ((TauCeti.dyadicCube s.1 s.2).indicator (fun y ↦ φ y * w y) x)
          have hg_int : ∀ s ∈ 𝒮, Integrable (g_s s) (volume.restrict Qtop) := fun s hs ↦
            Integrable.const_mul
              (((integrable_indicator_iff (TauCeti.measurableSet_dyadicCube s.1 s.2)).mpr
                (hφw_int.mono_set (h𝒮 s hs))).restrict) _
          have hsum_int : ∀ F : Finset (ℤ × (Fin d → ℤ)), F ⊆ 𝒮 →
              Integrable (fun x ↦ ∑ s ∈ F, g_s s x) (volume.restrict Qtop) ∧
                (∫ x in Qtop, (∑ s ∈ F, g_s s x) ∂volume) =
                  ∑ s ∈ F, ∫ x in Qtop, g_s s x ∂volume := by
            intro F hF
            induction F using Finset.induction_on with
            | empty => simp
            | insert a F ha ih =>
              obtain ⟨hiF, heqF⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hF)
              have hia := hg_int a (hF (Finset.mem_insert_self _ _))
              simp only [Finset.sum_insert ha]
              exact ⟨hia.add hiF, (integral_add hia hiF).trans (congrArg _ heqF)⟩
          exact (hsum_int 𝒮 Subset.rfl).2
      _ = ∑ s ∈ 𝒮, T s := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hS_Q₀ := (h𝒮 s hs).trans hKM
          rw [integral_const_mul, integral_indicator (TauCeti.measurableSet_dyadicCube s.1 s.2),
            Measure.restrict_restrict_of_subset (h𝒮 s hs), ← wt_mul_mAvg_tw hw _ hS_Q₀,
            ← cAvg_mul_vol_tw w s]
          dsimp only [avg_s, T]; ring
  let A : ℝ := jointApChar volume (dyadicSubcubes Q₀) w σ p
  have hA_pos : 0 < A := ENNReal.toReal_pos hap_pos.ne' hap_ne
  have hap_ratio : ∀ s ∈ 𝒮, 1 ≤ A / (cAvg_tw w s * (cAvg_tw σ s) ^ (p - 1)) := by
    intro s hs
    have hS_Q₀ := (h𝒮 s hs).trans hKM
    have hpos_ap := mul_pos (cAvg_pos_tw hw hS_Q₀)
        (Real.rpow_pos_of_pos (cAvg_pos_tw hσ hS_Q₀) (p - 1))
    exact (one_le_div hpos_ap).mpr (cAvg_ap_le_jointApChar_tw hw hσ hap_lt hS_Q₀)
  let kIdx : (ℤ × (Fin d → ℤ)) → ℕ := fun s ↦
    if hs : s ∈ 𝒮 then Classical.choose (exists_nat_two_pow_le_lt_tw (hap_ratio s hs)) else 0
  let Kmax := 𝒮.sup kIdx
  let Sk := fun k ↦ 𝒮.filter fun s ↦ kIdx s = k
  have hSk_sum := sum_fibers_eq_tw 𝒮 (Finset.range (Kmax + 1)) kIdx
    (fun s hs ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hs))) T
  let Jh : ℝ := (eWeightedLpNorm volume Qtop σ p f ^ p).toReal
  set fwS := fujiiWilsonChar volume (dyadicSubcubes Q₀) σ
  set W_fw := fujiiWilsonChar volume (dyadicSubcubes Q₀) w
  have hfwS_nn : 0 ≤ fwS := ENNReal.toReal_nonneg
  have hW_nn : 0 ≤ W_fw := ENNReal.toReal_nonneg
  have hJh_nn : 0 ≤ Jh := ENNReal.toReal_nonneg
  have hSk_bound : ∀ k ∈ Finset.range (Kmax + 1),
      (∑ s ∈ Sk k, T s) ≤
        B₀ * A ^ (2 / p) * (W_fw ^ (1 - 2 / p) + fwS ^ (2 / p)) *
          Jh ^ (2 / p) * I ^ (1 - 2 / p) * (((2 : ℝ) ^ (-(2 / p))) ^ k) := by
    intro k _
    let Ak : ℝ := A / (2 : ℝ) ^ k
    have hAk_pos : 0 < Ak := div_pos hA_pos (by positivity)
    have hSk_ap : ∀ s ∈ Sk k, Ak / 2 < cAvg_tw w s * (cAvg_tw σ s) ^ (p - 1) ∧
        cAvg_tw w s * (cAvg_tw σ s) ^ (p - 1) ≤ Ak := by
      intro s hs
      obtain ⟨hs𝒮, hk_eq⟩ := Finset.mem_filter.mp hs
      have hspec : (2 : ℝ) ^ (kIdx s) ≤ A / (cAvg_tw w s * (cAvg_tw σ s) ^ (p - 1)) ∧
          A / (cAvg_tw w s * (cAvg_tw σ s) ^ (p - 1)) < (2 : ℝ) ^ (kIdx s + 1) := by
        simp only [kIdx, hs𝒮, ↓reduceDIte]
        exact Classical.choose_spec (exists_nat_two_pow_le_lt_tw (hap_ratio s hs𝒮))
      rw [hk_eq] at hspec
      have hS_Q₀ := (h𝒮 s hs𝒮).trans hKM
      have hpos_ap := mul_pos (cAvg_pos_tw hw hS_Q₀)
        (Real.rpow_pos_of_pos (cAvg_pos_tw hσ hS_Q₀) (p - 1))
      have h1 : A / (2 : ℝ) ^ (k + 1) < cAvg_tw w s * (cAvg_tw σ s) ^ (p - 1) :=
        (div_lt_iff₀ (by positivity)).mpr
          (((div_lt_iff₀ hpos_ap).mp hspec.2).trans_eq (mul_comm _ _))
      have h2 : cAvg_tw w s * (cAvg_tw σ s) ^ (p - 1) ≤ A / (2 : ℝ) ^ k :=
        (le_div_iff₀ (by positivity)).mpr
          (((le_div_iff₀ hpos_ap).mp hspec.1).trans_eq' (mul_comm _ _))
      refine ⟨?_, h2⟩
      calc Ak / 2 = A / (2 : ℝ) ^ (k + 1) := by dsimp [Ak]; rw [div_div, pow_succ]
        _ < cAvg_tw w s * (cAvg_tw σ s) ^ (p - 1) := h1
    have hsh := sum_bilinearSparseShell_le hp2 hKM h𝒮 hE_meas hE_sub hE_disj hE_sparse hw hσ
      hfwσ_lt hfww_lt hh_meas hh_nn hφ_meas hφ_nn hhσ_int hφw_int hlp_h hlp_φ
      (Finset.filter_subset _ 𝒮) hAk_pos hSk_ap
    have hAk_pow : Ak ^ (2 / p) = A ^ (2 / p) * ((2 : ℝ) ^ (-(2 / p))) ^ k := by
      dsimp [Ak]
      rw [Real.div_rpow hA_pos.le (by positivity), div_eq_mul_inv, ← Real.rpow_natCast 2 k,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two,
        show -((k : ℝ) * (2 / p)) = -(2 / p) * (k : ℝ) by ring,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]
    change (∑ s ∈ Sk k, T s) ≤ B₀ * Ak ^ (2 / p) * (W_fw ^ (1 - 2 / p) + fwS ^ (2 / p)) *
      (∫⁻ x in Qtop, ENNReal.ofReal (h x ^ p) * ENNReal.ofReal (σ x) ∂volume).toReal ^ (2 / p) *
      (∫⁻ x in Qtop, ENNReal.ofReal (φ x ^ r') * ENNReal.ofReal (w x) ∂volume).toReal ^
        (1 - 2 / p) at hsh
    rw [hlp_h_eq, hlp_φ_eq, ENNReal.toReal_ofReal hI_nn, hAk_pow] at hsh
    exact hsh.trans_eq (by ring)
  have hI_le : I ≤ B₁ * A ^ (2 / p) * (W_fw ^ (1 - 2 / p) + fwS ^ (2 / p)) *
      Jh ^ (2 / p) * I ^ (1 - 2 / p) := by
    calc I = ∑ k ∈ Finset.range (Kmax + 1), ∑ s ∈ Sk k, T s := hI_eq_sumT.trans hSk_sum
      _ ≤ (B₀ * A ^ (2 / p) * (W_fw ^ (1 - 2 / p) + fwS ^ (2 / p)) *
            Jh ^ (2 / p) * I ^ (1 - 2 / p)) *
            ∑ k ∈ Finset.range (Kmax + 1), ((2 : ℝ) ^ (-(2 / p))) ^ k :=
          (Finset.sum_le_sum hSk_bound).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ (B₀ * A ^ (2 / p) * (W_fw ^ (1 - 2 / p) + fwS ^ (2 / p)) *
            Jh ^ (2 / p) * I ^ (1 - 2 / p)) * (1 - (2 : ℝ) ^ (-(2 / p)))⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_geom_le_inv_one_sub_tw (by positivity) hq2_lt1 _)
            (by positivity)
      _ = B₁ * A ^ (2 / p) * (W_fw ^ (1 - 2 / p) + fwS ^ (2 / p)) *
            Jh ^ (2 / p) * I ^ (1 - 2 / p) := by dsimp [B₁]; ring
  have hI_2p_le : I ^ (2 / p) ≤
      B₁ * A ^ (2 / p) * (W_fw ^ (1 - 2 / p) + fwS ^ (2 / p)) * Jh ^ (2 / p) := by
    have hI_split : I = (I ^ (2 / p)) * (I ^ (1 - 2 / p)) := by
      rw [← Real.rpow_add hI_pos, add_sub_cancel, Real.rpow_one]
    conv_lhs at hI_le => rw [hI_split]
    exact le_of_mul_le_mul_right hI_le (Real.rpow_pos_of_pos hI_pos _)
  have hI_1p_le : I ^ (1 / p) ≤
      C_real * A ^ (1 / p) * (W_fw ^ (1 / 2 - 1 / p) + fwS ^ (1 / p)) * Jh ^ (1 / p) := by
    have hsqrt := Real.rpow_le_rpow (Real.rpow_nonneg hI_pos.le _) hI_2p_le
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul hI_pos.le, show (2 / p) * (1 / 2 : ℝ) = 1 / p by ring,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hJh_nn _),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hB₁_pos.le (Real.rpow_nonneg hA_pos.le _),
      ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hJh_nn,
      show (2 / p) * (1 / 2 : ℝ) = 1 / p by ring] at hsqrt
    have hsub_add := Real.rpow_add_le_add_rpow
      (Real.rpow_nonneg hW_nn (1 - 2 / p)) (Real.rpow_nonneg hfwS_nn (2 / p))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [← Real.rpow_mul hW_nn, ← Real.rpow_mul hfwS_nn,
      show (1 - 2 / p) * (1 / 2 : ℝ) = 1 / 2 - 1 / p by ring,
      show (2 / p) * (1 / 2 : ℝ) = 1 / p by ring] at hsub_add
    exact hsqrt.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub_add (by positivity))
      (Real.rpow_nonneg hJh_nn _))
  rw [hlhs_int_eq, ENNReal.ofReal_rpow_of_pos hI_pos]
  refine (ENNReal.ofReal_le_ofReal hI_1p_le).trans_eq ?_
  have hJh_1p : ENNReal.ofReal (Jh ^ (1 / p)) = eWeightedLpNorm volume Qtop σ p f := by
    change ENNReal.ofReal ((eWeightedLpNorm volume Qtop σ p f ^ p).toReal ^ (1 / p)) = _
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h1p_pos.le,
      ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg hp0.le hf.2.ne).ne,
      ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hA_1p : ENNReal.ofReal (A ^ (1 / p)) =
      (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) := by
    change ENNReal.ofReal ((eRealJointApChar volume (dyadicSubcubes Q₀) w σ p).toReal ^ (1 / p)) = _
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h1p_pos.le,
      ENNReal.ofReal_toReal hap_ne]
  have hW_pow : ENNReal.ofReal (W_fw ^ (1 / 2 - 1 / p)) =
      (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) := by
    change ENNReal.ofReal
      ((eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w).toReal ^ (1 / 2 - 1 / p)) = _
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hexp_w_pos.le,
      ENNReal.ofReal_toReal hfww_ne]
  have hfwS_pow : ENNReal.ofReal (fwS ^ (1 / p)) =
      (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p) := by
    change ENNReal.ofReal
      ((eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ).toReal ^ (1 / p)) = _
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h1p_pos.le,
      ENNReal.ofReal_toReal hfwσ_ne]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hC_real_pos.le,
    ENNReal.ofReal_add (Real.rpow_nonneg hW_nn _) (Real.rpow_nonneg hfwS_nn _),
    hA_1p, hW_pow, hfwS_pow, hJh_1p]

/-- **Unified Quantitative Two-Weight Bound for Finite Dyadic Sparse Square Functions**
($1 < p < \infty$): for every positive dimension $d \ne 0$ and exponent $1 < p < \infty$, there
exists a finite strictly positive constant $C = C_p \in (0, \infty)$ such that on every top dyadic
cube $Q_{\mathrm{top}} = Q(K, M) \subseteq Q_0$ and every finite $\frac{1}{2}$-Lebesgue-sparse
family $\mathcal{S}$ of dyadic subcubes of $Q_{\mathrm{top}}$,
$$\|\mathcal{A}_{\mathcal{S}}^{(2)}(|f \sigma|)\|_{L^p(Q_{\mathrm{top}}, w)}
  \le C \, [w, \sigma]_{A_p, \mathcal{D}(Q_0)}^{1 / p}
    \Phi_p\bigl([w]_{A_\infty, \mathcal{D}(Q_0)}, [\sigma]_{A_\infty, \mathcal{D}(Q_0)}\bigr)
    \|f\|_{L^p(Q_{\mathrm{top}}, \sigma)}^{\mathrm{e}}.$$ -/
theorem sparseSquareFunction_twoWeight_bound {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ (Q₀ : Set (Fin d → ℝ)) (K : ℤ) (M : Fin d → ℤ),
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
              C * (eRealJointApChar volume (dyadicSubcubes Q₀) w σ p) ^ (1 / p) *
                (if p ≤ 2 then
                  (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)
                else
                  (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 / 2 - 1 / p) +
                    (eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (1 / p)) *
                eWeightedLpNorm volume (TauCeti.dyadicCube K M) σ p f := by
  by_cases hp2 : p ≤ 2
  · have hp0 : 0 < p := zero_lt_one.trans hp
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    refine ⟨ENNReal.ofReal ((2 * p * 2 ^ p / (p - 1)) ^ (1 / p)),
      ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_ne_top,
      fun Q₀ K M hKM 𝒮 E h𝒮 hE_meas hE_sub hE_disj hE_sparse w σ f hw hσ hf ↦ ?_⟩
    simp only [hp2, ↓reduceIte]
    exact sparseSquareFunction_twoWeight_bound_le_two hp hp2 hKM h𝒮 hE_meas hE_sub hE_disj
      hE_sparse hw hσ hf
  · obtain ⟨C, hC0, hCtop, hbound⟩ :=
      sparseSquareFunction_twoWeight_bound_gt_two (d := d) (lt_of_not_ge hp2)
    refine ⟨C, hC0, hCtop,
      fun Q₀ K M hKM 𝒮 E h𝒮 hE_meas hE_sub hE_disj hE_sparse w σ f hw hσ hf ↦ ?_⟩
    simp only [hp2, ↓reduceIte]
    exact hbound Q₀ K M hKM 𝒮 E h𝒮 hE_meas hE_sub hE_disj hE_sparse w σ f hw hσ hf

end GtTwo

end MeasureTheory
