module

public import PaperLib.Analysis.DyadicSquareFunction.SparseOperator

/-!
# Single-Shell Bilinear Two-Weight Estimate for Dyadic Sparse Forms ($2 < p < \infty$)

This module proves the quantitative bilinear estimate (`MeasureTheory.sum_bilinearSparseShell_le`)
on a single dyadic joint-$A_p$ shell $U \subseteq \mathcal{S}$ inside a finite
$\frac{1}{2}$-Lebesgue-sparse family $\mathcal{S}$ of dyadic subcubes of $Q_{\mathrm{top}} =
Q(K, M) \subseteq Q_0$ (`Fin d → ℝ`, $d \ne 0$, $2 < p < \infty$) under standard Lean axioms.

Inside a shell where $A_k / 2 < \langle w \rangle_s \langle \sigma \rangle_s^{p - 1} \le A_k$,
parallel $\sigma$- and $w$-principal stopping trees (`exists_dyadicPrincipalStopping_finset`) split
$U$ into four regimes according to the nesting of minimal stopping ancestors $Q(\pi_{\mathcal{G}}
(s))$ and $Q(\pi_{\mathcal{F}}(s))$ and the relative size of $\langle \sigma \rangle_s$, yielding
decay $A_k^{2 / p}$ with exact Fujii–Wilson exponents $[w]_{A_\infty}^{1 - 2 / p} +
[\sigma]_{A_\infty}^{2 / p}$.

## Main declarations

* `MeasureTheory.sum_bilinearSparseShell_le`: four-regime bilinear estimate on a single joint-$A_p$
  shell of a $\frac{1}{2}$-Lebesgue-sparse dyadic family for $2 < p < \infty$.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace MeasureTheory

section BilinearShell

variable {d : ℕ}
private lemma sum_fibers_eq_bs {α β : Type*} [DecidableEq β]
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

private lemma holder_sum_le_bs {α : Type*} (S : Finset α) {r r' : ℝ}
    (hconj : r.HolderConjugate r') {a b : α → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) :
    ∑ i ∈ S, a i ^ (1 / r) * b i ^ (1 / r') ≤
      (∑ i ∈ S, a i) ^ (1 / r) * (∑ i ∈ S, b i) ^ (1 / r') := by
  have hr0 : 0 < r := hconj.pos; have hr'0 : 0 < r' := hconj.symm.pos
  refine (Real.inner_le_Lp_mul_Lq_of_nonneg (s := S) hconj
    (fun i hi ↦ Real.rpow_nonneg (ha i hi) _)
    (fun i hi ↦ Real.rpow_nonneg (hb i hi) _)).trans_eq ?_
  congr 2
  · exact Finset.sum_congr rfl fun i hi ↦ by
      rw [← Real.rpow_mul (ha i hi), one_div_mul_cancel hr0.ne', Real.rpow_one]
  · exact Finset.sum_congr rfl fun i hi ↦ by
      rw [← Real.rpow_mul (hb i hi), one_div_mul_cancel hr'0.ne', Real.rpow_one]

private lemma vol_real_pos_bs (s : ℤ × (Fin d → ℤ)) :
    0 < volume.real (TauCeti.dyadicCube s.1 s.2) := by
  rw [measureReal_def, TauCeti.volume_dyadicCube, Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity)]
  positivity

private noncomputable def wt_bs (ν : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) : ℝ :=
  weightMeasure volume ν (TauCeti.dyadicCube s.1 s.2)

private noncomputable def cAvg_bs (ν : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) : ℝ :=
  wt_bs ν s / volume.real (TauCeti.dyadicCube s.1 s.2)

private noncomputable def mAvg_bs (ν g : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) : ℝ :=
  (wt_bs ν s)⁻¹ * ∫ x in TauCeti.dyadicCube s.1 s.2, g x ∂volume

private noncomputable def aF_bs (σ h : (Fin d → ℝ) → ℝ) (p : ℝ) (s : ℤ × (Fin d → ℤ)) : ℝ :=
  wt_bs σ s * (mAvg_bs σ (fun y ↦ h y * σ y) s) ^ p

private noncomputable def bG_bs (w φ : (Fin d → ℝ) → ℝ) (r' : ℝ) (s : ℤ × (Fin d → ℤ)) : ℝ :=
  wt_bs w s * (mAvg_bs w (fun y ↦ φ y * w y) s) ^ r'

private noncomputable def term_bs (w σ h φ : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) : ℝ :=
  volume.real (TauCeti.dyadicCube s.1 s.2) * (cAvg_bs σ s) ^ 2 * cAvg_bs w s *
    (mAvg_bs σ (fun y ↦ h y * σ y) s) ^ 2 * mAvg_bs w (fun y ↦ φ y * w y) s

private lemma eWeightMeasure_pos_ne_top_bs {Q₀ : Set (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν) {s : ℤ × (Fin d → ℤ)}
    (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) :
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
  rw [eWeightMeasure_apply] at h0
  have : NeZero (volume.restrict S) :=
    ⟨by simpa [Measure.restrict_eq_zero] using (TauCeti.volume_dyadicCube_pos s.1 s.2).ne'⟩
  obtain ⟨_, hx0, hxpos⟩ :=
    (((lintegral_eq_zero_iff' hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mp h0).and
      hpos_ae).exists
  exact (ENNReal.ofReal_pos.mpr hxpos).ne' hx0

private lemma ofReal_wt_eq_bs {Q₀ : Set (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν) {s : ℤ × (Fin d → ℤ)}
    (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) :
    ENNReal.ofReal (wt_bs ν s) = eWeightMeasure volume ν (TauCeti.dyadicCube s.1 s.2) :=
  (eWeightMeasure_eq_ofReal_weightMeasure (hν.integrableOn ⟨⟨s.1, s.2, rfl⟩, hs⟩ hs)
    ((ae_restrict_of_ae_restrict_of_subset hs hν.ae_pos).mono fun _ hx ↦ hx.le)).symm

private lemma wt_pos_bs {Q₀ : Set (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν) {s : ℤ × (Fin d → ℤ)}
    (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) : 0 < wt_bs ν s := by
  obtain ⟨h0, -⟩ := eWeightMeasure_pos_ne_top_bs hν hs
  rwa [← ofReal_wt_eq_bs hν hs, ENNReal.ofReal_pos] at h0

private lemma cAvg_pos_bs {Q₀ : Set (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν) {s : ℤ × (Fin d → ℤ)}
    (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀) : 0 < cAvg_bs ν s :=
  div_pos (wt_pos_bs hν hs) (vol_real_pos_bs s)

private lemma cAvg_mul_vol_bs (ν : (Fin d → ℝ) → ℝ) (s : ℤ × (Fin d → ℤ)) :
    cAvg_bs ν s * volume.real (TauCeti.dyadicCube s.1 s.2) = wt_bs ν s :=
  div_mul_cancel₀ _ (vol_real_pos_bs s).ne'

private lemma mAvg_nonneg_bs {Q₀ : Set (Fin d → ℝ)} {ν : (Fin d → ℝ) → ℝ}
    (hν : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ ν) {g : (Fin d → ℝ) → ℝ}
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀)
    (hg : ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube s.1 s.2), 0 ≤ g x) : 0 ≤ mAvg_bs ν g s :=
  mul_nonneg (inv_nonneg.mpr (wt_pos_bs hν hs).le) (integral_nonneg_of_ae hg)

private abbrev sum_wt_le_mul_fw_bs := @sum_weightMeasure_le_mul_fujiiWilsonChar

private abbrev sum_vol_le_two_mul_bs := @sum_measureReal_dyadicSparse_le

private lemma exists_nat_two_pow_le_lt_bs {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ x ∧ x < (2 : ℝ) ^ (k + 1) := by
  classical
  have hnat_lt : ∀ n : ℕ, (n : ℝ) < (2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ k ih =>
      push_cast; rw [pow_succ]; linarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := k)]
  have hex : ∃ n : ℕ, x < (2 : ℝ) ^ n :=
    let ⟨n, hn⟩ := exists_nat_gt x; ⟨n, hn.trans (hnat_lt n)⟩
  let n₀ := Nat.find hex; have hn₀_spec : x < (2 : ℝ) ^ n₀ := Nat.find_spec hex
  have hn₀_ne : n₀ ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hn₀_spec; linarith
  refine ⟨n₀ - 1, ?_, by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn₀_ne)]⟩
  exact not_lt.mp (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn₀_ne) zero_lt_one))

private lemma sum_geom_le_inv_one_sub_bs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, r ^ i) ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hid : (1 - r) * ∑ i ∈ Finset.range n, r ^ i = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [← one_div, le_div_iff₀' h1r, hid]; linarith [pow_nonneg hr0 n]

private abbrev sum_vol_le_of_cAvg_ge_bs := @sum_measureReal_dyadicSparse_of_average_ge_le

private lemma cube_ap_rpow_le_bs {Q₀ : Set (Fin d → ℝ)} {w σ : (Fin d → ℝ) → ℝ}
    (hw : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ w)
    (hσ : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ) {p : ℝ} (hp2 : 2 < p) {Ak : ℝ} (hAk : 0 < Ak)
    {s : ℤ × (Fin d → ℤ)} (hs : TauCeti.dyadicCube s.1 s.2 ⊆ Q₀)
    (hlo : Ak / 2 < cAvg_bs w s * (cAvg_bs σ s) ^ (p - 1)) :
    volume.real (TauCeti.dyadicCube s.1 s.2) * Ak * (cAvg_bs σ s) ^ (3 - p) ≤
      2 * Ak ^ (2 / p) * (wt_bs σ s) ^ (2 / p) * (wt_bs w s) ^ (1 - 2 / p) := by
  have hp0 : 0 < p := by linarith
  have h1r' : 0 < 1 - 2 / p := by rw [sub_pos, div_lt_one hp0]; exact hp2
  have hw_pos := cAvg_pos_bs hw hs; have hσ_pos := cAvg_pos_bs hσ hs
  have hvol_pos := vol_real_pos_bs s
  have hAk_rpow : Ak ^ (1 - 2 / p) ≤
      2 * (cAvg_bs w s) ^ (1 - 2 / p) * (cAvg_bs σ s) ^ ((p - 1) * (1 - 2 / p)) := by
    have h1 := Real.rpow_le_rpow hAk.le (show Ak ≤ 2 * (cAvg_bs w s * (cAvg_bs σ s) ^ (p - 1))
      by linarith) h1r'.le
    have h2_le : (2 : ℝ) ^ (1 - 2 / p) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by linarith [div_pos two_pos hp0])).trans_eq (Real.rpow_one 2)
    rw [Real.mul_rpow zero_le_two (by positivity),
      Real.mul_rpow hw_pos.le (Real.rpow_nonneg hσ_pos.le _),
      ← Real.rpow_mul hσ_pos.le, ← mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hw_pos.le _))
      (Real.rpow_nonneg hσ_pos.le _))
  have hAk_split : Ak = Ak ^ (2 / p) * Ak ^ (1 - 2 / p) := by
    rw [← Real.rpow_add hAk, add_sub_cancel, Real.rpow_one]
  have hvol_split : volume.real (TauCeti.dyadicCube s.1 s.2) =
      volume.real (TauCeti.dyadicCube s.1 s.2) ^ (2 / p) *
        volume.real (TauCeti.dyadicCube s.1 s.2) ^ (1 - 2 / p) := by
    rw [← Real.rpow_add hvol_pos, add_sub_cancel, Real.rpow_one]
  have hσ_exp : (cAvg_bs σ s) ^ ((p - 1) * (1 - 2 / p)) * (cAvg_bs σ s) ^ (3 - p) =
      (cAvg_bs σ s) ^ (2 / p) := by
    rw [← Real.rpow_add hσ_pos]; congr 1; field_simp [hp0.ne']; ring
  calc volume.real (TauCeti.dyadicCube s.1 s.2) * Ak * (cAvg_bs σ s) ^ (3 - p)
      = volume.real (TauCeti.dyadicCube s.1 s.2) * Ak ^ (2 / p) *
          Ak ^ (1 - 2 / p) * (cAvg_bs σ s) ^ (3 - p) := by
        conv_lhs => rw [hAk_split]
        ring
    _ ≤ volume.real (TauCeti.dyadicCube s.1 s.2) * Ak ^ (2 / p) *
          (2 * (cAvg_bs w s) ^ (1 - 2 / p) * (cAvg_bs σ s) ^ ((p - 1) * (1 - 2 / p))) *
          (cAvg_bs σ s) ^ (3 - p) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAk_rpow (by positivity))
          (Real.rpow_pos_of_pos hσ_pos _).le
    _ = 2 * Ak ^ (2 / p) * (volume.real (TauCeti.dyadicCube s.1 s.2) *
            ((cAvg_bs σ s) ^ ((p - 1) * (1 - 2 / p)) * (cAvg_bs σ s) ^ (3 - p)) *
            (cAvg_bs w s) ^ (1 - 2 / p)) := by ring
    _ = 2 * Ak ^ (2 / p) * ((cAvg_bs σ s * volume.real (TauCeti.dyadicCube s.1 s.2)) ^ (2 / p) *
            (cAvg_bs w s * volume.real (TauCeti.dyadicCube s.1 s.2)) ^ (1 - 2 / p)) := by
        rw [hσ_exp, Real.mul_rpow hσ_pos.le hvol_pos.le, Real.mul_rpow hw_pos.le hvol_pos.le]
        conv_lhs => rw [hvol_split]
        ring
    _ = 2 * Ak ^ (2 / p) * (wt_bs σ s) ^ (2 / p) * (wt_bs w s) ^ (1 - 2 / p) := by
        rw [cAvg_mul_vol_bs, cAvg_mul_vol_bs]; ring

section ShellPieces

variable [NeZero d] {p : ℝ} {Q₀ : Set (Fin d → ℝ)} {K : ℤ} {M : Fin d → ℤ}
  {𝒮 U ℱ 𝒢 : Finset (ℤ × (Fin d → ℤ))} {E : (ℤ × (Fin d → ℤ)) → Set (Fin d → ℝ)}
  {w σ h φ : (Fin d → ℝ) → ℝ} {Ak Dp Dr' Jh Jφ : ℝ}
  {πℱ π𝒢 : (ℤ × (Fin d → ℤ)) → (ℤ × (Fin d → ℤ))}

private lemma sum_u1_lo_bs (hp2 : 2 < p) (hKM : TauCeti.dyadicCube K M ⊆ Q₀)
    (h𝒮 : ∀ s ∈ 𝒮, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube K M)
    (hE_meas : ∀ s ∈ 𝒮, MeasurableSet (E s)) (hE_sub : ∀ s ∈ 𝒮, E s ⊆ TauCeti.dyadicCube s.1 s.2)
    (hE_disj : (𝒮 : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint E)
    (hE_sparse : ∀ s ∈ 𝒮, volume (TauCeti.dyadicCube s.1 s.2) ≤ 2 * volume (E s))
    (hw : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ w)
    (hσ : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ)
    (hfwσ : eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ < ⊤)
    (hhσ_nn : ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube K M), 0 ≤ h x * σ x)
    (hφw_nn : ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube K M), 0 ≤ φ x * w x)
    (hU_𝒮 : U ⊆ 𝒮) (hAk : 0 < Ak) (hDp_pos : 0 < Dp) (hDr'_pos : 0 < Dr')
    (hJh_nn : 0 ≤ Jh) (hJφ_nn : 0 ≤ Jφ)
    (hU_ap' : ∀ s ∈ U, Ak / 2 < cAvg_bs w s * (cAvg_bs σ s) ^ (p - 1) ∧
      cAvg_bs w s * (cAvg_bs σ s) ^ (p - 1) ≤ Ak)
    (hws_le_Ak : ∀ s ∈ U, cAvg_bs w s ≤ Ak * (cAvg_bs σ s) ^ (1 - p))
    (hℱ_U : ℱ ⊆ U) (h𝒢_U : 𝒢 ⊆ U)
    (hπℱ : ∀ s ∈ U, πℱ s ∈ ℱ ∧ TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2 ∧
      mAvg_bs σ (fun y ↦ h y * σ y) s ≤ 2 * mAvg_bs σ (fun y ↦ h y * σ y) (πℱ s) ∧
      ∀ F ∈ ℱ, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube F.1 F.2 →
        TauCeti.dyadicCube F.1 F.2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2 → F = πℱ s)
    (hπ𝒢 : ∀ s ∈ U, π𝒢 s ∈ 𝒢 ∧ TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ∧
      mAvg_bs w (fun y ↦ φ y * w y) s ≤ 2 * mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 s) ∧
      ∀ G ∈ 𝒢, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube G.1 G.2 →
        TauCeti.dyadicCube G.1 G.2 ⊆ TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 → G = π𝒢 s)
    (hπℱ_of_sub : ∀ s ∈ U,
      TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2 →
      πℱ (π𝒢 s) = πℱ s)
    (hMh : (∑ F ∈ ℱ, aF_bs σ h p F) ≤ Dp * Jh)
    (hMφ : (∑ G ∈ 𝒢, bG_bs w φ (p / (p - 2)) G) ≤ Dr' * Jφ)
    {U1_in : Finset (ℤ × (Fin d → ℤ))}
    (hU1_in : ∀ s, s ∈ U1_in ↔ s ∈ U ∧
      TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2 ∧
        cAvg_bs σ s < cAvg_bs σ (π𝒢 s)) :
    (∑ s ∈ U1_in, term_bs w σ h φ s) ≤
      192 * max 1 ((2 : ℝ) ^ (p - 3)) * Dp ^ (2 / p) * Dr' ^ (1 - 2 / p) * Ak ^ (2 / p) *
        (fujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (2 / p) *
        Jh ^ (2 / p) * Jφ ^ (1 - 2 / p) := by
  classical
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2_sub : 0 < p - 2 := sub_pos.mpr hp2
  set r : ℝ := p / 2
  set r' : ℝ := p / (p - 2)
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr'1 : 1 < r' := by dsimp [r']; rw [one_lt_div hp2_sub]; linarith
  have hr'0 : 0 < r' := zero_lt_one.trans hr'1
  have hconj : r.HolderConjugate r' := Real.holderConjugate_iff.mpr
    ⟨hr1, by dsimp [r, r']; field_simp [hp0.ne', hp2_sub.ne']; ring⟩
  have h1r : 1 / r = 2 / p := by dsimp [r]; ring
  have h1r' : 1 / r' = 1 - 2 / p := by dsimp [r']; field_simp [hp0.ne']
  have hU_top : ∀ s ∈ U, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube K M :=
    fun s hs ↦ h𝒮 s (hU_𝒮 hs)
  set fwS := fujiiWilsonChar volume (dyadicSubcubes Q₀) σ
  have hfwS_nn : 0 ≤ fwS := ENNReal.toReal_nonneg
  let aF := aF_bs σ h p; let bG := bG_bs w φ r'; let T := term_bs w σ h φ
  have hbG_nn : ∀ s ∈ 𝒮, 0 ≤ bG s := fun s hs ↦
    mul_nonneg (wt_pos_bs hw ((h𝒮 s hs).trans hKM)).le (Real.rpow_nonneg
      (mAvg_nonneg_bs hw ((h𝒮 s hs).trans hKM)
        (ae_restrict_of_ae_restrict_of_subset (h𝒮 s hs) hφw_nn)) _)
  let U1_lo := U.filter fun s ↦
    TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2 ∧
      cAvg_bs σ s < cAvg_bs σ (π𝒢 s)
  have hU1_eq : U1_in = U1_lo := by
    ext s; dsimp only [U1_lo]; rw [Finset.mem_filter]; exact hU1_in s
  rw [hU1_eq]
  change (∑ s ∈ U1_lo, T s) ≤ _
  let fibG := fun G ↦ U1_lo.filter fun s ↦ π𝒢 s = G
  rw [sum_fibers_eq_bs U1_lo 𝒢 π𝒢 (fun s hs ↦ (hπ𝒢 s (Finset.mem_filter.mp hs).1).1)]
  have hfib : ∀ G ∈ 𝒢, (∑ s ∈ fibG G, T s) ≤
      96 * max 1 ((2 : ℝ) ^ (p - 3)) * Ak ^ (2 / p) *
        (wt_bs σ G * (mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ p) ^ (1 / r) *
          (bG G) ^ (1 / r') := by
    intro G hG; have hGU := h𝒢_U hG; have hG_Q₀ := (hU_top G hGU).trans hKM
    have hσG_pos := cAvg_pos_bs hσ hG_Q₀
    have hFG_U := hℱ_U (hπℱ G hGU).1; have hFG_Q₀ := (hU_top (πℱ G) hFG_U).trans hKM
    have hhFG_nn := mAvg_nonneg_bs hσ hFG_Q₀
      (ae_restrict_of_ae_restrict_of_subset (hU_top (πℱ G) hFG_U) hhσ_nn)
    have hφG_nn := mAvg_nonneg_bs hw hG_Q₀
      (ae_restrict_of_ae_restrict_of_subset (hU_top G hGU) hφw_nn)
    have hterm_w : ∀ s ∈ fibG G, T s ≤
        8 * (mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ 2 * mAvg_bs w (fun y ↦ φ y * w y) G *
          (volume.real (TauCeti.dyadicCube s.1 s.2) * Ak * (cAvg_bs σ s) ^ (3 - p)) := by
      intro s hs; obtain ⟨hs1, hπGs⟩ := Finset.mem_filter.mp hs
      obtain ⟨hsU, hGF, -⟩ := Finset.mem_filter.mp hs1; have hs_Q₀ := (hU_top s hsU).trans hKM
      have hσs_pos := cAvg_pos_bs hσ hs_Q₀
      have hπFs_eq : πℱ s = πℱ G := by rw [← hπGs, hπℱ_of_sub s hsU hGF]
      have hh_s_nn := mAvg_nonneg_bs hσ hs_Q₀
        (ae_restrict_of_ae_restrict_of_subset (hU_top s hsU) hhσ_nn)
      have hφ_s_nn := mAvg_nonneg_bs hw hs_Q₀
        (ae_restrict_of_ae_restrict_of_subset (hU_top s hsU) hφw_nn)
      have hh_sq : (mAvg_bs σ (fun y ↦ h y * σ y) s) ^ 2 ≤
          4 * (mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ 2 := by
        have := hπFs_eq ▸ (hπℱ s hsU).2.2.1
        calc (mAvg_bs σ (fun y ↦ h y * σ y) s) ^ 2
            ≤ (2 * mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ 2 := pow_le_pow_left₀ hh_s_nn this 2
          _ = 4 * (mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ 2 := by ring
      have hφ_stop : mAvg_bs w (fun y ↦ φ y * w y) s ≤ 2 * mAvg_bs w (fun y ↦ φ y * w y) G :=
        hπGs ▸ (hπ𝒢 s hsU).2.2.1
      have h2_1p : (cAvg_bs σ s) ^ 2 * (cAvg_bs σ s) ^ (1 - p) = (cAvg_bs σ s) ^ (3 - p) := by
        rw [← Real.rpow_two, ← Real.rpow_add (cAvg_pos_bs hσ hs_Q₀)]; congr 1; ring
      calc T s
          ≤ volume.real (TauCeti.dyadicCube s.1 s.2) * (cAvg_bs σ s) ^ 2 *
              (Ak * (cAvg_bs σ s) ^ (1 - p)) * (4 * (mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ 2) *
              (2 * mAvg_bs w (fun y ↦ φ y * w y) G) := by
            dsimp only [T, term_bs]; exact mul_le_mul (mul_le_mul
              (mul_le_mul_of_nonneg_left (hws_le_Ak s hsU) (by positivity))
              hh_sq (sq_nonneg _) (by positivity)) hφ_stop hφ_s_nn (by positivity)
        _ = 8 * (mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ 2 * mAvg_bs w (fun y ↦ φ y * w y) G *
              (volume.real (TauCeti.dyadicCube s.1 s.2) * Ak *
                ((cAvg_bs σ s) ^ 2 * (cAvg_bs σ s) ^ (1 - p))) := by ring
        _ = 8 * (mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ 2 * mAvg_bs w (fun y ↦ φ y * w y) G *
              (volume.real (TauCeti.dyadicCube s.1 s.2) * Ak * (cAvg_bs σ s) ^ (3 - p)) := by
            rw [h2_1p]
    have hratio_ge : ∀ s ∈ fibG G, 1 ≤ cAvg_bs σ G / cAvg_bs σ s := fun s hs ↦ by
      obtain ⟨hs1, hπGs⟩ := Finset.mem_filter.mp hs
      have hlt := (Finset.mem_filter.mp hs1).2.2; rw [hπGs] at hlt
      exact (one_le_div (cAvg_pos_bs hσ ((hU_top s (Finset.mem_filter.mp hs1).1).trans hKM))).mpr
        hlt.le
    let jIdx : (ℤ × (Fin d → ℤ)) → ℕ := fun s ↦
      if hs : s ∈ fibG G then Classical.choose (exists_nat_two_pow_le_lt_bs (hratio_ge s hs))
      else 0
    let Jmax := (fibG G).sup jIdx; let shG := fun j ↦ (fibG G).filter fun s ↦ jIdx s = j
    have hsh_sum := sum_fibers_eq_bs (fibG G) (Finset.range (Jmax + 1)) jIdx
      (fun s hs ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hs)))
      (fun s ↦ volume.real (TauCeti.dyadicCube s.1 s.2) * Ak * (cAvg_bs σ s) ^ (3 - p))
    have hsh_le : ∀ j ∈ Finset.range (Jmax + 1),
        (∑ s ∈ shG j, volume.real (TauCeti.dyadicCube s.1 s.2) * Ak * (cAvg_bs σ s) ^ (3 - p)) ≤
          4 * max 1 ((2 : ℝ) ^ (p - 3)) * (volume.real (TauCeti.dyadicCube G.1 G.2) * Ak *
            (cAvg_bs σ G) ^ (3 - p)) * ((4⁻¹ : ℝ) ^ j) := by
      intro j _; have hs_sh_props : ∀ s ∈ shG j, cAvg_bs σ G / (2 : ℝ) ^ (j + 1) < cAvg_bs σ s ∧
            cAvg_bs σ s ≤ cAvg_bs σ G / (2 : ℝ) ^ j := by
        intro s hs; obtain ⟨hs_fib, hj_eq⟩ := Finset.mem_filter.mp hs
        have hspec : (2 : ℝ) ^ (jIdx s) ≤ cAvg_bs σ G / cAvg_bs σ s ∧
            cAvg_bs σ G / cAvg_bs σ s < (2 : ℝ) ^ (jIdx s + 1) := by
          simp only [jIdx, hs_fib, ↓reduceDIte]
          exact Classical.choose_spec (exists_nat_two_pow_le_lt_bs (hratio_ge s hs_fib))
        rw [hj_eq] at hspec
        have hs_pos := cAvg_pos_bs hσ
          ((hU_top s (Finset.mem_filter.mp (Finset.mem_filter.mp hs_fib).1).1).trans hKM)
        have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        have h2j1 : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
        exact ⟨(div_lt_iff₀ h2j1).mpr
            (((div_lt_iff₀ hs_pos).mp hspec.2).trans_eq (mul_comm _ _)),
          (le_div_iff₀ h2j).mpr (((le_div_iff₀ hs_pos).mp hspec.1).trans_eq' (mul_comm _ _))⟩
      have hc_pos : 0 < (2⁻¹ : ℝ) * ((2 : ℝ) ^ (p - 1)) ^ j := by positivity
      have hvol_sh := sum_vol_le_of_cAvg_ge_bs hE_meas hE_sub hE_disj hE_sparse hw hG_Q₀
        (V := shG j)
        (fun s hs ↦ hU_𝒮
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1)
        (fun s hs ↦ by
          obtain ⟨hs1, hπGs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
          exact hπGs ▸ (hπ𝒢 s (Finset.mem_filter.mp hs1).1).2.1)
        hc_pos
        (fun s hs ↦ by
          have hs_fib := (Finset.mem_filter.mp hs).1
          have hsU := (Finset.mem_filter.mp (Finset.mem_filter.mp hs_fib).1).1
          have hs_Q₀ := (hU_top s hsU).trans hKM; have hap_s := (hU_ap' s hsU).1
          have hap_G := (hU_ap' G hGU).2
          have hσs_pow : (cAvg_bs σ s) ^ (p - 1) ≤
              (cAvg_bs σ G) ^ (p - 1) / ((2 : ℝ) ^ (p - 1)) ^ j := by
            calc (cAvg_bs σ s) ^ (p - 1)
                ≤ (cAvg_bs σ G / (2 : ℝ) ^ j) ^ (p - 1) :=
                  Real.rpow_le_rpow (cAvg_pos_bs hσ hs_Q₀).le (hs_sh_props s hs).2 hp1.le
              _ = (cAvg_bs σ G) ^ (p - 1) / ((2 : ℝ) ^ j) ^ (p - 1) :=
                  Real.div_rpow hσG_pos.le (by positivity) _
              _ = (cAvg_bs σ G) ^ (p - 1) / ((2 : ℝ) ^ (p - 1)) ^ j := by
                  rw [← Real.rpow_natCast 2 j, ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ),
                    Real.rpow_mul zero_le_two, Real.rpow_natCast]
          have hlt1 : cAvg_bs w G * (cAvg_bs σ G) ^ (p - 1) / 2 <
              cAvg_bs w s * ((cAvg_bs σ G) ^ (p - 1) / ((2 : ℝ) ^ (p - 1)) ^ j) := by
            have hle_rhs := mul_le_mul_of_nonneg_left hσs_pow (cAvg_pos_bs hw hs_Q₀).le
            linarith
          have hpos_pow : 0 < (cAvg_bs σ G) ^ (p - 1) := Real.rpow_pos_of_pos hσG_pos _
          rw [mul_div_assoc', lt_div_iff₀ (by positivity)] at hlt1
          have hmul_c : (2⁻¹ * ((2 : ℝ) ^ (p - 1)) ^ j * cAvg_bs w G) *
              (cAvg_bs σ G) ^ (p - 1) < cAvg_bs w s * (cAvg_bs σ G) ^ (p - 1) := by linarith
          exact (lt_of_mul_lt_mul_right hmul_c hpos_pow.le).le)
      have h3p_bound : ∀ s ∈ shG j, (cAvg_bs σ s) ^ (3 - p) ≤
          max 1 ((2 : ℝ) ^ (p - 3)) * ((2 : ℝ) ^ (p - 3)) ^ j * (cAvg_bs σ G) ^ (3 - p) := by
        intro s hs; obtain ⟨hlo_s, hhi_s⟩ := hs_sh_props s hs
        have hsU := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1
        have hσs_pos := cAvg_pos_bs hσ ((hU_top s hsU).trans hKM)
        by_cases h3p : 0 ≤ 3 - p
        · have h1 := Real.rpow_le_rpow hσs_pos.le hhi_s h3p
          rw [Real.div_rpow hσG_pos.le (by positivity), div_eq_inv_mul,
            ← Real.rpow_natCast 2 j, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two,
            show -((j : ℝ) * (3 - p)) = (p - 3) * (j : ℝ) by ring,
            Real.rpow_mul zero_le_two, Real.rpow_natCast,
            ← one_mul (((2 : ℝ) ^ (p - 3)) ^ j)] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left 1 _) (by positivity))
            (Real.rpow_nonneg hσG_pos.le _))
        · push Not at h3p
          have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hlo_s.le h3p.le
          rw [Real.div_rpow hσG_pos.le (by positivity), div_eq_inv_mul,
            ← Real.rpow_natCast 2 (j + 1), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_neg zero_le_two] at h1
          push_cast at h1
          rw [show -(((j : ℝ) + 1) * (3 - p)) = (p - 3) + (p - 3) * (j : ℝ) by ring,
            Real.rpow_add two_pos, Real.rpow_mul zero_le_two, Real.rpow_natCast] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
            (Real.rpow_nonneg hσG_pos.le _))
      have hj_prod : ((2 : ℝ) ^ (p - 3)) ^ j * (2 / ((2⁻¹ : ℝ) * ((2 : ℝ) ^ (p - 1)) ^ j)) =
          4 * (4⁻¹ : ℝ) ^ j := by
        have hbase : (2 : ℝ) ^ (p - 3) / (2 : ℝ) ^ (p - 1) = 4⁻¹ := by
          rw [← Real.rpow_sub two_pos, show p - 3 - (p - 1) = -2 by ring]; norm_num
        calc ((2 : ℝ) ^ (p - 3)) ^ j * (2 / ((2⁻¹ : ℝ) * ((2 : ℝ) ^ (p - 1)) ^ j))
            = 4 * ((2 : ℝ) ^ (p - 3) / (2 : ℝ) ^ (p - 1)) ^ j := by rw [div_pow]; ring
          _ = 4 * (4⁻¹ : ℝ) ^ j := by rw [hbase]
      calc ∑ s ∈ shG j, volume.real (TauCeti.dyadicCube s.1 s.2) * Ak * (cAvg_bs σ s) ^ (3 - p)
          ≤ (Ak * max 1 ((2 : ℝ) ^ (p - 3)) * ((2 : ℝ) ^ (p - 3)) ^ j * (cAvg_bs σ G) ^ (3 - p)) *
              ∑ s ∈ shG j, volume.real (TauCeti.dyadicCube s.1 s.2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun s hs ↦ ?_
            have := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (h3p_bound s hs) hAk.le) (vol_real_pos_bs s).le
            linarith
        _ ≤ (Ak * max 1 ((2 : ℝ) ^ (p - 3)) * ((2 : ℝ) ^ (p - 3)) ^ j * (cAvg_bs σ G) ^ (3 - p)) *
              ((2 / ((2⁻¹ : ℝ) * ((2 : ℝ) ^ (p - 1)) ^ j)) *
                volume.real (TauCeti.dyadicCube G.1 G.2)) :=
            mul_le_mul_of_nonneg_left hvol_sh (by positivity)
        _ = max 1 ((2 : ℝ) ^ (p - 3)) *
              (volume.real (TauCeti.dyadicCube G.1 G.2) * Ak * (cAvg_bs σ G) ^ (3 - p)) *
              (((2 : ℝ) ^ (p - 3)) ^ j * (2 / ((2⁻¹ : ℝ) * ((2 : ℝ) ^ (p - 1)) ^ j))) := by
            ring
        _ = 4 * max 1 ((2 : ℝ) ^ (p - 3)) *
              (volume.real (TauCeti.dyadicCube G.1 G.2) * Ak * (cAvg_bs σ G) ^ (3 - p)) *
              ((4⁻¹ : ℝ) ^ j) := by rw [hj_prod]; ring
    have hgeom4 : (∑ j ∈ Finset.range (Jmax + 1), (4⁻¹ : ℝ) ^ j) ≤ 4 / 3 :=
      (sum_geom_le_inv_one_sub_bs (by norm_num) (by norm_num) _).trans_eq (by norm_num)
    have hw_sum_G : (∑ s ∈ fibG G,
          volume.real (TauCeti.dyadicCube s.1 s.2) * Ak * (cAvg_bs σ s) ^ (3 - p)) ≤
        12 * max 1 ((2 : ℝ) ^ (p - 3)) * Ak ^ (2 / p) *
          (wt_bs σ G) ^ (2 / p) * (wt_bs w G) ^ (1 - 2 / p) := by
      have hwtσG := wt_pos_bs hσ hG_Q₀; have hwtwG := wt_pos_bs hw hG_Q₀
      rw [hsh_sum]
      calc ∑ j ∈ Finset.range (Jmax + 1), ∑ s ∈ shG j,
              volume.real (TauCeti.dyadicCube s.1 s.2) * Ak * (cAvg_bs σ s) ^ (3 - p)
          ≤ 4 * max 1 ((2 : ℝ) ^ (p - 3)) *
              (volume.real (TauCeti.dyadicCube G.1 G.2) * Ak * (cAvg_bs σ G) ^ (3 - p)) *
              ∑ j ∈ Finset.range (Jmax + 1), (4⁻¹ : ℝ) ^ j :=
            (Finset.sum_le_sum hsh_le).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * max 1 ((2 : ℝ) ^ (p - 3)) *
              (2 * Ak ^ (2 / p) * (wt_bs σ G) ^ (2 / p) * (wt_bs w G) ^ (1 - 2 / p)) * (4 / 3) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left
                (cube_ap_rpow_le_bs hw hσ hp2 hAk hG_Q₀ (hU_ap' G hGU).1) (by positivity))
              hgeom4 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ ≤ 12 * max 1 ((2 : ℝ) ^ (p - 3)) * Ak ^ (2 / p) *
              (wt_bs σ G) ^ (2 / p) * (wt_bs w G) ^ (1 - 2 / p) := by
            have : 0 ≤ max 1 ((2 : ℝ) ^ (p - 3)) * Ak ^ (2 / p) *
              (wt_bs σ G) ^ (2 / p) * (wt_bs w G) ^ (1 - 2 / p) := by positivity
            linarith
    have hh_sq : (mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ 2 =
        ((mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ p) ^ (1 / r) := by
      rw [← Real.rpow_mul hhFG_nn, h1r, mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
    have hφ_pow : mAvg_bs w (fun y ↦ φ y * w y) G =
        ((mAvg_bs w (fun y ↦ φ y * w y) G) ^ r') ^ (1 / r') := by
      rw [← Real.rpow_mul hφG_nn, mul_one_div_cancel hr'0.ne', Real.rpow_one]
    calc ∑ s ∈ fibG G, T s
        ≤ 8 * (mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ 2 * mAvg_bs w (fun y ↦ φ y * w y) G *
            (12 * max 1 ((2 : ℝ) ^ (p - 3)) * Ak ^ (2 / p) *
              (wt_bs σ G) ^ (2 / p) * (wt_bs w G) ^ (1 - 2 / p)) :=
          ((Finset.sum_le_sum hterm_w).trans_eq (Finset.mul_sum _ _ _).symm).trans
            (mul_le_mul_of_nonneg_left hw_sum_G (by positivity))
      _ = 96 * max 1 ((2 : ℝ) ^ (p - 3)) * Ak ^ (2 / p) *
            (wt_bs σ G * (mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ p) ^ (1 / r) *
            (bG G) ^ (1 / r') := by
          dsimp only [bG, bG_bs]; rw [← h1r', ← h1r, hh_sq,
            Real.mul_rpow (wt_pos_bs hσ hG_Q₀).le (Real.rpow_nonneg hhFG_nn _),
            Real.mul_rpow (wt_pos_bs hw hG_Q₀).le (Real.rpow_nonneg hφG_nn _), ← hφ_pow]
          ring
  have hG_to_F : (∑ G ∈ 𝒢, wt_bs σ G * (mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ p) ≤
      2 * fwS * Dp * Jh := by
    rw [sum_fibers_eq_bs 𝒢 ℱ πℱ (fun G hG ↦ (hπℱ G (h𝒢_U hG)).1)]
    have hF_term : ∀ F ∈ ℱ, (∑ G ∈ 𝒢.filter (fun G ↦ πℱ G = F),
          wt_bs σ G * (mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ p) ≤ 2 * fwS * aF F := by
      intro F hF; have hFU := hℱ_U hF
      have hF_Q₀ := (hU_top F hFU).trans hKM; have hhF_nn := mAvg_nonneg_bs hσ hF_Q₀
        (ae_restrict_of_ae_restrict_of_subset (hU_top F hFU) hhσ_nn)
      have heq_sum : (∑ G ∈ 𝒢.filter (fun G ↦ πℱ G = F),
            wt_bs σ G * (mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ p) =
          (∑ G ∈ 𝒢.filter (fun G ↦ πℱ G = F), wt_bs σ G) *
            (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ p := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun G hG ↦ by rw [(Finset.mem_filter.mp hG).2]
      have hfw_G := sum_wt_le_mul_fw_bs (fun s hs ↦ (h𝒮 s hs).trans hKM) hE_meas hE_sub hE_disj
        hE_sparse hσ hfwσ hF_Q₀ (𝒢.filter fun G ↦ πℱ G = F)
        ((Finset.filter_subset _ 𝒢).trans (h𝒢_U.trans hU_𝒮)) fun G hG ↦ by
          obtain ⟨hG𝒢, hπeq⟩ := Finset.mem_filter.mp hG; exact hπeq ▸ (hπℱ G (h𝒢_U hG𝒢)).2.1
      rw [heq_sum]; dsimp only [aF, aF_bs, wt_bs, fwS]
      exact (mul_le_mul_of_nonneg_right hfw_G (Real.rpow_nonneg hhF_nn _)).trans_eq (by ring)
    exact ((Finset.sum_le_sum hF_term).trans_eq (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left hMh (by positivity)).trans_eq (by ring))
  have hhold_G := holder_sum_le_bs 𝒢 hconj
    (a := fun G ↦ wt_bs σ G * (mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ p) (b := bG)
    (fun G hG ↦ by
      have hGU := h𝒢_U hG; have hFG_U := hℱ_U (hπℱ G hGU).1
      exact mul_nonneg (wt_pos_bs hσ ((hU_top G hGU).trans hKM)).le (Real.rpow_nonneg
        (mAvg_nonneg_bs hσ ((hU_top (πℱ G) hFG_U).trans hKM)
          (ae_restrict_of_ae_restrict_of_subset (hU_top (πℱ G) hFG_U) hhσ_nn)) _))
    (fun G hG ↦ hbG_nn G (hU_𝒮 (h𝒢_U hG)))
  have h2_2p : (2 : ℝ) ^ (2 / p) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two ((div_lt_one hp0).mpr hp2).le).trans_eq
      (Real.rpow_one 2)
  calc ∑ G ∈ 𝒢, ∑ s ∈ fibG G, T s
      ≤ 96 * max 1 ((2 : ℝ) ^ (p - 3)) * Ak ^ (2 / p) *
          ∑ G ∈ 𝒢, (wt_bs σ G * (mAvg_bs σ (fun y ↦ h y * σ y) (πℱ G)) ^ p) ^ (1 / r) *
            (bG G) ^ (1 / r') := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun G hG ↦ by simpa only [mul_assoc] using hfib G hG
    _ ≤ 96 * max 1 ((2 : ℝ) ^ (p - 3)) * Ak ^ (2 / p) *
          ((2 * fwS * Dp * Jh) ^ (2 / p) * (Dr' * Jφ) ^ (1 - 2 / p)) := by
        refine mul_le_mul_of_nonneg_left (hhold_G.trans ?_) (by positivity)
        rw [h1r, h1r']; exact mul_le_mul
          (Real.rpow_le_rpow (Finset.sum_nonneg fun G hG ↦ by
            have hGU := h𝒢_U hG; have hFG_U := hℱ_U (hπℱ G hGU).1
            exact mul_nonneg (wt_pos_bs hσ ((hU_top G hGU).trans hKM)).le (Real.rpow_nonneg
              (mAvg_nonneg_bs hσ ((hU_top (πℱ G) hFG_U).trans hKM)
                (ae_restrict_of_ae_restrict_of_subset (hU_top (πℱ G) hFG_U) hhσ_nn)) _))
            hG_to_F (by positivity))
          (Real.rpow_le_rpow (Finset.sum_nonneg fun G hG ↦ hbG_nn G (hU_𝒮 (h𝒢_U hG)))
            hMφ (by rw [← h1r']; positivity))
          (Real.rpow_nonneg (Finset.sum_nonneg fun G hG ↦ hbG_nn G (hU_𝒮 (h𝒢_U hG))) _)
          (Real.rpow_nonneg (by positivity) _)
    _ = (96 * (2 : ℝ) ^ (2 / p)) * max 1 ((2 : ℝ) ^ (p - 3)) *
          Dp ^ (2 / p) * Dr' ^ (1 - 2 / p) * Ak ^ (2 / p) * fwS ^ (2 / p) *
          Jh ^ (2 / p) * Jφ ^ (1 - 2 / p) := by
        rw [Real.mul_rpow (by positivity) hJh_nn, Real.mul_rpow (by positivity) hDp_pos.le,
          Real.mul_rpow zero_le_two hfwS_nn, Real.mul_rpow hDr'_pos.le hJφ_nn]; ring
    _ ≤ 192 * max 1 ((2 : ℝ) ^ (p - 3)) *
          Dp ^ (2 / p) * Dr' ^ (1 - 2 / p) * Ak ^ (2 / p) * fwS ^ (2 / p) *
          Jh ^ (2 / p) * Jφ ^ (1 - 2 / p) := by
        have : 0 ≤ max 1 ((2 : ℝ) ^ (p - 3)) * Dp ^ (2 / p) * Dr' ^ (1 - 2 / p) *
          Ak ^ (2 / p) * fwS ^ (2 / p) * Jh ^ (2 / p) * Jφ ^ (1 - 2 / p) := by positivity
        nlinarith

private lemma sum_u2_hi_bs (hp2 : 2 < p) (hKM : TauCeti.dyadicCube K M ⊆ Q₀)
    (h𝒮 : ∀ s ∈ 𝒮, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube K M)
    (hE_meas : ∀ s ∈ 𝒮, MeasurableSet (E s)) (hE_sub : ∀ s ∈ 𝒮, E s ⊆ TauCeti.dyadicCube s.1 s.2)
    (hE_disj : (𝒮 : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint E)
    (hE_sparse : ∀ s ∈ 𝒮, volume (TauCeti.dyadicCube s.1 s.2) ≤ 2 * volume (E s))
    (hw : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ w)
    (hσ : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ)
    (hfww : eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w < ⊤)
    (hhσ_nn : ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube K M), 0 ≤ h x * σ x)
    (hφw_nn : ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube K M), 0 ≤ φ x * w x)
    (hU_𝒮 : U ⊆ 𝒮) (hAk : 0 < Ak) (hDp_pos : 0 < Dp) (hDr'_pos : 0 < Dr')
    (hJh_nn : 0 ≤ Jh) (hJφ_nn : 0 ≤ Jφ)
    (hU_ap' : ∀ s ∈ U, Ak / 2 < cAvg_bs w s * (cAvg_bs σ s) ^ (p - 1) ∧
      cAvg_bs w s * (cAvg_bs σ s) ^ (p - 1) ≤ Ak)
    (hws_le_Ak : ∀ s ∈ U, cAvg_bs w s ≤ Ak * (cAvg_bs σ s) ^ (1 - p))
    (hℱ_U : ℱ ⊆ U) (h𝒢_U : 𝒢 ⊆ U)
    (hπℱ : ∀ s ∈ U, πℱ s ∈ ℱ ∧ TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2 ∧
      mAvg_bs σ (fun y ↦ h y * σ y) s ≤ 2 * mAvg_bs σ (fun y ↦ h y * σ y) (πℱ s) ∧
      ∀ F ∈ ℱ, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube F.1 F.2 →
        TauCeti.dyadicCube F.1 F.2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2 → F = πℱ s)
    (hπ𝒢 : ∀ s ∈ U, π𝒢 s ∈ 𝒢 ∧ TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ∧
      mAvg_bs w (fun y ↦ φ y * w y) s ≤ 2 * mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 s) ∧
      ∀ G ∈ 𝒢, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube G.1 G.2 →
        TauCeti.dyadicCube G.1 G.2 ⊆ TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 → G = π𝒢 s)
    (hπ𝒢_of_sub : ∀ s ∈ U,
      TauCeti.dyadicCube (πℱ s).1 (πℱ s).2 ⊆ TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 →
      π𝒢 (πℱ s) = π𝒢 s)
    (hFG_of_not_GF : ∀ s ∈ U,
      ¬ (TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2) →
      TauCeti.dyadicCube (πℱ s).1 (πℱ s).2 ⊆ TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2)
    (hMh : (∑ F ∈ ℱ, aF_bs σ h p F) ≤ Dp * Jh)
    (hMφ : (∑ G ∈ 𝒢, bG_bs w φ (p / (p - 2)) G) ≤ Dr' * Jφ)
    {U2_in : Finset (ℤ × (Fin d → ℤ))}
    (hU2_in : ∀ s, s ∈ U2_in ↔ s ∈ U ∧
      ¬ (TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2) ∧
        cAvg_bs σ (πℱ s) < cAvg_bs σ s) :
    (∑ s ∈ U2_in, term_bs w σ h φ s) ≤
      128 * (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹ * Dp ^ (2 / p) * Dr' ^ (1 - 2 / p) * Ak ^ (2 / p) *
        (fujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 - 2 / p) *
        Jh ^ (2 / p) * Jφ ^ (1 - 2 / p) := by
  classical
  have hp0 : 0 < p := by linarith
  have hp2_sub : 0 < p - 2 := sub_pos.mpr hp2
  set r : ℝ := p / 2; set r' : ℝ := p / (p - 2)
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr'1 : 1 < r' := by dsimp [r']; rw [one_lt_div hp2_sub]; linarith
  have hr'0 : 0 < r' := zero_lt_one.trans hr'1
  have hconj : r.HolderConjugate r' := Real.holderConjugate_iff.mpr
    ⟨hr1, by dsimp [r, r']; field_simp [hp0.ne', hp2_sub.ne']; ring⟩
  have h1r : 1 / r = 2 / p := by dsimp [r]; ring
  have h1r' : 1 / r' = 1 - 2 / p := by dsimp [r']; field_simp [hp0.ne']
  have hU_top : ∀ s ∈ U, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube K M :=
    fun s hs ↦ h𝒮 s (hU_𝒮 hs)
  set W_fw := fujiiWilsonChar volume (dyadicSubcubes Q₀) w
  have hW_nn : 0 ≤ W_fw := ENNReal.toReal_nonneg
  let aF := aF_bs σ h p; let bG := bG_bs w φ r'; let T := term_bs w σ h φ
  have haF_nn : ∀ s ∈ 𝒮, 0 ≤ aF s := fun s hs ↦
    mul_nonneg (wt_pos_bs hσ ((h𝒮 s hs).trans hKM)).le (Real.rpow_nonneg
      (mAvg_nonneg_bs hσ ((h𝒮 s hs).trans hKM)
        (ae_restrict_of_ae_restrict_of_subset (h𝒮 s hs) hhσ_nn)) _)
  let U2_hi := U.filter fun s ↦
    ¬ (TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2) ∧
      cAvg_bs σ (πℱ s) < cAvg_bs σ s
  have hU2_eq : U2_in = U2_hi := by
    ext s; dsimp only [U2_hi]; rw [Finset.mem_filter]; exact hU2_in s
  rw [hU2_eq]
  change (∑ s ∈ U2_hi, T s) ≤ _
  let fibF := fun F ↦ U2_hi.filter fun s ↦ πℱ s = F
  rw [sum_fibers_eq_bs U2_hi ℱ πℱ (fun s hs ↦ (hπℱ s (Finset.mem_filter.mp hs).1).1)]
  have hq_lt1 : (2 : ℝ) ^ (-(p - 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_lt_zero.mpr hp2_sub)
  have hinv_pos : 0 < (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹ := inv_pos.mpr (sub_pos.mpr hq_lt1)
  have hfib : ∀ F ∈ ℱ, (∑ s ∈ fibF F, T s) ≤
      64 * (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹ * Ak ^ (2 / p) * (aF F) ^ (1 / r) *
        (wt_bs w F * (mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 F)) ^ r') ^ (1 / r') := by
    intro F hF; have hFU := hℱ_U hF; have hF_Q₀ := (hU_top F hFU).trans hKM
    have hσF_pos := cAvg_pos_bs hσ hF_Q₀
    have hGF_U := h𝒢_U (hπ𝒢 F hFU).1; have hGF_Q₀ := (hU_top (π𝒢 F) hGF_U).trans hKM
    have hhF_nn := mAvg_nonneg_bs hσ hF_Q₀
      (ae_restrict_of_ae_restrict_of_subset (hU_top F hFU) hhσ_nn)
    have hφGF_nn := mAvg_nonneg_bs hw hGF_Q₀
      (ae_restrict_of_ae_restrict_of_subset (hU_top (π𝒢 F) hGF_U) hφw_nn)
    have hterm_w : ∀ s ∈ fibF F, T s ≤
        8 * (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 * mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 F) *
          (volume.real (TauCeti.dyadicCube s.1 s.2) * Ak * (cAvg_bs σ s) ^ (3 - p)) := by
      intro s hs; obtain ⟨hs1, hπFs⟩ := Finset.mem_filter.mp hs
      obtain ⟨hsU, hnotGF, -⟩ := Finset.mem_filter.mp hs1; have hs_Q₀ := (hU_top s hsU).trans hKM
      have hσs_pos := cAvg_pos_bs hσ hs_Q₀
      have hπGs_eq : π𝒢 s = π𝒢 F := by rw [← hπFs, hπ𝒢_of_sub s hsU (hFG_of_not_GF s hsU hnotGF)]
      have hh_s_nn := mAvg_nonneg_bs hσ hs_Q₀
        (ae_restrict_of_ae_restrict_of_subset (hU_top s hsU) hhσ_nn)
      have hφ_s_nn := mAvg_nonneg_bs hw hs_Q₀
        (ae_restrict_of_ae_restrict_of_subset (hU_top s hsU) hφw_nn)
      have hh_sq : (mAvg_bs σ (fun y ↦ h y * σ y) s) ^ 2 ≤
          4 * (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 := by
        have := hπFs ▸ (hπℱ s hsU).2.2.1
        calc (mAvg_bs σ (fun y ↦ h y * σ y) s) ^ 2
            ≤ (2 * mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 := pow_le_pow_left₀ hh_s_nn this 2
          _ = 4 * (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 := by ring
      have hφ_stop : mAvg_bs w (fun y ↦ φ y * w y) s ≤ 2 * mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 F) :=
        hπGs_eq ▸ (hπ𝒢 s hsU).2.2.1
      have h2_1p : (cAvg_bs σ s) ^ 2 * (cAvg_bs σ s) ^ (1 - p) = (cAvg_bs σ s) ^ (3 - p) := by
        rw [← Real.rpow_two, ← Real.rpow_add (cAvg_pos_bs hσ hs_Q₀)]; congr 1; ring
      calc T s
          ≤ volume.real (TauCeti.dyadicCube s.1 s.2) * (cAvg_bs σ s) ^ 2 *
              (Ak * (cAvg_bs σ s) ^ (1 - p)) * (4 * (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2) *
              (2 * mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 F)) := by
            dsimp only [T, term_bs]; exact mul_le_mul (mul_le_mul
              (mul_le_mul_of_nonneg_left (hws_le_Ak s hsU) (by positivity))
              hh_sq (sq_nonneg _) (by positivity)) hφ_stop hφ_s_nn (by positivity)
        _ = 8 * (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 * mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 F) *
              (volume.real (TauCeti.dyadicCube s.1 s.2) * Ak *
                ((cAvg_bs σ s) ^ 2 * (cAvg_bs σ s) ^ (1 - p))) := by ring
        _ = 8 * (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 * mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 F) *
              (volume.real (TauCeti.dyadicCube s.1 s.2) * Ak * (cAvg_bs σ s) ^ (3 - p)) := by
            rw [h2_1p]
    have hratio_ge : ∀ s ∈ fibF F, 1 ≤ cAvg_bs σ s / cAvg_bs σ F := fun s hs ↦ by
      obtain ⟨hs1, hπFs⟩ := Finset.mem_filter.mp hs
      have hlt := (Finset.mem_filter.mp hs1).2.2; rw [hπFs] at hlt
      exact (one_le_div hσF_pos).mpr hlt.le
    let jIdx : (ℤ × (Fin d → ℤ)) → ℕ := fun s ↦
      if hs : s ∈ fibF F then Classical.choose (exists_nat_two_pow_le_lt_bs (hratio_ge s hs))
      else 0
    let Jmax := (fibF F).sup jIdx; let shF := fun j ↦ (fibF F).filter fun s ↦ jIdx s = j
    have hsh_sum := sum_fibers_eq_bs (fibF F) (Finset.range (Jmax + 1)) jIdx
      (fun s hs ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hs)))
      (fun s ↦ volume.real (TauCeti.dyadicCube s.1 s.2) * Ak * (cAvg_bs σ s) ^ (3 - p))
    have hsh_le : ∀ j ∈ Finset.range (Jmax + 1),
        (∑ s ∈ shF j, volume.real (TauCeti.dyadicCube s.1 s.2) * Ak * (cAvg_bs σ s) ^ (3 - p)) ≤
          4 * (volume.real (TauCeti.dyadicCube F.1 F.2) * Ak * (cAvg_bs σ F) ^ (3 - p)) *
            (((2 : ℝ) ^ (-(p - 2))) ^ j) := by
      intro j _; have hs_sh_props : ∀ s ∈ shF j, (2 : ℝ) ^ j * cAvg_bs σ F ≤ cAvg_bs σ s ∧
            cAvg_bs σ s < (2 : ℝ) ^ (j + 1) * cAvg_bs σ F := by
        intro s hs; obtain ⟨hs_fib, hj_eq⟩ := Finset.mem_filter.mp hs
        have hspec : (2 : ℝ) ^ (jIdx s) ≤ cAvg_bs σ s / cAvg_bs σ F ∧
            cAvg_bs σ s / cAvg_bs σ F < (2 : ℝ) ^ (jIdx s + 1) := by
          simp only [jIdx, hs_fib, ↓reduceDIte]
          exact Classical.choose_spec (exists_nat_two_pow_le_lt_bs (hratio_ge s hs_fib))
        rw [hj_eq] at hspec
        exact ⟨(le_div_iff₀ hσF_pos).mp hspec.1, (div_lt_iff₀ hσF_pos).mp hspec.2⟩
      have hvol_sh := sum_vol_le_of_cAvg_ge_bs hE_meas hE_sub hE_disj hE_sparse hσ hF_Q₀
        (V := shF j)
        (fun s hs ↦ hU_𝒮
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1)
        (fun s hs ↦ by
          obtain ⟨hs1, hπFs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
          exact hπFs ▸ (hπℱ s (Finset.mem_filter.mp hs1).1).2.1)
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ j) (fun s hs ↦ (hs_sh_props s hs).1)
      have h3p_bound : ∀ s ∈ shF j, (cAvg_bs σ s) ^ (3 - p) ≤
          2 * ((2 : ℝ) ^ (3 - p)) ^ j * (cAvg_bs σ F) ^ (3 - p) := by
        intro s hs; obtain ⟨hlo_s, hhi_s⟩ := hs_sh_props s hs
        have hsU := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1
        have hσs_pos := cAvg_pos_bs hσ ((hU_top s hsU).trans hKM)
        by_cases h3p : 0 ≤ 3 - p
        · have h1 := Real.rpow_le_rpow hσs_pos.le hhi_s.le h3p
          rw [Real.mul_rpow (by positivity) hσF_pos.le, ← Real.rpow_natCast 2 (j + 1),
            ← Real.rpow_mul zero_le_two] at h1
          push_cast at h1
          rw [show ((j : ℝ) + 1) * (3 - p) = (3 - p) + (3 - p) * (j : ℝ) by ring,
            Real.rpow_add two_pos, Real.rpow_mul zero_le_two, Real.rpow_natCast] at h1
          have h2_le : (2 : ℝ) ^ (3 - p) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2_le (by positivity)) (by positivity))
        · push Not at h3p
          have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hlo_s h3p.le
          rw [Real.mul_rpow (by positivity) hσF_pos.le, ← Real.rpow_natCast 2 j,
            ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ), Real.rpow_mul zero_le_two,
            Real.rpow_natCast, ← one_mul (((2 : ℝ) ^ (3 - p)) ^ j)] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right one_le_two (by positivity)) (by positivity))
      have hj_prod : 2 * ((2 : ℝ) ^ (3 - p)) ^ j * (2 / (2 : ℝ) ^ j) =
          4 * ((2 : ℝ) ^ (-(p - 2))) ^ j := by
        have hbase : (2 : ℝ) ^ (3 - p) / 2 = (2 : ℝ) ^ (-(p - 2)) := by
          calc (2 : ℝ) ^ (3 - p) / 2
              = (2 : ℝ) ^ (3 - p) / (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (2 : ℝ) ^ (-(p - 2)) := by rw [← Real.rpow_sub two_pos]; congr 1; ring
        calc 2 * ((2 : ℝ) ^ (3 - p)) ^ j * (2 / (2 : ℝ) ^ j)
            = 4 * ((2 : ℝ) ^ (3 - p) / 2) ^ j := by rw [div_pow]; ring
          _ = 4 * ((2 : ℝ) ^ (-(p - 2))) ^ j := by rw [hbase]
      calc ∑ s ∈ shF j, volume.real (TauCeti.dyadicCube s.1 s.2) * Ak * (cAvg_bs σ s) ^ (3 - p)
          ≤ (Ak * 2 * ((2 : ℝ) ^ (3 - p)) ^ j * (cAvg_bs σ F) ^ (3 - p)) *
              ∑ s ∈ shF j, volume.real (TauCeti.dyadicCube s.1 s.2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun s hs ↦ ?_
            have := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (h3p_bound s hs) hAk.le) (vol_real_pos_bs s).le
            linarith
        _ ≤ (Ak * 2 * ((2 : ℝ) ^ (3 - p)) ^ j * (cAvg_bs σ F) ^ (3 - p)) *
              ((2 / (2 : ℝ) ^ j) * volume.real (TauCeti.dyadicCube F.1 F.2)) :=
            mul_le_mul_of_nonneg_left hvol_sh (by positivity)
        _ = (volume.real (TauCeti.dyadicCube F.1 F.2) * Ak * (cAvg_bs σ F) ^ (3 - p)) *
              (2 * ((2 : ℝ) ^ (3 - p)) ^ j * (2 / (2 : ℝ) ^ j)) := by ring
        _ = 4 * (volume.real (TauCeti.dyadicCube F.1 F.2) * Ak * (cAvg_bs σ F) ^ (3 - p)) *
              (((2 : ℝ) ^ (-(p - 2))) ^ j) := by rw [hj_prod]; ring
    have hw_sum_F : (∑ s ∈ fibF F,
          volume.real (TauCeti.dyadicCube s.1 s.2) * Ak * (cAvg_bs σ s) ^ (3 - p)) ≤
        8 * (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹ * Ak ^ (2 / p) *
          (wt_bs σ F) ^ (2 / p) * (wt_bs w F) ^ (1 - 2 / p) := by
      have hwtσF := wt_pos_bs hσ hF_Q₀; have hwtwF := wt_pos_bs hw hF_Q₀
      rw [hsh_sum]
      calc ∑ j ∈ Finset.range (Jmax + 1), ∑ s ∈ shF j,
              volume.real (TauCeti.dyadicCube s.1 s.2) * Ak * (cAvg_bs σ s) ^ (3 - p)
          ≤ 4 * (volume.real (TauCeti.dyadicCube F.1 F.2) * Ak * (cAvg_bs σ F) ^ (3 - p)) *
              ∑ j ∈ Finset.range (Jmax + 1), ((2 : ℝ) ^ (-(p - 2))) ^ j :=
            (Finset.sum_le_sum hsh_le).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * (2 * Ak ^ (2 / p) * (wt_bs σ F) ^ (2 / p) * (wt_bs w F) ^ (1 - 2 / p)) *
              (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹ :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left
                (cube_ap_rpow_le_bs hw hσ hp2 hAk hF_Q₀ (hU_ap' F hFU).1) zero_le_four)
              (sum_geom_le_inv_one_sub_bs (by positivity) hq_lt1 _)
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = 8 * (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹ * Ak ^ (2 / p) *
              (wt_bs σ F) ^ (2 / p) * (wt_bs w F) ^ (1 - 2 / p) := by ring
    have hh_sq : (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 =
        ((mAvg_bs σ (fun y ↦ h y * σ y) F) ^ p) ^ (1 / r) := by
      rw [← Real.rpow_mul hhF_nn, h1r, mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
    have hφ_pow : mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 F) =
        ((mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 F)) ^ r') ^ (1 / r') := by
      rw [← Real.rpow_mul hφGF_nn, mul_one_div_cancel hr'0.ne', Real.rpow_one]
    calc ∑ s ∈ fibF F, T s
        ≤ 8 * (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 * mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 F) *
            (8 * (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹ * Ak ^ (2 / p) *
              (wt_bs σ F) ^ (2 / p) * (wt_bs w F) ^ (1 - 2 / p)) :=
          ((Finset.sum_le_sum hterm_w).trans_eq (Finset.mul_sum _ _ _).symm).trans
            (mul_le_mul_of_nonneg_left hw_sum_F (by positivity))
      _ = 64 * (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹ * Ak ^ (2 / p) * (aF F) ^ (1 / r) *
            (wt_bs w F * (mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 F)) ^ r') ^ (1 / r') := by
          dsimp only [aF, aF_bs]; rw [← h1r', ← h1r, hh_sq,
            Real.mul_rpow (wt_pos_bs hσ hF_Q₀).le (Real.rpow_nonneg hhF_nn _),
            Real.mul_rpow (wt_pos_bs hw hF_Q₀).le (Real.rpow_nonneg hφGF_nn _), ← hφ_pow]
          ring
  have hF_to_G : (∑ F ∈ ℱ, wt_bs w F * (mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 F)) ^ r') ≤
      2 * W_fw * Dr' * Jφ := by
    rw [sum_fibers_eq_bs ℱ 𝒢 π𝒢 (fun F hF ↦ (hπ𝒢 F (hℱ_U hF)).1)]
    have hG_term : ∀ G ∈ 𝒢, (∑ F ∈ ℱ.filter (fun F ↦ π𝒢 F = G),
          wt_bs w F * (mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 F)) ^ r') ≤ 2 * W_fw * bG G := by
      intro G hG; have hGU := h𝒢_U hG
      have hG_Q₀ := (hU_top G hGU).trans hKM; have hφG_nn := mAvg_nonneg_bs hw hG_Q₀
        (ae_restrict_of_ae_restrict_of_subset (hU_top G hGU) hφw_nn)
      have heq_sum : (∑ F ∈ ℱ.filter (fun F ↦ π𝒢 F = G),
            wt_bs w F * (mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 F)) ^ r') =
          (∑ F ∈ ℱ.filter (fun F ↦ π𝒢 F = G), wt_bs w F) *
            (mAvg_bs w (fun y ↦ φ y * w y) G) ^ r' := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun F hF ↦ by rw [(Finset.mem_filter.mp hF).2]
      have hfw_F := sum_wt_le_mul_fw_bs (fun s hs ↦ (h𝒮 s hs).trans hKM) hE_meas hE_sub hE_disj
        hE_sparse hw hfww hG_Q₀ (ℱ.filter fun F ↦ π𝒢 F = G)
        ((Finset.filter_subset _ ℱ).trans (hℱ_U.trans hU_𝒮)) fun F hF ↦ by
          obtain ⟨hFℱ, hπeq⟩ := Finset.mem_filter.mp hF; exact hπeq ▸ (hπ𝒢 F (hℱ_U hFℱ)).2.1
      rw [heq_sum]; dsimp only [bG, bG_bs, wt_bs, W_fw]
      exact (mul_le_mul_of_nonneg_right hfw_F (Real.rpow_nonneg hφG_nn _)).trans_eq (by ring)
    exact ((Finset.sum_le_sum hG_term).trans_eq (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left hMφ (by positivity)).trans_eq (by ring))
  have hhold_F := holder_sum_le_bs ℱ hconj (a := aF)
    (b := fun F ↦ wt_bs w F * (mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 F)) ^ r')
    (fun F hF ↦ haF_nn F (hU_𝒮 (hℱ_U hF)))
    (fun F hF ↦ by
      have hFU := hℱ_U hF; have hGF_U := h𝒢_U (hπ𝒢 F hFU).1
      exact mul_nonneg (wt_pos_bs hw ((hU_top F hFU).trans hKM)).le (Real.rpow_nonneg
        (mAvg_nonneg_bs hw ((hU_top (π𝒢 F) hGF_U).trans hKM)
          (ae_restrict_of_ae_restrict_of_subset (hU_top (π𝒢 F) hGF_U) hφw_nn)) _))
  have h2_1r' : (2 : ℝ) ^ (1 - 2 / p) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith [div_pos two_pos hp0])).trans_eq (Real.rpow_one 2)
  calc ∑ F ∈ ℱ, ∑ s ∈ fibF F, T s
      ≤ 64 * (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹ * Ak ^ (2 / p) * ∑ F ∈ ℱ, (aF F) ^ (1 / r) *
            (wt_bs w F * (mAvg_bs w (fun y ↦ φ y * w y) (π𝒢 F)) ^ r') ^ (1 / r') := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun F hF ↦ by simpa only [mul_assoc] using hfib F hF
    _ ≤ 64 * (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹ * Ak ^ (2 / p) *
          ((Dp * Jh) ^ (2 / p) * (2 * W_fw * Dr' * Jφ) ^ (1 - 2 / p)) := by
        refine mul_le_mul_of_nonneg_left (hhold_F.trans ?_) (by positivity)
        rw [h1r, h1r']; exact mul_le_mul
          (Real.rpow_le_rpow (Finset.sum_nonneg fun F hF ↦ haF_nn F (hU_𝒮 (hℱ_U hF)))
            hMh (by positivity))
          (Real.rpow_le_rpow (Finset.sum_nonneg fun F hF ↦ by
            have hFU := hℱ_U hF; have hGF_U := h𝒢_U (hπ𝒢 F hFU).1
            exact mul_nonneg (wt_pos_bs hw ((hU_top F hFU).trans hKM)).le (Real.rpow_nonneg
              (mAvg_nonneg_bs hw ((hU_top (π𝒢 F) hGF_U).trans hKM)
                (ae_restrict_of_ae_restrict_of_subset (hU_top (π𝒢 F) hGF_U) hφw_nn)) _))
            hF_to_G (by rw [← h1r']; positivity))
          (Real.rpow_nonneg (Finset.sum_nonneg fun F hF ↦ by
            have hFU := hℱ_U hF; have hGF_U := h𝒢_U (hπ𝒢 F hFU).1
            exact mul_nonneg (wt_pos_bs hw ((hU_top F hFU).trans hKM)).le (Real.rpow_nonneg
              (mAvg_nonneg_bs hw ((hU_top (π𝒢 F) hGF_U).trans hKM)
                (ae_restrict_of_ae_restrict_of_subset (hU_top (π𝒢 F) hGF_U) hφw_nn)) _)) _)
          (Real.rpow_nonneg (by positivity) _)
    _ = (64 * (2 : ℝ) ^ (1 - 2 / p)) * (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹ *
          Dp ^ (2 / p) * Dr' ^ (1 - 2 / p) * Ak ^ (2 / p) * W_fw ^ (1 - 2 / p) *
          Jh ^ (2 / p) * Jφ ^ (1 - 2 / p) := by
        rw [Real.mul_rpow hDp_pos.le hJh_nn, Real.mul_rpow (by positivity) hJφ_nn,
          Real.mul_rpow (by positivity) hDr'_pos.le, Real.mul_rpow zero_le_two hW_nn]; ring
    _ ≤ 128 * (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹ *
          Dp ^ (2 / p) * Dr' ^ (1 - 2 / p) * Ak ^ (2 / p) * W_fw ^ (1 - 2 / p) *
          Jh ^ (2 / p) * Jφ ^ (1 - 2 / p) := by
        have : 0 ≤ (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹ * Dp ^ (2 / p) * Dr' ^ (1 - 2 / p) *
          Ak ^ (2 / p) * W_fw ^ (1 - 2 / p) * Jh ^ (2 / p) * Jφ ^ (1 - 2 / p) := by positivity
        nlinarith


end ShellPieces

/-- **Single-Shell Bilinear Estimate for Dyadic Sparse Forms** ($2 < p < \infty$): on any joint
$A_p$ shell $U \subseteq \mathcal{S}$ where $A_k / 2 < \langle w \rangle_s \langle \sigma
\rangle_s^{p - 1} \le A_k$, the bilinear sparse sum is bounded with geometric decay $A_k^{2 / p}$
and Fujii–Wilson dependence $[w]_{A_\infty}^{1 - 2 / p} + [\sigma]_{A_\infty}^{2 / p}$. -/
theorem sum_bilinearSparseShell_le [NeZero d] {p : ℝ} (hp2 : 2 < p)
    {Q₀ : Set (Fin d → ℝ)} {K : ℤ} {M : Fin d → ℤ} (hKM : TauCeti.dyadicCube K M ⊆ Q₀)
    {𝒮 : Finset (ℤ × (Fin d → ℤ))} {E : (ℤ × (Fin d → ℤ)) → Set (Fin d → ℝ)}
    (h𝒮 : ∀ s ∈ 𝒮, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube K M)
    (hE_meas : ∀ s ∈ 𝒮, MeasurableSet (E s)) (hE_sub : ∀ s ∈ 𝒮, E s ⊆ TauCeti.dyadicCube s.1 s.2)
    (hE_disj : (𝒮 : Set (ℤ × (Fin d → ℤ))).PairwiseDisjoint E)
    (hE_sparse : ∀ s ∈ 𝒮, volume (TauCeti.dyadicCube s.1 s.2) ≤ 2 * volume (E s))
    {w σ h φ : (Fin d → ℝ) → ℝ} (hw : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ w)
    (hσ : IsWeightOn volume (dyadicSubcubes Q₀) Q₀ σ)
    (hfwσ : eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) σ < ⊤)
    (hfww : eRealFujiiWilsonChar volume (dyadicSubcubes Q₀) w < ⊤)
    (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x) (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hhσ_int : IntegrableOn (fun x ↦ h x * σ x) (TauCeti.dyadicCube K M) volume)
    (hφw_int : IntegrableOn (fun x ↦ φ x * w x) (TauCeti.dyadicCube K M) volume)
    (hlp_h : ∫⁻ x in TauCeti.dyadicCube K M,
      ENNReal.ofReal (h x ^ p) * ENNReal.ofReal (σ x) ∂volume < ⊤)
    (hlp_φ : ∫⁻ x in TauCeti.dyadicCube K M,
      ENNReal.ofReal (φ x ^ (p / (p - 2))) * ENNReal.ofReal (w x) ∂volume < ⊤)
    {U : Finset (ℤ × (Fin d → ℤ))} (hU_𝒮 : U ⊆ 𝒮) {Ak : ℝ} (hAk : 0 < Ak)
    (hU_ap : ∀ s ∈ U, Ak / 2 < (weightMeasure volume w (TauCeti.dyadicCube s.1 s.2) /
          volume.real (TauCeti.dyadicCube s.1 s.2)) *
        (weightMeasure volume σ (TauCeti.dyadicCube s.1 s.2) /
          volume.real (TauCeti.dyadicCube s.1 s.2)) ^ (p - 1) ∧
      (weightMeasure volume w (TauCeti.dyadicCube s.1 s.2) /
          volume.real (TauCeti.dyadicCube s.1 s.2)) *
        (weightMeasure volume σ (TauCeti.dyadicCube s.1 s.2) /
          volume.real (TauCeti.dyadicCube s.1 s.2)) ^ (p - 1) ≤ Ak) :
    (∑ s ∈ U, volume.real (TauCeti.dyadicCube s.1 s.2) *
        (weightMeasure volume σ (TauCeti.dyadicCube s.1 s.2) /
          volume.real (TauCeti.dyadicCube s.1 s.2)) ^ 2 *
        (weightMeasure volume w (TauCeti.dyadicCube s.1 s.2) /
          volume.real (TauCeti.dyadicCube s.1 s.2)) *
        ((weightMeasure volume σ (TauCeti.dyadicCube s.1 s.2))⁻¹ *
          ∫ y in TauCeti.dyadicCube s.1 s.2, h y * σ y ∂volume) ^ 2 *
        ((weightMeasure volume w (TauCeti.dyadicCube s.1 s.2))⁻¹ *
          ∫ y in TauCeti.dyadicCube s.1 s.2, φ y * w y ∂volume)) ≤
      (200 * max 1 ((2 : ℝ) ^ (p - 3)) + 136 * (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹) *
        (2 * p * 2 ^ p / (p - 1)) ^ (2 / p) *
        (2 * (p / (p - 2)) * 2 ^ (p / (p - 2)) / (p / (p - 2) - 1)) ^ (1 - 2 / p) * Ak ^ (2 / p) *
        ((fujiiWilsonChar volume (dyadicSubcubes Q₀) w) ^ (1 - 2 / p) +
          (fujiiWilsonChar volume (dyadicSubcubes Q₀) σ) ^ (2 / p)) *
        (∫⁻ x in TauCeti.dyadicCube K M,
          ENNReal.ofReal (h x ^ p) * ENNReal.ofReal (σ x) ∂volume).toReal ^ (2 / p) *
        (∫⁻ x in TauCeti.dyadicCube K M,
          ENNReal.ofReal (φ x ^ (p / (p - 2))) * ENNReal.ofReal (w x) ∂volume).toReal ^
            (1 - 2 / p) := by
  classical
  set r' : ℝ := p / (p - 2); set Dp : ℝ := 2 * p * 2 ^ p / (p - 1)
  set Dr' : ℝ := 2 * r' * 2 ^ r' / (r' - 1); set Jh : ℝ := (∫⁻ x in TauCeti.dyadicCube K M,
    ENNReal.ofReal (h x ^ p) * ENNReal.ofReal (σ x) ∂volume).toReal
  set Jφ : ℝ := (∫⁻ x in TauCeti.dyadicCube K M,
    ENNReal.ofReal (φ x ^ r') * ENNReal.ofReal (w x) ∂volume).toReal
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2_sub : 0 < p - 2 := sub_pos.mpr hp2; set r : ℝ := p / 2
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr'1 : 1 < r' := by dsimp [r']; rw [one_lt_div hp2_sub]; linarith
  have hr'0 : 0 < r' := zero_lt_one.trans hr'1
  have hconj : r.HolderConjugate r' := by
    refine Real.holderConjugate_iff.mpr ⟨hr1, ?_⟩
    dsimp [r, r']; field_simp [hp0.ne', hp2_sub.ne']; ring
  have h1r : 1 / r = 2 / p := by dsimp [r]; ring
  have h1r' : 1 / r' = 1 - 2 / p := by dsimp [r']; field_simp [hp0.ne']
  have hU_top : ∀ s ∈ U, TauCeti.dyadicCube s.1 s.2 ⊆ TauCeti.dyadicCube K M :=
    fun s hs ↦ h𝒮 s (hU_𝒮 hs)
  have hhσ_nn : ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube K M), 0 ≤ h x * σ x :=
    (ae_restrict_of_ae_restrict_of_subset hKM hσ.ae_pos).mono fun x hx ↦ mul_nonneg (hh_nn x) hx.le
  have hφw_nn : ∀ᵐ x ∂volume.restrict (TauCeti.dyadicCube K M), 0 ≤ φ x * w x :=
    (ae_restrict_of_ae_restrict_of_subset hKM hw.ae_pos).mono fun x hx ↦ mul_nonneg (hφ_nn x) hx.le
  obtain ⟨ℱ, πℱ, hℱ_U, hℱ_pack, hπℱ⟩ :=
    exists_dyadicPrincipalStopping_finset hKM U hU_top hσ hhσ_int hhσ_nn
  obtain ⟨𝒢, π𝒢, h𝒢_U, h𝒢_pack, hπ𝒢⟩ :=
    exists_dyadicPrincipalStopping_finset hKM U hU_top hw hφw_int hφw_nn
  set fwS := fujiiWilsonChar volume (dyadicSubcubes Q₀) σ
  set W_fw := fujiiWilsonChar volume (dyadicSubcubes Q₀) w
  have hfwS_nn : 0 ≤ fwS := ENNReal.toReal_nonneg; have hW_nn : 0 ≤ W_fw := ENNReal.toReal_nonneg
  have hDp_pos : 0 < Dp := by dsimp [Dp]; positivity
  have hDr'_pos : 0 < Dr' := by dsimp [Dr']; have : 0 < r' - 1 := sub_pos.mpr hr'1; positivity
  have hJh_nn : 0 ≤ Jh := ENNReal.toReal_nonneg; have hJφ_nn : 0 ≤ Jφ := ENNReal.toReal_nonneg
  have hMh : (∑ F ∈ ℱ, wt_bs σ F * (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ p) ≤ Dp * Jh :=
    (sum_weightMeasure_dyadicCarleson_rpow_le hKM (by linarith) hσ hh_meas hh_nn hlp_h
      (fun F hF ↦ hU_top F (hℱ_U hF)) zero_le_two hℱ_pack).trans_eq (by dsimp [Dp, Jh]; ring)
  have hMφ : (∑ G ∈ 𝒢, wt_bs w G * (mAvg_bs w (fun y ↦ φ y * w y) G) ^ r') ≤ Dr' * Jφ :=
    (sum_weightMeasure_dyadicCarleson_rpow_le hKM hr'1 hw hφ_meas hφ_nn hlp_φ
      (fun G hG ↦ hU_top G (h𝒢_U hG)) zero_le_two h𝒢_pack).trans_eq (by dsimp [Dr', Jφ]; ring)
  have hSh : (∑ s ∈ 𝒮, wt_bs σ s * (mAvg_bs σ (fun y ↦ h y * σ y) s) ^ p) ≤ fwS * Dp * Jh := by
    have := sum_weightMeasure_dyadicCarleson_rpow_le hKM (by linarith) hσ hh_meas hh_nn hlp_h h𝒮
      (by positivity : 0 ≤ 2 * fwS) fun q hq H hH hHq ↦
        sum_wt_le_mul_fw_bs (fun s hs ↦ (h𝒮 s hs).trans hKM) hE_meas hE_sub hE_disj
          hE_sparse hσ hfwσ ((h𝒮 q hq).trans hKM) H hH hHq
    calc ∑ s ∈ 𝒮, wt_bs σ s * (mAvg_bs σ (fun y ↦ h y * σ y) s) ^ p
        ≤ 2 * fwS * (p * 2 ^ p / (p - 1)) * Jh := this
      _ = fwS * Dp * Jh := by dsimp [Dp]; ring
  have hSφ : (∑ s ∈ 𝒮, wt_bs w s * (mAvg_bs w (fun y ↦ φ y * w y) s) ^ r') ≤ W_fw * Dr' * Jφ := by
    have := sum_weightMeasure_dyadicCarleson_rpow_le hKM hr'1 hw hφ_meas hφ_nn hlp_φ h𝒮
      (by positivity : 0 ≤ 2 * W_fw) fun q hq H hH hHq ↦
        sum_wt_le_mul_fw_bs (fun s hs ↦ (h𝒮 s hs).trans hKM) hE_meas hE_sub hE_disj
          hE_sparse hw hfww ((h𝒮 q hq).trans hKM) H hH hHq
    calc ∑ s ∈ 𝒮, wt_bs w s * (mAvg_bs w (fun y ↦ φ y * w y) s) ^ r'
        ≤ 2 * W_fw * (r' * 2 ^ r' / (r' - 1)) * Jφ := this
      _ = W_fw * Dr' * Jφ := by dsimp [Dr']; ring
  let aF := aF_bs σ h p; let bG := bG_bs w φ r'
  have haF_nn : ∀ s ∈ 𝒮, 0 ≤ aF s := fun s hs ↦
    mul_nonneg (wt_pos_bs hσ ((h𝒮 s hs).trans hKM)).le (Real.rpow_nonneg
      (mAvg_nonneg_bs hσ ((h𝒮 s hs).trans hKM)
        (ae_restrict_of_ae_restrict_of_subset (h𝒮 s hs) hhσ_nn)) _)
  have hbG_nn : ∀ s ∈ 𝒮, 0 ≤ bG s := fun s hs ↦
    mul_nonneg (wt_pos_bs hw ((h𝒮 s hs).trans hKM)).le (Real.rpow_nonneg
      (mAvg_nonneg_bs hw ((h𝒮 s hs).trans hKM)
        (ae_restrict_of_ae_restrict_of_subset (h𝒮 s hs) hφw_nn)) _)
  let T := term_bs w σ h φ
  change (∑ s ∈ U, T s) ≤ _
  have hU_ap' : ∀ s ∈ U, Ak / 2 < cAvg_bs w s * (cAvg_bs σ s) ^ (p - 1) ∧
      cAvg_bs w s * (cAvg_bs σ s) ^ (p - 1) ≤ Ak := hU_ap
  have hws_le_Ak : ∀ s ∈ U, cAvg_bs w s ≤ Ak * (cAvg_bs σ s) ^ (1 - p) := fun s hs ↦ by
    have hσs_pos := cAvg_pos_bs hσ ((hU_top s hs).trans hKM)
    have hmul := mul_le_mul_of_nonneg_right (hU_ap' s hs).2 (Real.rpow_nonneg hσs_pos.le (1 - p))
    rwa [mul_assoc, ← Real.rpow_add hσs_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero,
      mul_one] at hmul
  have hπℱ_of_sub : ∀ s ∈ U,
      TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2 →
      πℱ (π𝒢 s) = πℱ s := by
    intro s hs hGF; obtain ⟨hF'_ℱ, hG_F', -, hF'_min⟩ := hπℱ (π𝒢 s) (h𝒢_U (hπ𝒢 s hs).1)
    obtain ⟨hF_ℱ, _, -, hF_min⟩ := hπℱ s hs
    obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty (π𝒢 s).1 (π𝒢 s).2
    by_cases hle : (πℱ (π𝒢 s)).1 ≤ (πℱ s).1
    · exact hF_min _ hF'_ℱ ((hπ𝒢 s hs).2.1.trans hG_F')
        ((TauCeti.dyadicCube_subset_or_disjoint hle _ _).resolve_right fun hd ↦
          Set.disjoint_left.mp hd (hG_F' hx) (hGF hx))
    · exact (hF'_min _ hF_ℱ hGF
        ((TauCeti.dyadicCube_subset_or_disjoint (by omega) _ _).resolve_right fun hd ↦
          Set.disjoint_left.mp hd (hGF hx) (hG_F' hx))).symm
  have hπ𝒢_of_sub : ∀ s ∈ U,
      TauCeti.dyadicCube (πℱ s).1 (πℱ s).2 ⊆ TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 →
      π𝒢 (πℱ s) = π𝒢 s := by
    intro s hs hFG; obtain ⟨hG'_𝒢, hF_G', -, hG'_min⟩ := hπ𝒢 (πℱ s) (hℱ_U (hπℱ s hs).1)
    obtain ⟨hG_𝒢, _, -, hG_min⟩ := hπ𝒢 s hs
    obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty (πℱ s).1 (πℱ s).2
    by_cases hle : (π𝒢 (πℱ s)).1 ≤ (π𝒢 s).1
    · exact hG_min _ hG'_𝒢 ((hπℱ s hs).2.1.trans hF_G')
        ((TauCeti.dyadicCube_subset_or_disjoint hle _ _).resolve_right fun hd ↦
          Set.disjoint_left.mp hd (hF_G' hx) (hFG hx))
    · exact (hG'_min _ hG_𝒢 hFG
        ((TauCeti.dyadicCube_subset_or_disjoint (by omega) _ _).resolve_right fun hd ↦
          Set.disjoint_left.mp hd (hFG hx) (hF_G' hx))).symm
  let U1_hi := U.filter fun s ↦
    TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2 ∧
      cAvg_bs σ (π𝒢 s) ≤ cAvg_bs σ s
  let U1_lo := U.filter fun s ↦
    TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2 ∧
      cAvg_bs σ s < cAvg_bs σ (π𝒢 s)
  let U2_lo := U.filter fun s ↦
    ¬ (TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2) ∧
      cAvg_bs σ s ≤ cAvg_bs σ (πℱ s)
  let U2_hi := U.filter fun s ↦
    ¬ (TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2) ∧
      cAvg_bs σ (πℱ s) < cAvg_bs σ s
  have hFG_of_not_GF : ∀ s ∈ U,
      ¬ (TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2) →
      TauCeti.dyadicCube (πℱ s).1 (πℱ s).2 ⊆ TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 := by
    intro s hs hnot; obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty s.1 s.2
    have hxF := (hπℱ s hs).2.1 hx; have hxG := (hπ𝒢 s hs).2.1 hx
    by_cases hle : (π𝒢 s).1 ≤ (πℱ s).1
    · exact (hnot ((TauCeti.dyadicCube_subset_or_disjoint hle _ _).resolve_right
        fun hd ↦ Set.disjoint_left.mp hd hxG hxF)).elim
    · exact (TauCeti.dyadicCube_subset_or_disjoint (by omega) _ _).resolve_right
        fun hd ↦ Set.disjoint_left.mp hd hxF hxG
  have hsplit_4 : (∑ s ∈ U, T s) =
      (∑ s ∈ U1_hi, T s) + (∑ s ∈ U1_lo, T s) + (∑ s ∈ U2_lo, T s) + (∑ s ∈ U2_hi, T s) := by
    let U1 := U.filter fun s ↦
      TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2
    let U2 := U.filter fun s ↦
      ¬ (TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2)
    have h1_split : (∑ s ∈ U1, T s) = (∑ s ∈ U1_hi, T s) + ∑ s ∈ U1_lo, T s := by
      have hhi : U1.filter (fun s ↦ cAvg_bs σ (π𝒢 s) ≤ cAvg_bs σ s) = U1_hi := by
        ext s; simp only [U1, U1_hi, Finset.mem_filter]; tauto
      have hlo : U1.filter (fun s ↦ ¬ (cAvg_bs σ (π𝒢 s) ≤ cAvg_bs σ s)) = U1_lo := by
        ext s; simp only [U1, U1_lo, Finset.mem_filter, not_le]; tauto
      rw [← hhi, ← hlo, Finset.sum_filter_add_sum_filter_not]
    have h2_split : (∑ s ∈ U2, T s) = (∑ s ∈ U2_lo, T s) + ∑ s ∈ U2_hi, T s := by
      have hlo : U2.filter (fun s ↦ cAvg_bs σ s ≤ cAvg_bs σ (πℱ s)) = U2_lo := by
        ext s; simp only [U2, U2_lo, Finset.mem_filter]; tauto
      have hhi : U2.filter (fun s ↦ ¬ (cAvg_bs σ s ≤ cAvg_bs σ (πℱ s))) = U2_hi := by
        ext s; simp only [U2, U2_hi, Finset.mem_filter, not_le]; tauto
      rw [← hlo, ← hhi, Finset.sum_filter_add_sum_filter_not]
    have h12 := (Finset.sum_filter_add_sum_filter_not U
      (fun s ↦ TauCeti.dyadicCube (π𝒢 s).1 (π𝒢 s).2 ⊆ TauCeti.dyadicCube (πℱ s).1 (πℱ s).2)
      T).symm
    rw [h12, h1_split, h2_split]; ring
  -- Piece 1-hi
  have hP1_hi : (∑ s ∈ U1_hi, T s) ≤
      8 * Dp ^ (2 / p) * Dr' ^ (1 - 2 / p) * Ak ^ (2 / p) * fwS ^ (2 / p) *
        Jh ^ (2 / p) * Jφ ^ (1 - 2 / p) := by
    let fibG := fun G ↦ U1_hi.filter fun s ↦ π𝒢 s = G
    rw [sum_fibers_eq_bs U1_hi 𝒢 π𝒢 (fun s hs ↦ (hπ𝒢 s (Finset.mem_filter.mp hs).1).1)]
    have hfib : ∀ G ∈ 𝒢, (∑ s ∈ fibG G, T s) ≤
        8 * Ak ^ (2 / p) * (∑ s ∈ fibG G, aF s) ^ (1 / r) * (bG G) ^ (1 / r') := by
      intro G hG; have hGU := h𝒢_U hG; have hG_Q₀ := (hU_top G hGU).trans hKM
      have hσG_pos := cAvg_pos_bs hσ hG_Q₀; have hφG_nn := mAvg_nonneg_bs hw hG_Q₀
        (ae_restrict_of_ae_restrict_of_subset (hU_top G hGU) hφw_nn)
      have hterm_s : ∀ s ∈ fibG G, T s ≤
          2 * Ak * (cAvg_bs σ G) ^ (-(p - 1) / r') * mAvg_bs w (fun y ↦ φ y * w y) G *
            ((aF s) ^ (1 / r) * volume.real (TauCeti.dyadicCube s.1 s.2) ^ (1 / r')) := by
        intro s hs; obtain ⟨hs1, hπGs⟩ := Finset.mem_filter.mp hs
        obtain ⟨hsU, -, hσGs⟩ := Finset.mem_filter.mp hs1; rw [hπGs] at hσGs
        have hs_Q₀ := (hU_top s hsU).trans hKM; have hvol_s := vol_real_pos_bs s
        have hσs_pos := cAvg_pos_bs hσ hs_Q₀; have hwts_pos := wt_pos_bs hσ hs_Q₀
        have hσ_mono : (cAvg_bs σ s) ^ (-(p - 1) / r') ≤ (cAvg_bs σ G) ^ (-(p - 1) / r') :=
          Real.rpow_le_rpow_of_nonpos hσG_pos hσGs
            (div_nonpos_iff.mpr (Or.inr ⟨by linarith, hr'0.le⟩))
        have hwt_s_eq : volume.real (TauCeti.dyadicCube s.1 s.2) * (cAvg_bs σ s) ^ (3 - p) =
            (wt_bs σ s) ^ (1 / r) * volume.real (TauCeti.dyadicCube s.1 s.2) ^ (1 / r') *
              (cAvg_bs σ s) ^ (-(p - 1) / r') := by
          rw [← cAvg_mul_vol_bs σ s, Real.mul_rpow hσs_pos.le hvol_s.le]
          have hv : volume.real (TauCeti.dyadicCube s.1 s.2) =
              volume.real (TauCeti.dyadicCube s.1 s.2) ^ (1 / r) *
                volume.real (TauCeti.dyadicCube s.1 s.2) ^ (1 / r') := by
            rw [← Real.rpow_add hvol_s, one_div, one_div, hconj.inv_add_inv_eq_one, Real.rpow_one]
          have hσe : (cAvg_bs σ s) ^ (3 - p) =
              (cAvg_bs σ s) ^ (1 / r) * (cAvg_bs σ s) ^ (-(p - 1) / r') := by
            rw [← Real.rpow_add hσs_pos, h1r]; dsimp [r']; congr 1
            field_simp [hp0.ne', hp2_sub.ne']; ring
          conv_lhs => rw [hv, hσe]
          ring
        have hh_nn_s := mAvg_nonneg_bs hσ hs_Q₀
          (ae_restrict_of_ae_restrict_of_subset (hU_top s hsU) hhσ_nn)
        have hφ_nn_s := mAvg_nonneg_bs hw hs_Q₀
          (ae_restrict_of_ae_restrict_of_subset (hU_top s hsU) hφw_nn)
        have hφ_stop : mAvg_bs w (fun y ↦ φ y * w y) s ≤ 2 * mAvg_bs w (fun y ↦ φ y * w y) G :=
          hπGs ▸ (hπ𝒢 s hsU).2.2.1
        have hh_sq : (mAvg_bs σ (fun y ↦ h y * σ y) s) ^ 2 =
            ((mAvg_bs σ (fun y ↦ h y * σ y) s) ^ p) ^ (1 / r) := by
          rw [← Real.rpow_mul hh_nn_s, h1r, mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
        have h2_1p : (cAvg_bs σ s) ^ 2 * (cAvg_bs σ s) ^ (1 - p) = (cAvg_bs σ s) ^ (3 - p) := by
          rw [← Real.rpow_two, ← Real.rpow_add hσs_pos]; congr 1; ring
        calc T s
            ≤ volume.real (TauCeti.dyadicCube s.1 s.2) * (cAvg_bs σ s) ^ 2 *
                (Ak * (cAvg_bs σ s) ^ (1 - p)) *
                (mAvg_bs σ (fun y ↦ h y * σ y) s) ^ 2 * (2 * mAvg_bs w (fun y ↦ φ y * w y) G) := by
              dsimp only [T, term_bs]; exact mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hws_le_Ak s hsU) (by positivity)) (sq_nonneg _))
                hφ_stop hφ_nn_s (by positivity)
          _ = 2 * Ak * mAvg_bs w (fun y ↦ φ y * w y) G * (volume.real (TauCeti.dyadicCube s.1 s.2) *
                  ((cAvg_bs σ s) ^ 2 * (cAvg_bs σ s) ^ (1 - p))) *
                (mAvg_bs σ (fun y ↦ h y * σ y) s) ^ 2 := by ring
          _ = 2 * Ak * mAvg_bs w (fun y ↦ φ y * w y) G *
                ((wt_bs σ s) ^ (1 / r) * volume.real (TauCeti.dyadicCube s.1 s.2) ^ (1 / r') *
                  (cAvg_bs σ s) ^ (-(p - 1) / r')) *
                ((mAvg_bs σ (fun y ↦ h y * σ y) s) ^ p) ^ (1 / r) := by rw [h2_1p, hwt_s_eq, hh_sq]
          _ ≤ 2 * Ak * mAvg_bs w (fun y ↦ φ y * w y) G *
                ((wt_bs σ s) ^ (1 / r) * volume.real (TauCeti.dyadicCube s.1 s.2) ^ (1 / r') *
                  (cAvg_bs σ G) ^ (-(p - 1) / r')) *
                ((mAvg_bs σ (fun y ↦ h y * σ y) s) ^ p) ^ (1 / r) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hσ_mono (by positivity)) (by positivity))
                (by positivity)
          _ = 2 * Ak * (cAvg_bs σ G) ^ (-(p - 1) / r') * mAvg_bs w (fun y ↦ φ y * w y) G *
                ((aF s) ^ (1 / r) * volume.real (TauCeti.dyadicCube s.1 s.2) ^ (1 / r')) := by
              dsimp only [aF, aF_bs]
              rw [Real.mul_rpow (wt_pos_bs hσ hs_Q₀).le (Real.rpow_nonneg hh_nn_s _)]; ring
      have hvol_fib := sum_vol_le_two_mul_bs hE_meas hE_sub hE_disj hE_sparse G (fibG G)
        (fun s hs ↦ hU_𝒮 (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1) fun s hs ↦ by
          obtain ⟨hs1, hπGs⟩ := Finset.mem_filter.mp hs
          exact hπGs ▸ (hπ𝒢 s (Finset.mem_filter.mp hs1).1).2.1
      have hG_coef : 2 * Ak * (cAvg_bs σ G) ^ (-(p - 1) / r') * mAvg_bs w (fun y ↦ φ y * w y) G *
            (2 * volume.real (TauCeti.dyadicCube G.1 G.2)) ^ (1 / r') ≤
          8 * Ak ^ (2 / p) * (bG G) ^ (1 / r') := by
        have hσG_pos := cAvg_pos_bs hσ hG_Q₀; have hvolG_pos := vol_real_pos_bs G
        have hAk_G : Ak * (cAvg_bs σ G) ^ (-(p - 1)) *
              volume.real (TauCeti.dyadicCube G.1 G.2) ≤ 2 * wt_bs w G := by
          have hlo := (hU_ap' G hGU).1
          have hmul : Ak * (cAvg_bs σ G) ^ (-(p - 1)) ≤
              2 * (cAvg_bs w G * (cAvg_bs σ G) ^ (p - 1)) * (cAvg_bs σ G) ^ (-(p - 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hσG_pos.le _)
          rw [mul_assoc (2 : ℝ), mul_assoc (cAvg_bs w G), ← Real.rpow_add hσG_pos, add_neg_cancel,
            Real.rpow_zero, mul_one] at hmul
          calc Ak * (cAvg_bs σ G) ^ (-(p - 1)) * volume.real (TauCeti.dyadicCube G.1 G.2)
              ≤ (2 * cAvg_bs w G) * volume.real (TauCeti.dyadicCube G.1 G.2) :=
                mul_le_mul_of_nonneg_right hmul hvolG_pos.le
            _ = 2 * wt_bs w G := by rw [mul_assoc, cAvg_mul_vol_bs]
        have hAk_split : Ak = Ak ^ (2 / p) * Ak ^ (1 / r') := by
          rw [← Real.rpow_add hAk, h1r', add_sub_cancel, Real.rpow_one]
        have hpow_le := Real.rpow_le_rpow (by positivity) hAk_G (one_div_nonneg.mpr hr'0.le)
        rw [Real.mul_rpow (by positivity) hvolG_pos.le,
          Real.mul_rpow hAk.le (Real.rpow_nonneg hσG_pos.le _),
          ← Real.rpow_mul hσG_pos.le, show -(p - 1) * (1 / r') = -(p - 1) / r' by ring,
          Real.mul_rpow zero_le_two (wt_pos_bs hw hG_Q₀).le] at hpow_le
        have hφ_pow : mAvg_bs w (fun y ↦ φ y * w y) G =
            ((mAvg_bs w (fun y ↦ φ y * w y) G) ^ r') ^ (1 / r') := by
          rw [← Real.rpow_mul hφG_nn, mul_one_div_cancel hr'0.ne', Real.rpow_one]
        have h2_le : 2 * (2 : ℝ) ^ (1 / r') * (2 : ℝ) ^ (1 / r') ≤ 8 := by
          have hle1 : (2 : ℝ) ^ (1 / r') ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two
              (by rw [h1r']; linarith [div_pos two_pos hp0])).trans_eq (Real.rpow_one 2)
          nlinarith [Real.rpow_nonneg zero_le_two (1 / r')]
        calc 2 * Ak * (cAvg_bs σ G) ^ (-(p - 1) / r') * mAvg_bs w (fun y ↦ φ y * w y) G *
              (2 * volume.real (TauCeti.dyadicCube G.1 G.2)) ^ (1 / r')
            = 2 * (2 : ℝ) ^ (1 / r') * Ak ^ (2 / p) *
                (Ak ^ (1 / r') * (cAvg_bs σ G) ^ (-(p - 1) / r') *
                  volume.real (TauCeti.dyadicCube G.1 G.2) ^ (1 / r')) *
                mAvg_bs w (fun y ↦ φ y * w y) G := by
              rw [Real.mul_rpow zero_le_two hvolG_pos.le]
              conv_lhs => rw [hAk_split]
              ring
          _ ≤ 2 * (2 : ℝ) ^ (1 / r') * Ak ^ (2 / p) *
                ((2 : ℝ) ^ (1 / r') * (wt_bs w G) ^ (1 / r')) * mAvg_bs w (fun y ↦ φ y * w y) G :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hφG_nn
          _ = (2 * (2 : ℝ) ^ (1 / r') * (2 : ℝ) ^ (1 / r')) * Ak ^ (2 / p) * (bG G) ^ (1 / r') := by
              dsimp only [bG, bG_bs]
              rw [Real.mul_rpow (wt_pos_bs hw hG_Q₀).le (Real.rpow_nonneg hφG_nn _), ← hφ_pow]; ring
          _ ≤ 8 * Ak ^ (2 / p) * (bG G) ^ (1 / r') :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le (by positivity))
                (by positivity [hbG_nn G (hU_𝒮 hGU)])
      have hhold_s := holder_sum_le_bs (fibG G) hconj
        (a := aF) (b := fun s ↦ volume.real (TauCeti.dyadicCube s.1 s.2))
        (fun s hs ↦ haF_nn s (hU_𝒮 (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1))
        (fun s _ ↦ (vol_real_pos_bs s).le)
      calc ∑ s ∈ fibG G, T s
          ≤ 2 * Ak * (cAvg_bs σ G) ^ (-(p - 1) / r') * mAvg_bs w (fun y ↦ φ y * w y) G *
              ∑ s ∈ fibG G,
                (aF s) ^ (1 / r) * volume.real (TauCeti.dyadicCube s.1 s.2) ^ (1 / r') :=
            (Finset.sum_le_sum hterm_s).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * Ak * (cAvg_bs σ G) ^ (-(p - 1) / r') * mAvg_bs w (fun y ↦ φ y * w y) G *
              ((∑ s ∈ fibG G, aF s) ^ (1 / r) *
                (2 * volume.real (TauCeti.dyadicCube G.1 G.2)) ^ (1 / r')) := by
            refine mul_le_mul_of_nonneg_left (hhold_s.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Finset.sum_nonneg fun s _ ↦ (vol_real_pos_bs s).le)
                hvol_fib (one_div_nonneg.mpr hr'0.le)) ?_)) (by positivity)
            exact Real.rpow_nonneg (Finset.sum_nonneg fun s hs ↦
              haF_nn s (hU_𝒮 (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)) _
        _ = (2 * Ak * (cAvg_bs σ G) ^ (-(p - 1) / r') * mAvg_bs w (fun y ↦ φ y * w y) G *
              (2 * volume.real (TauCeti.dyadicCube G.1 G.2)) ^ (1 / r')) *
              (∑ s ∈ fibG G, aF s) ^ (1 / r) := by ring
        _ ≤ (8 * Ak ^ (2 / p) * (bG G) ^ (1 / r')) * (∑ s ∈ fibG G, aF s) ^ (1 / r) :=
            mul_le_mul_of_nonneg_right hG_coef (Real.rpow_nonneg (Finset.sum_nonneg fun s hs ↦
              haF_nn s (hU_𝒮 (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)) _)
        _ = 8 * Ak ^ (2 / p) * (∑ s ∈ fibG G, aF s) ^ (1 / r) * (bG G) ^ (1 / r') := by ring
    have hsum_fib_Sh : (∑ G ∈ 𝒢, ∑ s ∈ fibG G, aF s) ≤ fwS * Dp * Jh := by
      rw [← sum_fibers_eq_bs U1_hi 𝒢 π𝒢 (fun s hs ↦ (hπ𝒢 s (Finset.mem_filter.mp hs).1).1)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.filter_subset _ U).trans hU_𝒮) fun s hs _ ↦ haF_nn s hs).trans hSh
    have hhold_G := holder_sum_le_bs 𝒢 hconj (a := fun G ↦ ∑ s ∈ fibG G, aF s) (b := bG)
      (fun G _ ↦ Finset.sum_nonneg fun s hs ↦
        haF_nn s (hU_𝒮 (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1))
      (fun G hG ↦ hbG_nn G (hU_𝒮 (h𝒢_U hG)))
    calc ∑ G ∈ 𝒢, ∑ s ∈ fibG G, T s
        ≤ 8 * Ak ^ (2 / p) * ∑ G ∈ 𝒢, (∑ s ∈ fibG G, aF s) ^ (1 / r) * (bG G) ^ (1 / r') := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun G hG ↦ by simpa only [mul_assoc] using hfib G hG
      _ ≤ 8 * Ak ^ (2 / p) * ((fwS * Dp * Jh) ^ (2 / p) * (Dr' * Jφ) ^ (1 - 2 / p)) := by
          refine mul_le_mul_of_nonneg_left (hhold_G.trans ?_) (by positivity)
          rw [h1r, h1r']; exact mul_le_mul
            (Real.rpow_le_rpow (Finset.sum_nonneg fun G _ ↦ Finset.sum_nonneg fun s hs ↦
              haF_nn s (hU_𝒮 (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1))
              hsum_fib_Sh (by positivity))
            (Real.rpow_le_rpow (Finset.sum_nonneg fun G hG ↦ hbG_nn G (hU_𝒮 (h𝒢_U hG)))
              hMφ (by rw [← h1r']; positivity))
            (Real.rpow_nonneg (Finset.sum_nonneg fun G hG ↦ hbG_nn G (hU_𝒮 (h𝒢_U hG))) _)
            (Real.rpow_nonneg (by positivity) _)
      _ = 8 * Dp ^ (2 / p) * Dr' ^ (1 - 2 / p) * Ak ^ (2 / p) * fwS ^ (2 / p) *
            Jh ^ (2 / p) * Jφ ^ (1 - 2 / p) := by
          rw [Real.mul_rpow (mul_nonneg hfwS_nn hDp_pos.le) hJh_nn,
            Real.mul_rpow hfwS_nn hDp_pos.le, Real.mul_rpow hDr'_pos.le hJφ_nn]
          ring
  -- Piece 1-lo
  have hP1_lo : (∑ s ∈ U1_lo, T s) ≤
      192 * max 1 ((2 : ℝ) ^ (p - 3)) * Dp ^ (2 / p) * Dr' ^ (1 - 2 / p) *
        Ak ^ (2 / p) * fwS ^ (2 / p) * Jh ^ (2 / p) * Jφ ^ (1 - 2 / p) :=
    sum_u1_lo_bs hp2 hKM h𝒮 hE_meas hE_sub hE_disj hE_sparse hw hσ hfwσ hhσ_nn hφw_nn hU_𝒮
      hAk hDp_pos hDr'_pos hJh_nn hJφ_nn hU_ap' hws_le_Ak hℱ_U h𝒢_U hπℱ hπ𝒢 hπℱ_of_sub hMh hMφ
      (U1_in := U1_lo) (fun _ ↦ Finset.mem_filter)
  -- Piece 2-lo
  have hP2_lo : (∑ s ∈ U2_lo, T s) ≤
      8 * Dp ^ (2 / p) * Dr' ^ (1 - 2 / p) * Ak ^ (2 / p) * W_fw ^ (1 - 2 / p) *
        Jh ^ (2 / p) * Jφ ^ (1 - 2 / p) := by
    let fibF := fun F ↦ U2_lo.filter fun s ↦ πℱ s = F
    rw [sum_fibers_eq_bs U2_lo ℱ πℱ (fun s hs ↦ (hπℱ s (Finset.mem_filter.mp hs).1).1)]
    have hfib : ∀ F ∈ ℱ, (∑ s ∈ fibF F, T s) ≤
        8 * Ak ^ (2 / p) * (aF F) ^ (1 / r) * (∑ s ∈ fibF F, bG s) ^ (1 / r') := by
      intro F hF; have hFU := hℱ_U hF
      have hF_Q₀ := (hU_top F hFU).trans hKM; have hσF_pos := cAvg_pos_bs hσ hF_Q₀
      have hhF_nn := mAvg_nonneg_bs hσ hF_Q₀
        (ae_restrict_of_ae_restrict_of_subset (hU_top F hFU) hhσ_nn)
      have hterm_s : ∀ s ∈ fibF F, T s ≤
          4 * Ak ^ (2 / p) * (cAvg_bs σ F) ^ (2 / p) * (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 *
            (volume.real (TauCeti.dyadicCube s.1 s.2) ^ (1 / r) * (bG s) ^ (1 / r')) := by
        intro s hs; obtain ⟨hs1, hπFs⟩ := Finset.mem_filter.mp hs
        obtain ⟨hsU, -, hσsF⟩ := Finset.mem_filter.mp hs1
        rw [hπFs] at hσsF
        have hs_Q₀ := (hU_top s hsU).trans hKM; have hvol_s := vol_real_pos_bs s
        have hws_pos := cAvg_pos_bs hw hs_Q₀; have hσs_pos := cAvg_pos_bs hσ hs_Q₀
        have hh_s_nn := mAvg_nonneg_bs hσ hs_Q₀
          (ae_restrict_of_ae_restrict_of_subset (hU_top s hsU) hhσ_nn)
        have hφ_s_nn := mAvg_nonneg_bs hw hs_Q₀
          (ae_restrict_of_ae_restrict_of_subset (hU_top s hsU) hφw_nn)
        have hh_stop : (mAvg_bs σ (fun y ↦ h y * σ y) s) ^ 2 ≤
            4 * (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 := by
          have := hπFs ▸ (hπℱ s hsU).2.2.1
          calc (mAvg_bs σ (fun y ↦ h y * σ y) s) ^ 2
              ≤ (2 * mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 := pow_le_pow_left₀ hh_s_nn this 2
            _ = 4 * (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 := by ring
        have hwσ_le : (cAvg_bs σ s) ^ 2 * cAvg_bs w s ≤
            Ak ^ (2 / p) * (cAvg_bs σ F) ^ (2 / p) * (cAvg_bs w s) ^ (1 / r') := by
          have hap_pow := Real.rpow_le_rpow (by positivity) (hU_ap' s hsU).2
            (by positivity : 0 ≤ 2 / p)
          rw [Real.mul_rpow hws_pos.le (Real.rpow_nonneg hσs_pos.le _),
            ← Real.rpow_mul hσs_pos.le] at hap_pow
          have hw_split : cAvg_bs w s = (cAvg_bs w s) ^ (2 / p) * (cAvg_bs w s) ^ (1 / r') := by
            rw [← Real.rpow_add hws_pos, h1r', add_sub_cancel, Real.rpow_one]
          have hσ_split : (cAvg_bs σ s) ^ 2 =
              (cAvg_bs σ s) ^ ((p - 1) * (2 / p)) * (cAvg_bs σ s) ^ (2 / p) := by
            rw [← Real.rpow_two, ← Real.rpow_add hσs_pos]; congr 1; field_simp [hp0.ne']; ring
          have hσ_mono := Real.rpow_le_rpow hσs_pos.le hσsF (by positivity : 0 ≤ 2 / p)
          calc (cAvg_bs σ s) ^ 2 * cAvg_bs w s
              = ((cAvg_bs w s) ^ (2 / p) * (cAvg_bs σ s) ^ ((p - 1) * (2 / p))) *
                  (cAvg_bs σ s) ^ (2 / p) * (cAvg_bs w s) ^ (1 / r') := by
                conv_lhs => rw [hw_split, hσ_split]
                ring
            _ ≤ Ak ^ (2 / p) * (cAvg_bs σ F) ^ (2 / p) * (cAvg_bs w s) ^ (1 / r') :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hap_pow hσ_mono (by positivity) (by positivity)) (by positivity)
        have hvol_w : volume.real (TauCeti.dyadicCube s.1 s.2) * (cAvg_bs w s) ^ (1 / r') *
              mAvg_bs w (fun y ↦ φ y * w y) s =
            volume.real (TauCeti.dyadicCube s.1 s.2) ^ (1 / r) * (bG s) ^ (1 / r') := by
          have hv : volume.real (TauCeti.dyadicCube s.1 s.2) =
              volume.real (TauCeti.dyadicCube s.1 s.2) ^ (1 / r) *
                volume.real (TauCeti.dyadicCube s.1 s.2) ^ (1 / r') := by
            rw [← Real.rpow_add hvol_s, one_div, one_div, hconj.inv_add_inv_eq_one, Real.rpow_one]
          have hφ_pow : mAvg_bs w (fun y ↦ φ y * w y) s =
              ((mAvg_bs w (fun y ↦ φ y * w y) s) ^ r') ^ (1 / r') := by
            rw [← Real.rpow_mul hφ_s_nn, mul_one_div_cancel hr'0.ne', Real.rpow_one]
          dsimp only [bG, bG_bs]
          rw [Real.mul_rpow (wt_pos_bs hw hs_Q₀).le (Real.rpow_nonneg hφ_s_nn _), ← hφ_pow,
            ← cAvg_mul_vol_bs w s, Real.mul_rpow hws_pos.le hvol_s.le]
          conv_lhs => rw [hv]
          ring
        calc T s
            ≤ volume.real (TauCeti.dyadicCube s.1 s.2) *
                (Ak ^ (2 / p) * (cAvg_bs σ F) ^ (2 / p) * (cAvg_bs w s) ^ (1 / r')) *
                (4 * (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2) * mAvg_bs w (fun y ↦ φ y * w y) s := by
              dsimp only [T, term_bs]; rw [mul_assoc (volume.real _)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hwσ_le hvol_s.le) hh_stop
                  (sq_nonneg _) (by positivity)) hφ_s_nn
          _ = 4 * Ak ^ (2 / p) * (cAvg_bs σ F) ^ (2 / p) * (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 *
                (volume.real (TauCeti.dyadicCube s.1 s.2) * (cAvg_bs w s) ^ (1 / r') *
                  mAvg_bs w (fun y ↦ φ y * w y) s) := by ring
          _ = 4 * Ak ^ (2 / p) * (cAvg_bs σ F) ^ (2 / p) * (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 *
                (volume.real (TauCeti.dyadicCube s.1 s.2) ^ (1 / r) * (bG s) ^ (1 / r')) := by
              rw [hvol_w]
      have hvol_fib := sum_vol_le_two_mul_bs hE_meas hE_sub hE_disj hE_sparse F (fibF F)
        (fun s hs ↦ hU_𝒮 (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1) fun s hs ↦ by
          obtain ⟨hs1, hπFs⟩ := Finset.mem_filter.mp hs
          exact hπFs ▸ (hπℱ s (Finset.mem_filter.mp hs1).1).2.1
      have hhold_s := holder_sum_le_bs (fibF F) hconj
        (a := fun s ↦ volume.real (TauCeti.dyadicCube s.1 s.2)) (b := bG)
        (fun s _ ↦ (vol_real_pos_bs s).le)
        (fun s hs ↦ hbG_nn s (hU_𝒮 (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1))
      have h2_1r : 4 * (2 : ℝ) ^ (1 / r) ≤ 8 := by
        have hle1 : (2 : ℝ) ^ (1 / r) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two
            (by rw [h1r]; exact ((div_lt_one hp0).mpr hp2).le)).trans_eq (Real.rpow_one 2)
        linarith
      have haF_eq : (cAvg_bs σ F) ^ (2 / p) * volume.real (TauCeti.dyadicCube F.1 F.2) ^ (1 / r) *
            (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 = (aF F) ^ (1 / r) := by
        have hh_sq : (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 =
            ((mAvg_bs σ (fun y ↦ h y * σ y) F) ^ p) ^ (1 / r) := by
          rw [← Real.rpow_mul hhF_nn, h1r, mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
        dsimp only [aF, aF_bs]
        rw [Real.mul_rpow (wt_pos_bs hσ hF_Q₀).le (Real.rpow_nonneg hhF_nn _), ← hh_sq,
          ← cAvg_mul_vol_bs σ F, Real.mul_rpow (cAvg_pos_bs hσ hF_Q₀).le (vol_real_pos_bs F).le,
          ← h1r]
      calc ∑ s ∈ fibF F, T s
          ≤ 4 * Ak ^ (2 / p) * (cAvg_bs σ F) ^ (2 / p) * (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 *
              ∑ s ∈ fibF F,
                volume.real (TauCeti.dyadicCube s.1 s.2) ^ (1 / r) * (bG s) ^ (1 / r') :=
            (Finset.sum_le_sum hterm_s).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * Ak ^ (2 / p) * (cAvg_bs σ F) ^ (2 / p) * (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2 *
              ((2 * volume.real (TauCeti.dyadicCube F.1 F.2)) ^ (1 / r) *
                (∑ s ∈ fibF F, bG s) ^ (1 / r')) := by
            refine mul_le_mul_of_nonneg_left (hhold_s.trans (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (Finset.sum_nonneg fun s _ ↦ (vol_real_pos_bs s).le)
                hvol_fib (one_div_nonneg.mpr hr0.le)) ?_)) (by positivity)
            exact Real.rpow_nonneg (Finset.sum_nonneg fun s hs ↦
              hbG_nn s (hU_𝒮 (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)) _
        _ = (4 * (2 : ℝ) ^ (1 / r)) * Ak ^ (2 / p) *
              ((cAvg_bs σ F) ^ (2 / p) * volume.real (TauCeti.dyadicCube F.1 F.2) ^ (1 / r) *
                (mAvg_bs σ (fun y ↦ h y * σ y) F) ^ 2) *
              (∑ s ∈ fibF F, bG s) ^ (1 / r') := by
            rw [Real.mul_rpow zero_le_two (vol_real_pos_bs F).le]; ring
        _ ≤ 8 * Ak ^ (2 / p) * (aF F) ^ (1 / r) * (∑ s ∈ fibF F, bG s) ^ (1 / r') := by
            rw [haF_eq]; exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_1r (by positivity))
                (by positivity [haF_nn F (hU_𝒮 hFU)]))
              (Real.rpow_nonneg (Finset.sum_nonneg fun s hs ↦
                hbG_nn s (hU_𝒮 (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)) _)
    have hsum_fib_Sφ : (∑ F ∈ ℱ, ∑ s ∈ fibF F, bG s) ≤ W_fw * Dr' * Jφ := by
      rw [← sum_fibers_eq_bs U2_lo ℱ πℱ (fun s hs ↦ (hπℱ s (Finset.mem_filter.mp hs).1).1)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.filter_subset _ U).trans hU_𝒮) fun s hs _ ↦ hbG_nn s hs).trans hSφ
    have hhold_F := holder_sum_le_bs ℱ hconj (a := aF) (b := fun F ↦ ∑ s ∈ fibF F, bG s)
      (fun F hF ↦ haF_nn F (hU_𝒮 (hℱ_U hF)))
      (fun F _ ↦ Finset.sum_nonneg fun s hs ↦
        hbG_nn s (hU_𝒮 (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1))
    calc ∑ F ∈ ℱ, ∑ s ∈ fibF F, T s
        ≤ 8 * Ak ^ (2 / p) * ∑ F ∈ ℱ, (aF F) ^ (1 / r) * (∑ s ∈ fibF F, bG s) ^ (1 / r') := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun F hF ↦ by simpa only [mul_assoc] using hfib F hF
      _ ≤ 8 * Ak ^ (2 / p) * ((Dp * Jh) ^ (2 / p) * (W_fw * Dr' * Jφ) ^ (1 - 2 / p)) := by
          refine mul_le_mul_of_nonneg_left (hhold_F.trans ?_) (by positivity)
          rw [h1r, h1r']; exact mul_le_mul
            (Real.rpow_le_rpow (Finset.sum_nonneg fun F hF ↦ haF_nn F (hU_𝒮 (hℱ_U hF)))
              hMh (by positivity))
            (Real.rpow_le_rpow (Finset.sum_nonneg fun F _ ↦ Finset.sum_nonneg fun s hs ↦
              hbG_nn s (hU_𝒮 (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1))
              hsum_fib_Sφ (by rw [← h1r']; positivity))
            (Real.rpow_nonneg (Finset.sum_nonneg fun F _ ↦ Finset.sum_nonneg fun s hs ↦
              hbG_nn s (hU_𝒮 (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)) _)
            (Real.rpow_nonneg (by positivity) _)
      _ = 8 * Dp ^ (2 / p) * Dr' ^ (1 - 2 / p) * Ak ^ (2 / p) * W_fw ^ (1 - 2 / p) *
            Jh ^ (2 / p) * Jφ ^ (1 - 2 / p) := by
          rw [Real.mul_rpow hDp_pos.le hJh_nn, Real.mul_rpow (mul_nonneg hW_nn hDr'_pos.le) hJφ_nn,
            Real.mul_rpow hW_nn hDr'_pos.le]; ring
  -- Piece 2-hi
  have hP2_hi : (∑ s ∈ U2_hi, T s) ≤
      128 * (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹ * Dp ^ (2 / p) * Dr' ^ (1 - 2 / p) *
        Ak ^ (2 / p) * W_fw ^ (1 - 2 / p) * Jh ^ (2 / p) * Jφ ^ (1 - 2 / p) :=
    sum_u2_hi_bs hp2 hKM h𝒮 hE_meas hE_sub hE_disj hE_sparse hw hσ hfww hhσ_nn hφw_nn hU_𝒮
      hAk hDp_pos hDr'_pos hJh_nn hJφ_nn hU_ap' hws_le_Ak hℱ_U h𝒢_U hπℱ hπ𝒢 hπ𝒢_of_sub
      hFG_of_not_GF hMh hMφ (U2_in := U2_hi) (fun _ ↦ Finset.mem_filter)
  rw [hsplit_4]
  have hm1 : (1 : ℝ) ≤ max 1 ((2 : ℝ) ^ (p - 3)) := le_max_left _ _
  have hinv_ge1 : (1 : ℝ) ≤ (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹ := by
    have hq_lt1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp2_sub)
    have h1_sub_le : 1 - (2 : ℝ) ^ (-(p - 2)) ≤ 1 := by
      linarith [Real.rpow_pos_of_pos two_pos (-(p - 2))]
    exact (one_le_inv₀ (sub_pos.mpr hq_lt1)).mpr h1_sub_le
  have hcommon_nn : 0 ≤ Dp ^ (2 / p) * Dr' ^ (1 - 2 / p) * Ak ^ (2 / p) *
      Jh ^ (2 / p) * Jφ ^ (1 - 2 / p) := by positivity
  have hfwS_rpow_nn : 0 ≤ fwS ^ (2 / p) := Real.rpow_nonneg hfwS_nn _
  have hW_rpow_nn : 0 ≤ W_fw ^ (1 - 2 / p) := Real.rpow_nonneg hW_nn _
  have hC_nn : 0 ≤ 200 * max 1 ((2 : ℝ) ^ (p - 3)) + 136 * (1 - (2 : ℝ) ^ (-(p - 2)))⁻¹ := by
    linarith
  nlinarith [mul_nonneg hC_nn (mul_nonneg hcommon_nn hW_rpow_nn),
    mul_nonneg hC_nn (mul_nonneg hcommon_nn hfwS_rpow_nn),
    mul_le_mul_of_nonneg_right hm1 (mul_nonneg hcommon_nn hfwS_rpow_nn),
    mul_le_mul_of_nonneg_right hinv_ge1 (mul_nonneg hcommon_nn hW_rpow_nn)]

end BilinearShell

end MeasureTheory
