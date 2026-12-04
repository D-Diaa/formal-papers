module

public import PaperLib.Analysis.FractionalPrimitiveEquations.KatoPonce

import PaperLib.Analysis.FractionalPrimitiveEquations.KatoPonce.PeriodicParaproduct
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Periodic Kato–Ponce Fractional Leibniz Inequality on $\mathbb{T}$

Complete proof under standard Lean axioms of the Kenig–Ponce–Vega / Grafakos–Oh / Bourgain–Li
periodic Kato–Ponce
fractional Leibniz inequality on the one-dimensional unit torus $\mathbb{T} = \mathbb{R}/\mathbb{Z}$
(`UnitAddCircle`) for every order $s > 0$ and every admissible exponent tuple
`[IsKatoPonceExponents r p₁ q₁ p₂ q₂]`.

## Proof outline

1. **Trigonometric polynomial density and automatic $L^2(\mathbb{T})$ regularity**: show via
   `span_fourierLp_closure_eq_top` and $L^u$–$L^{u'}$ duality that Fourier coefficients determine
   $L^u(\mathbb{T})$ functions for $1 < u < \infty$, deduce $f \in L^2(\mathbb{T})$ from
   $f \in L^p(\mathbb{T}) \cap \mathcal{D}(\Lambda_h^s)$ ($p > 1$, $s > 0$), and prove
   $S_N f \to f$ in $L^2(\mathbb{T})$ by Parseval's identity and dominated convergence.
2. **Finite Bony paraproduct assembly**: combine the uniform low-high, high-low, low-diagonal,
   and high-high bounds from `PeriodicParaproduct` and pass $N \to \infty$ against any finite
   trigonometric polynomial $h$.
3. **Density and $L^r$–$L^{r'}$ duality**: extend the pairing estimate from finite trigonometric
   polynomials to all bounded test functions via density in $L^{\max(2, r')}(\mathbb{T})$, and
   conclude via `AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le`.

## Main declarations

- `kenigPonceVega_periodic_katoPonce_leibniz_proof`: pure-proof under standard Lean axioms of
  `PeriodicKatoPonceLeibnizAt Set.univ s r p₁ q₁ p₂ q₂` for every $s > 0$ and
  `[IsKatoPonceExponents r p₁ q₁ p₂ q₂]`.
-/

@[expose] public section

namespace FractionalPrimitiveEquations

open MeasureTheory AddCircle Filter Set
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace FourierTransform SchwartzMap Topology

private lemma volume_eq_haar_kp :
    (volume : Measure UnitAddCircle) = (haarAddCircle : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma eLpNorm_ofReal_eq (f : UnitAddCircle → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x : UnitAddCircle ↦ (f x : ℂ)) p volume = eLpNorm f p volume := by
  by_cases hf : AEStronglyMeasurable f volume
  · exact eLpNorm_congr_eNorm_ae (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hf) hf
      (Eventually.of_forall fun x ↦ by simp [eNorm_eq_nnNorm])
  · have hfC : ¬ AEStronglyMeasurable (fun x : UnitAddCircle ↦ (f x : ℂ)) volume := fun h ↦
      hf (Complex.reCLM.continuous.comp_aestronglyMeasurable h)
    rw [eLpNorm_of_not_aestronglyMeasurable hf, eLpNorm_of_not_aestronglyMeasurable hfC]

private lemma memLp_ofReal_iff (f : UnitAddCircle → ℝ) (p : ℝ≥0∞) :
    MemLp (fun x : UnitAddCircle ↦ (f x : ℂ)) p volume ↔ MemLp f p volume := by
  simp only [memLp_iff, eLpNorm_ofReal_eq]

private lemma one_lt_of_inv_add_inv_eq {p q r : ℝ≥0∞} (hr : 1 < r)
    (hinv : r⁻¹ = p⁻¹ + q⁻¹) : 1 < p := by
  have hinv_lt : p⁻¹ < 1 := by
    have hle : p⁻¹ ≤ r⁻¹ := hinv ▸ le_self_add
    exact lt_of_le_of_lt hle (ENNReal.inv_lt_one.mpr hr)
  exact ENNReal.inv_lt_one.mp hinv_lt

private lemma one_lt_conjExponent {r : ℝ≥0∞} (hr_top : r ≠ ∞) :
    1 < r.conjExponent := by
  rw [ENNReal.conjExponent]
  have hsub_top : r - 1 ≠ ∞ := ENNReal.sub_ne_top hr_top
  have hpos : 0 < (r - 1)⁻¹ := ENNReal.inv_pos.mpr hsub_top
  exact ENNReal.lt_add_right ENNReal.one_ne_top hpos.ne'

private lemma conjExponent_ne_top {r : ℝ≥0∞} (hr1 : 1 < r) : r.conjExponent ≠ ∞ := by
  rw [ENNReal.conjExponent]
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr1).ne'⟩

/-! ### Trigonometric Polynomial Density in $L^v(\mathbb{T})$ -/

private lemma coeFn_finset_sum_smul_fourierLp {v : ℝ≥0∞} [Fact (1 ≤ v)]
    (F : Finset ℤ) (c : ℤ → ℂ) :
    ((∑ n ∈ F, c n • fourierLp (T := 1) v n : Lp ℂ v (haarAddCircle : Measure UnitAddCircle)) :
        UnitAddCircle → ℂ) =ᵐ[haarAddCircle] trigPoly F c := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show trigPoly ∅ c = 0 by ext x; simp [trigPoly_apply]]
    exact Lp.coeFn_zero ℂ v (haarAddCircle : Measure UnitAddCircle)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hadd := Lp.coeFn_add (c a • fourierLp (T := 1) v a) (∑ n ∈ s, c n • fourierLp (T := 1) v n)
    have hsmul := Lp.coeFn_smul (c a) (fourierLp (T := 1) v a)
    have hfour := coeFn_fourierLp (T := 1) v a
    filter_upwards [hadd, hsmul, hfour, ih] with x h1 h2 h3 h4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, trigPoly_apply,
      Finset.sum_insert ha] at h1 h2 h4 ⊢
    rw [h1, h2, h3, h4]

private lemma exists_trigPoly_eLpNorm_sub_lt {v : ℝ≥0∞} (hv1 : 1 ≤ v) (hv_top : v ≠ ∞)
    {g : UnitAddCircle → ℂ} (hg : MemLp g v volume) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (F : Finset ℤ) (c : ℤ → ℂ), eLpNorm (g - trigPoly F c) v volume < ε := by
  rw [volume_eq_haar_kp] at hg ⊢
  have hvFact : Fact (1 ≤ v) := ⟨hv1⟩
  set gLp : Lp ℂ v (haarAddCircle : Measure UnitAddCircle) := hg.toLp g
  have hdense : (Submodule.span ℂ (Set.range (@fourierLp 1 _ v hvFact))).topologicalClosure = ⊤ :=
    @span_fourierLp_closure_eq_top 1 _ v hvFact hv_top
  have hmem : gLp ∈ closure (Submodule.span ℂ (Set.range (@fourierLp 1 _ v hvFact)) :
      Set (Lp ℂ v (haarAddCircle : Measure UnitAddCircle))) := by
    have htop :
        gLp ∈ (Submodule.span ℂ (Set.range (@fourierLp 1 _ v hvFact))).topologicalClosure := by
      rw [hdense]; trivial
    exact htop
  set η : ℝ≥0∞ := min 1 ε
  have hη_pos : 0 < η := lt_min zero_lt_one hε
  have hη_ne_top : η ≠ ∞ := ((min_le_left 1 ε).trans_lt ENNReal.one_lt_top).ne
  set δ : ℝ := η.toReal / 2
  have hδ_pos : 0 < δ := half_pos (ENNReal.toReal_pos hη_pos.ne' hη_ne_top)
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨pLp, hp_mem, hdist⟩ := hmem δ hδ_pos
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hp_mem
  obtain ⟨c, rfl⟩ := hp_mem
  refine ⟨c.support, fun n ↦ c n, ?_⟩
  have hcoe : ((gLp - c.sum fun n a ↦ a • @fourierLp 1 _ v hvFact n :
      Lp ℂ v (haarAddCircle : Measure UnitAddCircle)) : UnitAddCircle → ℂ) =ᵐ[haarAddCircle]
      g - trigPoly c.support (fun n ↦ c n) := by
    have hsub := Lp.coeFn_sub gLp (c.sum fun n a ↦ a • @fourierLp 1 _ v hvFact n)
    have hsum : ((c.sum fun n a ↦ a • @fourierLp 1 _ v hvFact n :
        Lp ℂ v (haarAddCircle : Measure UnitAddCircle)) : UnitAddCircle → ℂ) =ᵐ[haarAddCircle]
        trigPoly c.support (fun n ↦ c n) := by
      rw [Finsupp.sum]
      exact @coeFn_finset_sum_smul_fourierLp v hvFact c.support (fun n ↦ c n)
    filter_upwards [hsub, hg.coeFn_toLp, hsum] with x h1 h2 h3
    simp only [Pi.sub_apply] at h1 ⊢
    rw [h1, h2, h3]
  rw [← eLpNorm_congr_ae hcoe]
  have hnorm_eq : eLpNorm ((gLp - c.sum fun n a ↦ a • @fourierLp 1 _ v hvFact n :
      Lp ℂ v (haarAddCircle : Measure UnitAddCircle)) : UnitAddCircle → ℂ) v haarAddCircle =
      ENNReal.ofReal ‖gLp - c.sum fun n a ↦ a • @fourierLp 1 _ v hvFact n‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [hnorm_eq, ← dist_eq_norm]
  calc ENNReal.ofReal (dist gLp (c.sum fun n a ↦ a • @fourierLp 1 _ v hvFact n))
      ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hdist.le
    _ < ENNReal.ofReal η.toReal :=
        ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hη_pos.ne' hη_ne_top) |>.mpr
          (half_lt_self (ENNReal.toReal_pos hη_pos.ne' hη_ne_top))
    _ = η := ENNReal.ofReal_toReal hη_ne_top
    _ ≤ ε := min_le_right 1 ε

/-! ### Fourier Uniqueness, Automatic $L^2(\mathbb{T})$ Membership, and Low-Pass Convergence -/

private lemma ae_eq_zero_of_fourierCoeff_eq_zero {u : ℝ≥0∞} (hu1 : 1 < u) (hu_top : u ≠ ∞)
    {d : UnitAddCircle → ℂ} (hd : MemLp d u volume)
    (hcoeff : ∀ k : ℤ, fourierCoeff (T := 1) d k = 0) :
    d =ᵐ[volume] 0 := by
  have hu0 : u ≠ 0 := (zero_lt_one.trans hu1).ne'
  set u' : ℝ≥0∞ := u.conjExponent
  have huu' : ENNReal.HolderConjugate u u' := ENNReal.HolderConjugate.conjExponent hu1.le
  have hu'1 : 1 < u' := one_lt_conjExponent hu_top
  have hu'_top : u' ≠ ∞ := conjExponent_ne_top hu1
  have hdu_ne_top : eLpNorm d u volume ≠ ∞ := hd.ne
  have hint_d : Integrable d volume := hd.integrable hu1.le
  have hzero : eLpNorm d u volume ≤ 0 := by
    refine hd.aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le
      (𝕜 := ℂ) (q' := u') hu_top ?_
    intro g _ _ _ hg_top
    rw [zero_mul, nonpos_iff_eq_zero]
    by_contra hne
    have hpos : 0 < ‖∫ x : UnitAddCircle, ⟪d x, g x⟫_ℂ‖ₑ := pos_iff_ne_zero.mpr hne
    have hg_u' : MemLp g u' volume := by
      rw [volume_eq_haar_kp] at hg_top ⊢
      exact hg_top.mono_exponent le_top
    set D : ℝ≥0∞ := eLpNorm d u volume + 1
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one le_add_self
    have hD_top : D ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hdu_ne_top, ENNReal.one_ne_top⟩
    set ε : ℝ≥0∞ := ‖∫ x : UnitAddCircle, ⟪d x, g x⟫_ℂ‖ₑ / (2 * D)
    have hε_pos : 0 < ε := by
      refine ENNReal.div_pos hpos.ne' (ENNReal.mul_ne_top (by norm_num) hD_top)
    obtain ⟨F, c, hP⟩ := exists_trigPoly_eLpNorm_sub_lt hu'1.le hu'_top hg_u' hε_pos
    have hP_zero : ∫ x : UnitAddCircle, ⟪d x, trigPoly F c x⟫_ℂ = 0 := by
      have hre : (fun x : UnitAddCircle ↦ ⟪d x, trigPoly F c x⟫_ℂ) =
          fun x ↦ ∑ n ∈ F, c n * (conj (d x) * fourier (T := 1) n x) := by
        ext x
        simp only [trigPoly_apply, RCLike.inner_apply', Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hre, integral_finsetSum]
      · refine Finset.sum_eq_zero fun n _ ↦ ?_
        rw [integral_const_mul]
        have hconj : ∫ x : UnitAddCircle, conj (d x) * fourier (T := 1) n x =
            conj (fourierCoeff (T := 1) d n) := by
          rw [fourierCoeff, ← volume_eq_haar_kp, ← integral_conj]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          simp [smul_eq_mul, mul_comm]
        rw [hconj, hcoeff n, map_zero, mul_zero]
      · intro n _
        have hcont : Continuous (fun x : UnitAddCircle ↦ c n * fourier (T := 1) n x) :=
          continuous_const.mul (fourier (T := 1) n).continuous
        rcases isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn with ⟨M, hM⟩
        have hconj_int : Integrable (fun x : UnitAddCircle ↦ conj (d x)) volume :=
          (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hint_d
        have hmul := hconj_int.bdd_mul hcont.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ hM x (mem_univ x))
        exact hmul.congr (Eventually.of_forall fun x ↦ by ring)
    have hint_g : Integrable (fun x : UnitAddCircle ↦ ⟪d x, g x⟫_ℂ) volume := by
      have h1 := hd.aestronglyMeasurable.inner (𝕜 := ℂ) hg_u'.aestronglyMeasurable
      have hbd : eLpNorm (fun x : UnitAddCircle ↦ ⟪d x, g x⟫_ℂ) 1 volume ≤
          eLpNorm d u volume * eLpNorm g u' volume := by
        calc eLpNorm (fun x : UnitAddCircle ↦ ⟪d x, g x⟫_ℂ) 1 volume
            = ∫⁻ x : UnitAddCircle, ‖⟪d x, g x⟫_ℂ‖ₑ :=
              eLpNorm_one_eq_lintegral_eNorm h1
          _ ≤ ∫⁻ x : UnitAddCircle, ‖d x‖ₑ * ‖g x‖ₑ := by
              refine lintegral_mono fun x ↦ ?_
              rw [RCLike.inner_apply', eNorm_mul]
              exact mul_le_mul' (by rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]) le_rfl
          _ = eLpNorm ((fun x ↦ ‖d x‖ₑ) * (fun x ↦ ‖g x‖ₑ)) 1 volume := by
              rw [eLpNorm_one_eq_lintegral_eNorm
                (hd.aestronglyMeasurable.eNorm.mul
                  hg_u'.aestronglyMeasurable.eNorm).aestronglyMeasurable]
              simp [Pi.mul_apply, eNorm_eq_self]
          _ ≤ eLpNorm (fun x ↦ ‖d x‖ₑ) u volume * eLpNorm (fun x ↦ ‖g x‖ₑ) u' volume :=
              eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos (hpqr := huu') zero_lt_one
          _ = eLpNorm d u volume * eLpNorm g u' volume := by
              rw [eLpNorm_eNorm _ hd.aestronglyMeasurable,
                eLpNorm_eNorm _ hg_u'.aestronglyMeasurable]
      exact memLp_one_iff_integrable.mp (lt_of_le_of_lt hbd (ENNReal.mul_lt_top hd hg_u'))
    have hint_P : Integrable (fun x : UnitAddCircle ↦ ⟪d x, trigPoly F c x⟫_ℂ) volume := by
      have hcont := continuous_trigPoly F c
      rcases isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn with ⟨M, hM⟩
      have hconj_int : Integrable (fun x : UnitAddCircle ↦ conj (d x)) volume :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hint_d
      have hmul := hconj_int.bdd_mul hcont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hM x (mem_univ x))
      exact hmul.congr (Eventually.of_forall fun x ↦ by simp [mul_comm])
    have hsplit : ∫ x : UnitAddCircle, ⟪d x, g x⟫_ℂ =
        ∫ x : UnitAddCircle, ⟪d x, (g - trigPoly F c) x⟫_ℂ := by
      have heq : (fun x : UnitAddCircle ↦ ⟪d x, (g - trigPoly F c) x⟫_ℂ) =
          fun x ↦ ⟪d x, g x⟫_ℂ - ⟪d x, trigPoly F c x⟫_ℂ := by
        ext x; rw [Pi.sub_apply, inner_sub_right]
      rw [heq, integral_sub hint_g hint_P, hP_zero, sub_zero]
    have hle : ‖∫ x : UnitAddCircle, ⟪d x, g x⟫_ℂ‖ₑ ≤ eLpNorm d u volume * ε := by
      rw [hsplit]
      calc ‖∫ x : UnitAddCircle, ⟪d x, (g - trigPoly F c) x⟫_ℂ‖ₑ
          ≤ ∫⁻ x : UnitAddCircle, ‖⟪d x, (g - trigPoly F c) x⟫_ℂ‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ x : UnitAddCircle, ‖d x‖ₑ * ‖(g - trigPoly F c) x‖ₑ := by
            refine lintegral_mono fun x ↦ ?_
            rw [RCLike.inner_apply', eNorm_mul]
            exact mul_le_mul' (by rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]) le_rfl
        _ = eLpNorm ((fun x ↦ ‖d x‖ₑ) * (fun x ↦ ‖(g - trigPoly F c) x‖ₑ)) 1 volume := by
            rw [eLpNorm_one_eq_lintegral_eNorm
              (hd.aestronglyMeasurable.eNorm.mul
                (hg_u'.sub (memLp_trigPoly F c u')).aestronglyMeasurable.eNorm
                ).aestronglyMeasurable]
            simp [Pi.mul_apply, eNorm_eq_self]
        _ ≤ eLpNorm (fun x ↦ ‖d x‖ₑ) u volume *
              eLpNorm (fun x ↦ ‖(g - trigPoly F c) x‖ₑ) u' volume :=
            eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos (hpqr := huu') zero_lt_one
        _ = eLpNorm d u volume * eLpNorm (g - trigPoly F c) u' volume := by
            rw [eLpNorm_eNorm _ hd.aestronglyMeasurable,
              eLpNorm_eNorm _ (hg_u'.sub (memLp_trigPoly F c u')).aestronglyMeasurable]
        _ ≤ eLpNorm d u volume * ε := mul_le_mul' le_rfl hP.le
    have hlt : eLpNorm d u volume * ε < ‖∫ x : UnitAddCircle, ⟪d x, g x⟫_ℂ‖ₑ := by
      have hhalf : D * ε = ‖∫ x : UnitAddCircle, ⟪d x, g x⟫_ℂ‖ₑ / 2 := by
        simp only [ε]
        rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl (by norm_num)),
          ← mul_assoc, mul_left_comm D, ENNReal.mul_inv_cancel hD_pos.ne' hD_top, mul_one,
          ENNReal.div_eq_inv_mul]
      calc eLpNorm d u volume * ε
          ≤ D * ε := mul_le_mul' le_self_add le_rfl
        _ = ‖∫ x : UnitAddCircle, ⟪d x, g x⟫_ℂ‖ₑ / 2 := hhalf
        _ < ‖∫ x : UnitAddCircle, ⟪d x, g x⟫_ℂ‖ₑ :=
            ENNReal.half_lt_self hpos.ne' eNorm_ne_top
    exact not_lt_of_ge hle hlt
  exact (eLpNorm_eq_zero_iff hu0).mp (nonpos_iff_eq_zero.mp hzero)

private lemma memLp_two_of_memLp_of_memCircleMultiplierDomain_fracLaplacian {s : ℝ} (hs : 0 < s)
    {p : ℝ≥0∞} (hp : 1 < p) {f : UnitAddCircle → ℝ} (hf : MemLp f p volume)
    (hdom : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) f) :
    MemLp f 2 volume := by
  have hℓ2 : MemCircleMultiplierDomain (fun _ : ℤ ↦ (1 : ℂ)) f := by
    rw [memCircleMultiplierDomain_iff,
      memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hdom ⊢
    have hzero_sum : Summable (fun k : ℤ ↦
        if k = 0 then ‖circleFourierCoeff f 0‖ ^ (2 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        rw [Finset.mem_singleton] at hk; simp [hk]
    refine (hzero_sum.add hdom).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    simp only [ENNReal.toReal_ofNat, one_mul]
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [↓reduceIte, le_add_iff_nonneg_right]; positivity
    · simp only [hk, ↓reduceIte, zero_add]
      have hbase : 1 ≤ 2 * Real.pi * |(k : ℝ)| := by
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
        nlinarith [Real.two_le_pi]
      have hge1 : 1 ≤ fracLaplacianSymbol s k := by
        rw [fracLaplacianSymbol_apply]
        exact Real.one_le_rpow hbase hs.le
      have hnorm : ‖circleFourierCoeff f k‖ ≤
          ‖(fracLaplacianSymbol s k : ℂ) * circleFourierCoeff f k‖ := by
        rw [norm_mul, Complex.norm_of_nonneg (fracLaplacianSymbol_nonneg s k)]
        exact le_mul_of_one_le_left (norm_nonneg _) hge1
      exact Real.rpow_le_rpow (norm_nonneg _) hnorm (by norm_num)
  set f₂ : UnitAddCircle → ℝ := circleMultiplier (fun _ ↦ (1 : ℂ)) f
  have hf₂_2 : MemLp f₂ 2 volume := memLp_circleMultiplier_two _ f
  have hcoeff_eq : ∀ k : ℤ, circleFourierCoeff f₂ k = circleFourierCoeff f k := fun k ↦ by
    simpa using circleFourierCoeff_circleMultiplier (fun _ ↦ by simp) hℓ2 k
  set u : ℝ≥0∞ := min p 2
  have hu1 : 1 < u := lt_min hp (by norm_num)
  have hu_top : u ≠ ∞ := ((min_le_right p 2).trans_lt ENNReal.ofNat_lt_top).ne
  have hf_u : MemLp (fun x : UnitAddCircle ↦ (f x : ℂ)) u volume := by
    rw [memLp_ofReal_iff, volume_eq_haar_kp]
    have hhaar : MemLp f p haarAddCircle := by rwa [← volume_eq_haar_kp]
    exact hhaar.mono_exponent (min_le_left p 2)
  have hf₂_u : MemLp (fun x : UnitAddCircle ↦ (f₂ x : ℂ)) u volume := by
    rw [memLp_ofReal_iff, volume_eq_haar_kp]
    have hhaar : MemLp f₂ 2 haarAddCircle := by rwa [← volume_eq_haar_kp]
    exact hhaar.mono_exponent (min_le_right p 2)
  have hd_u : MemLp (fun x : UnitAddCircle ↦ (f x : ℂ) - (f₂ x : ℂ)) u volume := hf_u.sub hf₂_u
  have hd_coeff : ∀ k : ℤ,
      fourierCoeff (T := 1) (fun x : UnitAddCircle ↦ (f x : ℂ) - (f₂ x : ℂ)) k = 0 := fun k ↦ by
    have hf1 : Integrable (fun x : UnitAddCircle ↦ (f x : ℂ)) haarAddCircle := by
      rw [← volume_eq_haar_kp]; exact hf_u.integrable hu1.le
    have hf₂1 : Integrable (fun x : UnitAddCircle ↦ (f₂ x : ℂ)) haarAddCircle := by
      rw [← volume_eq_haar_kp]; exact hf₂_u.integrable hu1.le
    have hsub : (fun x : UnitAddCircle ↦ (f x : ℂ) - (f₂ x : ℂ)) =
        (fun x ↦ (f x : ℂ)) + fun x ↦ (-1 : ℂ) * (f₂ x : ℂ) := by
      ext x; simp only [Pi.add_apply]; ring
    rw [hsub, congr_fun (fourierCoeff.add hf1 (hf₂1.const_mul (-1))) k, Pi.add_apply,
      fourierCoeff.const_mul, ← circleFourierCoeff_def, ← circleFourierCoeff_def, hcoeff_eq k]
    ring
  have hae : (fun x : UnitAddCircle ↦ (f x : ℂ) - (f₂ x : ℂ)) =ᵐ[volume] 0 :=
    ae_eq_zero_of_fourierCoeff_eq_zero hu1 hu_top hd_u hd_coeff
  have hf_eq : f =ᵐ[volume] f₂ := hae.mono fun x hx ↦
    Complex.ofReal_injective (sub_eq_zero.mp hx)
  exact hf₂_2.ae_eq hf_eq.symm

private lemma tendsto_eLpNorm_dyadicLowPass_sub_two {u : UnitAddCircle → ℂ}
    (hu : MemLp u 2 volume) :
    Tendsto (fun N : ℕ ↦
        (eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) u - u) 2 volume).toReal)
      atTop (𝓝 0) := by
  rw [volume_eq_haar_kp] at hu ⊢
  set uLp : Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle) := hu.toLp u
  have hsum_u : Summable (fun k : ℤ ↦ ‖fourierCoeff (T := 1) u k‖ ^ 2) := by
    have hparse := (hasSum_sq_fourierCoeff uLp).summable
    have hcongr : (fun k : ℤ ↦ ‖fourierCoeff (T := 1) (uLp : UnitAddCircle → ℂ) k‖ ^ 2) =
        fun k ↦ ‖fourierCoeff (T := 1) u k‖ ^ 2 := by
      ext k; rw [fourierCoeff_congr_ae hu.coeFn_toLp]
    rwa [hcongr] at hparse
  have hsq_eq : ∀ N : ℕ,
      (eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) u - u) 2 haarAddCircle).toReal ^ 2 =
        ∑' k : ℤ, ‖dyadicLowPassSymbol N (k : ℝ) - 1‖ ^ 2 * ‖fourierCoeff (T := 1) u k‖ ^ 2 := by
    intro N
    have hSN : MemLp (periodicSchwartzOp (dyadicLowPassSymbol N) u) 2 haarAddCircle := by
      rw [← volume_eq_haar_kp]; exact memLp_periodicSchwartzOp _ u 2
    have hdiff : MemLp (periodicSchwartzOp (dyadicLowPassSymbol N) u - u) 2 haarAddCircle :=
      hSN.sub hu
    set dLp : Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle) := hdiff.toLp _
    have hnorm_sq : (eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) u - u) 2
        haarAddCircle).toReal ^ 2 = ∫ x : UnitAddCircle, ‖dLp x‖ ^ 2 ∂haarAddCircle := by
      have h1 : (eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) u - u) 2
          haarAddCircle).toReal = lpNorm (dLp : UnitAddCircle → ℂ) 2 haarAddCircle := by
        rw [lpNorm, eLpNorm_congr_ae hdiff.coeFn_toLp]
      rw [h1, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable dLp), ENNReal.toReal_ofNat, ← Real.rpow_natCast _ 2,
        Nat.cast_ofNat, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
        inv_mul_cancel₀ two_ne_zero, Real.rpow_one]
      simp_rw [Real.rpow_two]
    rw [hnorm_sq, ← tsum_sq_fourierCoeff dLp]
    refine tsum_congr fun k ↦ ?_
    rw [fourierCoeff_congr_ae hdiff.coeFn_toLp]
    have hsub : periodicSchwartzOp (dyadicLowPassSymbol N) u - u =
        periodicSchwartzOp (dyadicLowPassSymbol N) u + fun x ↦ (-1 : ℂ) * u x := by
      ext x; simp [sub_eq_add_neg]
    rw [hsub, congr_fun (fourierCoeff.add (hSN.integrable one_le_two)
      ((hu.integrable one_le_two).const_mul (-1))) k, Pi.add_apply,
      fourierCoeff_periodicSchwartzOp, fourierCoeff.const_mul]
    have hfac : dyadicLowPassSymbol N (k : ℝ) * fourierCoeff (T := 1) u k +
        (-1 : ℂ) * fourierCoeff (T := 1) u k =
        (dyadicLowPassSymbol N (k : ℝ) - 1) * fourierCoeff (T := 1) u k := by ring
    rw [hfac, norm_mul, mul_pow]
  have htsum_tend : Tendsto (fun N : ℕ ↦
      ∑' k : ℤ, ‖dyadicLowPassSymbol N (k : ℝ) - 1‖ ^ 2 * ‖fourierCoeff (T := 1) u k‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑' _ : ℤ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_tsum_of_dominated_convergence (hsum_u.mul_left 4) (fun k ↦ ?_)
      (Eventually.of_forall fun N k ↦ ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_dyadicLowPassSymbol_eq_one (k : ℝ)] with N hN
      simp [hN]
    · rw [Real.norm_of_nonneg (by positivity)]
      have hle2 : ‖dyadicLowPassSymbol N (k : ℝ) - 1‖ ≤ 2 := by
        calc ‖dyadicLowPassSymbol N (k : ℝ) - 1‖
            ≤ ‖dyadicLowPassSymbol N (k : ℝ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (norm_dyadicLowPassSymbol_le_one N (k : ℝ)) (by simp)
          _ = 2 := by norm_num
      have hnn := norm_nonneg (dyadicLowPassSymbol N (k : ℝ) - 1)
      have hsq : ‖dyadicLowPassSymbol N (k : ℝ) - 1‖ ^ 2 ≤ 4 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htsum_tend
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun N ↦ ?_
  simp only [Function.comp_apply, ← hsq_eq N, Real.sqrt_sq ENNReal.toReal_nonneg]

private lemma tendsto_integral_dyadicLowPass_mul {f g : UnitAddCircle → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    {φ : UnitAddCircle → ℂ} (hφ : Continuous φ) :
    Tendsto (fun N : ℕ ↦
        ∫ x : UnitAddCircle,
          (periodicSchwartzOp (dyadicLowPassSymbol N) f x *
            periodicSchwartzOp (dyadicLowPassSymbol N) g x) * φ x)
      atTop (𝓝 (∫ x : UnitAddCircle, (f x * g x) * φ x)) := by
  rcases isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn with ⟨M, hM⟩
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (mem_univ _))
  have hfg1 : Integrable (fun x : UnitAddCircle ↦ (f x * g x) * φ x) volume := by
    have hfg : Integrable (fun x : UnitAddCircle ↦ f x * g x) volume := by
      have hmul : MemLp (f * g) 1 volume := hf.mul hg
      exact memLp_one_iff_integrable.mp hmul
    exact (hfg.bdd_mul hφ.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hM x (mem_univ x))).congr
      (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hSN_f := tendsto_eLpNorm_dyadicLowPass_sub_two hf
  have hSN_g := tendsto_eLpNorm_dyadicLowPass_sub_two hg
  have hSN_g_bd : ∀ N : ℕ,
      (eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) g) 2 volume).toReal ≤
        (eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) g - g) 2 volume).toReal +
          (eLpNorm g 2 volume).toReal := fun N ↦ by
    have hadd : periodicSchwartzOp (dyadicLowPassSymbol N) g =
        (periodicSchwartzOp (dyadicLowPassSymbol N) g - g) + g := by ext x; simp
    have h1 : eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) g) 2 volume ≤
        eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) g - g) 2 volume +
          eLpNorm g 2 volume := by
      conv_lhs => rw [hadd]
      exact eLpNorm_add_le one_le_two
    have hne1 : eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) g - g) 2 volume ≠ ∞ :=
      ((memLp_periodicSchwartzOp _ g 2).sub hg).ne
    have hne2 : eLpNorm g 2 volume ≠ ∞ := hg.ne
    calc (eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) g) 2 volume).toReal
        ≤ (eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) g - g) 2 volume +
            eLpNorm g 2 volume).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) h1
      _ = _ := ENNReal.toReal_add hne1 hne2
  have hrhs : Tendsto (fun N : ℕ ↦
      M * ((eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) f - f) 2 volume).toReal *
            ((eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) g - g) 2 volume).toReal +
              (eLpNorm g 2 volume).toReal) +
          (eLpNorm f 2 volume).toReal *
            (eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) g - g) 2 volume).toReal))
      atTop (𝓝 0) := by
    have hlim : M * (0 * (0 + (eLpNorm g 2 volume).toReal) +
        (eLpNorm f 2 volume).toReal * 0) = 0 := by ring
    rw [← hlim]
    exact (tendsto_const_nhds (x := M)).mul
      ((hSN_f.mul (hSN_g.add (tendsto_const_nhds (x := (eLpNorm g 2 volume).toReal)))).add
        ((tendsto_const_nhds (x := (eLpNorm f 2 volume).toReal)).mul hSN_g))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hrhs
  have hSN_int : Integrable (fun x : UnitAddCircle ↦
      (periodicSchwartzOp (dyadicLowPassSymbol N) f x *
        periodicSchwartzOp (dyadicLowPassSymbol N) g x) * φ x) volume :=
    (((continuous_periodicSchwartzOp _ f).mul (continuous_periodicSchwartzOp _ g)).mul hφ
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_sub hSN_int hfg1]
  have hL2_mul : ∀ {a b : UnitAddCircle → ℂ}, MemLp a 2 volume → MemLp b 2 volume →
      ∫⁻ x : UnitAddCircle, ‖a x‖ₑ * ‖b x‖ₑ ≤ eLpNorm a 2 volume * eLpNorm b 2 volume := by
    intro a b ha hb
    calc ∫⁻ x : UnitAddCircle, ‖a x‖ₑ * ‖b x‖ₑ
        = eLpNorm ((fun x ↦ ‖a x‖ₑ) * (fun x ↦ ‖b x‖ₑ)) 1 volume := by
          rw [eLpNorm_one_eq_lintegral_eNorm
            (ha.aestronglyMeasurable.eNorm.mul hb.aestronglyMeasurable.eNorm).aestronglyMeasurable]
          simp [Pi.mul_apply, eNorm_eq_self]
      _ ≤ eLpNorm (fun x ↦ ‖a x‖ₑ) 2 volume * eLpNorm (fun x ↦ ‖b x‖ₑ) 2 volume :=
          eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos zero_lt_one
      _ = eLpNorm a 2 volume * eLpNorm b 2 volume := by
          rw [eLpNorm_eNorm _ ha.aestronglyMeasurable, eLpNorm_eNorm _ hb.aestronglyMeasurable]
  have hdf : MemLp (periodicSchwartzOp (dyadicLowPassSymbol N) f - f) 2 volume :=
    (memLp_periodicSchwartzOp _ f 2).sub hf
  have hdg : MemLp (periodicSchwartzOp (dyadicLowPassSymbol N) g - g) 2 volume :=
    (memLp_periodicSchwartzOp _ g 2).sub hg
  have hSg : MemLp (periodicSchwartzOp (dyadicLowPassSymbol N) g) 2 volume :=
    memLp_periodicSchwartzOp _ g 2
  have henorm : ‖∫ x : UnitAddCircle,
      ((periodicSchwartzOp (dyadicLowPassSymbol N) f x *
          periodicSchwartzOp (dyadicLowPassSymbol N) g x) * φ x - (f x * g x) * φ x)‖ₑ ≤
      ENNReal.ofReal M *
        (eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) f - f) 2 volume *
            eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) g) 2 volume +
          eLpNorm f 2 volume *
            eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) g - g) 2 volume) := by
    calc ‖∫ x : UnitAddCircle,
            ((periodicSchwartzOp (dyadicLowPassSymbol N) f x *
                periodicSchwartzOp (dyadicLowPassSymbol N) g x) * φ x -
              (f x * g x) * φ x)‖ₑ
        ≤ ∫⁻ x : UnitAddCircle,
            ‖(periodicSchwartzOp (dyadicLowPassSymbol N) f x *
                periodicSchwartzOp (dyadicLowPassSymbol N) g x) * φ x -
              (f x * g x) * φ x‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x : UnitAddCircle,
            ENNReal.ofReal M *
              (‖(periodicSchwartzOp (dyadicLowPassSymbol N) f - f) x‖ₑ *
                  ‖periodicSchwartzOp (dyadicLowPassSymbol N) g x‖ₑ +
                ‖f x‖ₑ * ‖(periodicSchwartzOp (dyadicLowPassSymbol N) g - g) x‖ₑ) := by
          refine lintegral_mono fun x ↦ ?_
          have halg : (periodicSchwartzOp (dyadicLowPassSymbol N) f x *
                periodicSchwartzOp (dyadicLowPassSymbol N) g x) * φ x - (f x * g x) * φ x =
              φ x * ((periodicSchwartzOp (dyadicLowPassSymbol N) f - f) x *
                  periodicSchwartzOp (dyadicLowPassSymbol N) g x +
                f x * (periodicSchwartzOp (dyadicLowPassSymbol N) g - g) x) := by
            simp only [Pi.sub_apply]; ring
          rw [halg, eNorm_mul]
          refine mul_le_mul' ?_ ?_
          · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM x (mem_univ x))
          · exact (eNorm_add_le _ _).trans
              (add_le_add (by rw [eNorm_mul]) (by rw [eNorm_mul]))
      _ = ENNReal.ofReal M *
            ((∫⁻ x : UnitAddCircle,
                ‖(periodicSchwartzOp (dyadicLowPassSymbol N) f - f) x‖ₑ *
                  ‖periodicSchwartzOp (dyadicLowPassSymbol N) g x‖ₑ) +
              ∫⁻ x : UnitAddCircle,
                ‖f x‖ₑ * ‖(periodicSchwartzOp (dyadicLowPassSymbol N) g - g) x‖ₑ) := by
          have hmeas1 : AEMeasurable (fun x : UnitAddCircle ↦
              ‖(periodicSchwartzOp (dyadicLowPassSymbol N) f - f) x‖ₑ *
                ‖periodicSchwartzOp (dyadicLowPassSymbol N) g x‖ₑ) volume :=
            hdf.aestronglyMeasurable.eNorm.mul hSg.aestronglyMeasurable.eNorm
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hmeas1]
      _ ≤ ENNReal.ofReal M *
            (eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) f - f) 2 volume *
                eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) g) 2 volume +
              eLpNorm f 2 volume *
                eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) g - g) 2 volume) := by
          gcongr
          · exact hL2_mul hdf hSg
          · exact hL2_mul hf hdg
  have hfin : ENNReal.ofReal M *
      (eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) f - f) 2 volume *
          eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) g) 2 volume +
        eLpNorm f 2 volume *
          eLpNorm (periodicSchwartzOp (dyadicLowPassSymbol N) g - g) 2 volume) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hdf.ne hSg.ne, ENNReal.mul_ne_top hf.ne hdg.ne⟩)
  have hreal := ENNReal.toReal_mono hfin henorm
  rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nn,
    ENNReal.toReal_add (ENNReal.mul_ne_top hdf.ne hSg.ne) (ENNReal.mul_ne_top hf.ne hdg.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hSN_g_bd N) ENNReal.toReal_nonneg) le_rfl) hM_nn)

private lemma integral_inner_circleFracLaplacian_trigPoly {s : ℝ}
    {u : UnitAddCircle → ℝ} (hu : Integrable u volume)
    (hdom : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) u)
    (F : Finset ℤ) (c : ℤ → ℂ) :
    ∫ x : UnitAddCircle, ⟪(circleFracLaplacian s u x : ℂ), trigPoly F c x⟫_ℂ =
      ∫ x : UnitAddCircle, (u x : ℂ) * trigPolyFracLaplacian s F c x := by
  have huC : Integrable (fun x : UnitAddCircle ↦ (u x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hu
  have hLuC : Integrable (fun x : UnitAddCircle ↦ (circleFracLaplacian s u x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp ((memLp_circleMultiplier_two _ u).integrable one_le_two)
  have hLHS : ∫ x : UnitAddCircle, ⟪(circleFracLaplacian s u x : ℂ), trigPoly F c x⟫_ℂ =
      ∑ n ∈ F, c n * circleFourierCoeff (circleFracLaplacian s u) (-n) := by
    have hre : (fun x : UnitAddCircle ↦ ⟪(circleFracLaplacian s u x : ℂ), trigPoly F c x⟫_ℂ) =
        fun x ↦ ∑ n ∈ F, c n * (fourier (T := 1) (-(-n)) x * (circleFracLaplacian s u x : ℂ)) := by
      ext x
      simp only [trigPoly_apply, RCLike.inner_apply', Complex.conj_ofReal, Finset.mul_sum, neg_neg]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hre, integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [integral_const_mul, volume_eq_haar_kp]
      rfl
    · intro n _
      have hcont : Continuous (fun x : UnitAddCircle ↦ c n * fourier (T := 1) (-(-n)) x) :=
        continuous_const.mul (fourier (-(-n))).continuous
      rcases isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn with ⟨M, hM⟩
      exact (hLuC.bdd_mul hcont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hM x (mem_univ x))).congr
        (Eventually.of_forall fun x ↦ by ring)
  have hRHS : ∫ x : UnitAddCircle, (u x : ℂ) * trigPolyFracLaplacian s F c x =
      ∑ n ∈ F, ((fracLaplacianSymbol s n : ℂ) * c n) * circleFourierCoeff u (-n) := by
    have hre : (fun x : UnitAddCircle ↦ (u x : ℂ) * trigPolyFracLaplacian s F c x) =
        fun x ↦ ∑ n ∈ F, ((fracLaplacianSymbol s n : ℂ) * c n) *
          (fourier (T := 1) (-(-n)) x * (u x : ℂ)) := by
      ext x
      simp only [trigPolyFracLaplacian_apply, Finset.mul_sum, neg_neg]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hre, integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [integral_const_mul, volume_eq_haar_kp]
      rfl
    · intro n _
      have hcont : Continuous (fun x : UnitAddCircle ↦
          ((fracLaplacianSymbol s n : ℂ) * c n) * fourier (T := 1) (-(-n)) x) :=
        continuous_const.mul (fourier (-(-n))).continuous
      rcases isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn with ⟨M, hM⟩
      exact (huC.bdd_mul hcont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hM x (mem_univ x))).congr
        (Eventually.of_forall fun x ↦ by ring)
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [circleFracLaplacian_def,
    circleFourierCoeff_circleMultiplier (fracLaplacianSymbol_conj_symm s) hdom (-n),
    fracLaplacianSymbol_neg]
  ring

/-! ### Finite Bony Paraproduct Decomposition -/

private lemma bony_paraproduct_decomp {N : ℕ} (hN : 3 ≤ N) (f g : UnitAddCircle → ℂ)
    (x : UnitAddCircle) :
    periodicSchwartzOp (dyadicLowPassSymbol N) f x *
      periodicSchwartzOp (dyadicLowPassSymbol N) g x =
    (∑ m ∈ Finset.range (N - 2),
      periodicSchwartzOp (dyadicLowPassSymbol m) f x *
        periodicSchwartzOp (dyadicBlockSymbol (m + 3)) g x) +
    (∑ m ∈ Finset.range (N - 2),
      periodicSchwartzOp (dyadicLowPassSymbol m) g x *
        periodicSchwartzOp (dyadicBlockSymbol (m + 3)) f x) +
    periodicSchwartzOp (dyadicBlockSymbol 0) f x *
      periodicSchwartzOp (dyadicBlockSymbol 0) g x +
    (∑ b ∈ Finset.range 2,
      periodicSchwartzOp (dyadicBlockSymbol 0) f x *
        periodicSchwartzOp (dyadicBlockSymbol (b + 1)) g x) +
    (∑ b ∈ Finset.range 2,
      periodicSchwartzOp (dyadicBlockSymbol 0) g x *
        periodicSchwartzOp (dyadicBlockSymbol (b + 1)) f x) +
    (∑ a ∈ Finset.range N,
      ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
        periodicSchwartzOp (dyadicBlockSymbol (a + 1)) f x *
          periodicSchwartzOp (dyadicBlockSymbol (b + 1)) g x) := by
  have hS : ∀ (K : ℕ) (u : UnitAddCircle → ℂ),
      periodicSchwartzOp (dyadicLowPassSymbol K) u x =
        ∑ j ∈ Finset.range (K + 1), periodicSchwartzOp (dyadicBlockSymbol j) u x := fun K u ↦ by
    have hsym : dyadicLowPassSymbol K = ∑ j ∈ Finset.range (K + 1), dyadicBlockSymbol j := by
      ext ξ
      rw [sum_apply, sum_dyadicBlockSymbol_range]
    rw [hsym, periodicSchwartzOp_sum_symbol]
  set α : ℕ → ℂ := fun j ↦ periodicSchwartzOp (dyadicBlockSymbol j) f x
  set β : ℕ → ℂ := fun k ↦ periodicSchwartzOp (dyadicBlockSymbol k) g x
  have hLHS : periodicSchwartzOp (dyadicLowPassSymbol N) f x *
        periodicSchwartzOp (dyadicLowPassSymbol N) g x =
      ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), α j * β k := by
    rw [hS N f, hS N g, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  have hLH : ∑ m ∈ Finset.range (N - 2),
        periodicSchwartzOp (dyadicLowPassSymbol m) f x * β (m + 3) =
      ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if j + 3 ≤ k then α j * β k else 0 := by
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.range (N + 1),
        (∑ j ∈ Finset.range (N + 1), if j + 3 ≤ k then α j * β k else 0) =
          if 3 ≤ k then (∑ j ∈ Finset.range (k - 2), α j) * β k else 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      split_ifs with hk3
      · rw [Finset.sum_mul, ← Finset.sum_filter]
        have hfilt : (Finset.range (N + 1)).filter (fun j ↦ j + 3 ≤ k) =
            Finset.range (k - 2) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
      · refine Finset.sum_eq_zero fun j _ ↦ by
          have hnot : ¬ j + 3 ≤ k := by omega
          simp [hnot]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hfilt_k : (Finset.range (N + 1)).filter (fun k ↦ 3 ≤ k) =
        (Finset.range (N - 2)).image (· + 3) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hk1, hk2⟩; exact ⟨k - 3, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hfilt_k, Finset.sum_image fun _ _ _ _ hab ↦ by omega]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hS m f, show m + 3 - 2 = m + 1 by omega]
  have hHL : ∑ m ∈ Finset.range (N - 2),
        periodicSchwartzOp (dyadicLowPassSymbol m) g x * α (m + 3) =
      ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if k + 3 ≤ j then α j * β k else 0 := by
    have hinner : ∀ j ∈ Finset.range (N + 1),
        (∑ k ∈ Finset.range (N + 1), if k + 3 ≤ j then α j * β k else 0) =
          if 3 ≤ j then (∑ k ∈ Finset.range (j - 2), β k) * α j else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      split_ifs with hj3
      · rw [Finset.sum_mul, ← Finset.sum_filter]
        have hfilt : (Finset.range (N + 1)).filter (fun k ↦ k + 3 ≤ j) =
            Finset.range (j - 2) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      · refine Finset.sum_eq_zero fun k _ ↦ by
          have hnot : ¬ k + 3 ≤ j := by omega
          simp [hnot]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hfilt_j : (Finset.range (N + 1)).filter (fun j ↦ 3 ≤ j) =
        (Finset.range (N - 2)).image (· + 3) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hj1, hj2⟩; exact ⟨j - 3, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hfilt_j, Finset.sum_image fun _ _ _ _ hab ↦ by omega]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hS m g, show m + 3 - 2 = m + 1 by omega]
  have hdiag : ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        (if ¬(j + 3 ≤ k) ∧ ¬(k + 3 ≤ j) then α j * β k else 0) =
      α 0 * β 0 +
      (∑ b ∈ Finset.range 2, α 0 * β (b + 1)) +
      (∑ b ∈ Finset.range 2, β 0 * α (b + 1)) +
      ∑ a ∈ Finset.range N,
        ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
          α (a + 1) * β (b + 1) := by
    rw [Finset.sum_range_succ' _ N]
    have hj0 : ∑ k ∈ Finset.range (N + 1),
        (if ¬(0 + 3 ≤ k) ∧ ¬(k + 3 ≤ 0) then α 0 * β k else 0) =
        α 0 * β 0 + ∑ b ∈ Finset.range 2, α 0 * β (b + 1) := by
      rw [Finset.sum_range_succ' _ N]
      have h0 : (if ¬(0 + 3 ≤ 0) ∧ ¬(0 + 3 ≤ 0) then α 0 * β 0 else 0) = α 0 * β 0 := by simp
      rw [h0, add_comm]
      congr 1
      have hsub : Finset.range 2 ⊆ Finset.range N := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Finset.mem_range] at hb
        have hcond : ¬(0 + 3 ≤ b + 1) ∧ ¬(b + 1 + 3 ≤ 0) := by omega
        simp [hcond]
      · intro b _ hb
        rw [Finset.mem_range] at hb
        have hle : 2 ≤ b := by omega
        simp [hle]
    have hsucc : ∑ a ∈ Finset.range N, ∑ k ∈ Finset.range (N + 1),
        (if ¬(a + 1 + 3 ≤ k) ∧ ¬(k + 3 ≤ a + 1) then α (a + 1) * β k else 0) =
        (∑ b ∈ Finset.range 2, β 0 * α (b + 1)) +
        ∑ a ∈ Finset.range N,
          ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
            α (a + 1) * β (b + 1) := by
      have hsplit : ∀ a ∈ Finset.range N,
          ∑ k ∈ Finset.range (N + 1),
            (if ¬(a + 1 + 3 ≤ k) ∧ ¬(k + 3 ≤ a + 1) then α (a + 1) * β k else 0) =
          (if a < 2 then β 0 * α (a + 1) else 0) +
          ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
            α (a + 1) * β (b + 1) := fun a _ ↦ by
        rw [Finset.sum_range_succ' _ N, add_comm]
        congr 1
        · split_ifs <;> first | omega | ring
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          split_ifs <;> first | omega | rfl
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      congr 1
      have hsub : Finset.range 2 ⊆ Finset.range N := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Finset.mem_range] at hb; simp [hb]
      · intro b _ hb
        rw [Finset.mem_range] at hb; simp [hb]
    rw [hj0, hsucc]; ring
  rw [hLHS, hLH, hHL]
  have hpart : ∀ j k : ℕ, α j * β k =
      (if j + 3 ≤ k then α j * β k else 0) +
      (if k + 3 ≤ j then α j * β k else 0) +
      (if ¬(j + 3 ≤ k) ∧ ¬(k + 3 ≤ j) then α j * β k else 0) := fun j k ↦ by
    split_ifs <;> first | omega | ring
  calc ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), α j * β k
      = ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          ((if j + 3 ≤ k then α j * β k else 0) +
           (if k + 3 ≤ j then α j * β k else 0) +
           (if ¬(j + 3 ≤ k) ∧ ¬(k + 3 ≤ j) then α j * β k else 0)) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hpart j k
    _ = (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          if j + 3 ≤ k then α j * β k else 0) +
        (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          if k + 3 ≤ j then α j * β k else 0) +
        (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          if ¬(j + 3 ≤ k) ∧ ¬(k + 3 ≤ j) then α j * β k else 0) := by
        simp_rw [Finset.sum_add_distrib]
    _ = _ := by rw [hdiag]; ring

/-! ### Main Periodic Kato–Ponce Fractional Leibniz Theorem -/

/-- Pure-proof under standard Lean axioms of the Kenig–Ponce–Vega / Grafakos–Oh / Bourgain–Li
periodic Kato–Ponce
fractional Leibniz inequality on `UnitAddCircle` for every order $s > 0$ and every admissible
exponent tuple `[IsKatoPonceExponents r p₁ q₁ p₂ q₂]`. -/
theorem kenigPonceVega_periodic_katoPonce_leibniz_proof {s : ℝ} {r p₁ q₁ p₂ q₂ : ℝ≥0∞}
    [IsKatoPonceExponents r p₁ q₁ p₂ q₂] (hs : 0 < s) :
    PeriodicKatoPonceLeibnizAt Set.univ s r p₁ q₁ p₂ q₂ := by
  have hr1 : 1 < r := IsKatoPonceExponents.one_lt_target (p₁ := p₁) (q₁ := q₁) (p₂ := p₂) (q₂ := q₂)
  have hr_top : r ≠ ∞ :=
    (IsKatoPonceExponents.target_lt_top (p₁ := p₁) (q₁ := q₁) (p₂ := p₂) (q₂ := q₂)).ne
  have hq₁1 : 1 < q₁ :=
    IsKatoPonceExponents.one_lt_first_right (r := r) (p₁ := p₁) (p₂ := p₂) (q₂ := q₂)
  have hq₁_top : q₁ ≠ ∞ :=
    (IsKatoPonceExponents.first_right_lt_top (r := r) (p₁ := p₁) (p₂ := p₂) (q₂ := q₂)).ne
  have hp₂1 : 1 < p₂ :=
    IsKatoPonceExponents.one_lt_second_left (r := r) (p₁ := p₁) (q₁ := q₁) (q₂ := q₂)
  have hp₂_top : p₂ ≠ ∞ :=
    (IsKatoPonceExponents.second_left_lt_top (r := r) (p₁ := p₁) (q₁ := q₁) (q₂ := q₂)).ne
  have hinv1 : r⁻¹ = p₁⁻¹ + q₁⁻¹ := IsKatoPonceExponents.inv_eq_first (p₂ := p₂) (q₂ := q₂)
  have hinv2 : r⁻¹ = p₂⁻¹ + q₂⁻¹ := IsKatoPonceExponents.inv_eq_second (p₁ := p₁) (q₁ := q₁)
  have hp₁1 : 1 < p₁ := one_lt_of_inv_add_inv_eq hr1 hinv1
  have hq₂1 : 1 < q₂ := one_lt_of_inv_add_inv_eq hr1 (by rw [add_comm]; exact hinv2)
  have hHT1 : ENNReal.HolderTriple p₁ q₁ r :=
    IsKatoPonceExponents.holderTriple_first (p₂ := p₂) (q₂ := q₂)
  have hHT2 : ENNReal.HolderTriple q₂ p₂ r :=
    (IsKatoPonceExponents.holderTriple_second (p₁ := p₁) (q₁ := q₁)).symm
  set r' : ℝ≥0∞ := r.conjExponent
  have hrr' : ENNReal.HolderConjugate r r' := ENNReal.HolderConjugate.conjExponent hr1.le
  have hr'1 : 1 < r' := one_lt_conjExponent hr_top
  have hr'_top : r' ≠ ∞ := conjExponent_ne_top hr1
  obtain ⟨C₁, hC₁⟩ := @exists_lowHigh_pairing_le s hs r p₁ q₁ r' hHT1 hrr'
    hr1 hp₁1 hq₁1 hq₁_top hr'1 hr'_top
  obtain ⟨C₂, hC₂⟩ := @exists_lowHigh_pairing_le s hs r q₂ p₂ r' hHT2 hrr'
    hr1 hq₂1 hp₂1 hp₂_top hr'1 hr'_top
  obtain ⟨C₃, hC₃⟩ := @exists_zero_low_pairing_le s hs r p₁ q₁ r' hHT1 hrr'
    hr1 hp₁1 hq₁1 hr'1
  obtain ⟨C₄, hC₄⟩ := @exists_zero_low_pairing_le s hs r q₂ p₂ r' hHT2 hrr'
    hr1 hq₂1 hp₂1 hr'1
  obtain ⟨C₅, hC₅⟩ := @exists_highHigh_pairing_le s hs r p₁ q₁ r' hHT1 hrr'
    hr1 hp₁1 hq₁1 hq₁_top hr'1 hr'_top
  set C_tot : ℝ≥0 := C₁ + C₂ + C₃ + C₄ + C₅ + 1
  have hC_pos : 0 < (C_tot : ℝ) := by
    have : (1 : ℝ) ≤ (C_tot : ℝ) := by
      simp only [C_tot, NNReal.coe_add, NNReal.coe_one]
      linarith [C₁.coe_nonneg, C₂.coe_nonneg, C₃.coe_nonneg, C₄.coe_nonneg, C₅.coe_nonneg]
    linarith
  rw [periodicKatoPonceLeibnizAt_iff]
  refine ⟨(C_tot : ℝ), hC_pos, fun f _ g _ hfp₁ hdomf hgq₂ hdomg hLgq₁ hLfp₂ hdomfg ↦ ?_⟩
  have hf2 : MemLp f 2 volume :=
    memLp_two_of_memLp_of_memCircleMultiplierDomain_fracLaplacian hs hp₁1 hfp₁ hdomf
  have hg2 : MemLp g 2 volume :=
    memLp_two_of_memLp_of_memCircleMultiplierDomain_fracLaplacian hs hq₂1 hgq₂ hdomg
  have hfg_int : Integrable (f * g) volume := memLp_one_iff_integrable.mp (hf2.mul hg2)
  set B : ℝ≥0∞ := (C_tot : ℝ≥0∞) *
    (eLpNorm f p₁ volume * eLpNorm (circleFracLaplacian s g) q₁ volume +
      eLpNorm (circleFracLaplacian s f) p₂ volume * eLpNorm g q₂ volume)
  have hB_lt_top : B < ∞ := by
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr ?_)
    exact ⟨ENNReal.mul_lt_top hfp₁ hLgq₁, ENNReal.mul_lt_top hLfp₂ hgq₂⟩
  have htrig_bd : ∀ (F : Finset ℤ) (c : ℤ → ℂ),
      ‖∫ x : UnitAddCircle, ⟪(circleFracLaplacian s (f * g) x : ℂ), trigPoly F c x⟫_ℂ‖ₑ ≤
        B * eLpNorm (trigPoly F c) r' volume := by
    intro F c
    rw [integral_inner_circleFracLaplacian_trigPoly hfg_int hdomfg F c]
    set fC : UnitAddCircle → ℂ := fun x ↦ (f x : ℂ)
    set gC : UnitAddCircle → ℂ := fun x ↦ (g x : ℂ)
    set Lh : UnitAddCircle → ℂ := trigPolyFracLaplacian s F c
    have hfC2 : MemLp fC 2 volume := (memLp_ofReal_iff f 2).mpr hf2
    have hgC2 : MemLp gC 2 volume := (memLp_ofReal_iff g 2).mpr hg2
    have htend := tendsto_integral_dyadicLowPass_mul hfC2 hgC2
      (continuous_trigPolyFracLaplacian s F c)
    have htend_enorm : Tendsto (fun N : ℕ ↦
        ‖∫ x : UnitAddCircle,
          (periodicSchwartzOp (dyadicLowPassSymbol N) fC x *
            periodicSchwartzOp (dyadicLowPassSymbol N) gC x) * Lh x‖ₑ)
        atTop (𝓝 ‖∫ x : UnitAddCircle, (fC x * gC x) * Lh x‖ₑ) :=
      (continuous_eNorm.tendsto _).comp htend
    have hN_bd : ∀ᶠ N : ℕ in atTop,
        ‖∫ x : UnitAddCircle,
          (periodicSchwartzOp (dyadicLowPassSymbol N) fC x *
            periodicSchwartzOp (dyadicLowPassSymbol N) gC x) * Lh x‖ₑ ≤
          B * eLpNorm (trigPoly F c) r' volume := by
      refine eventually_atTop.mpr ⟨3, fun N hN ↦ ?_⟩
      have hdecomp : (fun x : UnitAddCircle ↦
          (periodicSchwartzOp (dyadicLowPassSymbol N) fC x *
            periodicSchwartzOp (dyadicLowPassSymbol N) gC x) * Lh x) =
          fun x ↦
            (∑ m ∈ Finset.range (N - 2),
              (periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
                periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) * Lh x) +
            (∑ m ∈ Finset.range (N - 2),
              (periodicSchwartzOp (dyadicLowPassSymbol m) gC x *
                periodicSchwartzOp (dyadicBlockSymbol (m + 3)) fC x) * Lh x) +
            (periodicSchwartzOp (dyadicBlockSymbol 0) fC x *
              periodicSchwartzOp (dyadicBlockSymbol 0) gC x) * Lh x +
            (∑ b ∈ Finset.range 2,
              (periodicSchwartzOp (dyadicBlockSymbol 0) fC x *
                periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) * Lh x) +
            (∑ b ∈ Finset.range 2,
              (periodicSchwartzOp (dyadicBlockSymbol 0) gC x *
                periodicSchwartzOp (dyadicBlockSymbol (b + 1)) fC x) * Lh x) +
            (∑ a ∈ Finset.range N,
              ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
                (periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
                  periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) * Lh x) := by
        ext x
        rw [bony_paraproduct_decomp hN fC gC x]
        simp only [add_mul, Finset.sum_mul]
      have hint_cont : ∀ {ψ : UnitAddCircle → ℂ}, Continuous ψ → Integrable ψ volume :=
        fun hψ ↦ hψ.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hI_eq : ∫ x : UnitAddCircle,
            (periodicSchwartzOp (dyadicLowPassSymbol N) fC x *
              periodicSchwartzOp (dyadicLowPassSymbol N) gC x) * Lh x =
          (∑ m ∈ Finset.range (N - 2), ∫ x : UnitAddCircle,
            (periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
              periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) * Lh x) +
          (∑ m ∈ Finset.range (N - 2), ∫ x : UnitAddCircle,
            (periodicSchwartzOp (dyadicLowPassSymbol m) gC x *
              periodicSchwartzOp (dyadicBlockSymbol (m + 3)) fC x) * Lh x) +
          (∫ x : UnitAddCircle,
            (periodicSchwartzOp (dyadicBlockSymbol 0) fC x *
              periodicSchwartzOp (dyadicBlockSymbol 0) gC x) * Lh x) +
          (∑ b ∈ Finset.range 2, ∫ x : UnitAddCircle,
            (periodicSchwartzOp (dyadicBlockSymbol 0) fC x *
              periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) * Lh x) +
          (∑ b ∈ Finset.range 2, ∫ x : UnitAddCircle,
            (periodicSchwartzOp (dyadicBlockSymbol 0) gC x *
              periodicSchwartzOp (dyadicBlockSymbol (b + 1)) fC x) * Lh x) +
          (∑ a ∈ Finset.range N,
            ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
              ∫ x : UnitAddCircle,
                (periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
                  periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) * Lh x) := by
        rw [hdecomp]
        have hLh_cont : Continuous Lh := continuous_trigPolyFracLaplacian s F c
        set F1 : UnitAddCircle → ℂ := fun x ↦ ∑ m ∈ Finset.range (N - 2),
            (periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
              periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) * Lh x
        set F2 : UnitAddCircle → ℂ := fun x ↦ ∑ m ∈ Finset.range (N - 2),
            (periodicSchwartzOp (dyadicLowPassSymbol m) gC x *
              periodicSchwartzOp (dyadicBlockSymbol (m + 3)) fC x) * Lh x
        set F3 : UnitAddCircle → ℂ := fun x ↦
            (periodicSchwartzOp (dyadicBlockSymbol 0) fC x *
              periodicSchwartzOp (dyadicBlockSymbol 0) gC x) * Lh x
        set F4 : UnitAddCircle → ℂ := fun x ↦ ∑ b ∈ Finset.range 2,
            (periodicSchwartzOp (dyadicBlockSymbol 0) fC x *
              periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) * Lh x
        set F5 : UnitAddCircle → ℂ := fun x ↦ ∑ b ∈ Finset.range 2,
            (periodicSchwartzOp (dyadicBlockSymbol 0) gC x *
              periodicSchwartzOp (dyadicBlockSymbol (b + 1)) fC x) * Lh x
        set F6 : UnitAddCircle → ℂ := fun x ↦ ∑ a ∈ Finset.range N,
            ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
              (periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
                periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) * Lh x
        have hi1 : Integrable F1 volume := hint_cont (continuous_finsetSum _ fun _ _ ↦
          ((continuous_periodicSchwartzOp _ fC).mul (continuous_periodicSchwartzOp _ gC)).mul
            hLh_cont)
        have hi2 : Integrable F2 volume := hint_cont (continuous_finsetSum _ fun _ _ ↦
          ((continuous_periodicSchwartzOp _ gC).mul (continuous_periodicSchwartzOp _ fC)).mul
            hLh_cont)
        have hi3 : Integrable F3 volume := hint_cont
          (((continuous_periodicSchwartzOp _ fC).mul (continuous_periodicSchwartzOp _ gC)).mul
            hLh_cont)
        have hi4 : Integrable F4 volume := hint_cont (continuous_finsetSum _ fun _ _ ↦
          ((continuous_periodicSchwartzOp _ fC).mul (continuous_periodicSchwartzOp _ gC)).mul
            hLh_cont)
        have hi5 : Integrable F5 volume := hint_cont (continuous_finsetSum _ fun _ _ ↦
          ((continuous_periodicSchwartzOp _ gC).mul (continuous_periodicSchwartzOp _ fC)).mul
            hLh_cont)
        have hi6 : Integrable F6 volume := hint_cont (continuous_finsetSum _ fun _ _ ↦
          continuous_finsetSum _ fun _ _ ↦
            ((continuous_periodicSchwartzOp _ fC).mul (continuous_periodicSchwartzOp _ gC)).mul
              hLh_cont)
        have hi12 : Integrable (fun x ↦ F1 x + F2 x) volume := hi1.add hi2
        have hi123 : Integrable (fun x ↦ F1 x + F2 x + F3 x) volume := hi12.add hi3
        have hi1234 : Integrable (fun x ↦ F1 x + F2 x + F3 x + F4 x) volume := hi123.add hi4
        have hi12345 : Integrable (fun x ↦ F1 x + F2 x + F3 x + F4 x + F5 x) volume :=
          hi1234.add hi5
        change ∫ x : UnitAddCircle, (F1 x + F2 x + F3 x + F4 x + F5 x) + F6 x = _
        rw [integral_add hi12345 hi6, integral_add hi1234 hi5, integral_add hi123 hi4,
          integral_add hi12 hi3, integral_add hi1 hi2]
        simp only [F1, F2, F3, F4, F5, F6]
        have hint_prod : ∀ (σ₁ σ₂ : 𝓢(ℝ, ℂ)) (u v : UnitAddCircle → ℂ),
            Integrable (fun x : UnitAddCircle ↦
              (periodicSchwartzOp σ₁ u x * periodicSchwartzOp σ₂ v x) * Lh x) volume :=
          fun σ₁ σ₂ u v ↦ hint_cont
            (((continuous_periodicSchwartzOp σ₁ u).mul (continuous_periodicSchwartzOp σ₂ v)).mul
              hLh_cont)
        have hint_inner : ∀ a : ℕ,
            Integrable (fun x : UnitAddCircle ↦
              ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
                (periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
                  periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) * Lh x) volume :=
          fun a ↦ hint_cont (continuous_finsetSum _ fun _ _ ↦
            ((continuous_periodicSchwartzOp _ fC).mul (continuous_periodicSchwartzOp _ gC)).mul
              hLh_cont)
        rw [integral_finsetSum _ fun _ _ ↦ hint_prod _ _ fC gC,
          integral_finsetSum _ fun _ _ ↦ hint_prod _ _ gC fC,
          integral_finsetSum _ fun _ _ ↦ hint_prod _ _ fC gC,
          integral_finsetSum _ fun _ _ ↦ hint_prod _ _ gC fC,
          integral_finsetSum _ fun a _ ↦ hint_inner a]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        exact integral_finsetSum _ fun _ _ ↦ hint_prod _ _ fC gC
      rw [hI_eq, integral_zero_zero_pairing_eq_zero hs fC gC F c, add_zero]
      have hb1 := hC₁ N f g hfp₁ hdomg hLgq₁ F c
      have hb2 := hC₂ N g f hgq₂ hdomf hLfp₂ F c
      have hb3 := hC₃ f g hfp₁ hdomg hLgq₁ F c
      have hb4 := hC₄ g f hgq₂ hdomf hLfp₂ F c
      have hb5 := hC₅ N f g hfp₁ hdomg hLgq₁ F c
      set T1 : ℝ≥0∞ := eLpNorm f p₁ volume * eLpNorm (circleFracLaplacian s g) q₁ volume
      set T2 : ℝ≥0∞ := eLpNorm (circleFracLaplacian s f) p₂ volume * eLpNorm g q₂ volume
      set Nh : ℝ≥0∞ := eLpNorm (trigPoly F c) r' volume
      calc ‖(∑ m ∈ Finset.range (N - 2), ∫ x : UnitAddCircle,
              (periodicSchwartzOp (dyadicLowPassSymbol m) fC x *
                periodicSchwartzOp (dyadicBlockSymbol (m + 3)) gC x) * Lh x) +
            (∑ m ∈ Finset.range (N - 2), ∫ x : UnitAddCircle,
              (periodicSchwartzOp (dyadicLowPassSymbol m) gC x *
                periodicSchwartzOp (dyadicBlockSymbol (m + 3)) fC x) * Lh x) +
            (∑ b ∈ Finset.range 2, ∫ x : UnitAddCircle,
              (periodicSchwartzOp (dyadicBlockSymbol 0) fC x *
                periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) * Lh x) +
            (∑ b ∈ Finset.range 2, ∫ x : UnitAddCircle,
              (periodicSchwartzOp (dyadicBlockSymbol 0) gC x *
                periodicSchwartzOp (dyadicBlockSymbol (b + 1)) fC x) * Lh x) +
            (∑ a ∈ Finset.range N,
              ∑ b ∈ (Finset.range N).filter (fun b ↦ a ≤ b + 2 ∧ b ≤ a + 2),
                ∫ x : UnitAddCircle,
                  (periodicSchwartzOp (dyadicBlockSymbol (a + 1)) fC x *
                    periodicSchwartzOp (dyadicBlockSymbol (b + 1)) gC x) * Lh x)‖ₑ
          ≤ (C₁ : ℝ≥0∞) * T1 * Nh + (C₂ : ℝ≥0∞) * T2 * Nh + (C₃ : ℝ≥0∞) * T1 * Nh +
              (C₄ : ℝ≥0∞) * T2 * Nh + (C₅ : ℝ≥0∞) * T1 * Nh := by
            refine (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add
              ((eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans
                (add_le_add ?_ ?_)) ?_)) ?_)) ?_)
            · simpa only [T1, Nh, mul_assoc] using hb1
            · simpa only [T2, Nh, mul_assoc, mul_left_comm (eLpNorm g q₂ volume)] using hb2
            · simpa only [T1, Nh, mul_assoc] using hb3
            · simpa only [T2, Nh, mul_assoc, mul_left_comm (eLpNorm g q₂ volume)] using hb4
            · simpa only [T1, Nh, mul_assoc] using hb5
        _ ≤ ((C₁ : ℝ≥0∞) + C₂ + C₃ + C₄ + C₅ + 1) * (T1 + T2) * Nh := by
            have hle1 : (C₁ : ℝ≥0∞) * T1 * Nh + (C₃ : ℝ≥0∞) * T1 * Nh + (C₅ : ℝ≥0∞) * T1 * Nh ≤
                ((C₁ : ℝ≥0∞) + C₂ + C₃ + C₄ + C₅ + 1) * T1 * Nh := by
              have hc : (C₁ : ℝ≥0∞) + C₃ + C₅ ≤ (C₁ : ℝ≥0∞) + C₂ + C₃ + C₄ + C₅ + 1 := by
                rw [show (C₁ : ℝ≥0∞) + C₂ + C₃ + C₄ + C₅ + 1 =
                  ((C₁ : ℝ≥0∞) + C₃ + C₅) + ((C₂ : ℝ≥0∞) + C₄ + 1) by ring]
                exact le_self_add
              calc (C₁ : ℝ≥0∞) * T1 * Nh + (C₃ : ℝ≥0∞) * T1 * Nh + (C₅ : ℝ≥0∞) * T1 * Nh
                  = ((C₁ : ℝ≥0∞) + C₃ + C₅) * T1 * Nh := by ring
                _ ≤ _ := by gcongr
            have hle2 : (C₂ : ℝ≥0∞) * T2 * Nh + (C₄ : ℝ≥0∞) * T2 * Nh ≤
                ((C₁ : ℝ≥0∞) + C₂ + C₃ + C₄ + C₅ + 1) * T2 * Nh := by
              have hc : (C₂ : ℝ≥0∞) + C₄ ≤ (C₁ : ℝ≥0∞) + C₂ + C₃ + C₄ + C₅ + 1 := by
                rw [show (C₁ : ℝ≥0∞) + C₂ + C₃ + C₄ + C₅ + 1 =
                  ((C₂ : ℝ≥0∞) + C₄) + ((C₁ : ℝ≥0∞) + C₃ + C₅ + 1) by ring]
                exact le_self_add
              calc (C₂ : ℝ≥0∞) * T2 * Nh + (C₄ : ℝ≥0∞) * T2 * Nh
                  = ((C₂ : ℝ≥0∞) + C₄) * T2 * Nh := by ring
                _ ≤ _ := by gcongr
            calc (C₁ : ℝ≥0∞) * T1 * Nh + (C₂ : ℝ≥0∞) * T2 * Nh + (C₃ : ℝ≥0∞) * T1 * Nh +
                  (C₄ : ℝ≥0∞) * T2 * Nh + (C₅ : ℝ≥0∞) * T1 * Nh
                = ((C₁ : ℝ≥0∞) * T1 * Nh + (C₃ : ℝ≥0∞) * T1 * Nh + (C₅ : ℝ≥0∞) * T1 * Nh) +
                    ((C₂ : ℝ≥0∞) * T2 * Nh + (C₄ : ℝ≥0∞) * T2 * Nh) := by ring
              _ ≤ ((C₁ : ℝ≥0∞) + C₂ + C₃ + C₄ + C₅ + 1) * T1 * Nh +
                    ((C₁ : ℝ≥0∞) + C₂ + C₃ + C₄ + C₅ + 1) * T2 * Nh := add_le_add hle1 hle2
              _ = _ := by ring
        _ = B * Nh := by
            simp only [B, C_tot, T1, T2]
            push_cast; ring
    have hlim := le_of_tendsto htend_enorm hN_bd
    have heq_fg : (fun x : UnitAddCircle ↦ (((f * g) x : ℝ) : ℂ) * Lh x) =
        fun x ↦ (fC x * gC x) * Lh x := by
      ext x; simp [fC, gC]
    rw [heq_fg]
    exact hlim
  have hLfg2 : MemLp (fun x : UnitAddCircle ↦ (circleFracLaplacian s (f * g) x : ℂ)) 2 volume := by
    rw [memLp_ofReal_iff, circleFracLaplacian_def]
    exact memLp_circleMultiplier_two _ (f * g)
  have hdual : eLpNorm (fun x : UnitAddCircle ↦ (circleFracLaplacian s (f * g) x : ℂ)) r volume ≤
      B := by
    refine hLfg2.aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le
      (𝕜 := ℂ) (q' := r') hr_top ?_
    intro h _ _ _ hh_top
    set u : ℝ≥0∞ := max 2 r'
    have hu1 : 1 ≤ u := le_trans one_le_two (le_max_left 2 r')
    have hu_top : u ≠ ∞ := (max_lt ENNReal.ofNat_lt_top hr'_top.lt_top).ne
    have hh_u : MemLp h u volume := by
      rw [volume_eq_haar_kp] at hh_top ⊢
      exact hh_top.mono_exponent le_top
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set D : ℝ≥0∞ := eLpNorm (fun x : UnitAddCircle ↦ (circleFracLaplacian s (f * g) x : ℂ))
      2 volume + B + 1
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one le_add_self
    have hD_top : D ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hLfg2.ne, hB_lt_top.ne⟩, ENNReal.one_ne_top⟩
    set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / D
    have hδ_pos : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' hD_top
    obtain ⟨F, c, hP⟩ := exists_trigPoly_eLpNorm_sub_lt hu1 hu_top hh_u hδ_pos
    have hP2 : eLpNorm (h - trigPoly F c) 2 volume ≤ δ := by
      have hmono : eLpNorm (h - trigPoly F c) 2 volume ≤ eLpNorm (h - trigPoly F c) u volume := by
        rw [volume_eq_haar_kp]
        exact eLpNorm_le_eLpNorm_of_exponent_le (le_max_left 2 r')
      exact hmono.trans hP.le
    have hPr' : eLpNorm (h - trigPoly F c) r' volume ≤ δ := by
      have hmono : eLpNorm (h - trigPoly F c) r' volume ≤ eLpNorm (h - trigPoly F c) u volume := by
        rw [volume_eq_haar_kp]
        exact eLpNorm_le_eLpNorm_of_exponent_le (le_max_right 2 r')
      exact hmono.trans hP.le
    have hP_norm : eLpNorm (trigPoly F c) r' volume ≤ eLpNorm h r' volume + δ := by
      have heq : trigPoly F c = h + (-(h - trigPoly F c)) := by ext x; simp
      calc eLpNorm (trigPoly F c) r' volume
          = eLpNorm (h + (-(h - trigPoly F c))) r' volume := by rw [← heq]
        _ ≤ eLpNorm h r' volume + eLpNorm (-(h - trigPoly F c)) r' volume :=
            eLpNorm_add_le hr'1.le
        _ = eLpNorm h r' volume + eLpNorm (h - trigPoly F c) r' volume := by rw [eLpNorm_neg]
        _ ≤ eLpNorm h r' volume + δ := add_le_add le_rfl hPr'
    have hint_h : Integrable (fun x : UnitAddCircle ↦
        ⟪(circleFracLaplacian s (f * g) x : ℂ), h x⟫_ℂ) volume := by
      have hh2 : MemLp h 2 volume := by
        rw [volume_eq_haar_kp] at hh_top ⊢; exact hh_top.mono_exponent le_top
      have hprod : MemLp ((fun x ↦ (circleFracLaplacian s (f * g) x : ℂ)) * h) 1 volume :=
        hLfg2.mul hh2
      exact (memLp_one_iff_integrable.mp hprod).congr
        (Eventually.of_forall fun x ↦ by
          rw [Pi.mul_apply]; dsimp only; rw [RCLike.inner_apply', Complex.conj_ofReal])
    have hint_P : Integrable (fun x : UnitAddCircle ↦
        ⟪(circleFracLaplacian s (f * g) x : ℂ), trigPoly F c x⟫_ℂ) volume := by
      have hprod : MemLp ((fun x ↦ (circleFracLaplacian s (f * g) x : ℂ)) *
          trigPoly F c) 1 volume := hLfg2.mul (memLp_trigPoly F c 2)
      exact (memLp_one_iff_integrable.mp hprod).congr
        (Eventually.of_forall fun x ↦ by
          rw [Pi.mul_apply]; dsimp only; rw [RCLike.inner_apply', Complex.conj_ofReal])
    have hsplit : ∫ x : UnitAddCircle, ⟪(circleFracLaplacian s (f * g) x : ℂ), h x⟫_ℂ =
        (∫ x : UnitAddCircle, ⟪(circleFracLaplacian s (f * g) x : ℂ), trigPoly F c x⟫_ℂ) +
        ∫ x : UnitAddCircle, ⟪(circleFracLaplacian s (f * g) x : ℂ), (h - trigPoly F c) x⟫_ℂ := by
      have heq : (fun x : UnitAddCircle ↦
          ⟪(circleFracLaplacian s (f * g) x : ℂ), (h - trigPoly F c) x⟫_ℂ) =
          fun x ↦ ⟪(circleFracLaplacian s (f * g) x : ℂ), h x⟫_ℂ -
            ⟪(circleFracLaplacian s (f * g) x : ℂ), trigPoly F c x⟫_ℂ := by
        ext x; rw [Pi.sub_apply, inner_sub_right]
      rw [heq, integral_sub hint_h hint_P, add_sub_cancel]
    have hrem : ‖∫ x : UnitAddCircle,
          ⟪(circleFracLaplacian s (f * g) x : ℂ), (h - trigPoly F c) x⟫_ℂ‖ₑ ≤
        eLpNorm (fun x : UnitAddCircle ↦ (circleFracLaplacian s (f * g) x : ℂ)) 2 volume * δ := by
      have hdiff2 : MemLp (h - trigPoly F c) 2 volume := by
        have hh2 : MemLp h 2 volume := by
          rw [volume_eq_haar_kp] at hh_top ⊢; exact hh_top.mono_exponent le_top
        exact hh2.sub (memLp_trigPoly F c 2)
      calc ‖∫ x : UnitAddCircle,
              ⟪(circleFracLaplacian s (f * g) x : ℂ), (h - trigPoly F c) x⟫_ℂ‖ₑ
          ≤ ∫⁻ x : UnitAddCircle,
              ‖⟪(circleFracLaplacian s (f * g) x : ℂ), (h - trigPoly F c) x⟫_ℂ‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ x : UnitAddCircle,
              ‖(circleFracLaplacian s (f * g) x : ℂ)‖ₑ * ‖(h - trigPoly F c) x‖ₑ := by
            refine lintegral_mono fun x ↦ ?_
            rw [RCLike.inner_apply', Complex.conj_ofReal, eNorm_mul]
        _ = eLpNorm ((fun x ↦ ‖(circleFracLaplacian s (f * g) x : ℂ)‖ₑ) *
              (fun x ↦ ‖(h - trigPoly F c) x‖ₑ)) 1 volume := by
            rw [eLpNorm_one_eq_lintegral_eNorm
              (hLfg2.aestronglyMeasurable.eNorm.mul
                hdiff2.aestronglyMeasurable.eNorm).aestronglyMeasurable]
            simp [Pi.mul_apply, eNorm_eq_self]
        _ ≤ eLpNorm (fun x ↦ ‖(circleFracLaplacian s (f * g) x : ℂ)‖ₑ) 2 volume *
              eLpNorm (fun x ↦ ‖(h - trigPoly F c) x‖ₑ) 2 volume :=
            eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos zero_lt_one
        _ = eLpNorm (fun x : UnitAddCircle ↦ (circleFracLaplacian s (f * g) x : ℂ)) 2 volume *
              eLpNorm (h - trigPoly F c) 2 volume := by
            rw [eLpNorm_eNorm _ hLfg2.aestronglyMeasurable,
              eLpNorm_eNorm _ hdiff2.aestronglyMeasurable]
        _ ≤ _ := mul_le_mul' le_rfl hP2
    rw [hsplit]
    calc ‖(∫ x : UnitAddCircle, ⟪(circleFracLaplacian s (f * g) x : ℂ), trigPoly F c x⟫_ℂ) +
            ∫ x : UnitAddCircle,
              ⟪(circleFracLaplacian s (f * g) x : ℂ), (h - trigPoly F c) x⟫_ℂ‖ₑ
        ≤ B * eLpNorm (trigPoly F c) r' volume +
            eLpNorm (fun x : UnitAddCircle ↦ (circleFracLaplacian s (f * g) x : ℂ)) 2 volume * δ :=
          (eNorm_add_le _ _).trans (add_le_add (htrig_bd F c) hrem)
      _ ≤ B * (eLpNorm h r' volume + δ) +
            eLpNorm (fun x : UnitAddCircle ↦ (circleFracLaplacian s (f * g) x : ℂ)) 2 volume * δ :=
          add_le_add (mul_le_mul' le_rfl hP_norm) le_rfl
      _ = B * eLpNorm h r' volume +
            (eLpNorm (fun x : UnitAddCircle ↦ (circleFracLaplacian s (f * g) x : ℂ)) 2 volume +
              B) * δ := by ring
      _ ≤ B * eLpNorm h r' volume + D * δ :=
          add_le_add le_rfl (mul_le_mul' le_self_add le_rfl)
      _ = B * eLpNorm h r' volume + (ε : ℝ≥0∞) := by
          rw [ENNReal.mul_div_cancel hD_pos.ne' hD_top]
  rw [eLpNorm_ofReal_eq] at hdual
  refine ⟨lt_of_le_of_lt hdual hB_lt_top, ?_⟩
  have hreal := ENNReal.toReal_mono hB_lt_top.ne hdual
  have hne1 : eLpNorm f p₁ volume * eLpNorm (circleFracLaplacian s g) q₁ volume ≠ ∞ :=
    ENNReal.mul_ne_top hfp₁.ne hLgq₁.ne
  have hne2 : eLpNorm (circleFracLaplacian s f) p₂ volume * eLpNorm g q₂ volume ≠ ∞ :=
    ENNReal.mul_ne_top hLfp₂.ne hgq₂.ne
  simp only [B, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_add hne1 hne2] at hreal
  simpa only [lpNorm] using hreal

end FractionalPrimitiveEquations
