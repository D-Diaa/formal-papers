module

public import PaperLib.Analysis.FractionalPrimitiveEquations.HarmonicBounds

import PaperLib.Analysis.FractionalPrimitiveEquations.PeriodicHilbert.EvenLp
import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# M. Riesz Periodic Hilbert Transform $L^p(\mathbb{T})$ Boundedness and $L^1$ Obstruction

Density extension of the even-integer $L^{2k}$ bounds from `PeriodicHilbert.EvenLp`, Riesz–Thorin
interpolation for $2 \le p < \infty$, $L^p$–$L^{p'}$ duality transfer to $1 < p < 2$, the
unconditional (under standard Lean axioms) M. Riesz periodic Hilbert transform boundedness theorems
on $L^p(\mathbb{T})$
($1 < p < \infty$), and the sharp $L^1(\mathbb{T})$ endpoint obstruction.

## Main declarations

- `mRiesz_periodicHilbertLpBoundednessOn`: `PeriodicHilbertLpBoundednessOn Set.univ p` for
  $1 < p < \infty$.
- `mRiesz_periodicHilbertLpBoundedness`: `PeriodicHilbertLpBoundedness ℱ` for every profile class
  $\mathcal{F}$.
- `mRieszPeriodicHilbertStatement`: unconditional proof of `MRieszPeriodicHilbertStatement`.
- `memLp_circleHilbertTransform`: $\mathcal{H} f \in L^p(\mathbb{T})$ for
  $f \in \mathcal{D}(\mathcal{H}) \cap L^p(\mathbb{T})$, $1 < p < \infty$.
- `exists_lpNorm_circleHilbertTransform_le`: explicit reflexive $L^p(\mathbb{T})$ norm bound for
  $\mathcal{H}$.
- `not_periodicHilbertLpBoundednessOn_univ_one`: failure of $L^1(\mathbb{T})$ boundedness of
  $\mathcal{H}$ on `Set.univ`.
-/

@[expose] public section

section PeriodicHilbertRieszBounds

namespace FractionalPrimitiveEquations

open MeasureTheory AddCircle Filter Set
open scoped ENNReal NNReal ComplexConjugate Topology

private lemma volume_eq_haar :
    (volume : Measure UnitAddCircle) = (haarAddCircle : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-! ### Density Extension to $L^{2k}$ and Riesz–Thorin Interpolation for $2 \le p < \infty$ -/

private lemma span_fourierLp_exists_finset {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {g : Lp ℂ q (haarAddCircle : Measure UnitAddCircle)}
    (hg : g ∈ Submodule.span ℂ (Set.range (fourierLp (T := 1) q))) :
    ∃ (s : Finset ℤ) (c : ℤ → ℂ),
      (g : UnitAddCircle → ℂ) =ᵐ[haarAddCircle] fun x ↦ ∑ n ∈ s, c n * fourier (T := 1) n x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨n, rfl⟩; refine ⟨{n}, fun _ ↦ 1, ?_⟩
    filter_upwards [coeFn_fourierLp (T := 1) q n] with x hx
    simp only [hx, Finset.sum_singleton, one_mul]
  · refine ⟨∅, 0, ?_⟩
    filter_upwards [Lp.coeFn_zero ℂ q haarAddCircle] with x hx; rw [hx]; simp
  · rintro g₁ g₂ _ _ ⟨s₁, c₁, h₁⟩ ⟨s₂, c₂, h₂⟩; classical
    refine ⟨s₁ ∪ s₂, fun n ↦ (if n ∈ s₁ then c₁ n else 0) + (if n ∈ s₂ then c₂ n else 0), ?_⟩
    filter_upwards [Lp.coeFn_add g₁ g₂, h₁, h₂] with x hadd hx₁ hx₂
    rw [hadd, Pi.add_apply, hx₁, hx₂]
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left,
      Finset.union_inter_cancel_right]
  · rintro a g _ ⟨s, c, h⟩; refine ⟨s, fun n ↦ a * c n, ?_⟩
    filter_upwards [Lp.coeFn_smul a g, h] with x hsmul hx
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring

private lemma eLpNorm_complexHilbertLp_even_le {k : ℕ} (hk : 1 ≤ k)
    (f : Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle))
    (hf : MemLp f ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle) :
    eLpNorm (complexHilbertLp f) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle ≤
      (((4 * 4 ^ k : ℕ) : ℝ≥0) : ℝ≥0∞) * eLpNorm f ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by
  set q : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞)
  have h2q : (2 : ℝ≥0∞) ≤ q := by simp only [q]; exact_mod_cast (show 2 ≤ 2 * k by omega)
  have h1q : Fact (1 ≤ q) := ⟨one_le_two.trans h2q⟩
  have hqtop : q ≠ ∞ := ENNReal.natCast_ne_top (2 * k)
  let fq : Lp ℂ q haarAddCircle := hf.toLp f
  have hdense : fq ∈ closure (Submodule.span ℂ (Set.range (fourierLp (T := 1) q)) :
      Set (Lp ℂ q haarAddCircle)) := by
    have htop : fq ∈ (Submodule.span ℂ (Set.range (fourierLp (T := 1) q))).topologicalClosure := by
      rw [span_fourierLp_closure_eq_top (T := 1) hqtop]; exact Submodule.mem_top
    exact htop
  rw [mem_closure_iff_seq_limit] at hdense
  rcases hdense with ⟨gn, hgn_mem, hgn_tendsto⟩
  let gn2 : ℕ → Lp ℂ 2 haarAddCircle :=
    fun j ↦ ((Lp.memLp (gn j)).mono_exponent h2q).toLp (gn j)
  have hgn2_tendsto : Tendsto gn2 atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hgn_tendsto)
    rw [Lp.norm_def, Lp.norm_def]
    have hdiff_ae : ((gn2 j - f : Lp ℂ 2 haarAddCircle) : UnitAddCircle → ℂ) =ᵐ[haarAddCircle]
        ((gn j - fq : Lp ℂ q haarAddCircle) : UnitAddCircle → ℂ) := by
      filter_upwards [Lp.coeFn_sub (gn2 j) f, Lp.coeFn_sub (gn j) fq,
        ((Lp.memLp (gn j)).mono_exponent h2q).coeFn_toLp, hf.coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4]
    rw [eLpNorm_congr_ae hdiff_ae]
    exact ENNReal.toReal_mono (Lp.memLp (gn j - fq)).eLpNorm_lt_top.ne
      (eLpNorm_le_eLpNorm_of_exponent_le h2q)
  have hT_tendsto : Tendsto (fun j ↦ complexHilbertLp (gn2 j)) atTop (𝓝 (complexHilbertLp f)) :=
    (complexHilbertLp.continuous.tendsto f).comp hgn2_tendsto
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hT_tendsto).exists_seq_tendsto_ae
  have hstep : ∀ j : ℕ, eLpNorm (complexHilbertLp (gn2 j)) q haarAddCircle ≤
      (((4 * 4 ^ k : ℕ) : ℝ≥0) : ℝ≥0∞) * eLpNorm (gn j) q haarAddCircle := fun j ↦ by
    obtain ⟨s, c, hs_ae⟩ := span_fourierLp_exists_finset (hgn_mem j)
    have hsum_ae : ∀ (d : ℤ → ℂ),
        ((∑ n ∈ s, d n • fourierLp (T := 1) 2 n : Lp ℂ 2 haarAddCircle) : UnitAddCircle → ℂ)
          =ᵐ[haarAddCircle] fun x ↦ ∑ n ∈ s, d n * fourier (T := 1) n x := fun d ↦ by
      refine (Lp.coeFn_finsetSum s (fun n ↦ d n • fourierLp (T := 1) 2 n)).trans ?_
      have hterm : ∀ n ∈ s, ((d n • fourierLp (T := 1) 2 n : Lp ℂ 2 haarAddCircle) :
          UnitAddCircle → ℂ) =ᵐ[haarAddCircle] fun x ↦ d n * fourier (T := 1) n x := fun n _ ↦ by
        filter_upwards [Lp.coeFn_smul (d n) (fourierLp (T := 1) 2 n),
          coeFn_fourierLp (T := 1) 2 n] with x hx1 hx2
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
      filter_upwards [eventuallyEq_sum hterm] with x hx
      rw [hx, Finset.sum_apply]
    have hgn2_eq : gn2 j = ∑ n ∈ s, c n • fourierLp (T := 1) 2 n :=
      Lp.ext ((((Lp.memLp (gn j)).mono_exponent h2q).coeFn_toLp.trans hs_ae).trans
        (hsum_ae c).symm)
    have hH_eq : complexHilbertLp (gn2 j) =
        ∑ n ∈ s, (hilbertTransformSymbol n * c n) • fourierLp (T := 1) 2 n := by
      rw [hgn2_eq, map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [map_smul, complexHilbertLp_fourierLp, smul_smul, mul_comm]
    rw [hH_eq, eLpNorm_congr_ae (hsum_ae fun n ↦ hilbertTransformSymbol n * c n),
      eLpNorm_congr_ae hs_ae]
    exact eLpNorm_trigPoly_hilbert_le hk s c
  have hnorm_tendsto : Tendsto (fun i ↦
      (((4 * 4 ^ k : ℕ) : ℝ≥0) : ℝ≥0∞) * eLpNorm (gn (ns i)) q haarAddCircle) atTop
      (𝓝 ((((4 * 4 ^ k : ℕ) : ℝ≥0) : ℝ≥0∞) * eLpNorm fq q haarAddCircle)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.coe_ne_top)
    have hcont : Tendsto (fun j ↦ ‖gn j‖ₑ) atTop (𝓝 ‖fq‖ₑ) :=
      (continuous_eNorm.tendsto fq).comp hgn_tendsto
    simpa only [MeasureTheory.Lp.eNorm_def, Function.comp_def] using hcont.comp hns.tendsto_atTop
  calc eLpNorm (complexHilbertLp f) q haarAddCircle
      ≤ atTop.liminf fun i ↦ eLpNorm (complexHilbertLp (gn2 (ns i))) q haarAddCircle :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ Lp.aestronglyMeasurable _) _
          (Lp.aestronglyMeasurable _) hae
    _ ≤ atTop.liminf fun i ↦
          (((4 * 4 ^ k : ℕ) : ℝ≥0) : ℝ≥0∞) * eLpNorm (gn (ns i)) q haarAddCircle :=
        liminf_le_liminf (Eventually.of_forall fun i ↦ hstep (ns i))
    _ = (((4 * 4 ^ k : ℕ) : ℝ≥0) : ℝ≥0∞) * eLpNorm fq q haarAddCircle := hnorm_tendsto.liminf_eq
    _ = (((4 * 4 ^ k : ℕ) : ℝ≥0) : ℝ≥0∞) * eLpNorm f q haarAddCircle := by
        rw [eLpNorm_congr_ae hf.coeFn_toLp]

private noncomputable def hilbertSimpleLM :
    SimpleFunc UnitAddCircle ℂ →ₗ[ℂ] (UnitAddCircle →ₘ[haarAddCircle] ℂ) where
  toFun s := (complexHilbertLp (((s.memLp_top haarAddCircle).mono_exponent le_top).toLp s) :
    UnitAddCircle →ₘ[haarAddCircle] ℂ)
  map_add' s t := by
    have hst : complexHilbertLp ((((s + t).memLp_top haarAddCircle).mono_exponent le_top).toLp
        (s + t)) =
        complexHilbertLp (((s.memLp_top haarAddCircle).mono_exponent le_top).toLp s) +
          complexHilbertLp (((t.memLp_top haarAddCircle).mono_exponent le_top).toLp t) := by
      rw [← map_add, ← MemLp.toLp_add]
    exact congrArg (fun u : Lp ℂ 2 haarAddCircle ↦ (u : UnitAddCircle →ₘ[haarAddCircle] ℂ)) hst
  map_smul' c s := by
    have hcs : complexHilbertLp ((((c • s).memLp_top haarAddCircle).mono_exponent le_top).toLp
        (c • s)) =
        c • complexHilbertLp (((s.memLp_top haarAddCircle).mono_exponent le_top).toLp s) := by
      rw [← map_smul, ← MemLp.toLp_const_smul]
    exact congrArg (fun u : Lp ℂ 2 haarAddCircle ↦ (u : UnitAddCircle →ₘ[haarAddCircle] ℂ)) hcs

private lemma exists_eLpNorm_complexHilbertLp_le_of_two_le {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    (hptop : p < ∞) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f : Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle)),
      MemLp f p haarAddCircle →
      eLpNorm (complexHilbertLp f) p haarAddCircle ≤ (C : ℝ≥0∞) * eLpNorm f p haarAddCircle := by
  have hnorm1 : ‖complexHilbertLp‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    simpa using norm_complexHilbertLp_le_one
  rcases hp2.eq_or_lt with rfl | hp2_lt
  · exact ⟨1, one_pos, fun f _ ↦
      ContinuousLinearMap.eLpNorm_apply_le_of_norm_le complexHilbertLp hnorm1 f⟩
  let r : ℝ := p.toReal
  have hr2 : 2 < r := by simpa [r] using ENNReal.toReal_strict_mono hptop.ne hp2_lt
  let k : ℕ := ⌊r⌋₊ + 2
  have hk1 : 1 ≤ k := by omega
  have hr_lt_2k : r < ((2 * k : ℕ) : ℝ) := by
    have hfl : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
    have hk_cast : ((2 * k : ℕ) : ℝ) = 2 * (⌊r⌋₊ : ℝ) + 4 := by simp only [k]; push_cast; ring
    rw [hk_cast]; linarith
  have h2k_gt_2 : (2 : ℝ) < ((2 * k : ℕ) : ℝ) := hr2.trans hr_lt_2k
  let θ : ℝ := (1 / 2 - 1 / r) / (1 / 2 - 1 / ((2 * k : ℕ) : ℝ))
  have hden_pos : 0 < 1 / 2 - 1 / ((2 * k : ℕ) : ℝ) := by
    rw [sub_pos, one_div_lt_one_div (by positivity) two_pos]; exact h2k_gt_2
  have hnum_pos : 0 < 1 / 2 - 1 / r := by
    rw [sub_pos, one_div_lt_one_div (by positivity) two_pos]; exact hr2
  have hnum_lt : 1 / 2 - 1 / r < 1 / 2 - 1 / ((2 * k : ℕ) : ℝ) := by
    have : 1 / ((2 * k : ℕ) : ℝ) < 1 / r :=
      (one_div_lt_one_div (by positivity) (by positivity)).mpr hr_lt_2k
    linarith
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr hnum_lt⟩
  have hinv_real : r⁻¹ = (1 - θ) * (2 : ℝ)⁻¹ + θ * ((2 * k : ℕ) : ℝ)⁻¹ := by
    have hr0 : r ≠ 0 := by linarith
    have h2k0 : ((2 * k : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [θ, one_div]; field_simp [hden_pos.ne', hr0, h2k0]; ring
  have hp_inv : p⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal θ * ((2 * k : ℕ) : ℝ≥0∞)⁻¹ := by
    have h1 : p⁻¹ = ENNReal.ofReal r⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_toReal hptop.ne]
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    have h3 : ((2 * k : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 * k : ℕ) : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    rw [h1, h2, h3, ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ.2.le), ← ENNReal.ofReal_mul hθ.1.le,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ.2.le) (by positivity))
        (mul_nonneg hθ.1.le (by positivity)), hinv_real]
  let M₁ : ℝ≥0 := (4 * 4 ^ k : ℕ)
  have hM₁_pos : (0 : ℝ≥0) < M₁ := by
    change (0 : ℝ≥0) < ((4 * 4 ^ k : ℕ) : ℝ≥0); exact_mod_cast (show 0 < 4 * 4 ^ k by positivity)
  let C : ℝ≥0 := (1 : ℝ≥0) ^ (1 - θ) * M₁ ^ θ
  have hC_pos : 0 < C := by simp only [C, NNReal.one_rpow, one_mul]; exact NNReal.rpow_pos hM₁_pos
  have h0_bd : ∀ s : SimpleFunc UnitAddCircle ℂ,
      eLpNorm (hilbertSimpleLM s) 2 haarAddCircle ≤ (1 : ℝ≥0) * eLpNorm s 2 haarAddCircle := by
    intro s; have hs2 : MemLp s 2 haarAddCircle := (s.memLp_top haarAddCircle).mono_exponent le_top
    exact (ContinuousLinearMap.eLpNorm_apply_le_of_norm_le complexHilbertLp hnorm1
      (hs2.toLp s)).trans_eq (by rw [eLpNorm_congr_ae hs2.coeFn_toLp])
  have h1_bd : ∀ s : SimpleFunc UnitAddCircle ℂ,
      eLpNorm (hilbertSimpleLM s) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle ≤
        M₁ * eLpNorm s ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle := by
    intro s; have hs2 : MemLp s 2 haarAddCircle := (s.memLp_top haarAddCircle).mono_exponent le_top
    have hs2k : MemLp (hs2.toLp s) ((2 * k : ℕ) : ℝ≥0∞) haarAddCircle :=
      ((s.memLp_top haarAddCircle).mono_exponent le_top).ae_eq hs2.coeFn_toLp.symm
    exact (eLpNorm_complexHilbertLp_even_le hk1 (hs2.toLp s) hs2k).trans_eq
      (by rw [eLpNorm_congr_ae hs2.coeFn_toLp])
  have hsimple : ∀ (s : SimpleFunc UnitAddCircle ℂ) (hs : MemLp s 2 haarAddCircle),
      eLpNorm (complexHilbertLp (hs.toLp s)) p haarAddCircle ≤
        (C : ℝ≥0∞) * eLpNorm s p haarAddCircle := fun s _ ↦
    TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := hilbertSimpleLM) one_le_two
      (by exact_mod_cast (show 1 ≤ 2 * k by omega)) hθ hp_inv hp_inv hptop.ne h0_bd h1_bd s
  exact ⟨C, hC_pos, fun f hf ↦ ContinuousLinearMap.eLpNorm_apply_le_of_forall_simpleFunc
    ENNReal.ofNat_ne_top complexHilbertLp (one_le_two.trans hp2) hptop.ne
    hsimple f hf⟩

/-! ### Duality Transfer to $1 < p < 2$ -/

private lemma periodicHilbertLpBoundednessOn_univ_of_two_le {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    (hptop : p < ∞) : PeriodicHilbertLpBoundednessOn Set.univ p := by
  obtain ⟨C, hC_pos, hbd⟩ := exists_eLpNorm_complexHilbertLp_le_of_two_le hp2 hptop
  rw [periodicHilbertLpBoundednessOn_iff]
  refine ⟨(C : ℝ), NNReal.coe_pos.mpr hC_pos, fun f _ _ hf ↦ ?_⟩
  have hf2 : MemLp f 2 (volume : Measure UnitAddCircle) := hf.mono_exponent hp2
  have hf_h : MemLp f p haarAddCircle := by rwa [← volume_eq_haar]
  have hfC2 : MemLp (fun x : UnitAddCircle ↦ (f x : ℂ)) 2 haarAddCircle :=
    Complex.ofRealCLM.comp_memLp' (by rwa [← volume_eq_haar])
  have hfCp : MemLp (hfC2.toLp _) p haarAddCircle :=
    (Complex.ofRealCLM.comp_memLp' hf_h).ae_eq hfC2.coeFn_toLp.symm
  have hH2_h : MemLp (circleHilbertTransform f) 2 haarAddCircle := by
    rw [← volume_eq_haar, circleHilbertTransform_def]
    exact memLp_circleMultiplier_two hilbertTransformSymbol f
  have hH_eLp : eLpNorm (circleHilbertTransform f) p volume ≤
      (C : ℝ≥0∞) * eLpNorm f p volume := by
    rw [volume_eq_haar]
    have hL : eLpNorm (circleHilbertTransform f) p haarAddCircle =
        eLpNorm (complexHilbertLp (hfC2.toLp _)) p haarAddCircle := by
      rw [eLpNorm_congr_ae (complexHilbertLp_ofReal_ae_eq hf2 hfC2)]
      exact eLpNorm_congr_norm_ae hH2_h.aestronglyMeasurable
        (Complex.ofRealCLM.comp_memLp' hH2_h).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by simp)
    have hR : eLpNorm f p haarAddCircle = eLpNorm (hfC2.toLp _) p haarAddCircle := by
      rw [eLpNorm_congr_ae hfC2.coeFn_toLp]
      exact eLpNorm_congr_norm_ae hf_h.aestronglyMeasurable
        (Complex.ofRealCLM.comp_memLp' hf_h).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by simp)
    rw [hL, hR]; exact hbd (hfC2.toLp _) hfCp
  refine ⟨memLp_iff.mpr (hH_eLp.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)),
    ?_⟩
  simp only [lpNorm]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hf.eLpNorm_lt_top.ne) hH_eLp
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at htoReal

private lemma periodicHilbertLpBoundednessOn_univ_of_lt_two {p : ℝ≥0∞} (hp1 : 1 < p)
    (hp2 : p < 2) : PeriodicHilbertLpBoundednessOn Set.univ p := by
  let p' : ℝ≥0∞ := p.conjExponent
  have hconj : p.HolderConjugate p' := ENNReal.HolderConjugate.conjExponent hp1.le
  have hFact_p : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hFact_p' : Fact (1 ≤ p') := ⟨hconj.symm.one_le⟩
  have hp'_ne_top : p' ≠ ∞ := fun htop ↦
    hp1.ne' ((ENNReal.HolderConjugate.eq_top_iff_eq_one p' p).mp htop)
  have h2_le_p' : 2 ≤ p' := by
    have h2half : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      have h := (ENNReal.HolderConjugate.conjExponent one_le_two).one_sub_inv
      rwa [ENNReal.HolderConjugate.conjExponent_eq (p := 2) (q := 2)] at h
    exact ENNReal.inv_le_inv.mp (by
      rw [← hconj.one_sub_inv, ← h2half]
      exact tsub_le_tsub_left (ENNReal.inv_lt_inv.mpr hp2).le 1)
  obtain ⟨C, hC_pos, hbd'⟩ :=
    exists_eLpNorm_complexHilbertLp_le_of_two_le h2_le_p' hp'_ne_top.lt_top
  rw [periodicHilbertLpBoundednessOn_iff]
  refine ⟨(C : ℝ), NNReal.coe_pos.mpr hC_pos, fun f _ hdom hf ↦ ?_⟩
  have hH2 : MemLp (circleHilbertTransform f) 2 (volume : Measure UnitAddCircle) := by
    rw [circleHilbertTransform_def]; exact memLp_circleMultiplier_two hilbertTransformSymbol f
  have hHp : MemLp (circleHilbertTransform f) p (volume : Measure UnitAddCircle) :=
    hH2.mono_exponent hp2.le
  refine ⟨hHp, ?_⟩
  have hHp_h : MemLp (circleHilbertTransform f) p haarAddCircle := by rwa [← volume_eq_haar]
  have hf_h : MemLp f p haarAddCircle := by rwa [← volume_eq_haar]
  let hC : UnitAddCircle → ℂ := fun x ↦ (circleHilbertTransform f x : ℂ)
  let fC : UnitAddCircle → ℂ := fun x ↦ (f x : ℂ)
  have hhC : MemLp hC p haarAddCircle := Complex.ofRealCLM.comp_memLp' hHp_h
  have hfC : MemLp fC p haarAddCircle := Complex.ofRealCLM.comp_memLp' hf_h
  let Λ : StrongDual ℂ (Lp ℂ p' haarAddCircle) :=
    Lp.toDual ℂ haarAddCircle p p' (hhC.toLp hC)
  have hpair : ∀ g ∈ Submodule.span ℂ (Set.range (fourierLp (T := 1) p')),
      Λ g = -∫ x : UnitAddCircle,
        fC x * (complexHilbertLp (((Lp.memLp g).mono_exponent h2_le_p').toLp g) :
          UnitAddCircle → ℂ) x ∂haarAddCircle := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨m, rfl⟩
      have hm2 : ((Lp.memLp (fourierLp (T := 1) p' m)).mono_exponent h2_le_p').toLp
          (fourierLp (T := 1) p' m) = fourierLp (T := 1) 2 m := by
        apply Lp.ext
        exact (((Lp.memLp (fourierLp (T := 1) p' m)).mono_exponent h2_le_p').coeFn_toLp.trans
          (coeFn_fourierLp (T := 1) p' m)).trans (coeFn_fourierLp (T := 1) 2 m).symm
      rw [hm2, complexHilbertLp_fourierLp]
      have hL : Λ (fourierLp (T := 1) p' m) =
          circleFourierCoeff (circleHilbertTransform f) (-m) := by
        simp only [Λ, Lp.toDual_apply, circleFourierCoeff_def, fourierCoeff, neg_neg, smul_eq_mul]
        refine integral_congr_ae ?_
        filter_upwards [hhC.coeFn_toLp, coeFn_fourierLp (T := 1) p' m] with x hx1 hx2
        rw [hx1, hx2, mul_comm]
      have hR : ∫ x : UnitAddCircle,
          fC x * ((hilbertTransformSymbol m • fourierLp (T := 1) 2 m :
            Lp ℂ 2 haarAddCircle) : UnitAddCircle → ℂ) x ∂haarAddCircle =
          hilbertTransformSymbol m * circleFourierCoeff f (-m) := by
        rw [circleFourierCoeff_def, fourierCoeff, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul (hilbertTransformSymbol m) (fourierLp (T := 1) 2 m),
          coeFn_fourierLp (T := 1) 2 m] with x hx1 hx2
        simp only [hx1, Pi.smul_apply, smul_eq_mul, hx2, neg_neg, fC]; ring
      rw [hL, hR, circleHilbertTransform_def,
        circleFourierCoeff_circleMultiplier hilbertTransformSymbol_neg hdom (-m),
        hilbertTransformSymbol_neg_eq_neg, neg_mul]
    · simp only [map_zero]
      have h0 : ((Lp.memLp (0 : Lp ℂ p' (haarAddCircle : Measure UnitAddCircle))).mono_exponent
          h2_le_p').toLp (0 : Lp ℂ p' (haarAddCircle : Measure UnitAddCircle)) = 0 := by
        apply Lp.ext
        exact (((Lp.memLp (0 : Lp ℂ p' (haarAddCircle : Measure UnitAddCircle))).mono_exponent
          h2_le_p').coeFn_toLp.trans (Lp.coeFn_zero ℂ p' haarAddCircle)).trans
          (Lp.coeFn_zero ℂ 2 haarAddCircle).symm
      rw [h0, map_zero, integral_eq_zero_of_ae (by
        filter_upwards [Lp.coeFn_zero ℂ 2 haarAddCircle] with x hx; rw [hx]; simp), neg_zero]
    · intro g₁ g₂ _ _ ih₁ ih₂
      rw [map_add, ih₁, ih₂, ← neg_add]
      congr 1
      let u₁ := ((Lp.memLp g₁).mono_exponent h2_le_p').toLp g₁
      let u₂ := ((Lp.memLp g₂).mono_exponent h2_le_p').toLp g₂
      have hu12 : ((Lp.memLp (g₁ + g₂)).mono_exponent h2_le_p').toLp (g₁ + g₂) = u₁ + u₂ := by
        apply Lp.ext
        filter_upwards [((Lp.memLp (g₁ + g₂)).mono_exponent h2_le_p').coeFn_toLp,
          Lp.coeFn_add g₁ g₂, Lp.coeFn_add u₁ u₂,
          ((Lp.memLp g₁).mono_exponent h2_le_p').coeFn_toLp,
          ((Lp.memLp g₂).mono_exponent h2_le_p').coeFn_toLp] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5]
      have hint : ∀ g : Lp ℂ p' haarAddCircle,
          Integrable (fun x : UnitAddCircle ↦
            fC x * (complexHilbertLp (((Lp.memLp g).mono_exponent h2_le_p').toLp g) :
              UnitAddCircle → ℂ) x) haarAddCircle := fun g ↦ by
        let u := ((Lp.memLp g).mono_exponent h2_le_p').toLp g
        have hmem : MemLp u p' haarAddCircle :=
          (Lp.memLp g).ae_eq ((Lp.memLp g).mono_exponent h2_le_p').coeFn_toLp.symm
        exact hfC.integrable_mul (memLp_iff.mpr ((hbd' u hmem).trans_lt
          (ENNReal.mul_lt_top ENNReal.coe_lt_top hmem.eLpNorm_lt_top)))
      rw [hu12, map_add, ← integral_add (hint g₁) (hint g₂)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (complexHilbertLp u₁) (complexHilbertLp u₂)] with x hx
      rw [hx, Pi.add_apply, mul_add]
    · intro a g _ ih
      rw [map_smul, ih, smul_eq_mul, mul_neg]; congr 1
      let u := ((Lp.memLp g).mono_exponent h2_le_p').toLp g
      have hau : ((Lp.memLp (a • g)).mono_exponent h2_le_p').toLp (a • g) = a • u := by
        apply Lp.ext
        filter_upwards [((Lp.memLp (a • g)).mono_exponent h2_le_p').coeFn_toLp,
          Lp.coeFn_smul a g, Lp.coeFn_smul a u,
          ((Lp.memLp g).mono_exponent h2_le_p').coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, Pi.smul_apply, h4]
      rw [hau, map_smul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul a (complexHilbertLp u)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]; ring
  have hbd_span : ∀ g ∈ Submodule.span ℂ (Set.range (fourierLp (T := 1) p')),
      ‖Λ g‖ ≤ (C : ℝ) * lpNorm f p volume * ‖g‖ := fun g hg ↦ by
    let u : Lp ℂ 2 haarAddCircle := ((Lp.memLp g).mono_exponent h2_le_p').toLp g
    have hu_p' : MemLp u p' haarAddCircle :=
      (Lp.memLp g).ae_eq ((Lp.memLp g).mono_exponent h2_le_p').coeFn_toLp.symm
    have hen : ‖Λ g‖ₑ ≤ (C : ℝ≥0∞) * eLpNorm f p volume * eLpNorm g p' haarAddCircle := by
      rw [hpair g hg, eNorm_neg]
      calc ‖∫ x : UnitAddCircle, fC x * (complexHilbertLp u : UnitAddCircle → ℂ) x
              ∂haarAddCircle‖ₑ
          ≤ eLpNorm fC p haarAddCircle * eLpNorm (complexHilbertLp u) p' haarAddCircle :=
            TauCeti.enorm_integral_mul_le
        _ ≤ eLpNorm fC p haarAddCircle * ((C : ℝ≥0∞) * eLpNorm u p' haarAddCircle) := by
            gcongr; exact hbd' u hu_p'
        _ = (C : ℝ≥0∞) * eLpNorm f p volume * eLpNorm g p' haarAddCircle := by
            have hfC_eq : eLpNorm fC p haarAddCircle = eLpNorm f p volume := by
              rw [volume_eq_haar]
              exact eLpNorm_congr_norm_ae hfC.aestronglyMeasurable hf_h.aestronglyMeasurable
                (Eventually.of_forall fun x ↦ by simp [fC])
            rw [hfC_eq, eLpNorm_congr_ae ((Lp.memLp g).mono_exponent h2_le_p').coeFn_toLp]; ring
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hf.eLpNorm_lt_top.ne) (Lp.memLp g).eLpNorm_lt_top.ne)
      hen
    rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ← Lp.norm_def] at hto
  have hbd_all : ∀ g : Lp ℂ p' haarAddCircle, ‖Λ g‖ ≤ (C : ℝ) * lpNorm f p volume * ‖g‖ := by
    refine fun g ↦ closure_minimal (s := (Submodule.span ℂ (Set.range (fourierLp (T := 1) p')) :
        Set (Lp ℂ p' haarAddCircle))) (fun x hx ↦ hbd_span x hx)
      (isClosed_le Λ.continuous.norm (continuous_const.mul continuous_norm)) ?_
    change g ∈ (Submodule.span ℂ (Set.range (fourierLp (T := 1) p'))).topologicalClosure
    rw [span_fourierLp_closure_eq_top (T := 1) (p := p') hp'_ne_top]; exact Submodule.mem_top
  have hnorm_eq : ‖Λ‖ = lpNorm (circleHilbertTransform f) p volume := by
    rw [LinearIsometry.norm_map, Lp.norm_toLp, volume_eq_haar]; simp only [lpNorm]; congr 1
    exact eLpNorm_congr_norm_ae hhC.aestronglyMeasurable hHp_h.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp [hC])
  exact hnorm_eq ▸ ContinuousLinearMap.opNorm_le_bound Λ
    (mul_nonneg C.coe_nonneg lpNorm_nonneg) hbd_all

/-! ### M. Riesz Periodic Hilbert Transform Boundedness Theorems -/

/-- **M. Riesz periodic Hilbert transform theorem (fixed exponent)**: for every $1 < p < \infty$,
the periodic Hilbert transform $\mathcal{H}$ is bounded on $L^p(\mathbb{T})$ over `Set.univ`. -/
theorem mRiesz_periodicHilbertLpBoundednessOn {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p < ∞) :
    PeriodicHilbertLpBoundednessOn Set.univ p := by
  rcases lt_or_ge p 2 with hp2 | hp2
  · exact periodicHilbertLpBoundednessOn_univ_of_lt_two hp1 hp2
  · exact periodicHilbertLpBoundednessOn_univ_of_two_le hp2 hptop

/-- **M. Riesz periodic Hilbert transform theorem (arbitrary class)**:
`PeriodicHilbertLpBoundedness` holds unconditionally on every profile class
$\mathcal{F} \subseteq (\mathbb{T} \to \mathbb{R})$. -/
theorem mRiesz_periodicHilbertLpBoundedness (ℱ : Set (UnitAddCircle → ℝ)) :
    PeriodicHilbertLpBoundedness ℱ :=
  ((periodicHilbertLpBoundedness_iff Set.univ).mpr
    (fun _ hp1 hptop ↦ mRiesz_periodicHilbertLpBoundednessOn hp1 hptop)).mono (subset_univ ℱ)

/-- Unconditional proof of `MRieszPeriodicHilbertStatement`. -/
theorem mRieszPeriodicHilbertStatement : MRieszPeriodicHilbertStatement :=
  mRieszPeriodicHilbertStatement_iff.mpr (mRiesz_periodicHilbertLpBoundedness Set.univ)

/-- Reflexive-range $L^p(\mathbb{T})$ membership: if $1 < p < \infty$,
$f \in \mathcal{D}(\mathcal{H})$, and $f \in L^p(\mathbb{T})$, then
$\mathcal{H} f \in L^p(\mathbb{T})$. -/
theorem memLp_circleHilbertTransform {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p < ∞)
    {f : UnitAddCircle → ℝ} (hdom : MemCircleMultiplierDomain hilbertTransformSymbol f)
    (hf : MemLp f p volume) : MemLp (circleHilbertTransform f) p volume := by
  obtain ⟨_, _, hbd⟩ :=
    (periodicHilbertLpBoundednessOn_iff Set.univ p).mp
      (mRiesz_periodicHilbertLpBoundednessOn hp1 hptop)
  exact (hbd f (mem_univ f) hdom hf).1

/-- Reflexive-range M. Riesz $L^p(\mathbb{T})$ norm estimate for $\mathcal{H}$: for every
$1 < p < \infty$, there exists $C > 0$ such that
$\|\mathcal{H} f\|_{L^p(\mathbb{T})} \le C \|f\|_{L^p(\mathbb{T})}$ for all
$f \in \mathcal{D}(\mathcal{H}) \cap L^p(\mathbb{T})$. -/
theorem exists_lpNorm_circleHilbertTransform_le {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p < ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : UnitAddCircle → ℝ,
      MemCircleMultiplierDomain hilbertTransformSymbol f → MemLp f p volume →
      lpNorm (circleHilbertTransform f) p volume ≤ C * lpNorm f p volume := by
  obtain ⟨C, hC, hbd⟩ :=
    (periodicHilbertLpBoundednessOn_iff Set.univ p).mp
      (mRiesz_periodicHilbertLpBoundednessOn hp1 hptop)
  exact ⟨C, hC, fun f hdom hf ↦ (hbd f (mem_univ f) hdom hf).2⟩

/-! ### Sharp $L^1(\mathbb{T})$ Endpoint Obstruction -/

private lemma abs_sin_nat_mul_le (k : ℕ) (β : ℝ) :
    |Real.sin ((k : ℝ) * β)| ≤ (k : ℝ) * |Real.sin β| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) * β = (k : ℝ) * β + β by push_cast; ring, Real.sin_add]
    calc |Real.sin ((k : ℝ) * β) * Real.cos β + Real.cos ((k : ℝ) * β) * Real.sin β|
        ≤ |Real.sin ((k : ℝ) * β)| * |Real.cos β| + |Real.cos ((k : ℝ) * β)| * |Real.sin β| := by
          simpa only [abs_mul] using abs_add_le
            (Real.sin ((k : ℝ) * β) * Real.cos β) (Real.cos ((k : ℝ) * β) * Real.sin β)
      _ ≤ ((k : ℝ) * |Real.sin β|) * 1 + 1 * |Real.sin β| := by
          gcongr <;> exact Real.abs_cos_le_one _
      _ = ((k + 1 : ℕ) : ℝ) * |Real.sin β| := by push_cast; ring

private lemma two_sin_mul_sum_sin (m : ℕ) (α : ℝ) :
    2 * Real.sin α * ∑ j ∈ Finset.range m, Real.sin (((j + 1 : ℕ) : ℝ) * (2 * α)) =
      Real.cos α - Real.cos (((2 * m + 1 : ℕ) : ℝ) * α) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 := Real.cos_sub (((2 * m + 2 : ℕ) : ℝ) * α) α
    have h2 := Real.cos_add (((2 * m + 2 : ℕ) : ℝ) * α) α
    rw [show ((2 * m + 2 : ℕ) : ℝ) * α - α = ((2 * m + 1 : ℕ) : ℝ) * α by push_cast; ring] at h1
    rw [show ((2 * m + 2 : ℕ) : ℝ) * α + α = ((2 * (m + 1) + 1 : ℕ) : ℝ) * α by
      push_cast; ring] at h2
    rw [show ((m + 1 : ℕ) : ℝ) * (2 * α) = ((2 * m + 2 : ℕ) : ℝ) * α by push_cast; ring]; linarith

private lemma abel_sum_diff_identity (D : ℕ → ℝ) (M K : ℕ) :
    (∑ j ∈ Finset.Ico M (M + K), ((j + 1 : ℝ))⁻¹ * (D (j + 1) - D j)) =
      ((M + K + 1 : ℝ))⁻¹ * D (M + K) - ((M + 1 : ℝ))⁻¹ * D M +
        ∑ j ∈ Finset.Ico M (M + K), (((j + 1 : ℝ))⁻¹ - ((j + 2 : ℝ))⁻¹) * D (j + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right M K),
      Finset.sum_Ico_succ_top (Nat.le_add_right M K), ih]; push_cast; ring

private lemma abs_sawtooth_sum_le_four (N : ℕ) (α : ℝ) :
    |∑ j ∈ Finset.range N, ((j + 1 : ℝ))⁻¹ * Real.sin (((j + 1 : ℕ) : ℝ) * (2 * α))| ≤ 4 := by
  by_cases hs : Real.sin α = 0
  · have hterm (j : ℕ) : Real.sin (((j + 1 : ℕ) : ℝ) * (2 * α)) = 0 := by
      have hle := abs_sin_nat_mul_le (2 * (j + 1)) α
      rw [show ((2 * (j + 1) : ℕ) : ℝ) * α = ((j + 1 : ℕ) : ℝ) * (2 * α) by push_cast; ring, hs,
        abs_zero, mul_zero, abs_nonpos_iff] at hle; exact hle
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [hterm j, mul_zero], abs_zero]; norm_num
  · have hpos : 0 < |Real.sin α| := abs_pos.mpr hs
    let M : ℕ := ⌊|Real.sin α|⁻¹⌋₊
    have hM_le : (M : ℝ) * |Real.sin α| ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hpos.le).trans_eq
        (inv_mul_cancel₀ hpos.ne')
    have hM_gt : 1 < ((M + 1 : ℕ) : ℝ) * |Real.sin α| :=
      (inv_mul_cancel₀ hpos.ne').symm.trans_lt
        (mul_lt_mul_of_pos_right (by simpa [M] using Nat.lt_floor_add_one |Real.sin α|⁻¹) hpos)
    have hhead (L : ℕ) (hLM : L ≤ M) :
        |∑ j ∈ Finset.range L, ((j + 1 : ℝ))⁻¹ * Real.sin (((j + 1 : ℕ) : ℝ) * (2 * α))| ≤ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ : ℕ ↦ 2 * |Real.sin α|) fun j _ ↦ ?_).trans ?_)
      · have hj1 : (0 : ℝ) < (j + 1 : ℝ) := by positivity
        rw [abs_mul, abs_of_pos (inv_pos.mpr hj1)]
        have hle := abs_sin_nat_mul_le (2 * (j + 1)) α
        rw [show ((2 * (j + 1) : ℕ) : ℝ) * α = ((j + 1 : ℕ) : ℝ) * (2 * α) by push_cast; ring]
          at hle
        calc (j + 1 : ℝ)⁻¹ * |Real.sin (((j + 1 : ℕ) : ℝ) * (2 * α))|
            ≤ (j + 1 : ℝ)⁻¹ * (((2 * (j + 1) : ℕ) : ℝ) * |Real.sin α|) := by gcongr
          _ = 2 * |Real.sin α| := by push_cast; field_simp [hj1.ne']
      · calc (∑ _ ∈ Finset.range L, 2 * |Real.sin α|)
            = 2 * ((L : ℝ) * |Real.sin α|) := by simp [mul_left_comm]
          _ ≤ 2 * ((M : ℝ) * |Real.sin α|) := by gcongr
          _ ≤ 2 := by linarith
    by_cases hNM : N ≤ M
    · exact (hhead N hNM).trans (by norm_num)
    · push Not at hNM
      let D : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, Real.sin (((j + 1 : ℕ) : ℝ) * (2 * α))
      have hD_bd (m : ℕ) : |D m| ≤ |Real.sin α|⁻¹ := by
        have hcos : |Real.cos α - Real.cos (((2 * m + 1 : ℕ) : ℝ) * α)| ≤ 2 := by
          have hc1 := Real.abs_cos_le_one α
          have hc2 := Real.abs_cos_le_one (((2 * m + 1 : ℕ) : ℝ) * α)
          exact (abs_sub _ _).trans (by linarith)
        have hmul : 2 * |Real.sin α| * |D m| ≤ 2 := by
          calc 2 * |Real.sin α| * |D m| = |2 * Real.sin α * D m| := by
                rw [abs_mul (2 * Real.sin α), abs_mul 2, abs_of_pos (two_pos : (0 : ℝ) < 2)]
            _ ≤ 2 := (two_sin_mul_sum_sin m α) ▸ hcos
        simpa [mul_inv_cancel_right₀ hpos.ne'] using
          mul_le_mul_of_nonneg_right (by linarith : |D m| * |Real.sin α| ≤ 1)
            (inv_nonneg.mpr hpos.le)
      let K : ℕ := N - M
      rw [← Nat.add_sub_of_le hNM.le, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right M K)]
      have htail : |∑ j ∈ Finset.Ico M (M + K),
          ((j + 1 : ℝ))⁻¹ * Real.sin (((j + 1 : ℕ) : ℝ) * (2 * α))| ≤ 2 := by
        simp_rw [show ∀ j : ℕ, Real.sin (((j + 1 : ℕ) : ℝ) * (2 * α)) = D (j + 1) - D j from
          fun j ↦ by simp [D, Finset.sum_range_succ]]
        rw [abel_sum_diff_identity D M K]
        have htele (k : ℕ) : (∑ j ∈ Finset.Ico M (M + k), (((j + 1 : ℝ))⁻¹ - ((j + 2 : ℝ))⁻¹)) =
            ((M + 1 : ℝ))⁻¹ - ((M + k + 1 : ℝ))⁻¹ := by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right M k), ih]
            push_cast; ring
        have h1 : |((M + K + 1 : ℝ))⁻¹ * D (M + K) - ((M + 1 : ℝ))⁻¹ * D M +
            ∑ j ∈ Finset.Ico M (M + K), (((j + 1 : ℝ))⁻¹ - ((j + 2 : ℝ))⁻¹) * D (j + 1)| ≤
            ((M + K + 1 : ℝ))⁻¹ * |Real.sin α|⁻¹ + ((M + 1 : ℝ))⁻¹ * |Real.sin α|⁻¹ +
              ∑ j ∈ Finset.Ico M (M + K),
                (((j + 1 : ℝ))⁻¹ - ((j + 2 : ℝ))⁻¹) * |Real.sin α|⁻¹ := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul, abs_of_pos (by positivity)]; gcongr; exact hD_bd _
          · rw [abs_mul, abs_of_pos (by positivity)]; gcongr; exact hD_bd _
          · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            have hnn : 0 ≤ ((j + 1 : ℝ))⁻¹ - ((j + 2 : ℝ))⁻¹ :=
              sub_nonneg.mpr (by gcongr; linarith)
            rw [abs_mul, abs_of_nonneg hnn]; gcongr; exact hD_bd _
        rw [← Finset.sum_mul, htele K, show ((M + K + 1 : ℝ))⁻¹ * |Real.sin α|⁻¹ +
          ((M + 1 : ℝ))⁻¹ * |Real.sin α|⁻¹ +
          (((M + 1 : ℝ))⁻¹ - ((M + K + 1 : ℝ))⁻¹) * |Real.sin α|⁻¹ =
          2 / (((M + 1 : ℕ) : ℝ) * |Real.sin α|) by push_cast; field_simp [hpos.ne']; ring] at h1
        exact h1.trans (div_le_self zero_le_two hM_gt.le)
      exact (abs_add_le _ _).trans (by linarith [hhead M le_rfl, htail])

private lemma sawtooth_hilbert_props (N : ℕ) :
    let fN : UnitAddCircle → ℝ := ∑ j ∈ Finset.range N, ((j + 1 : ℝ))⁻¹ • sinMode ((j + 1 : ℕ) : ℤ)
    SummableCircleMultiplier hilbertTransformSymbol fN ∧ Continuous fN ∧ circleHilbertTransform fN =
      -(∑ j ∈ Finset.range N, ((j + 1 : ℝ))⁻¹ • cosMode ((j + 1 : ℕ) : ℤ)) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, neg_zero]
    exact ⟨by rw [summableCircleMultiplier_iff]; simp, continuous_const,
      circleHilbertTransform_zero_right⟩
  | succ k ih =>
    rcases ih with ⟨hsk, hck, hHk⟩
    let m : ℤ := ((k + 1 : ℕ) : ℤ)
    have hsum_m := summableCircleMultiplier_sinMode hilbertTransformSymbol (by omega : m ≠ 0)
    have hsk_int : Integrable (∑ j ∈ Finset.range k,
        ((j + 1 : ℝ))⁻¹ • sinMode ((j + 1 : ℕ) : ℤ)) volume :=
      hck.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have htk_cont : Continuous (((k + 1 : ℝ))⁻¹ • sinMode m) :=
      continuous_const.smul (continuous_sinMode m)
    have htk_int := ((memLp_sinMode m 2).integrable one_le_two).smul ((k + 1 : ℝ))⁻¹
    have htk_sum := hsum_m.smul ((k + 1 : ℝ))⁻¹
    simp only [Finset.sum_range_succ]
    refine ⟨hsk.add hsk_int htk_int htk_sum, hck.add htk_cont, ?_⟩
    rw [circleHilbertTransform_def, circleMultiplier_add_of_summable hsk_int htk_int hsk htk_sum,
      ← circleHilbertTransform_def, hHk, circleMultiplier_smul_of_summable ((k + 1 : ℝ))⁻¹ hsum_m,
      ← circleHilbertTransform_def, circleHilbertTransform_sinMode (by omega : 0 < m), smul_neg,
      neg_add]

/-- Endpoint failure of M. Riesz boundedness at $p = 1$ on `Set.univ`: the periodic Hilbert
transform is unbounded on $L^1(\mathbb{T})$. -/
theorem not_periodicHilbertLpBoundednessOn_univ_one :
    ¬ PeriodicHilbertLpBoundednessOn Set.univ 1 := by
  rw [periodicHilbertLpBoundednessOn_iff]
  rintro ⟨C, hC, hbd⟩
  have hharm (N : ℕ) : ∑ j ∈ Finset.range N, ((j + 1 : ℝ))⁻¹ ≤ 4 * C + 1 := by
    let fN : UnitAddCircle → ℝ :=
      ∑ j ∈ Finset.range N, ((j + 1 : ℝ))⁻¹ • sinMode ((j + 1 : ℕ) : ℤ)
    have hpkg := sawtooth_hilbert_props N
    have hfN_bd (x : UnitAddCircle) : |fN x| ≤ 4 := by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [show fN (y : UnitAddCircle) =
          ∑ j ∈ Finset.range N, ((j + 1 : ℝ))⁻¹ *
            Real.sin (((j + 1 : ℕ) : ℝ) * (2 * (Real.pi * y))) by
        simp only [fN, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sinMode_apply,
          fourier_coe_apply]
        refine Finset.sum_congr rfl fun j _ ↦ congr_arg _ ?_
        rw [show (2 : ℂ) * Real.pi * Complex.I * (((j + 1 : ℕ) : ℤ) : ℂ) * (y : ℂ) / (1 : ℝ) =
          ((((j + 1 : ℕ) : ℝ) * (2 * (Real.pi * y)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add]]
      exact abs_sawtooth_sum_le_four N (Real.pi * y)
    have hfN_mem2 : MemLp fN 2 (volume : Measure UnitAddCircle) :=
      MemLp.of_bound hpkg.2.1.aestronglyMeasurable 4
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hfN_bd x)
    have hH_cont : Continuous (circleHilbertTransform fN) := by
      rw [circleHilbertTransform_def]; exact continuous_circleMultiplier_of_summable hpkg.1
    let HN : ℝ := ∑ j ∈ Finset.range N, ((j + 1 : ℝ))⁻¹
    have hH0 : circleHilbertTransform fN 0 = -HN := by
      rw [hpkg.2.2, Pi.neg_apply, Finset.sum_apply]; simp [HN, cosMode_apply]
    let U : Set UnitAddCircle := {x | circleHilbertTransform fN x < -HN + 1}
    have hU_open : IsOpen U := isOpen_lt hH_cont continuous_const
    have h0U : (0 : UnitAddCircle) ∈ U := by
      change circleHilbertTransform fN 0 < -HN + 1; linarith
    have hU_pos : 0 < (volume : Measure UnitAddCircle) U := hU_open.measure_pos volume ⟨0, h0U⟩
    have hU_lt_top : (volume : Measure UnitAddCircle) U < ∞ := measure_lt_top volume U
    have hU_real_pos : 0 < ((volume : Measure UnitAddCircle) U).toReal :=
      ENNReal.toReal_pos hU_pos.ne' hU_lt_top.ne
    let g : UnitAddCircle → ℝ := U.indicator (fun _ ↦ (1 : ℝ))
    have hg_mem2 : MemLp g 2 (volume : Measure UnitAddCircle) :=
      memLp_indicator_const 2 hU_open.measurableSet.nullMeasurableSet 1 (Or.inr hU_lt_top.ne)
    have hg_mem1 : MemLp g 1 (volume : Measure UnitAddCircle) := hg_mem2.mono_exponent one_le_two
    have hg_norm1 : lpNorm g 1 (volume : Measure UnitAddCircle) =
        ((volume : Measure UnitAddCircle) U).toReal := by
      simp only [lpNorm, g]
      rw [eLpNorm_indicator_const hU_open.measurableSet.nullMeasurableSet one_ne_zero
        ENNReal.one_ne_top]
      simp
    rcases hbd g (mem_univ g) (memCircleMultiplierDomain_hilbert_of_memLp_two hg_mem2) hg_mem1
      with ⟨hHg_mem1, hHg_le⟩
    have hHg_int : Integrable (circleHilbertTransform g) (volume : Measure UnitAddCircle) :=
      memLp_one_iff_integrable.mp hHg_mem1
    have hlow : (HN - 1) * ((volume : Measure UnitAddCircle) U).toReal ≤
        -∫ x : UnitAddCircle, circleHilbertTransform fN x * g x := by
      have hrewrite : -∫ x : UnitAddCircle, circleHilbertTransform fN x * g x =
          ∫ x in U, (-circleHilbertTransform fN x) := by
        rw [← integral_neg, ← integral_indicator hU_open.measurableSet]
        congr 1 with x; by_cases hx : x ∈ U <;> simp [g, hx]
      rw [hrewrite]
      calc (HN - 1) * ((volume : Measure UnitAddCircle) U).toReal
          = ∫ _ in U, (HN - 1 : ℝ) := by
            rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in U, (-circleHilbertTransform fN x) :=
            setIntegral_mono_on (integrableOn_const (hs := hU_lt_top.ne))
              (hH_cont.neg.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)).integrableOn
              hU_open.measurableSet fun x hx ↦ by
                have : circleHilbertTransform fN x < -HN + 1 := hx; linarith
    have hhigh : ∫ x : UnitAddCircle, fN x * circleHilbertTransform g x ≤
        4 * lpNorm (circleHilbertTransform g) 1 volume := by
      have hprod_int : Integrable (fun x : UnitAddCircle ↦ fN x * circleHilbertTransform g x)
          volume :=
        hfN_mem2.integrable_mul (by
          rw [circleHilbertTransform_def]
          exact memLp_circleMultiplier_two hilbertTransformSymbol g)
      calc ∫ x : UnitAddCircle, fN x * circleHilbertTransform g x
          ≤ ∫ x : UnitAddCircle, 4 * |circleHilbertTransform g x| :=
            integral_mono hprod_int (hHg_int.abs.const_mul 4) fun x ↦
              (le_abs_self _).trans ((abs_mul _ _).le.trans
                (mul_le_mul_of_nonneg_right (hfN_bd x) (abs_nonneg _)))
        _ = 4 * ∫ x : UnitAddCircle, |circleHilbertTransform g x| := integral_const_mul _ _
        _ = 4 * lpNorm (circleHilbertTransform g) 1 volume := by
            congr 1
            rw [lpNorm_eq_integral_norm_rpow_toReal one_ne_zero ENNReal.one_ne_top
              hHg_mem1.aestronglyMeasurable]
            simp [Real.norm_eq_abs]
    have hskew := integral_circleHilbertTransform_mul_eq_neg hfN_mem2 hg_mem2
    have hcomb : (HN - 1) * ((volume : Measure UnitAddCircle) U).toReal ≤
        (4 * C) * ((volume : Measure UnitAddCircle) U).toReal := calc
      (HN - 1) * ((volume : Measure UnitAddCircle) U).toReal
          ≤ -∫ x : UnitAddCircle, circleHilbertTransform fN x * g x := hlow
      _ = ∫ x : UnitAddCircle, fN x * circleHilbertTransform g x := by rw [hskew, neg_neg]
      _ ≤ 4 * lpNorm (circleHilbertTransform g) 1 volume := hhigh
      _ ≤ 4 * (C * lpNorm g 1 volume) := by gcongr
      _ = (4 * C) * ((volume : Measure UnitAddCircle) U).toReal := by rw [hg_norm1]; ring
    linarith [le_of_mul_le_mul_right hcomb hU_real_pos]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp
    (summable_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ by simpa using hharm N))

end FractionalPrimitiveEquations

end PeriodicHilbertRieszBounds
