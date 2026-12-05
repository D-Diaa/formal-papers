module

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.DyadicChaining
public import PaperLib.Probability.StochasticProcess.Modification

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification

/-!
# Banach-Valued Hölder Path Spaces and Quantitative $L^p$ Dyadic Chaining

This module develops Banach-valued $\theta$-Hölder path spaces $\mathcal{C}^\theta([0, T]; E)$
over compact intervals $[0, T]$, establishes their normed vector space structure and Banach
completeness, proves the deterministic dyadic-chaining Hölder seminorm bound and the quantitative
$L^p(\Omega; \mathcal{C}^\theta([0, T]; E))$ moment inequality (with a continuous modification
companion), and deduces almost-sure and $L^p$ convergence of telescoping
$L^p(\Omega; \mathcal{C}^\theta([0, T]; E))$-summable sequences of processes.

## Main declarations

* `ProbabilityTheory.holderPathSeminorm`, `ProbabilityTheory.holderPathENorm`,
  `ProbabilityTheory.MemHolderPath`: extended $\theta$-Hölder seminorm, full path norm, and
  membership predicate on `Set.Icc (0 : ℝ) T → E`, with `_def`/`_iff`, algebraic, pointwise,
  continuity, and dyadic-supremum API.
* `ProbabilityTheory.HolderPath`: bundled space $\mathcal{C}^\theta([0, T]; E)$ with `FunLike`,
  `@[ext]`, `NormedAddCommGroup`, `NormedSpace ℝ`, and `CompleteSpace`.
* `ProbabilityTheory.holderPathSeminorm_le_tsum_dyadicMax`,
  `ProbabilityTheory.aemeasurable_holderPathSeminorm_of_continuous`,
  `ProbabilityTheory.aemeasurable_holderPathENorm_of_continuous`: deterministic dyadic-chaining
  bound and measurability of Hölder norms for almost surely continuous processes.
* `ProbabilityTheory.exists_lintegral_holderPathSeminorm_rpow_le`,
  `ProbabilityTheory.exists_lintegral_holderPathENorm_rpow_le`,
  `ProbabilityTheory.exists_continuous_modification_lintegral_holderPathENorm_rpow_le`:
  quantitative $L^p(\Omega; \mathcal{C}^\theta([0, T]; E))$ moment bounds and continuous
  modification companion.
* `ProbabilityTheory.exists_ae_memHolderPath_tendsto_of_summable_rpow`: telescoping convergence of
  $L^p(\Omega; \mathcal{C}^\theta([0, T]; E))$-summable sequences of processes.
* `ProbabilityTheory.memHolderPath_id_real`, `ProbabilityTheory.not_memHolderPath_step_real`:
  positive and negative nontriviality witnesses on `[0, 1] → ℝ`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Extended $\theta$-Hölder seminorm and path norm on $[0, T]$ -/

section HolderPathENorm

variable {E : Type*} [NormedAddCommGroup E]

/-- Extended $\theta$-Hölder seminorm of `f : Set.Icc (0 : ℝ) T → E`, defined as the supremum of
`‖f t - f s‖ₑ / ENNReal.ofReal ((t - s) ^ θ)` over `s < t` in `[0, T]`. -/
noncomputable def holderPathSeminorm (T θ : ℝ) (f : Icc (0 : ℝ) T → E) : ℝ≥0∞ :=
  ⨆ (s : Icc (0 : ℝ) T) (t : Icc (0 : ℝ) T) (_ : (s : ℝ) < (t : ℝ)),
    ‖f t - f s‖ₑ / ENNReal.ofReal (((t : ℝ) - (s : ℝ)) ^ θ)

/-- Definitional expansion of `ProbabilityTheory.holderPathSeminorm`. -/
theorem holderPathSeminorm_def (T θ : ℝ) (f : Icc (0 : ℝ) T → E) :
    holderPathSeminorm T θ f = ⨆ (s : Icc (0 : ℝ) T) (t : Icc (0 : ℝ) T) (_ : (s : ℝ) < (t : ℝ)),
      ‖f t - f s‖ₑ / ENNReal.ofReal (((t : ℝ) - (s : ℝ)) ^ θ) := rfl

/-- Extended full $\theta$-Hölder path norm `(⨆ t, ‖f t‖ₑ) + holderPathSeminorm T θ f`. -/
noncomputable def holderPathENorm (T θ : ℝ) (f : Icc (0 : ℝ) T → E) : ℝ≥0∞ :=
  (⨆ t : Icc (0 : ℝ) T, ‖f t‖ₑ) + holderPathSeminorm T θ f

/-- Definitional expansion of `ProbabilityTheory.holderPathENorm`. -/
theorem holderPathENorm_def (T θ : ℝ) (f : Icc (0 : ℝ) T → E) :
    holderPathENorm T θ f = (⨆ t : Icc (0 : ℝ) T, ‖f t‖ₑ) + holderPathSeminorm T θ f := rfl

/-- Membership predicate for the $\theta$-Hölder path space on `[0, T]`. -/
def MemHolderPath (T θ : ℝ) (f : Icc (0 : ℝ) T → E) : Prop :=
  holderPathENorm T θ f < ∞

/-- Definitional expansion of `ProbabilityTheory.MemHolderPath`. -/
theorem memHolderPath_def (T θ : ℝ) (f : Icc (0 : ℝ) T → E) :
    MemHolderPath T θ f = (holderPathENorm T θ f < ∞) := rfl

/-- Equivalence characterization of `ProbabilityTheory.MemHolderPath`. -/
@[simp, grind =] theorem memHolderPath_iff {T θ : ℝ} {f : Icc (0 : ℝ) T → E} :
    MemHolderPath T θ f ↔ holderPathENorm T θ f < ∞ := Iff.rfl

/-- `holderPathSeminorm` vanishes on the zero path. -/
@[simp, grind =] theorem holderPathSeminorm_zero (T θ : ℝ) :
    holderPathSeminorm T θ (0 : Icc (0 : ℝ) T → E) = 0 := by simp [holderPathSeminorm_def]

/-- `holderPathENorm` vanishes on the zero path. -/
@[simp, grind =] theorem holderPathENorm_zero (T θ : ℝ) :
    holderPathENorm T θ (0 : Icc (0 : ℝ) T → E) = 0 := by simp [holderPathENorm_def]

theorem memHolderPath_zero (T θ : ℝ) : MemHolderPath T θ (0 : Icc (0 : ℝ) T → E) := by
  simp [memHolderPath_iff]

@[simp, grind =] theorem holderPathSeminorm_neg (T θ : ℝ) (f : Icc (0 : ℝ) T → E) :
    holderPathSeminorm T θ (-f) = holderPathSeminorm T θ f :=
  iSup_congr fun s ↦ iSup_congr fun t ↦ iSup_congr fun _ ↦ by
    simp only [Pi.neg_apply]; rw [show -f t - -f s = -(f t - f s) by abel, eNorm_neg]

@[simp, grind =] theorem holderPathENorm_neg (T θ : ℝ) (f : Icc (0 : ℝ) T → E) :
    holderPathENorm T θ (-f) = holderPathENorm T θ f := by simp [holderPathENorm_def]

/-- Closure of `MemHolderPath` under negation. -/
theorem MemHolderPath.neg {T θ : ℝ} {f : Icc (0 : ℝ) T → E} (hf : MemHolderPath T θ f) :
    MemHolderPath T θ (-f) := by simpa [memHolderPath_iff] using hf

/-- Triangle inequality for `holderPathSeminorm`. -/
theorem holderPathSeminorm_add_le (T θ : ℝ) (f g : Icc (0 : ℝ) T → E) :
    holderPathSeminorm T θ (f + g) ≤ holderPathSeminorm T θ f + holderPathSeminorm T θ g :=
  iSup_le fun s ↦ iSup_le fun t ↦ iSup_le fun hst ↦ by
    have h1 : ‖(f + g) t - (f + g) s‖ₑ ≤ ‖f t - f s‖ₑ + ‖g t - g s‖ₑ := by
      simp only [Pi.add_apply]
      rw [show f t + g t - (f s + g s) = (f t - f s) + (g t - g s) by abel]
      exact eNorm_add_le _ _
    exact (ENNReal.div_le_div_right h1 _).trans <| ENNReal.add_div.trans_le <| add_le_add
      (le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le hst le_rfl)))
      (le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le hst le_rfl)))

/-- Triangle inequality for `holderPathENorm`. -/
theorem holderPathENorm_add_le (T θ : ℝ) (f g : Icc (0 : ℝ) T → E) :
    holderPathENorm T θ (f + g) ≤ holderPathENorm T θ f + holderPathENorm T θ g :=
  (add_le_add (iSup_le fun t ↦ (eNorm_add_le (f t) (g t)).trans
      (add_le_add (le_iSup (fun u ↦ ‖f u‖ₑ) t) (le_iSup (fun u ↦ ‖g u‖ₑ) t)))
    (holderPathSeminorm_add_le T θ f g)).trans_eq (by simp only [holderPathENorm_def]; ac_rfl)

/-- Closure of `MemHolderPath` under pointwise addition. -/
theorem MemHolderPath.add {T θ : ℝ} {f g : Icc (0 : ℝ) T → E}
    (hf : MemHolderPath T θ f) (hg : MemHolderPath T θ g) : MemHolderPath T θ (f + g) :=
  (holderPathENorm_add_le T θ f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

/-- Subadditivity of `holderPathENorm` under subtraction. -/
theorem holderPathENorm_sub_le (T θ : ℝ) (f g : Icc (0 : ℝ) T → E) :
    holderPathENorm T θ (f - g) ≤ holderPathENorm T θ f + holderPathENorm T θ g := by
  rw [sub_eq_add_neg]; simpa only [holderPathENorm_neg] using holderPathENorm_add_le T θ f (-g)

/-- Closure of `MemHolderPath` under pointwise subtraction. -/
theorem MemHolderPath.sub {T θ : ℝ} {f g : Icc (0 : ℝ) T → E}
    (hf : MemHolderPath T θ f) (hg : MemHolderPath T θ g) : MemHolderPath T θ (f - g) :=
  (holderPathENorm_sub_le T θ f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

/-- Pointwise extended-norm bound by `holderPathENorm`. -/
theorem enorm_apply_le_holderPathENorm (T θ : ℝ) (f : Icc (0 : ℝ) T → E) (t : Icc (0 : ℝ) T) :
    ‖f t‖ₑ ≤ holderPathENorm T θ f :=
  (le_iSup (fun u : Icc (0 : ℝ) T ↦ ‖f u‖ₑ) t).trans le_self_add

/-- Upper bound of `holderPathSeminorm` by `holderPathENorm`. -/
theorem holderPathSeminorm_le_holderPathENorm (T θ : ℝ) (f : Icc (0 : ℝ) T → E) :
    holderPathSeminorm T θ f ≤ holderPathENorm T θ f := le_add_self

/-- Increment bound `‖f t - f s‖ₑ ≤ holderPathSeminorm T θ f * ENNReal.ofReal (|t - s| ^ θ)`. -/
theorem enorm_sub_le_holderPathSeminorm (T θ : ℝ) (f : Icc (0 : ℝ) T → E) (s t : Icc (0 : ℝ) T) :
    ‖f t - f s‖ₑ ≤ holderPathSeminorm T θ f * ENNReal.ofReal (|(t : ℝ) - (s : ℝ)| ^ θ) := by
  have hlt (u v : Icc (0 : ℝ) T) (huv : (u : ℝ) < (v : ℝ)) :
      ‖f v - f u‖ₑ ≤ holderPathSeminorm T θ f * ENNReal.ofReal (|(v : ℝ) - (u : ℝ)| ^ θ) := by
    rw [abs_of_pos (sub_pos.mpr huv), ← ENNReal.div_le_iff_le_mul
      (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr huv) θ)).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    exact le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le huv le_rfl))
  rcases lt_trichotomy (s : ℝ) (t : ℝ) with hst | hst | hts
  · exact hlt s t hst
  · rw [show t = s from Subtype.ext hst.symm, sub_self, eNorm_zero]; exact zero_le
  · rw [eNorm_sub_rev, abs_sub_comm]; exact hlt t s hts

/-- Non-degeneracy of `holderPathENorm`: `holderPathENorm T θ f = 0 ↔ f = 0`. -/
@[simp, grind =] theorem holderPathENorm_eq_zero_iff (T θ : ℝ) (f : Icc (0 : ℝ) T → E) :
    holderPathENorm T θ f = 0 ↔ f = 0 :=
  ⟨fun h ↦ funext fun t ↦ eNorm_eq_zero.mp
    (le_antisymm ((enorm_apply_le_holderPathENorm T θ f t).trans_eq h) zero_le),
   fun h ↦ h ▸ holderPathENorm_zero T θ⟩

/-- Control of `holderPathENorm` by the initial value at `0` and `holderPathSeminorm`. -/
theorem holderPathENorm_le_eval_zero_add_holderPathSeminorm {T θ : ℝ} (hT : 0 ≤ T) (hθ : 0 < θ)
    (f : Icc (0 : ℝ) T → E) :
    holderPathENorm T θ f ≤
      ‖f ⟨0, ⟨le_rfl, hT⟩⟩‖ₑ + ENNReal.ofReal (1 + T ^ θ) * holderPathSeminorm T θ f := by
  have hsup : (⨆ t : Icc (0 : ℝ) T, ‖f t‖ₑ) ≤
      ‖f ⟨0, ⟨le_rfl, hT⟩⟩‖ₑ + ENNReal.ofReal (T ^ θ) * holderPathSeminorm T θ f :=
    iSup_le fun t ↦ by
      have htri : ‖f t‖ₑ ≤ ‖f ⟨0, ⟨le_rfl, hT⟩⟩‖ₑ + ‖f t - f ⟨0, ⟨le_rfl, hT⟩⟩‖ₑ := by
        simpa [add_comm] using eNorm_add_le (f ⟨0, ⟨le_rfl, hT⟩⟩) (f t - f ⟨0, ⟨le_rfl, hT⟩⟩)
      refine htri.trans (add_le_add le_rfl ?_)
      refine (enorm_sub_le_holderPathSeminorm T θ f ⟨0, ⟨le_rfl, hT⟩⟩ t).trans ?_
      rw [mul_comm]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal <| by
        rw [sub_zero, abs_of_nonneg t.2.1]; exact Real.rpow_le_rpow t.2.1 t.2.2 hθ.le) _
  exact (add_le_add hsup le_rfl).trans_eq <| by
    rw [ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hT θ), ENNReal.ofReal_one, add_mul,
      one_mul, add_assoc, add_comm (holderPathSeminorm T θ f)]

/-- Every path satisfying `MemHolderPath T θ f` with `0 < θ` is continuous on `[0, T]`. -/
theorem continuous_of_memHolderPath {T θ : ℝ} (hθ : 0 < θ) {f : Icc (0 : ℝ) T → E}
    (hf : MemHolderPath T θ f) : Continuous f := by
  have hsemi_lt := (holderPathSeminorm_le_holderPathENorm T θ f).trans_lt hf
  set C : ℝ≥0 := (holderPathSeminorm T θ f).toNNReal; set θ' : ℝ≥0 := ⟨θ, hθ.le⟩
  have hhold : HolderWith C θ' f := fun s t ↦ by
    rw [eDist_eq_eNorm_sub, eNorm_sub_rev, ENNReal.coe_toNNReal hsemi_lt.ne]
    refine (enorm_sub_le_holderPathSeminorm T θ f s t).trans_eq (congrArg _ ?_)
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      show (θ' : ℝ) = θ from rfl, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hθ.le]
  exact hhold.continuous (show (0 : ℝ≥0) < θ' from hθ)

/-- For a continuous path `f : Set.Icc (0 : ℝ) T → E`, `holderPathSeminorm T θ f` equals the
supremum restricted to dyadic pairs `s, t ∈ dyadicGridSet 0 T` with `s < t`. -/
theorem holderPathSeminorm_eq_iSup_dyadic {T θ : ℝ} {f : Icc (0 : ℝ) T → E} (hf : Continuous f) :
    holderPathSeminorm T θ f =
      ⨆ (s : Icc (0 : ℝ) T) (_ : s ∈ dyadicGridSet 0 T)
        (t : Icc (0 : ℝ) T) (_ : t ∈ dyadicGridSet 0 T) (_ : (s : ℝ) < (t : ℝ)),
        ‖f t - f s‖ₑ / ENNReal.ofReal (((t : ℝ) - (s : ℝ)) ^ θ) := by
  refine le_antisymm (iSup_le fun s ↦ iSup_le fun t ↦ iSup_le fun hst ↦ ?_)
    (iSup_le fun s ↦ iSup_le fun _ ↦ iSup_le fun t ↦ iSup_le fun _ ↦
      iSup_le fun hst ↦ le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le hst le_rfl)))
  have hT : 0 ≤ T := s.2.1.trans s.2.2
  obtain ⟨sn, hsn_mem, hsn_lim⟩ :=
    mem_closure_iff_seq_limit.mp ((dense_dyadicGridSet hT).closure_eq.symm ▸ mem_univ s)
  obtain ⟨tn, htn_mem, htn_lim⟩ :=
    mem_closure_iff_seq_limit.mp ((dense_dyadicGridSet hT).closure_eq.symm ▸ mem_univ t)
  have hdiff_lim : Tendsto (fun n ↦ (tn n : ℝ) - (sn n : ℝ)) atTop (𝓝 ((t : ℝ) - (s : ℝ))) :=
    (continuous_subtype_val.continuousAt.tendsto.comp htn_lim).sub
      (continuous_subtype_val.continuousAt.tendsto.comp hsn_lim)
  have hquot_lim := ENNReal.Tendsto.div
    (continuous_eNorm.continuousAt.tendsto.comp
      (((hf.tendsto t).comp htn_lim).sub ((hf.tendsto s).comp hsn_lim)))
    (Or.inr (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hst) θ)).ne')
    ((ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuousAt_rpow_const _ θ (Or.inl (sub_pos.mpr hst).ne')).tendsto.comp hdiff_lim))
    (Or.inl ENNReal.ofReal_ne_top)
  exact le_of_tendsto hquot_lim
    ((hdiff_lim.eventually (Ioi_mem_nhds (sub_pos.mpr hst))).mono fun n hn ↦
      le_iSup_of_le (sn n) (le_iSup_of_le (hsn_mem n)
        (le_iSup_of_le (tn n) (le_iSup_of_le (htn_mem n) (le_iSup_of_le (sub_pos.mp hn) le_rfl)))))

end HolderPathENorm

section HolderPathSMul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Absolute homogeneity of `holderPathSeminorm` under real scalar multiplication. -/
theorem holderPathSeminorm_smul (T θ : ℝ) (c : ℝ) (f : Icc (0 : ℝ) T → E) :
    holderPathSeminorm T θ (c • f) = ‖c‖ₑ * holderPathSeminorm T θ f := by
  simp only [holderPathSeminorm_def, Pi.smul_apply]
  rw [ENNReal.mul_iSup]; refine iSup_congr fun s ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_congr fun t ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
  rw [← smul_sub, eNorm_smul, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

/-- Absolute homogeneity of `holderPathENorm` under real scalar multiplication. -/
theorem holderPathENorm_smul (T θ : ℝ) (c : ℝ) (f : Icc (0 : ℝ) T → E) :
    holderPathENorm T θ (c • f) = ‖c‖ₑ * holderPathENorm T θ f := by
  simp only [holderPathENorm_def, Pi.smul_apply, eNorm_smul, holderPathSeminorm_smul]
  rw [← ENNReal.mul_iSup, mul_add]

/-- Closure of `MemHolderPath` under real scalar multiplication. -/
theorem MemHolderPath.smul {T θ : ℝ} {f : Icc (0 : ℝ) T → E} (c : ℝ)
    (hf : MemHolderPath T θ f) : MemHolderPath T θ (c • f) := by
  rw [memHolderPath_iff, holderPathENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hf

end HolderPathSMul

/-! ### Bundled $\theta$-Hölder Banach space $\mathcal{C}^\theta([0, T]; E)$ -/

/-- The bundled space $\mathcal{C}^\theta([0, T]; E)$ of paths `Set.Icc (0 : ℝ) T → E` with
finite extended $\theta$-Hölder norm `holderPathENorm T θ`. -/
structure HolderPath (T θ : ℝ) (E : Type*) [NormedAddCommGroup E] where
  /-- The underlying path on `[0, T]`. -/
  toFun : Icc (0 : ℝ) T → E
  /-- Finiteness of the extended $\theta$-Hölder norm. -/
  memHolderPath' : MemHolderPath T θ toFun

namespace HolderPath

section Algebraic

variable {T θ : ℝ} {E : Type*} [NormedAddCommGroup E]

/-- Coercion of `HolderPath T θ E` to functions `Set.Icc (0 : ℝ) T → E`. -/
instance instFunLike : FunLike (HolderPath T θ E) (Icc (0 : ℝ) T) E where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] theorem mk_apply (f : Icc (0 : ℝ) T → E) (hf : MemHolderPath T θ f)
    (t : Icc (0 : ℝ) T) : (⟨f, hf⟩ : HolderPath T θ E) t = f t := rfl

/-- Every element of `HolderPath T θ E` satisfies `MemHolderPath T θ`. -/
theorem memHolderPath (f : HolderPath T θ E) : MemHolderPath T θ f := f.memHolderPath'

/-- Every element of `HolderPath T θ E` is continuous when `0 < θ`. -/
theorem continuous (f : HolderPath T θ E) (hθ : 0 < θ) : Continuous f :=
  continuous_of_memHolderPath hθ f.memHolderPath

/-- Two elements of `HolderPath T θ E` coincide iff they agree pointwise on `[0, T]`. -/
@[ext] theorem ext {f g : HolderPath T θ E} (h : ∀ t : Icc (0 : ℝ) T, f t = g t) : f = g :=
  DFunLike.ext f g h

/-- Zero path in `HolderPath T θ E`. -/
instance instZero : Zero (HolderPath T θ E) := ⟨⟨0, memHolderPath_zero T θ⟩⟩

/-- Pointwise addition on `HolderPath T θ E`. -/
instance instAdd : Add (HolderPath T θ E) :=
  ⟨fun f g ↦ ⟨f + g, f.memHolderPath.add g.memHolderPath⟩⟩

/-- Pointwise negation on `HolderPath T θ E`. -/
instance instNeg : Neg (HolderPath T θ E) := ⟨fun f ↦ ⟨-f, f.memHolderPath.neg⟩⟩

/-- Pointwise subtraction on `HolderPath T θ E`. -/
instance instSub : Sub (HolderPath T θ E) :=
  ⟨fun f g ↦ ⟨f - g, f.memHolderPath.sub g.memHolderPath⟩⟩

/-- Natural-number scalar multiplication on `HolderPath T θ E`. -/
instance instSMulNat : SMul ℕ (HolderPath T θ E) where
  smul n f := ⟨n • (f : Icc (0 : ℝ) T → E), by
    induction n with
    | zero => simp
    | succ n ih => simpa [succ_nsmul] using ih.add f.memHolderPath⟩

/-- Integer scalar multiplication on `HolderPath T θ E`. -/
instance instSMulInt : SMul ℤ (HolderPath T θ E) where
  smul n f := ⟨n • (f : Icc (0 : ℝ) T → E), by
    cases n with
    | ofNat m =>
      exact (show Int.ofNat m • (f : Icc (0 : ℝ) T → E) =
        ((m • f : HolderPath T θ E) : Icc (0 : ℝ) T → E) by ext t; simp; rfl) ▸
        (m • f).memHolderPath
    | negSucc m =>
      exact (show Int.negSucc m • (f : Icc (0 : ℝ) T → E) =
        -(((m + 1) • f : HolderPath T θ E) : Icc (0 : ℝ) T → E) by
          ext t; simp [negSucc_zsmul]; rfl) ▸ ((m + 1) • f).memHolderPath.neg⟩

@[simp, grind =] theorem coe_zero : ((0 : HolderPath T θ E) : Icc (0 : ℝ) T → E) = 0 := rfl

@[simp, grind =] theorem coe_add (f g : HolderPath T θ E) :
    ((f + g : HolderPath T θ E) : Icc (0 : ℝ) T → E) = (f : Icc (0 : ℝ) T → E) + g := rfl

@[simp, grind =] theorem coe_neg (f : HolderPath T θ E) :
    ((-f : HolderPath T θ E) : Icc (0 : ℝ) T → E) = -(f : Icc (0 : ℝ) T → E) := rfl

@[simp, grind =] theorem coe_sub (f g : HolderPath T θ E) :
    ((f - g : HolderPath T θ E) : Icc (0 : ℝ) T → E) = (f : Icc (0 : ℝ) T → E) - g := rfl

@[simp, grind =] theorem coe_nsmul (n : ℕ) (f : HolderPath T θ E) :
    ((n • f : HolderPath T θ E) : Icc (0 : ℝ) T → E) = n • (f : Icc (0 : ℝ) T → E) := rfl

@[simp, grind =] theorem coe_zsmul (n : ℤ) (f : HolderPath T θ E) :
    ((n • f : HolderPath T θ E) : Icc (0 : ℝ) T → E) = n • (f : Icc (0 : ℝ) T → E) := rfl

@[simp, grind =] theorem zero_apply (t : Icc (0 : ℝ) T) : (0 : HolderPath T θ E) t = 0 := rfl

@[simp, grind =] theorem add_apply (f g : HolderPath T θ E) (t : Icc (0 : ℝ) T) :
    (f + g) t = f t + g t := rfl

@[simp, grind =] theorem neg_apply (f : HolderPath T θ E) (t : Icc (0 : ℝ) T) :
    (-f) t = -f t := rfl

@[simp, grind =] theorem sub_apply (f g : HolderPath T θ E) (t : Icc (0 : ℝ) T) :
    (f - g) t = f t - g t := rfl

/-- Additive commutative group structure on `HolderPath T θ E`. -/
instance instAddCommGroup : AddCommGroup (HolderPath T θ E) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun f n ↦ coe_nsmul n f) (fun f n ↦ coe_zsmul n f)

/-- Normed additive commutative group structure on `HolderPath T θ E`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HolderPath T θ E) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ (holderPathENorm T θ f).toReal
      map_zero' := by simp
      add_le' := fun f g ↦ by
        rw [coe_add, ← ENNReal.toReal_add f.memHolderPath.ne g.memHolderPath.ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.memHolderPath.ne, g.memHolderPath.ne⟩)
          (holderPathENorm_add_le T θ f g)
      neg' := fun f ↦ by simp
      eq_zero_of_map_eq_zero' := fun f hf ↦ DFunLike.coe_injective <|
        (holderPathENorm_eq_zero_iff T θ f).mp
          ((ENNReal.toReal_eq_zero_iff _).mp hf |>.resolve_right f.memHolderPath.ne) }

/-- Definitional expansion of the norm on `HolderPath T θ E`. -/
theorem norm_def (f : HolderPath T θ E) : ‖f‖ = (holderPathENorm T θ f).toReal := rfl

@[simp, grind =] theorem enorm_eq (f : HolderPath T θ E) : ‖f‖ₑ = holderPathENorm T θ f := by
  rw [← ofReal_norm, norm_def, ENNReal.ofReal_toReal f.memHolderPath.ne]

end Algebraic

section VectorSpace

variable {T θ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real scalar multiplication on `HolderPath T θ E`. -/
instance instSMulReal : SMul ℝ (HolderPath T θ E) :=
  ⟨fun c f ↦ ⟨c • (f : Icc (0 : ℝ) T → E), f.memHolderPath.smul c⟩⟩

@[simp, grind =] theorem coe_smul (c : ℝ) (f : HolderPath T θ E) :
    ((c • f : HolderPath T θ E) : Icc (0 : ℝ) T → E) = c • (f : Icc (0 : ℝ) T → E) := rfl

@[simp, grind =] theorem smul_apply (c : ℝ) (f : HolderPath T θ E) (t : Icc (0 : ℝ) T) :
    (c • f) t = c • f t := rfl

/-- Real vector space structure on `HolderPath T θ E`. -/
instance instModule : Module ℝ (HolderPath T θ E) :=
  DFunLike.coe_injective.module ℝ
    ({ toFun := fun f : HolderPath T θ E ↦ (f : Icc (0 : ℝ) T → E)
       map_zero' := coe_zero, map_add' := coe_add } : HolderPath T θ E →+ (Icc (0 : ℝ) T → E))
    coe_smul

/-- Real normed space structure on `HolderPath T θ E`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (HolderPath T θ E) where
  toModule := inferInstance
  norm_smul_le c f := by
    rw [norm_def, coe_smul, holderPathENorm_smul, ENNReal.toReal_mul, norm_def, toReal_eNorm]

end VectorSpace

section Completeness

variable {T θ : ℝ} {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- Banach-space completeness of `HolderPath T θ E` whenever `E` is complete. -/
instance instCompleteSpace : CompleteSpace (HolderPath T θ E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_cauchy (t : Icc (0 : ℝ) T) : CauchySeq (fun n ↦ u n t) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      ⟨N, fun m hm n hn ↦ (by
        rw [dist_eq_norm, dist_eq_norm, norm_def, ← toReal_eNorm]
        exact ENNReal.toReal_mono (u m - u n).memHolderPath.ne
          (enorm_apply_le_holderPathENorm T θ (u m - u n) t) :
        dist (u m t) (u n t) ≤ dist (u m) (u n)).trans_lt (hN m hm n hn)⟩
  choose g hg_lim using fun t ↦ cauchySeq_tendsto_of_complete (hpt_cauchy t)
  have htail {ε : ℝ} (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, holderPathENorm T θ (fun t ↦ u n t - g t) ≤ ENNReal.ofReal (2 * ε) := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmn {m : ℕ} (hm : N ≤ m) : holderPathENorm T θ (u n - u m) ≤ ENNReal.ofReal ε :=
      (ENNReal.le_ofReal_iff_toReal_le (u n - u m).memHolderPath.ne hε.le).mpr
        (by simpa only [dist_eq_norm, norm_def] using (hN n hn m hm).le)
    have hsup : (⨆ t : Icc (0 : ℝ) T, ‖u n t - g t‖ₑ) ≤ ENNReal.ofReal ε := iSup_le fun t ↦
      le_of_tendsto (continuous_eNorm.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hg_lim t)))
        (eventually_atTop.mpr ⟨N, fun m hm ↦
          (enorm_apply_le_holderPathENorm T θ (u n - u m) t).trans (hmn hm)⟩)
    have hsemi : holderPathSeminorm T θ (fun t ↦ u n t - g t) ≤ ENNReal.ofReal ε :=
      iSup_le fun s ↦ iSup_le fun t ↦ iSup_le fun hst ↦ le_of_tendsto
        (ENNReal.Tendsto.div (continuous_eNorm.continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := u n t) |>.sub (hg_lim t)).sub
              (tendsto_const_nhds (x := u n s) |>.sub (hg_lim s))))
          (Or.inr (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hst) θ)).ne')
          (tendsto_const_nhds (x := ENNReal.ofReal (((t : ℝ) - (s : ℝ)) ^ θ)))
          (Or.inl ENNReal.ofReal_ne_top))
        (eventually_atTop.mpr ⟨N, fun m hm ↦
          (le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le hst le_rfl)) :
            ‖(u n - u m) t - (u n - u m) s‖ₑ / ENNReal.ofReal (((t : ℝ) - (s : ℝ)) ^ θ) ≤
              holderPathSeminorm T θ (u n - u m)).trans
            ((holderPathSeminorm_le_holderPathENorm T θ (u n - u m)).trans (hmn hm))⟩)
    exact (add_le_add hsup hsemi).trans_eq (by rw [← ENNReal.ofReal_add hε.le hε.le, two_mul])
  obtain ⟨N₀, hN₀⟩ := htail zero_lt_one
  let gPath : HolderPath T θ E := ⟨g, by
    rw [show g = (u N₀ : Icc (0 : ℝ) T → E) - (fun t ↦ u N₀ t - g t) by ext t; simp]
    exact (u N₀).memHolderPath.sub ((hN₀ N₀ le_rfl).trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨gPath, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (by linarith : 0 < ε / 3)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_def]
  have hreal : (holderPathENorm T θ (u n - gPath)).toReal ≤ 2 * (ε / 3) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN n hn)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  linarith

end Completeness

end HolderPath

/-! ### Deterministic dyadic chaining and measurability of Hölder norms -/

section DyadicChainingBound

private noncomputable def dyadicIcc {T : ℝ} (hT : 0 ≤ T) (m k : ℕ) (hk : k ≤ 2 ^ m) :
    Icc (0 : ℝ) T := ⟨dyadicGridPt 0 T m k, dyadicGridPt_mem_Icc hT m hk⟩

private noncomputable def dyadicMax {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T)
    (f : Icc (0 : ℝ) T → E) (m : ℕ) : ℝ≥0∞ :=
  ⨆ k : Fin (2 ^ m), ‖f (dyadicIcc hT m (k.1 + 1) (Nat.succ_le_of_lt k.2)) -
    f (dyadicIcc hT m k.1 (Nat.le_of_lt k.2))‖ₑ

private lemma enorm_dyadicIcc_step {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T)
    (f : Icc (0 : ℝ) T → E) (m k : ℕ) (hk : k < 2 ^ m) :
    ‖f (dyadicIcc hT m (k + 1) (Nat.succ_le_of_lt hk)) -
      f (dyadicIcc hT m k (Nat.le_of_lt hk))‖ₑ ≤ dyadicMax hT f m :=
  le_iSup (fun j : Fin (2 ^ m) ↦ ‖f (dyadicIcc hT m (j.1 + 1) (Nat.succ_le_of_lt j.2)) -
    f (dyadicIcc hT m j.1 (Nat.le_of_lt j.2))‖ₑ) ⟨k, hk⟩

private lemma enorm_dyadicIcc_chaining {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T)
    (f : Icc (0 : ℝ) T → E) :
    ∀ (d m j k : ℕ) (hj : j ≤ 2 ^ (m + d)) (hk : k ≤ 2 ^ m),
      j < (k + 1) * 2 ^ d → k * 2 ^ d < j + 2 ^ d →
      ‖f (dyadicIcc hT (m + d) j hj) - f (dyadicIcc hT m k hk)‖ₑ ≤
        ∑ i ∈ Finset.Ioc m (m + d), dyadicMax hT f i := by
  intro d; induction d with
  | zero =>
    intro m j k hj hk hhi hlo
    rw [show dyadicIcc hT (m + 0) j hj = dyadicIcc hT m k hk from
      Subtype.ext (by simp [dyadicIcc, show j = k by omega]), sub_self, eNorm_zero]; exact zero_le
  | succ d ih =>
    intro m j k hj hk hhi hlo
    have hhi' : j < (k * 2 ^ d + 2 ^ d) * 2 := by
      rw [add_one_mul, pow_succ, ← mul_assoc] at hhi; linarith
    have hlo' : (k * 2 ^ d) * 2 < j + (2 ^ d) * 2 := by simpa [pow_succ, mul_assoc] using hlo
    have hm_pow : 2 ^ (m + (d + 1)) = 2 ^ (m + d) * 2 := by rw [← add_assoc, pow_succ]
    have hk_pow : k * 2 ^ d ≤ 2 ^ (m + d) := pow_add 2 m d ▸ Nat.mul_le_mul_right (2 ^ d) hk
    set q := if (k * 2 ^ d) * 2 ≤ j then j / 2 else (j + 1) / 2
    have hq_le : q ≤ 2 ^ (m + d) := by dsimp only [q]; split_ifs <;> omega
    have hq_hi : q < (k + 1) * 2 ^ d := by rw [add_one_mul]; dsimp only [q]; split_ifs <;> omega
    have hq_lo : k * 2 ^ d < q + 2 ^ d := by dsimp only [q]; split_ifs <;> omega
    have hstep : ‖f (dyadicIcc hT (m + (d + 1)) j hj) - f (dyadicIcc hT (m + d) q hq_le)‖ₑ ≤
        dyadicMax hT f (m + d + 1) := by
      have hbase := (dyadicGridPt_succ_two_mul 0 T (m + d) q).symm
      rcases (show j = 2 * q ∨ j = 2 * q + 1 ∨ j + 1 = 2 * q by
        dsimp only [q]; split_ifs <;> omega) with hj_eq | hj_odd | hj_prev
      · rw [show dyadicIcc hT (m + (d + 1)) j hj = dyadicIcc hT (m + d) q hq_le from
          Subtype.ext (by simp [dyadicIcc, hj_eq, ← add_assoc, hbase]), sub_self, eNorm_zero]
        exact zero_le
      · have hlt : 2 * q < 2 ^ (m + d + 1) := by rw [add_assoc]; omega
        rw [show dyadicIcc hT (m + (d + 1)) j hj =
            dyadicIcc hT (m + d + 1) (2 * q + 1) (Nat.succ_le_of_lt hlt) from
            Subtype.ext (by simp [dyadicIcc, hj_odd, add_assoc]),
          show dyadicIcc hT (m + d) q hq_le =
            dyadicIcc hT (m + d + 1) (2 * q) (Nat.le_of_lt hlt) from Subtype.ext hbase]
        exact enorm_dyadicIcc_step hT f (m + d + 1) (2 * q) hlt
      · have hlt : j < 2 ^ (m + d + 1) := by rw [add_assoc]; omega
        rw [eNorm_sub_rev,
          show dyadicIcc hT (m + d) q hq_le =
            dyadicIcc hT (m + d + 1) (j + 1) (Nat.succ_le_of_lt hlt) from
            Subtype.ext (by simp [dyadicIcc, hbase, hj_prev]),
          show dyadicIcc hT (m + (d + 1)) j hj =
            dyadicIcc hT (m + d + 1) j (Nat.le_of_lt hlt) from
            Subtype.ext (by simp [dyadicIcc, add_assoc])]
        exact enorm_dyadicIcc_step hT f (m + d + 1) j hlt
    have htri : ‖f (dyadicIcc hT (m + (d + 1)) j hj) - f (dyadicIcc hT m k hk)‖ₑ ≤
        ‖f (dyadicIcc hT (m + (d + 1)) j hj) - f (dyadicIcc hT (m + d) q hq_le)‖ₑ +
          ‖f (dyadicIcc hT (m + d) q hq_le) - f (dyadicIcc hT m k hk)‖ₑ := by
      simpa using eNorm_add_le
        (f (dyadicIcc hT (m + (d + 1)) j hj) - f (dyadicIcc hT (m + d) q hq_le))
        (f (dyadicIcc hT (m + d) q hq_le) - f (dyadicIcc hT m k hk))
    rw [show ∑ i ∈ Finset.Ioc m (m + (d + 1)), dyadicMax hT f i =
      (∑ i ∈ Finset.Ioc m (m + d), dyadicMax hT f i) + dyadicMax hT f (m + d + 1) by
        rw [← add_assoc m d 1, Finset.sum_Ioc_succ_top (by omega)]]
    exact (htri.trans (add_le_add hstep (ih m q k hq_le hk hq_hi hq_lo))).trans_eq (add_comm _ _)

private lemma enorm_dyadic_anchor_bound {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T)
    (f : Icc (0 : ℝ) T → E) {m₀ m₁ d₁ js jt k₁ : ℕ} (hm : m₀ ≤ m₁)
    (hjs : js ≤ 2 ^ (m₁ + d₁)) (hjt : jt ≤ 2 ^ (m₁ + d₁)) (hk₁ : k₁ + 1 ≤ 2 ^ m₁)
    (hjs_lo : k₁ * 2 ^ d₁ ≤ js) (hjs_hi : js < (k₁ + 1) * 2 ^ d₁)
    (hjt_lo : (k₁ + 1) * 2 ^ d₁ ≤ jt) (hjt_hi : jt < (k₁ + 2) * 2 ^ d₁) :
    ‖f (dyadicIcc hT (m₁ + d₁) jt hjt) - f (dyadicIcc hT (m₁ + d₁) js hjs)‖ₑ ≤
      2 * ∑ i ∈ Finset.Icc m₀ (m₁ + d₁), dyadicMax hT f i := by
  have hleft : ‖f (dyadicIcc hT m₁ (k₁ + 1) hk₁) - f (dyadicIcc hT (m₁ + d₁) js hjs)‖ₑ ≤
      dyadicMax hT f m₁ + ∑ i ∈ Finset.Ioc m₁ (m₁ + d₁), dyadicMax hT f i := by
    by_cases hjs_eq : js = k₁ * 2 ^ d₁
    · rw [show dyadicIcc hT (m₁ + d₁) js hjs = dyadicIcc hT m₁ k₁ (Nat.le_of_succ_le hk₁) from
        Subtype.ext (by simp [dyadicIcc, hjs_eq, dyadicGridPt_add_mul_pow])]
      exact (enorm_dyadicIcc_step hT f m₁ k₁ (Nat.lt_of_succ_le hk₁)).trans le_self_add
    · rw [eNorm_sub_rev]
      have hgt := lt_of_le_of_ne hjs_lo (Ne.symm hjs_eq)
      exact (enorm_dyadicIcc_chaining hT f d₁ m₁ js (k₁ + 1) hjs hk₁
        (by nlinarith) (by nlinarith)).trans le_add_self
  have hright := enorm_dyadicIcc_chaining hT f d₁ m₁ jt (k₁ + 1) hjt hk₁
    (by nlinarith) (by nlinarith)
  have htri : ‖f (dyadicIcc hT (m₁ + d₁) jt hjt) - f (dyadicIcc hT (m₁ + d₁) js hjs)‖ₑ ≤
      ‖f (dyadicIcc hT (m₁ + d₁) jt hjt) - f (dyadicIcc hT m₁ (k₁ + 1) hk₁)‖ₑ +
        ‖f (dyadicIcc hT m₁ (k₁ + 1) hk₁) - f (dyadicIcc hT (m₁ + d₁) js hjs)‖ₑ := by
    simpa using eNorm_add_le
      (f (dyadicIcc hT (m₁ + d₁) jt hjt) - f (dyadicIcc hT m₁ (k₁ + 1) hk₁))
      (f (dyadicIcc hT m₁ (k₁ + 1) hk₁) - f (dyadicIcc hT (m₁ + d₁) js hjs))
  have hsub₁ : dyadicMax hT f m₁ + ∑ i ∈ Finset.Ioc m₁ (m₁ + d₁), dyadicMax hT f i ≤
      ∑ i ∈ Finset.Icc m₀ (m₁ + d₁), dyadicMax hT f i := by
    rw [← Finset.sum_insert (by simp : m₁ ∉ Finset.Ioc m₁ (m₁ + d₁)),
      show insert m₁ (Finset.Ioc m₁ (m₁ + d₁)) = Finset.Icc m₁ (m₁ + d₁) by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ioc, Finset.mem_Icc]; omega]
    exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc hm le_rfl)
  have hsub₂ : ∑ i ∈ Finset.Ioc m₁ (m₁ + d₁), dyadicMax hT f i ≤
      ∑ i ∈ Finset.Icc m₀ (m₁ + d₁), dyadicMax hT f i :=
    Finset.sum_le_sum_of_subset fun i hi ↦ by
      simp only [Finset.mem_Ioc, Finset.mem_Icc] at hi ⊢; omega
  exact (htri.trans (add_le_add (hright.trans hsub₂) (hleft.trans hsub₁))).trans_eq (two_mul _).symm

/-- **Deterministic dyadic-chaining bound**: for any continuous path `f : Set.Icc (0 : ℝ) T → E`
(`0 < T`, `0 < θ`), `holderPathSeminorm T θ f` is bounded by `2 ^ (1 + θ) * T ^ (-θ)` times the
weighted series of levelwise maximal dyadic increments. -/
theorem holderPathSeminorm_le_tsum_dyadicMax {E : Type*} [NormedAddCommGroup E]
    {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) {f : Icc (0 : ℝ) T → E} (hf : Continuous f) :
    holderPathSeminorm T θ f ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 + θ) * T ^ (-θ)) *
        ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * θ)) *
          (⨆ k : Fin (2 ^ m),
            ‖f ⟨dyadicGridPt 0 T m (k.1 + 1),
                dyadicGridPt_mem_Icc hT.le m (Nat.succ_le_of_lt k.2)⟩ -
              f ⟨dyadicGridPt 0 T m k.1,
                dyadicGridPt_mem_Icc hT.le m (Nat.le_of_lt k.2)⟩‖ₑ) := by
  classical
  rw [holderPathSeminorm_eq_iSup_dyadic hf]
  refine iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun t ↦ iSup_le fun ht ↦ iSup_le fun hst ↦ ?_
  set δ : ℝ := ((t : ℝ) - (s : ℝ)) / T
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hst) hT
  have hδ_le : δ ≤ 1 := (div_le_one hT).mpr (by linarith [s.2.1, t.2.2])
  have hlt : ∃ n : ℕ, (2⁻¹ : ℝ) ^ n < δ := exists_pow_lt_of_lt_one hδ_pos (by norm_num)
  let N := Nat.find hlt; have hN_lt : (2⁻¹ : ℝ) ^ N < δ := Nat.find_spec hlt
  have hN_pos : 0 < N := by by_contra h0; rw [show N = 0 by omega, pow_zero] at hN_lt; linarith
  let m₀ := N - 1
  have hm₀_lo : (2⁻¹ : ℝ) ^ (m₀ + 1) < δ := Nat.sub_add_cancel hN_pos ▸ hN_lt
  have hm₀_hi : δ ≤ (2⁻¹ : ℝ) ^ m₀ :=
    le_of_not_gt (Nat.find_min hlt (Nat.sub_lt hN_pos zero_lt_one))
  obtain ⟨ns, ks_raw, hks_raw, hxs_raw⟩ := mem_dyadicGridSet_iff.mp hs
  obtain ⟨nt, kt_raw, hkt_raw, hxt_raw⟩ := mem_dyadicGridSet_iff.mp ht
  let d' := max ns nt; let d := d' + 1; let r := m₀ + d
  obtain ⟨js, hjs, hxs⟩ := mem_dyadicGridLevelSet_iff.mp
    (dyadicGridLevelSet_mono (a := 0) (b := T) (by omega : ns ≤ r) ⟨ks_raw, hks_raw, hxs_raw⟩)
  obtain ⟨jt, hjt, hxt⟩ := mem_dyadicGridLevelSet_iff.mp
    (dyadicGridLevelSet_mono (a := 0) (b := T) (by omega : nt ≤ r) ⟨kt_raw, hkt_raw, hxt_raw⟩)
  have hdiff_δ : δ = ((jt : ℝ) - (js : ℝ)) * (2⁻¹ : ℝ) ^ r := by
    dsimp only [δ]
    rw [hxt, hxs, dyadicGridPt_sub_dyadicGridPt, sub_zero, mul_div_cancel_right₀ _ hT.ne']
  have hnat_gt : js + 2 ^ d' < jt := by
    have hmul := mul_lt_mul_of_pos_right (hdiff_δ ▸ hm₀_lo) (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one] at hmul
    have hlhs : (2⁻¹ : ℝ) ^ (m₀ + 1) * (2 : ℝ) ^ r = (2 : ℝ) ^ d' := by
      rw [show r = (m₀ + 1) + d' by omega, pow_add (2 : ℝ) (m₀ + 1) d', ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
    rw [hlhs] at hmul
    exact_mod_cast (by linarith : (js : ℝ) + (2 : ℝ) ^ d' < (jt : ℝ))
  have hnat_le : jt ≤ js + 2 ^ d := by
    have hmul := mul_le_mul_of_nonneg_right (hdiff_δ ▸ hm₀_hi)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r)
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one,
      show r = m₀ + d from rfl, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero,
      one_pow, one_mul] at hmul
    exact_mod_cast (by linarith : (jt : ℝ) ≤ (js : ℝ) + (2 : ℝ) ^ d)
  let ks := js / 2 ^ d; let kt := jt / 2 ^ d; have hd_pos : 0 < 2 ^ d := by positivity
  have hjs_lo : ks * 2 ^ d ≤ js := Nat.div_mul_le_self js (2 ^ d)
  have hjs_hi : js < (ks + 1) * 2 ^ d := by rw [add_one_mul]; exact Nat.lt_div_mul_add hd_pos
  have hjt_lo : kt * 2 ^ d ≤ jt := Nat.div_mul_le_self jt (2 ^ d)
  have hjt_hi : jt < (kt + 1) * 2 ^ d := by rw [add_one_mul]; exact Nat.lt_div_mul_add hd_pos
  have hjs_lt_jt : js < jt := lt_of_le_of_lt (Nat.le_add_right js _) hnat_gt
  have hks_le_kt : ks ≤ kt := Nat.div_le_div_right hjs_lt_jt.le
  have hkt_le_ks1 : kt ≤ ks + 1 := by
    by_contra hcon
    have hmul := Nat.mul_le_mul_right (2 ^ d) (by omega : ks + 2 ≤ kt)
    have heq : (ks + 1) * 2 ^ d + 2 ^ d = (ks + 2) * 2 ^ d := by ring
    omega
  have hdiff_le_sum : ‖f t - f s‖ₑ ≤ 2 * ∑ i ∈ Finset.Icc m₀ r, dyadicMax hT.le f i := by
    rw [show t = dyadicIcc hT.le r jt hjt from Subtype.ext hxt,
      show s = dyadicIcc hT.le r js hjs from Subtype.ext hxs]
    rcases hks_le_kt.eq_or_lt with heq_k | hlt_k
    · have hks_lt : ks < 2 ^ m₀ := (Nat.div_lt_iff_lt_mul hd_pos).mpr <|
        (hjs_lt_jt.trans_le hjt).trans_eq (pow_add 2 m₀ d)
      have hr_eq : m₀ + 1 + d' = r := by omega
      have h2d : 2 ^ d = 2 * 2 ^ d' := by change 2 ^ (d' + 1) = _; rw [pow_succ]; ring
      simpa only [hr_eq] using enorm_dyadic_anchor_bound hT.le f (m₀ := m₀) (m₁ := m₀ + 1)
        (d₁ := d') (js := js) (jt := jt) (k₁ := 2 * ks) (Nat.le_succ m₀) (hr_eq.symm ▸ hjs)
        (hr_eq.symm ▸ hjt) (by rw [pow_succ]; omega) (by nlinarith) (by nlinarith)
        (by nlinarith) (by nlinarith)
    · have hkt_eq : kt = ks + 1 := by omega
      have hkt_le : ks + 1 ≤ 2 ^ m₀ :=
        hkt_eq ▸ Nat.le_of_mul_le_mul_right (pow_add 2 m₀ d ▸ hjt_lo.trans hjt) hd_pos
      exact enorm_dyadic_anchor_bound hT.le f (m₀ := m₀) (m₁ := m₀) (d₁ := d)
        (js := js) (jt := jt) (k₁ := ks) le_rfl hjs hjt hkt_le hjs_lo hjs_hi
        (hkt_eq ▸ hjt_lo) (by rw [show ks + 2 = kt + 1 by omega]; exact hjt_hi)
  have hinv_le : (ENNReal.ofReal (((t : ℝ) - (s : ℝ)) ^ θ))⁻¹ ≤
      ENNReal.ofReal ((2 : ℝ) ^ θ * T ^ (-θ)) * ENNReal.ofReal ((2 : ℝ) ^ ((m₀ : ℝ) * θ)) := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hst) θ),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : (((2⁻¹ : ℝ) ^ (m₀ + 1) * T) ^ θ)⁻¹ =
        (2 : ℝ) ^ θ * T ^ (-θ) * (2 : ℝ) ^ ((m₀ : ℝ) * θ) := by
      rw [Real.mul_rpow (by positivity) hT.le, mul_inv,
        ← Real.rpow_natCast (2⁻¹ : ℝ) (m₀ + 1), ← Real.rpow_mul (by norm_num),
        show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_neg zero_le_two, ← Real.rpow_neg hT.le,
        show -(-1 * (((m₀ + 1 : ℕ) : ℝ) * θ)) = θ + (m₀ : ℝ) * θ by push_cast; ring,
        Real.rpow_add zero_lt_two]; ring
    rw [← hpow]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) θ)
      (Real.rpow_le_rpow (by positivity) ((lt_div_iff₀ hT).mp hm₀_lo).le hθ.le)
  have h2 : ENNReal.ofReal ((2 : ℝ) ^ θ * T ^ (-θ)) * 2 =
      ENNReal.ofReal ((2 : ℝ) ^ (1 + θ) * T ^ (-θ)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity), Real.rpow_add zero_lt_two, Real.rpow_one]
    congr 1; ring
  calc ‖f t - f s‖ₑ / ENNReal.ofReal (((t : ℝ) - (s : ℝ)) ^ θ)
      = (ENNReal.ofReal (((t : ℝ) - (s : ℝ)) ^ θ))⁻¹ * ‖f t - f s‖ₑ := by
        rw [div_eq_mul_inv, mul_comm]
    _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ θ * T ^ (-θ)) * ENNReal.ofReal ((2 : ℝ) ^ ((m₀ : ℝ) * θ))) *
          (2 * ∑ i ∈ Finset.Icc m₀ r, dyadicMax hT.le f i) := mul_le_mul' hinv_le hdiff_le_sum
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + θ) * T ^ (-θ)) *
          ∑ i ∈ Finset.Icc m₀ r,
            ENNReal.ofReal ((2 : ℝ) ^ ((m₀ : ℝ) * θ)) * dyadicMax hT.le f i := by
        rw [← mul_assoc, mul_assoc (ENNReal.ofReal ((2 : ℝ) ^ θ * T ^ (-θ))),
          mul_comm (ENNReal.ofReal ((2 : ℝ) ^ ((m₀ : ℝ) * θ))) 2,
          ← mul_assoc (ENNReal.ofReal ((2 : ℝ) ^ θ * T ^ (-θ))), h2, mul_assoc, Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 + θ) * T ^ (-θ)) *
          ∑ i ∈ Finset.Icc m₀ r,
            ENNReal.ofReal ((2 : ℝ) ^ ((i : ℝ) * θ)) * dyadicMax hT.le f i := by
        gcongr with i hi
        · exact one_le_two
        · exact (Finset.mem_Icc.mp hi).1
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 + θ) * T ^ (-θ)) *
          ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * θ)) * dyadicMax hT.le f m := by
        gcongr; exact sum_le_tsum _

/-- Almost-everywhere measurability of `ω ↦ holderPathSeminorm T θ (X · ω)` for almost surely
continuous `AEStronglyMeasurable` processes. -/
theorem aemeasurable_holderPathSeminorm_of_continuous
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
    (T θ : ℝ) {X : Icc (0 : ℝ) T → Ω → E}
    (hXm : ∀ t, AEStronglyMeasurable (X t) P) (hXc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    AEMeasurable (fun ω ↦ holderPathSeminorm T θ (X · ω)) P := by
  by_cases hT : 0 ≤ T
  · have : Countable (dyadicGridSet 0 T) := countable_coe_iff.mpr (countable_dyadicGridSet hT)
    refine (AEMeasurable.iSup fun s : dyadicGridSet 0 T ↦
      AEMeasurable.iSup fun t : dyadicGridSet 0 T ↦
      AEMeasurable.iSup fun _ : (s.1 : ℝ) < (t.1 : ℝ) ↦
        ((hXm t.1).sub (hXm s.1)).eNorm.div_const
          (ENNReal.ofReal (((t.1 : ℝ) - (s.1 : ℝ)) ^ θ))).congr (hXc.mono fun ω hω ↦ ?_)
    dsimp only; rw [holderPathSeminorm_eq_iSup_dyadic hω]
    exact le_antisymm
      (iSup_le fun s ↦ iSup_le fun t ↦ iSup_le fun hst ↦ le_iSup_of_le s.1 (le_iSup_of_le s.2
        (le_iSup_of_le t.1 (le_iSup_of_le t.2 (le_iSup_of_le hst le_rfl)))))
      (iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun t ↦ iSup_le fun ht ↦ iSup_le fun hst ↦
        le_iSup_of_le ⟨s, hs⟩ (le_iSup_of_le ⟨t, ht⟩ (le_iSup_of_le hst le_rfl)))
  · rw [show (fun ω ↦ holderPathSeminorm T θ (X · ω)) = 0 from funext fun ω ↦
      le_antisymm (iSup_le fun s ↦ False.elim (hT (s.2.1.trans s.2.2))) zero_le]
    exact aemeasurable_const

/-- Almost-everywhere measurability of `ω ↦ holderPathENorm T θ (X · ω)` for almost surely
continuous `AEStronglyMeasurable` processes. -/
theorem aemeasurable_holderPathENorm_of_continuous
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
    (T θ : ℝ) {X : Icc (0 : ℝ) T → Ω → E}
    (hXm : ∀ t, AEStronglyMeasurable (X t) P) (hXc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    AEMeasurable (fun ω ↦ holderPathENorm T θ (X · ω)) P := by
  have hsup : AEMeasurable (fun ω ↦ ⨆ t : Icc (0 : ℝ) T, ‖X t ω‖ₑ) P := by
    by_cases hT : 0 ≤ T
    · have : Countable (dyadicGridSet 0 T) := countable_coe_iff.mpr (countable_dyadicGridSet hT)
      refine (AEMeasurable.iSup fun t : dyadicGridSet 0 T ↦ (hXm t.1).eNorm).congr
        (hXc.mono fun ω hω ↦ le_antisymm
          (iSup_le fun t ↦ le_iSup (fun u : Icc (0 : ℝ) T ↦ ‖X u ω‖ₑ) t.1) (iSup_le fun t ↦ ?_))
      obtain ⟨tn, htn_mem, htn_lim⟩ :=
        mem_closure_iff_seq_limit.mp ((dense_dyadicGridSet hT).closure_eq.symm ▸ mem_univ t)
      exact le_of_tendsto (continuous_eNorm.continuousAt.tendsto.comp ((hω.tendsto t).comp htn_lim))
        (Eventually.of_forall fun n ↦
          le_iSup (fun u : dyadicGridSet 0 T ↦ ‖X u.1 ω‖ₑ) ⟨tn n, htn_mem n⟩)
    · rw [show (fun ω ↦ ⨆ t : Icc (0 : ℝ) T, ‖X t ω‖ₑ) = 0 from funext fun ω ↦
        le_antisymm (iSup_le fun t ↦ False.elim (hT (t.2.1.trans t.2.2))) zero_le]
      exact aemeasurable_const
  exact hsup.add (aemeasurable_holderPathSeminorm_of_continuous T θ hXm hXc)

end DyadicChainingBound

/-! ### Quantitative $L^p(\Omega; \mathcal{C}^\theta([0, T]; E))$ moment bounds -/

section LpHolderMoment

private lemma aemeasurable_tsum_nat {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ m, AEMeasurable (f m) P) :
    AEMeasurable (fun ω ↦ ∑' m : ℕ, f m ω) P := by
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  exact AEMeasurable.iSup fun N ↦ Finset.aemeasurable_fun_sum _ fun m _ ↦ hf m

private lemma lintegral_tsum_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {p : ℝ} (hp : 1 ≤ p) {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ m, AEMeasurable (f m) P) :
    (∫⁻ ω, (∑' m : ℕ, f m ω) ^ p ∂P) ^ (1 / p) ≤
      ∑' m : ℕ, (∫⁻ ω, f m ω ^ p ∂P) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hfin (N : ℕ) : (∫⁻ ω, (∑ m ∈ Finset.range N, f m ω) ^ p ∂P) ^ (1 / p) ≤
      ∑ m ∈ Finset.range N, (∫⁻ ω, f m ω ^ p ∂P) ^ (1 / p) := by
    induction N with
    | zero => simp [hp_pos]
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact (ENNReal.lintegral_Lp_add_le
        (Finset.aemeasurable_fun_sum _ fun m _ ↦ hf m) (hf N) hp).trans (add_le_add ih le_rfl)
  have hmon (ω : Ω) : Monotone (fun N : ℕ ↦ (∑ m ∈ Finset.range N, f m ω) ^ p) :=
    fun _ _ hle ↦ ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (Finset.range_mono hle)) hp_pos.le
  have heq : (fun ω ↦ (∑' m : ℕ, f m ω) ^ p) =
      fun ω ↦ ⨆ N : ℕ, (∑ m ∈ Finset.range N, f m ω) ^ p := funext fun ω ↦ by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact tendsto_nhds_unique ((ENNReal.continuous_rpow_const.tendsto _).comp
      (tendsto_atTop_iSup fun _ _ hle ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hle)))
      (tendsto_atTop_iSup (hmon ω))
  have hmain : ∫⁻ ω, (∑' m : ℕ, f m ω) ^ p ∂P ≤ (∑' m : ℕ, (∫⁻ ω, f m ω ^ p ∂P) ^ (1 / p)) ^ p := by
    rw [heq, lintegral_iSup' (fun N ↦ (Finset.aemeasurable_fun_sum _ fun m _ ↦ hf m).pow_const p)
      (Eventually.of_forall hmon)]
    refine iSup_le fun N ↦ ?_
    have hN := ENNReal.rpow_le_rpow ((hfin N).trans (sum_le_tsum _)) hp_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hN
  have h1 := ENNReal.rpow_le_rpow hmain (div_pos zero_lt_one hp_pos).le
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at h1

/-- **Quantitative $L^p$ Hölder seminorm inequality**: for `0 < T`, `1 ≤ p`, `0 < θ < β - 1 / p`,
there exists a finite constant `C` depending only on `(p, β, θ, T)` such that every
almost-surely continuous `AEStronglyMeasurable` process satisfying the $L^p$ increment bound with
constant `K` satisfies `∫⁻ ω, holderPathSeminorm T θ (X · ω) ^ p ∂P ≤ C * K`. -/
theorem exists_lintegral_holderPathSeminorm_rpow_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
    {T p β θ : ℝ} (hT : 0 < T) (hp : 1 ≤ p) (hθ : 0 < θ) (hθβ : θ < β - 1 / p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (K : ℝ≥0∞) (X : Icc (0 : ℝ) T → Ω → E),
        (∀ t, AEStronglyMeasurable (X t) P) →
        (∀ᵐ ω ∂P, Continuous (X · ω)) →
        (∀ s t : Icc (0 : ℝ) T,
          ∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ p ∂P ≤
            K * ENNReal.ofReal (|(t : ℝ) - (s : ℝ)| ^ (β * p))) →
        ∫⁻ ω, holderPathSeminorm T θ (X · ω) ^ p ∂P ≤ C * K := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set r : ℝ := (2 : ℝ) ^ (-(β - 1 / p - θ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt_one : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (sub_pos.mpr hθβ))
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  set A_real : ℝ := (2 : ℝ) ^ (1 + θ) * T ^ (β - θ) / (1 - r)
  refine ⟨ENNReal.ofReal (A_real ^ p), ENNReal.ofReal_lt_top, fun K X hXm hXc hX ↦ ?_⟩
  let g : ℕ → Ω → ℝ≥0∞ := fun m ω ↦
    ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * θ)) * dyadicMax hT.le (X · ω) m
  have hDm_meas (m : ℕ) : AEMeasurable (fun ω ↦ dyadicMax hT.le (X · ω) m) P :=
    AEMeasurable.iSup fun _ : Fin (2 ^ m) ↦ ((hXm _).sub (hXm _)).eNorm
  have hg_meas (m : ℕ) : AEMeasurable (g m) P := (hDm_meas m).const_mul _
  have hgm_bound (m : ℕ) : (∫⁻ ω, g m ω ^ p ∂P) ^ (1 / p) ≤
      ENNReal.ofReal (T ^ β) * ENNReal.ofReal (r ^ m) * K ^ (1 / p) := by
    let inc (k : Fin (2 ^ m)) (ω : Ω) : ℝ≥0∞ :=
      ‖X (dyadicIcc hT.le m (k.1 + 1) (Nat.succ_le_of_lt k.2)) ω -
        X (dyadicIcc hT.le m k.1 (Nat.le_of_lt k.2)) ω‖ₑ
    have hmax_le (ω : Ω) : dyadicMax hT.le (X · ω) m ^ p ≤ ∑ k : Fin (2 ^ m), inc k ω ^ p := by
      have h1 : dyadicMax hT.le (X · ω) m ≤ (∑ k : Fin (2 ^ m), inc k ω ^ p) ^ (1 / p) :=
        iSup_le fun k ↦ by
          have hk := ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun j ↦ inc j ω ^ p)
            (fun _ _ ↦ zero_le) (Finset.mem_univ k)) (div_pos zero_lt_one hp_pos).le
          rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hk
      have h2 := ENNReal.rpow_le_rpow h1 hp_pos.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h2
    have hDm_int : ∫⁻ ω, dyadicMax hT.le (X · ω) m ^ p ∂P ≤
        ENNReal.ofReal ((2 : ℝ) ^ m * ((2⁻¹ : ℝ) ^ m * T) ^ (β * p)) * K := by
      calc ∫⁻ ω, dyadicMax hT.le (X · ω) m ^ p ∂P
          ≤ ∫⁻ ω, ∑ k : Fin (2 ^ m), inc k ω ^ p ∂P := lintegral_mono hmax_le
        _ = ∑ k : Fin (2 ^ m), ∫⁻ ω, inc k ω ^ p ∂P :=
            lintegral_finsetSum' _ fun _ _ ↦ ((hXm _).sub (hXm _)).eNorm.pow_const p
        _ ≤ ∑ _k : Fin (2 ^ m), K * ENNReal.ofReal (((2⁻¹ : ℝ) ^ m * T) ^ (β * p)) :=
            Finset.sum_le_sum fun k _ ↦ by
              have hdiff : |(dyadicIcc hT.le m (k.1 + 1) (Nat.succ_le_of_lt k.2) : ℝ) -
                  (dyadicIcc hT.le m k.1 (Nat.le_of_lt k.2) : ℝ)| = (2⁻¹ : ℝ) ^ m * T := by
                simp only [dyadicIcc, dyadicGridPt_sub_dyadicGridPt]
                push_cast; rw [add_sub_cancel_left, one_mul, sub_zero, abs_of_pos (by positivity)]
              simpa only [inc, hdiff] using hX (dyadicIcc hT.le m k.1 (Nat.le_of_lt k.2))
                (dyadicIcc hT.le m (k.1 + 1) (Nat.succ_le_of_lt k.2))
        _ = ENNReal.ofReal ((2 : ℝ) ^ m * ((2⁻¹ : ℝ) ^ m * T) ^ (β * p)) * K := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [show ((2 ^ m : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ m) by
              rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_pow,
                Nat.cast_ofNat], ENNReal.ofReal_mul (by positivity)]; ring
    have hpull : (∫⁻ ω, g m ω ^ p ∂P) ^ (1 / p) =
        ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * θ)) *
          (∫⁻ ω, dyadicMax hT.le (X · ω) m ^ p ∂P) ^ (1 / p) := by
      simp_rw [g, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
      rw [lintegral_const_mul'' _ ((hDm_meas m).pow_const p),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    have hpow_alg : (2 : ℝ) ^ ((m : ℝ) * θ) *
        ((2 : ℝ) ^ m * ((2⁻¹ : ℝ) ^ m * T) ^ (β * p)) ^ (1 / p) = T ^ β * r ^ m := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        show β * p * (1 / p) = β by field_simp, Real.mul_rpow (by positivity) hT.le,
        ← Real.rpow_natCast (2 : ℝ) m,
        show (2⁻¹ : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) by
          rw [inv_pow, ← Real.rpow_natCast 2 m, ← Real.rpow_neg zero_le_two],
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
        show r ^ m = (2 : ℝ) ^ (-((m : ℝ) * (β - 1 / p - θ))) by
          dsimp only [r]; rw [← Real.rpow_natCast _ m, ← Real.rpow_mul zero_le_two]; congr 1; ring]
      rw [show (2 : ℝ) ^ ((m : ℝ) * θ) * ((2 : ℝ) ^ ((m : ℝ) * (1 / p)) *
          ((2 : ℝ) ^ (-(m : ℝ) * β) * T ^ β)) = T ^ β * ((2 : ℝ) ^ ((m : ℝ) * θ) *
            (2 : ℝ) ^ ((m : ℝ) * (1 / p)) * (2 : ℝ) ^ (-(m : ℝ) * β)) by ring,
        ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 2; ring
    rw [hpull]
    exact (mul_le_mul_right (ENNReal.rpow_le_rpow hDm_int (by positivity)) _).trans_eq <| by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_pos (by positivity), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), hpow_alg, ENNReal.ofReal_mul (by positivity)]
  have htsum_r : ∑' m : ℕ, ENNReal.ofReal (r ^ m) = ENNReal.ofReal ((1 - r)⁻¹) := by
    have hgeom := hasSum_geometric_of_lt_one hr_pos.le hr_lt_one
    rw [← hgeom.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hr_pos.le _) hgeom.summable]
  have hLp_tsum : (∫⁻ ω, (∑' m : ℕ, g m ω) ^ p ∂P) ^ (1 / p) ≤
      ENNReal.ofReal (T ^ β * (1 - r)⁻¹) * K ^ (1 / p) :=
    ((lintegral_tsum_rpow_le hp hg_meas).trans (tsum_le_tsum hgm_bound)).trans_eq <| by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, htsum_r,
        ← ENNReal.ofReal_mul (by positivity)]
  have htsum_pow : ∫⁻ ω, (∑' m : ℕ, g m ω) ^ p ∂P ≤
      ENNReal.ofReal ((T ^ β * (1 - r)⁻¹) ^ p) * K := by
    have hpow := ENNReal.rpow_le_rpow hLp_tsum hp_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (by positivity)] at hpow
  have hconst_eq : ENNReal.ofReal ((2 : ℝ) ^ (1 + θ) * T ^ (-θ)) ^ p *
      ENNReal.ofReal ((T ^ β * (1 - r)⁻¹) ^ p) = ENNReal.ofReal (A_real ^ p) := by
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2; dsimp only [A_real]
    rw [div_eq_mul_inv, show (2 : ℝ) ^ (1 + θ) * T ^ (-θ) * (T ^ β * (1 - r)⁻¹) =
      (2 : ℝ) ^ (1 + θ) * (T ^ (-θ) * T ^ β) * (1 - r)⁻¹ by ring,
      ← Real.rpow_add hT, show -θ + β = β - θ by ring]
  calc ∫⁻ ω, holderPathSeminorm T θ (X · ω) ^ p ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((2 : ℝ) ^ (1 + θ) * T ^ (-θ)) ^ p * (∑' m : ℕ, g m ω) ^ p ∂P :=
        lintegral_mono_ae <| hXc.mono fun ω hω ↦ by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
          exact ENNReal.rpow_le_rpow (holderPathSeminorm_le_tsum_dyadicMax hT hθ hω) hp_pos.le
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + θ) * T ^ (-θ)) ^ p * ∫⁻ ω, (∑' m : ℕ, g m ω) ^ p ∂P :=
        lintegral_const_mul'' _ ((aemeasurable_tsum_nat hg_meas).pow_const p)
    _ ≤ ENNReal.ofReal (A_real ^ p) * K :=
        (mul_le_mul_right htsum_pow _).trans_eq (by rw [← mul_assoc, hconst_eq])

/-- **Quantitative $L^p$ full Hölder path norm inequality**: for `0 < T`, `1 ≤ p`,
`0 < θ < β - 1 / p`, there exists a finite constant `C` depending only on `(p, β, θ, T)` such
that every almost-surely continuous `AEStronglyMeasurable` process satisfying the $L^p$ increment
bound with constant `K` satisfies
`∫⁻ ω, holderPathENorm T θ (X · ω) ^ p ∂P ≤ C * ((∫⁻ ω, ‖X ⟨0, _⟩ ω‖ₑ ^ p ∂P) + K)`. -/
theorem exists_lintegral_holderPathENorm_rpow_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
    {T p β θ : ℝ} (hT : 0 < T) (hp : 1 ≤ p) (hθ : 0 < θ) (hθβ : θ < β - 1 / p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (K : ℝ≥0∞) (X : Icc (0 : ℝ) T → Ω → E),
        (∀ t, AEStronglyMeasurable (X t) P) →
        (∀ᵐ ω ∂P, Continuous (X · ω)) →
        (∀ s t : Icc (0 : ℝ) T,
          ∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ p ∂P ≤
            K * ENNReal.ofReal (|(t : ℝ) - (s : ℝ)| ^ (β * p))) →
        ∫⁻ ω, holderPathENorm T θ (X · ω) ^ p ∂P ≤
          C * ((∫⁻ ω, ‖X ⟨0, ⟨le_rfl, hT.le⟩⟩ ω‖ₑ ^ p ∂P) + K) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C₁, hC₁_lt, hC₁⟩ := exists_lintegral_holderPathSeminorm_rpow_le (P := P) (E := E)
    hT hp hθ hθβ
  set c₀ : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (p - 1)
  set c₁ : ℝ≥0∞ := c₀ * ENNReal.ofReal (1 + T ^ θ) ^ p * C₁
  set C : ℝ≥0∞ := max c₀ c₁
  have hc₀_lt : c₀ < ∞ := ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hp) ENNReal.ofNat_ne_top
  refine ⟨C, max_lt hc₀_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hc₀_lt
    (ENNReal.rpow_lt_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)) hC₁_lt),
    fun K X hXm hXc hX ↦ ?_⟩
  have hsemi_m := aemeasurable_holderPathSeminorm_of_continuous T θ hXm hXc
  calc ∫⁻ ω, holderPathENorm T θ (X · ω) ^ p ∂P
      ≤ ∫⁻ ω, (c₀ * ‖X ⟨0, ⟨le_rfl, hT.le⟩⟩ ω‖ₑ ^ p +
          (c₀ * ENNReal.ofReal (1 + T ^ θ) ^ p) * holderPathSeminorm T θ (X · ω) ^ p) ∂P :=
        lintegral_mono fun ω ↦ (ENNReal.rpow_le_rpow
          (holderPathENorm_le_eval_zero_add_holderPathSeminorm hT.le hθ (X · ω)) hp_pos.le).trans
          ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp).trans_eq
            (by rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, mul_add, mul_assoc]))
    _ = c₀ * (∫⁻ ω, ‖X ⟨0, ⟨le_rfl, hT.le⟩⟩ ω‖ₑ ^ p ∂P) +
          (c₀ * ENNReal.ofReal (1 + T ^ θ) ^ p) *
            ∫⁻ ω, holderPathSeminorm T θ (X · ω) ^ p ∂P := by
        rw [lintegral_add_left' (((hXm _).eNorm.pow_const p).const_mul c₀),
          lintegral_const_mul'' _ ((hXm _).eNorm.pow_const p),
          lintegral_const_mul'' _ (hsemi_m.pow_const p)]
    _ ≤ c₀ * (∫⁻ ω, ‖X ⟨0, ⟨le_rfl, hT.le⟩⟩ ω‖ₑ ^ p ∂P) + c₁ * K :=
        add_le_add le_rfl ((mul_le_mul_right (hC₁ K X hXm hXc hX) _).trans_eq (mul_assoc ..).symm)
    _ ≤ C * ((∫⁻ ω, ‖X ⟨0, ⟨le_rfl, hT.le⟩⟩ ω‖ₑ ^ p ∂P) + K) := by
        rw [mul_add]; exact add_le_add (mul_le_mul_left (le_max_left _ _) _)
          (mul_le_mul_left (le_max_right _ _) _)

/-- **Continuous modification companion to `exists_lintegral_holderPathENorm_rpow_le`**: without
assuming path continuity a priori, if `E` is complete and `K < ∞`, any `AEStronglyMeasurable`
process satisfying the $L^p$ increment bound admits a continuous modification `Y` satisfying the
same quantitative $L^p(\Omega; \mathcal{C}^\theta([0, T]; E))$ moment inequality. -/
theorem exists_continuous_modification_lintegral_holderPathENorm_rpow_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [CompleteSpace E]
    {T p β θ : ℝ} (hT : 0 < T) (hp : 1 ≤ p) (hθ : 0 < θ) (hθβ : θ < β - 1 / p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ (K : ℝ≥0∞), K < ∞ →
      ∀ (X : Icc (0 : ℝ) T → Ω → E),
        (∀ t, AEStronglyMeasurable (X t) P) →
        (∀ s t : Icc (0 : ℝ) T,
          ∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ p ∂P ≤
            K * ENNReal.ofReal (|(t : ℝ) - (s : ℝ)| ^ (β * p))) →
        ∃ Y : Icc (0 : ℝ) T → Ω → E,
          IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
          (∀ t, AEStronglyMeasurable (Y t) P) ∧
          ∫⁻ ω, holderPathENorm T θ (Y · ω) ^ p ∂P ≤
            C * ((∫⁻ ω, ‖X ⟨0, ⟨le_rfl, hT.le⟩⟩ ω‖ₑ ^ p ∂P) + K) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hβp_gt : 1 < β * p := by have := (div_lt_iff₀ hp_pos).mp (by linarith : 1 / p < β); linarith
  obtain ⟨C, hC_lt, hC⟩ := exists_lintegral_holderPathENorm_rpow_le (P := P) (E := E) hT hp hθ hθβ
  refine ⟨C, hC_lt, fun K hK X hXm hX ↦ ?_⟩
  let Z : Icc (0 : ℝ) T → Ω → E := fun t ↦ (hXm t).mk (X t)
  have hZ_kol : IsAEKolmogorovProcess X P p (β * p) K.toNNReal := by
    refine ⟨Z, ⟨fun s t ↦ ?_, fun s t ↦ ?_, hp_pos, zero_lt_one.trans hβp_gt⟩,
      fun t ↦ (hXm t).ae_eq_mk⟩
    · let _ : MeasurableSpace (E × E) := borel (E × E); have _ : BorelSpace (E × E) := ⟨rfl⟩
      exact ((hXm s).stronglyMeasurable_mk.prodMk (hXm t).stronglyMeasurable_mk).measurable
    · have hint : ∫⁻ ω, edist (Z s ω) (Z t ω) ^ p ∂P = ∫⁻ ω, ‖X t ω - X s ω‖ₑ ^ p ∂P :=
        lintegral_congr_ae <| ((hXm s).ae_eq_mk.and (hXm t).ae_eq_mk).mono fun ω ⟨h1, h2⟩ ↦ by
          dsimp only [Z]; rw [← h1, ← h2, eDist_eq_eNorm_sub, eNorm_sub_rev]
      rw [hint, ENNReal.coe_toNNReal hK.ne]
      refine (hX s t).trans_eq (congrArg _ ?_)
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_lt_one.trans hβp_gt).le]
  obtain ⟨Y, hY_mod, hY_cont, _, _⟩ := hZ_kol.exists_holderModification_Icc hT.le hβp_gt
  have hYm (t : Icc (0 : ℝ) T) : AEStronglyMeasurable (Y t) P := (hXm t).congr (hY_mod t)
  have hY0 : ∫⁻ ω, ‖Y ⟨0, ⟨le_rfl, hT.le⟩⟩ ω‖ₑ ^ p ∂P =
      ∫⁻ ω, ‖X ⟨0, ⟨le_rfl, hT.le⟩⟩ ω‖ₑ ^ p ∂P :=
    lintegral_congr_ae <| (hY_mod ⟨0, ⟨le_rfl, hT.le⟩⟩).mono fun _ hω ↦ by dsimp only; rw [hω]
  exact ⟨Y, hY_mod, hY_cont, hYm, by
    simpa only [hY0] using hC K Y hYm (Eventually.of_forall hY_cont) fun s t ↦
      (lintegral_congr_ae <| ((hY_mod s).and (hY_mod t)).mono fun _ ⟨h1, h2⟩ ↦ by
        rw [h1, h2]).trans_le (hX s t)⟩

end LpHolderMoment

/-! ### Telescoping $L^p(\Omega; \mathcal{C}^\theta([0, T]; E))$ convergence -/

section TelescopingConvergence

private lemma tendsto_tsum_nat_add_zero {a : ℕ → ℝ≥0∞} (ha : ∑' n : ℕ, a n < ∞) :
    Tendsto (fun n ↦ ∑' k : ℕ, a (n + k)) atTop (𝓝 0) := by
  have ha_summ : Summable (fun n : ℕ ↦ (a n).toReal) := ENNReal.summable_toReal ha.ne
  have hsub : Tendsto (fun n ↦ (∑' k : ℕ, (a k).toReal) - ∑ k ∈ Finset.range n, (a k).toReal)
      atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, (a k).toReal)).sub ha_summ.hasSum.tendsto_sum_nat
  have hreal : Tendsto (fun n ↦ ∑' k : ℕ, (a (n + k)).toReal) atTop (𝓝 0) := hsub.congr fun n ↦ by
    have hsplit := ha_summ.sum_add_tsum_nat_add n
    have hcomm : (∑' k : ℕ, (a (k + n)).toReal) = ∑' k : ℕ, (a (n + k)).toReal :=
      tsum_congr fun k ↦ by rw [add_comm]
    linarith
  have hof : Tendsto (fun n ↦ ENNReal.ofReal (∑' k : ℕ, (a (n + k)).toReal)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine hof.congr fun n ↦ ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
    (ha_summ.comp_injective (add_right_injective n))]
  exact tsum_congr fun k ↦ ENNReal.ofReal_toReal ((le_tsum a (n + k)).trans_lt ha).ne

/-- **Telescoping $L^p(\Omega; \mathcal{C}^\theta([0, T]; E))$ convergence**: if `X n` has
`AEStronglyMeasurable` marginals, almost surely $\theta$-Hölder paths (`0 < θ`), and
$L^p$-summable consecutive $\mathcal{C}^\theta$-increments (`1 ≤ p`), then `X n` converges almost
surely in $\mathcal{C}^\theta([0, T]; E)$ and in $L^p(\Omega; \mathcal{C}^\theta([0, T]; E))$ to
an almost surely $\theta$-Hölder limit process `X_lim`. -/
theorem exists_ae_memHolderPath_tendsto_of_summable_rpow
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [CompleteSpace E]
    {T θ p : ℝ} (hθ : 0 < θ) (hp : 1 ≤ p)
    {X : ℕ → Icc (0 : ℝ) T → Ω → E}
    (hX : ∀ n, (∀ t, AEStronglyMeasurable (X n t) P) ∧ ∀ᵐ ω ∂P, MemHolderPath T θ (X n · ω))
    (hsum : ∑' n : ℕ, (∫⁻ ω, holderPathENorm T θ (fun t ↦ X (n + 1) t ω - X n t ω) ^ p ∂P) ^
        (1 / p) < ∞) :
    ∃ X_lim : Icc (0 : ℝ) T → Ω → E,
      (∀ᵐ ω ∂P, MemHolderPath T θ (X_lim · ω)) ∧
      (∀ t, AEStronglyMeasurable (X_lim t) P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ holderPathENorm T θ (fun t ↦ X n t ω - X_lim t ω))
        atTop (𝓝 0)) ∧
      Tendsto (fun n ↦ ∫⁻ ω, holderPathENorm T θ (fun t ↦ X n t ω - X_lim t ω) ^ p ∂P)
        atTop (𝓝 0) := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let Δ : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ holderPathENorm T θ (fun t ↦ X (n + 1) t ω - X n t ω)
  have hΔ_meas (n : ℕ) : AEMeasurable (Δ n) P :=
    aemeasurable_holderPathENorm_of_continuous T θ (fun t ↦ ((hX (n + 1)).1 t).sub ((hX n).1 t))
      (((hX (n + 1)).2.and (hX n).2).mono fun _ ⟨h1, h0⟩ ↦
        continuous_of_memHolderPath hθ (h1.sub h0))
  have hS_int : ∫⁻ ω, (∑' n : ℕ, Δ n ω) ^ p ∂P < ∞ := by
    have h1 := ENNReal.rpow_le_rpow (lintegral_tsum_rpow_le hp hΔ_meas) hp_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h1
    exact h1.trans_lt (ENNReal.rpow_lt_top_of_nonneg hp_pos.le hsum.ne)
  let Good : Ω → Prop := fun ω ↦ (∀ n, MemHolderPath T θ (X n · ω)) ∧ ∑' n : ℕ, Δ n ω < ∞
  have hGood_ae : ∀ᵐ ω ∂P, Good ω :=
    (ae_all_iff.mpr fun n ↦ (hX n).2).and <|
      (ae_lt_top' ((aemeasurable_tsum_nat hΔ_meas).pow_const p) hS_int.ne).mono fun ω hω ↦ by
        by_contra htop
        rw [top_unique (not_lt.mp htop), ENNReal.top_rpow_of_pos hp_pos] at hω; exact lt_irrefl _ hω
  let path (ω : Ω) (hω : Good ω) (n : ℕ) : HolderPath T θ E := ⟨(X n · ω), hω.1 n⟩
  have hstep_enorm (ω : Ω) (hω : Good ω) (n : ℕ) :
      ‖path ω hω n - path ω hω (n + 1)‖ₑ = Δ n ω := by
    rw [HolderPath.enorm_eq, HolderPath.coe_sub]
    rw [show (path ω hω n : Icc (0 : ℝ) T → E) - path ω hω (n + 1) =
      -(fun t ↦ X (n + 1) t ω - X n t ω) by ext t; simp [path], holderPathENorm_neg]
  have hcauchy (ω : Ω) (hω : Good ω) : CauchySeq (path ω hω) :=
    cauchySeq_of_summable_dist <| (ENNReal.summable_toReal hω.2.ne).congr fun n ↦ by
      rw [dist_eq_norm, ← toReal_eNorm, Nat.succ_eq_add_one, hstep_enorm ω hω]
  let limPath (ω : Ω) (hω : Good ω) : HolderPath T θ E :=
    (cauchySeq_tendsto_of_complete (hcauchy ω hω)).choose
  have hlim_spec (ω : Ω) (hω : Good ω) :=
    (cauchySeq_tendsto_of_complete (hcauchy ω hω)).choose_spec
  let X_lim : Icc (0 : ℝ) T → Ω → E := fun t ω ↦ if hω : Good ω then limPath ω hω t else 0
  have hsub_eq (ω : Ω) (hω : Good ω) (n : ℕ) :
      ‖path ω hω n - limPath ω hω‖ₑ = holderPathENorm T θ (fun t ↦ X n t ω - X_lim t ω) := by
    rw [HolderPath.enorm_eq, HolderPath.coe_sub]
    congr 1; ext t; simp [path, X_lim, dite_eq_left hω]
  have hXlim_tendsto : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ holderPathENorm T θ (fun t ↦ X n t ω - X_lim t ω)) atTop (𝓝 0) :=
    hGood_ae.mono fun ω hω ↦
      ((show Tendsto (fun n ↦ ENNReal.ofReal ‖path ω hω n - limPath ω hω‖) atTop (𝓝 0) by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp
            (tendsto_iff_norm_sub_tendsto_zero.mp (hlim_spec ω hω)))).congr fun n ↦ by
        rw [ofReal_norm, hsub_eq ω hω]
  have htail_ae (n : ℕ) : ∀ᵐ ω ∂P,
      holderPathENorm T θ (fun t ↦ X n t ω - X_lim t ω) ≤ ∑' k : ℕ, Δ (n + k) ω :=
    hGood_ae.mono fun ω hω ↦ by
      rw [← hsub_eq ω hω n]
      refine le_of_tendsto
        (continuous_eNorm.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hlim_spec ω hω)))
        (eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      have htele : ∀ d : ℕ, ‖path ω hω n - path ω hω (n + d)‖ₑ ≤
          ∑ k ∈ Finset.range d, Δ (n + k) ω := by
        intro d; induction d with
        | zero => simp
        | succ d ih =>
          rw [Finset.sum_range_succ, ← add_assoc, ← hstep_enorm ω hω (n + d)]
          have htri : ‖path ω hω n - path ω hω (n + d + 1)‖ₑ ≤
              ‖path ω hω n - path ω hω (n + d)‖ₑ +
                ‖path ω hω (n + d) - path ω hω (n + d + 1)‖ₑ := by
            simpa using eNorm_add_le (path ω hω n - path ω hω (n + d))
              (path ω hω (n + d) - path ω hω (n + d + 1))
          exact htri.trans (add_le_add ih le_rfl)
      exact (htele d).trans (sum_le_tsum _)
  let a : ℕ → ℝ≥0∞ := fun n ↦ (∫⁻ ω, Δ n ω ^ p ∂P) ^ (1 / p)
  have hpow_zero : Tendsto (fun n ↦ (∑' k : ℕ, a (n + k)) ^ p) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hp_pos] using
      (ENNReal.continuous_rpow_const (y := p)).tendsto 0 |>.comp (tendsto_tsum_nat_add_zero hsum)
  refine ⟨X_lim, hGood_ae.mono fun ω hω ↦ by
      simpa only [X_lim, dite_eq_left hω] using (limPath ω hω).memHolderPath,
    fun t ↦ aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hX n).1 t) <|
      hXlim_tendsto.mono fun ω hω ↦ by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have h0 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω
          (fun _ ↦ zero_le) (fun n ↦ enorm_apply_le_holderPathENorm T θ
            (fun s ↦ X n s ω - X_lim s ω) t)
        simpa only [Function.comp_def, ENNReal.toReal_zero, toReal_eNorm] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0,
    hXlim_tendsto, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_zero
      (fun _ ↦ zero_le) fun n ↦ ?_⟩
  have h1 := lintegral_mono_ae ((htail_ae n).mono fun _ hω ↦ ENNReal.rpow_le_rpow hω hp_pos.le)
  have h2 := ENNReal.rpow_le_rpow
    (lintegral_tsum_rpow_le hp (fun k ↦ hΔ_meas (n + k))) hp_pos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h2
  exact h1.trans h2

end TelescopingConvergence

/-! ### Positive and negative nontriviality witnesses -/

section NontrivialWitnesses

/-- Positive witness on `[0, 1] → ℝ`: the identity path `t ↦ (t : ℝ)` satisfies
`MemHolderPath 1 (1 / 2)`. -/
theorem memHolderPath_id_real :
    MemHolderPath (1 : ℝ) (1 / 2 : ℝ) (fun t : Icc (0 : ℝ) 1 ↦ (t : ℝ)) := by
  rw [memHolderPath_iff, holderPathENorm_def]
  have hsup : (⨆ t : Icc (0 : ℝ) 1, ‖(t : ℝ)‖ₑ) ≤ 1 := iSup_le fun t ↦ by
    rw [Real.eNorm_eq_ofReal t.2.1, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal t.2.2
  have hsemi : holderPathSeminorm (1 : ℝ) (1 / 2 : ℝ) (fun t : Icc (0 : ℝ) 1 ↦ (t : ℝ)) ≤ 1 :=
    iSup_le fun s ↦ iSup_le fun t ↦ iSup_le fun hst ↦ by
      have hpos : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
      rw [Real.eNorm_eq_ofReal hpos.le, ENNReal.div_le_iff_le_mul
        (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpos _)).ne')
        (Or.inl ENNReal.ofReal_ne_top), one_mul]
      have hpow : (t : ℝ) - (s : ℝ) ≤ ((t : ℝ) - (s : ℝ)) ^ (1 / 2 : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hpos (by linarith [s.2.1, t.2.2])
            (by norm_num : (1 / 2 : ℝ) ≤ 1)
      exact ENNReal.ofReal_le_ofReal hpow
  exact (add_le_add hsup hsemi).trans_lt (by norm_num)

/-- Negative witness on `[0, 1] → ℝ`: the step path `1_{(1 / 2, 1]}` does not satisfy
`MemHolderPath 1 (1 / 2)`. -/
theorem not_memHolderPath_step_real :
    ¬ MemHolderPath (1 : ℝ) (1 / 2 : ℝ)
        (fun t : Icc (0 : ℝ) 1 ↦ if (t : ℝ) ≤ 1 / 2 then (0 : ℝ) else 1) := by
  intro hmem
  have hcont := continuous_of_memHolderPath (by norm_num : (0 : ℝ) < 1 / 2) hmem
  let seq : ℕ → Icc (0 : ℝ) 1 := fun n ↦ ⟨1 / 2 + 1 / (2 * ((n : ℝ) + 1)), ⟨by positivity, by
    have h1 : (1 : ℝ) / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith⟩⟩
  have hseq_lim : Tendsto seq atTop (𝓝 ⟨1 / 2, by norm_num⟩) := by
    rw [tendsto_subtype_rng]
    simpa only [add_zero] using tendsto_const_nhds.add
      (show Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ))
  have hlim := (hcont.tendsto ⟨1 / 2, by norm_num⟩).comp hseq_lim
  have h1 : ((fun t : Icc (0 : ℝ) 1 ↦ if (t : ℝ) ≤ 1 / 2 then (0 : ℝ) else 1) ∘ seq) =
      fun _ ↦ (1 : ℝ) := funext fun n ↦ by
    dsimp only [Function.comp_def, seq]; refine ite_eq_right ?_
    have : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    linarith
  rw [h1, ite_eq_left le_rfl] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

end NontrivialWitnesses

end ProbabilityTheory
