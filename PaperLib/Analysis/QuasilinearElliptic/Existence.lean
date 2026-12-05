module

public import PaperLib.Analysis.QuasilinearElliptic.MintyLimit

import PaperLib.Analysis.Sobolev.Hardy.Operator
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Global Browder–Minty / Leray–Lions Existence in `D^{1,p}_0(ℝ^N)`

This module completes global surjectivity and nonnegativity with vanishing essential infimum
for divergence-form second-order quasilinear elliptic operators
$-\mathrm{div}\, A(x, u, \nabla u)$ on the homogeneous Sobolev space
$D^{1,p}_0(\mathbb{R}^N)$ ($1 < p < N$, $N \ge 1$):

1. **Global surjectivity onto `D^{1,p}_0(ℝ^N)^*`** (`exists_d1p0_weakQuasilinearSol_of_dual`):
   applying Minty's trick ($v = u - t w$, $t \to 0^+$) to `exists_monotone_limit_d1p0` yields
   $\langle \mathcal{A}(u), v \rangle = F(v)$ for every $F \in D^{1,p}_0(\mathbb{R}^N)^*$.
2. **Nonnegativity and vanishing global essential infimum**
   (`exists_d1p0_weakQuasilinearSol_nonneg_of_rhs`): when $F$ is represented on
   $C_c^\infty(\mathbb{R}^N)$ by $g \in L^1_{\mathrm{loc}}(\mathbb{R}^N)$ and $F(v) \le 0$ whenever
   $v \le 0$ a.e., testing with Hardy-weighted radial cutoffs of $-\max(-u, 0)$ as $R \to \infty$
   yields $u \in W^{1,p}_{\mathrm{loc}}(\mathbb{R}^N)$, $u \ge 0$ a.e., and
   $\mathrm{ess\,inf}_{\mathbb{R}^N} u = 0$.

## Main declarations

* `PDE.exists_d1p0_weakQuasilinearSol_of_dual`: global surjectivity onto $D^{1,p}_0(\mathbb{R}^N)^*$
  for Carathéodory monotone $p$-structure operators ($1 < p < N$).
* `PDE.exists_d1p0_weakQuasilinearSol_nonneg_of_rhs`: weak solution in
  $W^{1,p}_{\mathrm{loc}}(\mathbb{R}^N)$, almost-everywhere nonnegativity, and zero global
  essential infimum when $F$ is represented by a nonnegative source density.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PDE

open TauCeti TauCeti.PDE

variable {N : ℕ}

private abbrev Rn (N : ℕ) := EuclideanSpace ℝ (Fin N)

private abbrev TopRn (N : ℕ) : Opens (Rn N) := ⊤

private abbrev GradLp (N : ℕ) (p : ℝ) :=
  Lp (Rn N) (ENNReal.ofReal p) (volume.restrict ((TopRn N : Opens (Rn N)) : Set (Rn N)))

private abbrev D1p0Top (N : ℕ) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :=
  TauCeti.D1p0 volume (TopRn N) (ENNReal.ofReal p)

private lemma gradLp_memLp {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (u : D1p0Top N p) :
    MemLp ((u : GradLp N p) : Rn N → Rn N) (ENNReal.ofReal p) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (u : GradLp N p)

private lemma holderTriple_ofReal_conj {p : ℝ} (hp1 : 1 < p) :
    ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 := ⟨by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp_sub
  rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hp0,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hq0.le) (inv_nonneg.mpr hp0.le), inv_one]
  field_simp
  rw [sub_add_cancel, div_self hp0.ne', ENNReal.ofReal_one]⟩

private lemma integrable_inner_d1p0 {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (u v w : D1p0Top N p) :
    Integrable (fun x ↦ ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
      ((v : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ, IntegrableOn] using
    hAp.integrable_inner_comp hAc (S := ((TopRn N : Opens (Rn N)) : Set (Rn N)))
      (Lp.aestronglyMeasurable _) (Lp.memLp _) (Lp.memLp _)

private lemma memLp_comp_d1p0 {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (u v : D1p0Top N p) :
    MemLp (fun x ↦ A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
      ((v : GradLp N p) x)) (ENNReal.ofReal (p / (p - 1))) volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    hAp.memLp_comp hAc (S := ((TopRn N : Opens (Rn N)) : Set (Rn N)))
      (Lp.aestronglyMeasurable _) (Lp.memLp _)

/-! ### 1. Global Browder–Minty / Leray–Lions Surjectivity in `D^{1,p}_0(ℝ^N)` -/

private lemma minty_directional_tendsto
    {p C₁ C₂ : ℝ} (hp1 : 1 < p)
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    (embU : Rn N → ℝ) (gradU gradW : Rn N → Rn N) (gradStep : ℕ → Rn N → Rn N)
    (hu_lp : MemLp gradU (ENNReal.ofReal p) volume)
    (hw_lp : MemLp gradW (ENNReal.ofReal p) volume)
    (hint_step : ∀ k : ℕ, Integrable (fun x ↦ ⟪A x (embU x) (gradStep k x), gradW x⟫_ℝ) volume)
    (hgrad_ae : ∀ k : ℕ, gradStep k =ᵐ[volume]
      fun x ↦ gradU x - (1 / ((k : ℝ) + 1)) • gradW x) :
    Tendsto (fun k ↦ ∫ x, ⟪A x (embU x) (gradStep k x), gradW x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x, ⟪A x (embU x) (gradU x), gradW x⟫_ℝ ∂volume)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp_sub
  let tSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_pos : ∀ k, 0 < tSeq k := fun k ↦ by dsimp only [tSeq]; positivity
  have ht_le1 : ∀ k, tSeq k ≤ 1 := fun k ↦ by
    dsimp only [tSeq]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsum_lp : MemLp (fun x ↦ ‖gradU x‖ + ‖gradW x‖) (ENNReal.ofReal p) volume :=
    hu_lp.norm.add hw_lp.norm
  have hpow_lp : MemLp (fun x ↦ C₂ * (‖gradU x‖ + ‖gradW x‖) ^ (p - 1))
      (ENNReal.ofReal (p / (p - 1))) volume := by
    have hnn : ∀ x, 0 ≤ ‖gradU x‖ + ‖gradW x‖ := fun _ ↦ by positivity
    have hm : AEStronglyMeasurable (fun x ↦ C₂ * (‖gradU x‖ + ‖gradW x‖) ^ (p - 1)) volume :=
      (hsum_lp.aestronglyMeasurable.aemeasurable.pow_const (p - 1)).aestronglyMeasurable.const_mul
        C₂
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hq0.le]
    have hi := hsum_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi
    have hpt : ∀ x, ‖C₂ * (‖gradU x‖ + ‖gradW x‖) ^ (p - 1)‖ₑ ^ (p / (p - 1)) ≤
        ENNReal.ofReal (C₂ ^ (p / (p - 1))) * ENNReal.ofReal (‖‖gradU x‖ + ‖gradW x‖‖ ^ p) :=
      fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hAp.2.1.le _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_of_nonneg (mul_nonneg hAp.2.1.le (Real.rpow_nonneg (hnn x) _)),
          Real.mul_rpow hAp.2.1.le (Real.rpow_nonneg (hnn x) _),
          ← Real.rpow_mul (hnn x), mul_div_cancel₀ _ hp_sub.ne', Real.norm_of_nonneg (hnn x)]
    have hfin : ∫⁻ x, ‖C₂ * (‖gradU x‖ + ‖gradW x‖) ^ (p - 1)‖ₑ ^ (p / (p - 1)) ∂volume < ⊤ := by
      calc _ ≤ ∫⁻ x, ENNReal.ofReal (C₂ ^ (p / (p - 1))) *
            ENNReal.ofReal (‖‖gradU x‖ + ‖gradW x‖‖ ^ p) ∂volume := lintegral_mono hpt
        _ = ENNReal.ofReal (C₂ ^ (p / (p - 1))) *
              ENNReal.ofReal (∫ x, ‖‖gradU x‖ + ‖gradW x‖‖ ^ p ∂volume) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← ofReal_integral_eq_lintegral_ofReal hi
                (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hfin.ne
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    holderTriple_ofReal_conj hp1
  refine tendsto_integral_of_dominated_convergence _
    (fun k ↦ (hint_step k).aestronglyMeasurable)
    (hpow_lp.integrable_mul hw_lp.norm) (fun k ↦ ?_) ?_
  · filter_upwards [hAp.2.2.2, hgrad_ae k] with x hx hgk
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hnorm_le : ‖gradStep k x‖ ≤ ‖gradU x‖ + ‖gradW x‖ := by
      rw [hgk]
      calc _ ≤ ‖gradU x‖ + ‖tSeq k • gradW x‖ := norm_sub_le _ _
        _ = ‖gradU x‖ + tSeq k * ‖gradW x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le]
        _ ≤ ‖gradU x‖ + 1 * ‖gradW x‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right (ht_le1 k) (norm_nonneg _))
        _ = _ := by rw [one_mul]
    exact (hx _ _).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp_sub.le) hAp.2.1.le)
  · filter_upwards [hAc.2, ae_all_iff.mpr hgrad_ae] with x hcont hgk
    have ht0 : Tendsto tSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hglim : Tendsto (fun k ↦ gradStep k x) atTop (𝓝 (gradU x)) := by
      have h1 : Tendsto (fun k ↦ gradU x - tSeq k • gradW x) atTop (𝓝 (gradU x)) := by
        simpa only [zero_smul, sub_zero] using tendsto_const_nhds.sub (ht0.smul_const (gradW x))
      exact h1.congr fun k ↦ (hgk k).symm
    have hpair : Tendsto (fun k ↦ (embU x, gradStep k x)) atTop (𝓝 (embU x, gradU x)) := by
      rw [nhds_prod_eq]
      exact tendsto_const_nhds.prodMk hglim
    exact ((hcont.tendsto (embU x, gradU x)).comp hpair).inner tendsto_const_nhds

private lemma minty_directional_le
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞}
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (F : StrongDual ℝ (D1p0Top N p)) (u : D1p0Top N p)
    (hmono : ∀ v : D1p0Top N p,
      ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
        ((v : GradLp N p) x), ((u : GradLp N p) x) - ((v : GradLp N p) x)⟫_ℝ ∂volume ≤
        F (u - v))
    (w : D1p0Top N p) :
    ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
      ((u : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ ∂volume ≤ F w := by
  let tSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_pos : ∀ k, 0 < tSeq k := fun k ↦ by dsimp only [tSeq]; positivity
  have hgrad_k_ae : ∀ k : ℕ, (((u - tSeq k • w : D1p0Top N p) : GradLp N p) : Rn N → Rn N)
      =ᵐ[volume] fun x ↦ ((u : GradLp N p) x) - tSeq k • ((w : GradLp N p) x) := fun k ↦ by
    rw [Submodule.coe_sub, Submodule.coe_smul]
    have hsub := Lp.coeFn_sub (u : GradLp N p) (tSeq k • (w : GradLp N p))
    have hsmul := Lp.coeFn_smul (tSeq k) (w : GradLp N p)
    simp only [Opens.coe_top, Measure.restrict_univ] at hsub hsmul
    filter_upwards [hsub, hsmul] with x h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply]
  have hstep_k : ∀ k : ℕ, ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
      (((u - tSeq k • w : D1p0Top N p) : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ ∂volume ≤
      F w := fun k ↦ by
    have hm := hmono (u - tSeq k • w)
    rw [sub_sub_cancel, map_smul, smul_eq_mul] at hm
    have hint_eq : ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
          (((u - tSeq k • w : D1p0Top N p) : GradLp N p) x),
          ((u : GradLp N p) x) - (((u - tSeq k • w : D1p0Top N p) : GradLp N p) x)⟫_ℝ ∂volume =
        tSeq k * ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
          (((u - tSeq k • w : D1p0Top N p) : GradLp N p) x), ((w : GradLp N p) x)⟫_ℝ ∂volume := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hgrad_k_ae k] with x hx; rw [hx, sub_sub_cancel, real_inner_smul_right]
    rw [hint_eq] at hm
    exact le_of_mul_le_mul_left hm (ht_pos k)
  exact le_of_tendsto
    (minty_directional_tendsto hp1 hAc hAp
      (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ)
      ((u : GradLp N p) : Rn N → Rn N) ((w : GradLp N p) : Rn N → Rn N)
      (fun k ↦ (((u - tSeq k • w : D1p0Top N p) : GradLp N p) : Rn N → Rn N))
      (gradLp_memLp u) (gradLp_memLp w)
      (fun k ↦ integrable_inner_d1p0 hAc hAp hexp u (u - tSeq k • w) w) hgrad_k_ae)
    (Eventually.of_forall hstep_k)

section Surjectivity

/-- **Global Browder–Minty / Leray–Lions surjectivity in `D^{1,p}_0(ℝ^N)`**: for `N ≥ 1`,
`1 < p < N`, and a Carathéodory monotone `p`-structure operator `A`, every continuous linear
functional `F ∈ D^{1,p}_0(ℝ^N)^*` is realized by a weak solution `u ∈ D^{1,p}_0(ℝ^N)` of
`-div A(x, u, ∇u) = F`. -/
theorem exists_d1p0_weakQuasilinearSol_of_dual
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p) (hpN : p < (N : ℝ))
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hAc : IsCaratheodoryOp A) (hAm : IsMonotonePStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (F : StrongDual ℝ (TauCeti.D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
      (ENNReal.ofReal p))) :
    ∃ u : TauCeti.D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) (ENNReal.ofReal p),
      ∀ v : TauCeti.D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) (ENNReal.ofReal p),
        ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin N) → ℝ) x)
          ((u : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
            (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
              Set (EuclideanSpace ℝ (Fin N))))) x),
          ((v : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
            (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
              Set (EuclideanSpace ℝ (Fin N))))) x)⟫_ℝ ∂volume = F v := by
  let _ := hpN
  obtain ⟨u, hmono⟩ := exists_monotone_limit_d1p0 hp1 hAc hAm hpstar hexp F
  have hle := minty_directional_le hp1 hAc hAm.1 hexp F u hmono
  refine ⟨u, fun v ↦ le_antisymm (hle v) ?_⟩
  have hneg := hle (-v)
  have hgrad_neg : ((-v : D1p0Top N p) : GradLp N p) =ᵐ[volume] fun x ↦ -((v : GradLp N p) x) := by
    rw [Submodule.coe_neg]
    have hneg_v := Lp.coeFn_neg (v : GradLp N p)
    simp only [Opens.coe_top, Measure.restrict_univ] at hneg_v
    exact hneg_v.mono fun x hx ↦ by rw [hx, Pi.neg_apply]
  have hint_neg : ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
        ((u : GradLp N p) x), ((-v : D1p0Top N p) : GradLp N p) x⟫_ℝ ∂volume =
      -∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x)
        ((u : GradLp N p) x), ((v : GradLp N p) x)⟫_ℝ ∂volume := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_neg] with x hx; rw [hx, inner_neg_right]
  rw [hint_neg, map_neg] at hneg
  linarith

end Surjectivity

/-! ### 2. Nonnegativity and Vanishing Global Essential Infimum -/

section Nonnegativity

private lemma w1p_gradient_mem_d1p0Submodule {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {v : TauCeti.W1p volume (TopRn N) (ENNReal.ofReal p)}
    (hv : v ∈ TauCeti.w1p0Submodule volume (TopRn N) (ENNReal.ofReal p)) :
    TauCeti.W1p.gradient v ∈
      (TauCeti.d1p0Submodule volume (TopRn N) (ENNReal.ofReal p) : Set _) := by
  let S_grad : Set (TauCeti.W1p volume (TopRn N) (ENNReal.ofReal p)) :=
    {w | TauCeti.W1p.gradient w ∈
      (TauCeti.d1p0Submodule volume (TopRn N) (ENNReal.ofReal p) : Set _)}
  have hS_eq : S_grad =
      TauCeti.W1p.gradientL ⁻¹'
        (TauCeti.d1p0Submodule volume (TopRn N) (ENNReal.ofReal p) : Set _) := by
    ext w
    simp only [S_grad, mem_ofPred_eq, mem_preimage, SetLike.mem_coe, TauCeti.W1p.gradientL_apply]
  have hclosed : IsClosed S_grad := by
    rw [hS_eq]
    exact (TauCeti.d1p0Submodule volume (TopRn N) (ENNReal.ofReal p)).isClosed.preimage
      TauCeti.W1p.gradientL.continuous
  refine TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) hv
  change TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume (TopRn N) (ENNReal.ofReal p) φ) ∈
    (TauCeti.d1p0Submodule volume (TopRn N) (ENNReal.ofReal p) : Set _)
  rw [TauCeti.W1p.gradient_ofTestFunctionₗ,
    ← TauCeti.D1p0.coe_ofTestFunctionₗ (mu := volume) (Omega := TopRn N) (p := ENNReal.ofReal p)]
  exact (TauCeti.D1p0.ofTestFunctionₗ volume (TopRn N) (ENNReal.ofReal p) φ).2

private def w1p0ToD1p0Top {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (Ω : Opens (Rn N)) :
    TauCeti.W1p0 volume Ω (ENNReal.ofReal p) →ₗ[ℝ] D1p0Top N p where
  toFun z := ⟨TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL (le_top : Ω ≤ ⊤) z :
      TauCeti.W1p volume (TopRn N) (ENNReal.ofReal p)),
    w1p_gradient_mem_d1p0Submodule (TauCeti.W1p0.extendByZeroL (le_top : Ω ≤ ⊤) z).2⟩
  map_add' z₁ z₂ := by
    ext1
    simp only [Submodule.coe_add, map_add, TauCeti.W1p.gradient_add]
  map_smul' c z := by
    ext1
    simp only [RingHom.id_apply, Submodule.coe_smul, map_smul,
      ← TauCeti.W1p.gradientL_apply]

private lemma w1p0ToD1p0Top_coe_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (Ω : Opens (Rn N)) (z : TauCeti.W1p0 volume Ω (ENNReal.ofReal p)) :
    ((w1p0ToD1p0Top Ω z : GradLp N p) : Rn N → Rn N) =ᵐ[volume]
      (Ω : Set (Rn N)).indicator
        (TauCeti.W1p.gradient (z : TauCeti.W1p volume Ω (ENNReal.ofReal p))) := by
  have h1 : ((w1p0ToD1p0Top Ω z : GradLp N p) : Rn N → Rn N) =
      (TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL (le_top : Ω ≤ ⊤) z :
        TauCeti.W1p volume (TopRn N) (ENNReal.ofReal p)) : Rn N → Rn N) := rfl
  rw [h1, TauCeti.W1p0.gradient_extendByZeroL]
  simpa only [Opens.coe_top, Measure.restrict_univ] using
    TauCeti.coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤))
      (TauCeti.W1p.gradient (z : TauCeti.W1p volume Ω (ENNReal.ofReal p)))

private def w1p0TopOfTest (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (φ : 𝓓((TopRn N : Opens (Rn N)), ℝ)) :
    TauCeti.W1p0 volume (TopRn N) (ENNReal.ofReal p) :=
  ⟨TauCeti.W1p.ofTestFunctionₗ volume (TopRn N) (ENNReal.ofReal p) φ,
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩

private lemma w1p0_top_sobolevEmbeddingL_ofTest_eq
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {pstar : ℝ≥0∞} (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (φ : 𝓓((TopRn N : Opens (Rn N)), ℝ)) :
    TauCeti.D1p0.sobolevEmbeddingL (Omega := TopRn N) hexp
      ⟨TauCeti.W1p.gradient
          ((w1p0TopOfTest p φ : TauCeti.W1p0 volume (TopRn N) (ENNReal.ofReal p)) :
            TauCeti.W1p volume (TopRn N) (ENNReal.ofReal p)),
        w1p_gradient_mem_d1p0Submodule (w1p0TopOfTest p φ).2⟩ =
      TauCeti.W1p0.sobolevEmbeddingL (mu := volume) (Omega := TopRn N) hpstar hexp
        (w1p0TopOfTest p φ) := by
  have hsub : (⟨TauCeti.W1p.gradient
      ((w1p0TopOfTest p φ : TauCeti.W1p0 volume (TopRn N) (ENNReal.ofReal p)) :
        TauCeti.W1p volume (TopRn N) (ENNReal.ofReal p)),
      w1p_gradient_mem_d1p0Submodule (w1p0TopOfTest p φ).2⟩ : D1p0Top N p) =
      TauCeti.D1p0.ofTestFunctionₗ volume (TopRn N) (ENNReal.ofReal p) φ := by
    ext1
    simp only [w1p0TopOfTest, TauCeti.W1p.gradient_ofTestFunctionₗ,
      TauCeti.D1p0.coe_ofTestFunctionₗ]
  rw [hsub, TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ hpstar hexp φ, Lp.ext_iff]
  filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) pstar φ,
    TauCeti.W1p0.coeFn_sobolevEmbeddingL hpstar hexp (w1p0TopOfTest p φ),
    TauCeti.testFunctionLp_apply_ae (mu := volume) (ENNReal.ofReal p) φ] with x htp hsob' htp2
  rw [htp, hsob']
  dsimp only [w1p0TopOfTest]
  rw [TauCeti.W1p.value_ofTestFunctionₗ, htp2]

private lemma w1p0_top_sobolevEmbeddingL_eq
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {pstar : ℝ≥0∞} (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (w : TauCeti.W1p0 volume (TopRn N) (ENNReal.ofReal p)) :
    TauCeti.D1p0.sobolevEmbeddingL (Omega := TopRn N) hexp
      ⟨TauCeti.W1p.gradient (w : TauCeti.W1p volume (TopRn N) (ENNReal.ofReal p)),
        w1p_gradient_mem_d1p0Submodule w.2⟩ =
      TauCeti.W1p0.sobolevEmbeddingL (mu := volume) (Omega := TopRn N) hpstar hexp w := by
  have : Fact (1 ≤ pstar) := ⟨one_le_of_inv_add_eq_inv hexp⟩
  have hdense : DenseRange (w1p0TopOfTest (N := N) p) := by
    intro u
    have hu : (u : TauCeti.W1p volume (TopRn N) (ENNReal.ofReal p)) ∈
        (TauCeti.w1p0Submodule volume (TopRn N) (ENNReal.ofReal p) : Set _) := u.2
    rw [TauCeti.coe_w1p0Submodule] at hu
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage,
      ← Set.range_comp]
    exact hu
  have hcont1 : Continuous fun u : TauCeti.W1p0 volume (TopRn N) (ENNReal.ofReal p) ↦
      TauCeti.D1p0.sobolevEmbeddingL (Omega := TopRn N) hexp
        ⟨TauCeti.W1p.gradient (u : TauCeti.W1p volume (TopRn N) (ENNReal.ofReal p)),
          w1p_gradient_mem_d1p0Submodule u.2⟩ := by
    refine (TauCeti.D1p0.sobolevEmbeddingL (Omega := TopRn N) hexp).continuous.comp ?_
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
      (TauCeti.W1p.gradientL (mu := volume) (Omega := TopRn N)
        (p := ENNReal.ofReal p)).continuous.comp continuous_subtype_val
  have hcont2 : Continuous
      (TauCeti.W1p0.sobolevEmbeddingL (mu := volume) (Omega := TopRn N) hpstar hexp) :=
    (TauCeti.W1p0.sobolevEmbeddingL (mu := volume) (Omega := TopRn N) hpstar hexp).continuous
  exact hdense.induction_on w (isClosed_eq hcont1 hcont2)
    (w1p0_top_sobolevEmbeddingL_ofTest_eq hpstar hexp)

private lemma w1p0ToD1p0Top_sobolevEmbeddingL_ae
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {pstar : ℝ≥0∞} (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (Ω : Opens (Rn N)) (z : TauCeti.W1p0 volume Ω (ENNReal.ofReal p)) :
    (TauCeti.D1p0.sobolevEmbeddingL hexp (w1p0ToD1p0Top Ω z) : Rn N → ℝ) =ᵐ[volume]
      (Ω : Set (Rn N)).indicator
        (TauCeti.W1p.value (z : TauCeti.W1p volume Ω (ENNReal.ofReal p))) := by
  let w := TauCeti.W1p0.extendByZeroL (le_top : Ω ≤ ⊤) z
  have hLw : (TauCeti.D1p0.sobolevEmbeddingL hexp (w1p0ToD1p0Top Ω z) : Rn N → ℝ) =
      (TauCeti.W1p0.sobolevEmbeddingL (mu := volume) (Omega := TopRn N) hpstar hexp w :
        Rn N → ℝ) :=
    congrArg (fun f : Lp ℝ pstar _ ↦ (f : Rn N → ℝ))
      (w1p0_top_sobolevEmbeddingL_eq hpstar hexp w)
  have hval_ae : ⇑(TauCeti.W1p.value (w : TauCeti.W1p volume (TopRn N) (ENNReal.ofReal p)))
      =ᵐ[volume] (Ω : Set (Rn N)).indicator
        (TauCeti.W1p.value (z : TauCeti.W1p volume Ω (ENNReal.ofReal p))) := by
    rw [TauCeti.W1p0.value_extendByZeroL]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      TauCeti.coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤))
        (TauCeti.W1p.value (z : TauCeti.W1p volume Ω (ENNReal.ofReal p)))
  have hsob_ae := TauCeti.W1p0.coeFn_sobolevEmbeddingL hpstar hexp w
  simp only [Opens.coe_top, Measure.restrict_univ] at hsob_ae
  filter_upwards [hsob_ae, hval_ae] with x h1 h2
  rw [hLw, h1, h2]

private lemma volume_univ_rn_eq_top [NeZero N] : volume (Set.univ : Set (Rn N)) = ⊤ := by
  by_contra hne
  have hi0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let e₀ : Rn N := EuclideanSpace.single ⟨0, hi0⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let pts : ℕ → Rn N := fun k ↦ (3 * (k : ℝ)) • e₀
  have hdisj : Pairwise (Disjoint on fun k : ℕ ↦ Metric.ball (pts k) 1) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    rw [Metric.mem_ball] at hxi hxj
    have hne_r : (i : ℝ) ≠ (j : ℝ) := Nat.cast_injective.ne hij
    have hdist : dist (pts i) (pts j) = 3 * |(i : ℝ) - (j : ℝ)| := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs, ← mul_sub,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3)]
    have habs : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne hne_r with hlt | hgt
      · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hlt)
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hgt)
        rw [abs_of_pos (by linarith)]; linarith
    have htri : dist (pts i) (pts j) ≤ dist (pts i) x + dist x (pts j) := dist_triangle _ _ _
    rw [dist_comm (pts i) x] at htri
    linarith
  have hsum_le : ∀ M : ℕ, (M : ℝ≥0∞) * volume (Metric.ball (0 : Rn N) 1) ≤
      volume (Set.univ : Set (Rn N)) := fun M ↦ by
    calc (M : ℝ≥0∞) * volume (Metric.ball (0 : Rn N) 1)
        = ∑ k ∈ Finset.range M, volume (Metric.ball (pts k) 1) := by
          simp [Measure.addHaar_ball_center volume _ 1]
      _ = volume (⋃ k ∈ Finset.range M, Metric.ball (pts k) 1) :=
          (measure_biUnion_finset (hdisj.set_pairwise _) fun _ _ ↦ measurableSet_ball).symm
      _ ≤ volume (Set.univ : Set (Rn N)) := measure_mono (subset_univ _)
  have hb_pos : 0 < volume (Metric.ball (0 : Rn N) 1) := measure_ball_pos volume _ zero_lt_one
  have hb_ne_top : volume (Metric.ball (0 : Rn N) 1) ≠ ⊤ :=
    (measure_ball_lt_top (x := (0 : Rn N)) (r := 1)).ne
  obtain ⟨M, hM⟩ := exists_nat_gt ((volume (Set.univ : Set (Rn N))).toReal /
    (volume (Metric.ball (0 : Rn N) 1)).toReal)
  have hle_real := ENNReal.toReal_mono hne (hsum_le M)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle_real
  have hbr_pos : 0 < (volume (Metric.ball (0 : Rn N) 1)).toReal :=
    ENNReal.toReal_pos hb_pos.ne' hb_ne_top
  rw [div_lt_iff₀ hbr_pos] at hM
  linarith

private lemma nonpos_of_ae_le_memLp [NeZero N] {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ⊤)
    {f : Rn N → ℝ} (hf : MemLp f q volume) {c : ℝ} (hc : ∀ᵐ x ∂volume, c ≤ ‖f x‖) : c ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hge : ENNReal.ofReal c * (volume (Set.univ : Set (Rn N))) ^ (1 / q.toReal) ≤
      eLpNorm f q volume := by
    have h1 := eLpNorm_mono_ae (μ := volume) (p := q) (f := fun _ : Rn N ↦ c) (g := f)
      aestronglyMeasurable_const
      (hc.mono fun x hx ↦ by rw [Real.norm_of_nonneg hpos.le]; exact hx)
    rwa [eLpNorm_const c hq0 (NeZero.ne volume), ← ofReal_norm, Real.norm_of_nonneg hpos.le] at h1
  rw [volume_univ_rn_eq_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hqr),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne'] at hge
  exact not_lt_of_ge hge hf.eLpNorm_lt_top

private lemma integrable_hardy_bound
    {p C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (u : D1p0Top N p) (C_cut : ℝ) :
    Integrable (fun x ↦ (2 * C_cut * C₂) *
      (‖(TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x‖ / ‖x‖) *
      ‖((u : GradLp N p) x)‖ ^ (p - 1)) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp_sub
  let embU : Rn N → ℝ := (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ)
  let gradU : Rn N → Rn N := ((u : GradLp N p) : Rn N → Rn N)
  have hhardy : MemLp (fun x ↦ embU x / ‖x‖) (ENNReal.ofReal p) volume := by
    simpa only [sub_zero, Opens.coe_top, Measure.restrict_univ] using
      TauCeti.D1p0.memLp_sobolevEmbeddingL_div_norm_sub (0 : Rn N) hpstar hexp u
  have hhardy_norm : MemLp (fun x ↦ (2 * C_cut * C₂) * (‖embU x‖ / ‖x‖))
      (ENNReal.ofReal p) volume := by
    have h1 : MemLp (fun x ↦ ‖embU x / ‖x‖‖) (ENNReal.ofReal p) volume := hhardy.norm
    have h2 : MemLp (fun x ↦ ‖embU x‖ / ‖x‖) (ENNReal.ofReal p) volume :=
      h1.ae_eq (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg _)]; rfl)
    exact h2.const_mul (2 * C_cut * C₂)
  have hg_pow : MemLp (fun x ↦ ‖gradU x‖ ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) volume := by
    have hm : AEStronglyMeasurable (fun x ↦ ‖gradU x‖ ^ (p - 1)) volume :=
      ((gradLp_memLp u).norm.aestronglyMeasurable.aemeasurable.pow_const
        (p - 1)).aestronglyMeasurable
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hq0.le]
    have hi := (gradLp_memLp u).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi
    have hpt : ∀ x, ‖‖gradU x‖ ^ (p - 1)‖ₑ ^ (p / (p - 1)) ≤ ENNReal.ofReal (‖gradU x‖ ^ p) :=
      fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_sub.ne']
    have hfin : ∫⁻ x, ‖‖gradU x‖ ^ (p - 1)‖ₑ ^ (p / (p - 1)) ∂volume < ⊤ := by
      calc _ ≤ ∫⁻ x, ENNReal.ofReal (‖gradU x‖ ^ p) ∂volume := lintegral_mono hpt
        _ = ENNReal.ofReal (∫ x, ‖gradU x‖ ^ p ∂volume) :=
            (ofReal_integral_eq_lintegral_ofReal hi
              (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hfin.ne
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    holderTriple_ofReal_conj hp1
  have hcomm : Integrable (fun x ↦ ‖gradU x‖ ^ (p - 1) *
      ((2 * C_cut * C₂) * (‖embU x‖ / ‖x‖))) volume :=
    hg_pow.integrable_mul hhardy_norm
  refine hcomm.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [embU, gradU]
  ring

private lemma neg_w1p0ToD1p0Top_coe_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (Ω : Opens (Rn N)) (z : TauCeti.W1p0 volume Ω (ENNReal.ofReal p)) :
    ((-(w1p0ToD1p0Top Ω z) : D1p0Top N p) : GradLp N p) =ᵐ[volume]
      fun x ↦ -((Ω : Set (Rn N)).indicator
        (TauCeti.W1p.gradient (z : TauCeti.W1p volume Ω (ENNReal.ofReal p))) x) := by
  rw [Submodule.coe_neg]
  have hneg := Lp.coeFn_neg (w1p0ToD1p0Top Ω z : GradLp N p)
  simp only [Opens.coe_top, Measure.restrict_univ] at hneg
  filter_upwards [hneg, w1p0ToD1p0Top_coe_ae Ω z] with x h1 h2
  rw [h1, Pi.neg_apply, h2]

private lemma negPart_cutoff_test
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {pstar : ℝ≥0∞} (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (u : D1p0Top N p) {R C_cut : ℝ} (hR : 0 < R) (_hC_cut : 0 ≤ C_cut)
    {η : Rn N → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_rng : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hη_zero : ∀ x, 2 * R < dist x 0 → η x = 0)
    (hη_grad : ∀ x, ‖∇ η x‖ ≤ C_cut * R⁻¹) :
    ∃ v_R : D1p0Top N p,
      (TauCeti.D1p0.sobolevEmbeddingL hexp v_R : Rn N → ℝ) ≤ᵐ[volume] 0 ∧
      ((v_R : GradLp N p) : Rn N → Rn N) =ᵐ[volume]
        (Metric.ball (0 : Rn N) (3 * R)).indicator (fun y ↦
          η y • ({z | (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) z < 0}.indicator
            ((u : GradLp N p) : Rn N → Rn N) y) -
          max (-(TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) y) 0 • ∇ η y) := by
  let embU : Rn N → ℝ := (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ)
  let gradU : Rn N → Rn N := ((u : GradLp N p) : Rn N → Rn N)
  let negGrad : Rn N → Rn N := {z | embU z < 0}.indicator gradU
  let B₃ : Opens (Rn N) := ⟨Metric.ball 0 (3 * R), Metric.isOpen_ball⟩
  have hη_ts : tsupport η ⊆ Metric.closedBall 0 (2 * R) := by
    intro x hx
    by_contra hmem
    have hdist : 2 * R < dist x 0 := by simpa only [Metric.mem_closedBall, not_le] using hmem
    have hopen : IsOpen {y : Rn N | 2 * R < dist y 0} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    exact notMem_tsupport_iff_eventuallyEq.mpr
      (Filter.eventually_of_mem (hopen.mem_nhds hdist) hη_zero) hx
  have hη_cpt : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
      ((subset_tsupport η).trans hη_ts)
  have hη_ts_B₃ : tsupport η ⊆ (B₃ : Set (Rn N)) :=
    hη_ts.trans (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨w₃, hw₃_val, hw₃_grad⟩ := (HasWeakGradLoc.of_d1p0 hpstar hexp u).exists_w1p
    (V := B₃) ((isCompact_closedBall (0 : Rn N) (3 * R)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall) (subset_univ _)
  let w₃_neg := TauCeti.W1p.negPart ENNReal.ofReal_ne_top w₃
  let M_cut : ℝ := max 1 (C_cut * R⁻¹)
  have hM_nn : 0 ≤ M_cut := by positivity
  have hη_b0 : ∀ x ∈ (B₃ : Set (Rn N)), |η x| ≤ M_cut := fun x _ ↦ by
    rw [abs_of_nonneg (hη_rng x).1]; exact (hη_rng x).2.trans (le_max_left _ _)
  have hη_b1 : ∀ x ∈ (B₃ : Set (Rn N)), ‖∇ η x‖ ≤ M_cut := fun x _ ↦
    (hη_grad x).trans (le_max_right _ _)
  have hw₃_cut := TauCeti.W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport
    (mu := volume) (Omega := B₃) (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top hη_cd
    hM_nn hη_b0 hη_b1 hη_cpt hη_ts_B₃ w₃_neg
  let z_R : TauCeti.W1p0 volume B₃ (ENNReal.ofReal p) := ⟨
    TauCeti.W1p.contDiffSMul η hη_cd hM_nn hη_b0 hη_b1 w₃_neg, hw₃_cut⟩
  refine ⟨-(w1p0ToD1p0Top B₃ z_R), ?_, ?_⟩
  · have h1 : (TauCeti.D1p0.sobolevEmbeddingL hexp (-(w1p0ToD1p0Top B₃ z_R)) : Rn N → ℝ)
        =ᵐ[volume]
        fun x ↦ -(TauCeti.D1p0.sobolevEmbeddingL hexp (w1p0ToD1p0Top B₃ z_R) : Rn N → ℝ) x := by
      rw [map_neg]
      have hneg := Lp.coeFn_neg (TauCeti.D1p0.sobolevEmbeddingL hexp (w1p0ToD1p0Top B₃ z_R))
      simp only [Opens.coe_top, Measure.restrict_univ] at hneg
      exact hneg.mono fun x hx ↦ by rw [hx, Pi.neg_apply]
    have h2a : (TauCeti.W1p.value (z_R : TauCeti.W1p volume B₃ (ENNReal.ofReal p)) : Rn N → ℝ)
        =ᵐ[volume.restrict (B₃ : Set (Rn N))] fun x ↦ η x * max (-embU x) 0 := by
      filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hη_cd hM_nn hη_b0 hη_b1 w₃_neg,
        TauCeti.W1p.value_negPart_ae ENNReal.ofReal_ne_top w₃, hw₃_val] with x hsmul hneg hval
      rw [hsmul, smul_eq_mul, hneg, hval]
    have h2 := (ae_restrict_iff' B₃.isOpen.measurableSet).mp h2a
    filter_upwards [h1, w1p0ToD1p0Top_sobolevEmbeddingL_ae hpstar hexp B₃ z_R, h2]
      with x hx1 hx2 hx3
    rw [hx1, hx2, Pi.zero_apply, neg_nonpos]
    by_cases hxB : x ∈ (B₃ : Set (Rn N))
    · rw [indicator_of_mem hxB, hx3 hxB]
      exact mul_nonneg (hη_rng x).1 (le_max_right _ _)
    · rw [indicator_of_notMem hxB]
  · have h2a : (TauCeti.W1p.gradient (z_R : TauCeti.W1p volume B₃ (ENNReal.ofReal p)) : Rn N → Rn N)
        =ᵐ[volume.restrict (B₃ : Set (Rn N))]
          fun x ↦ -(η x • negGrad x - max (-embU x) 0 • ∇ η x) := by
      filter_upwards [TauCeti.W1p.gradient_contDiffSMul_ae hη_cd hM_nn hη_b0 hη_b1 w₃_neg,
        TauCeti.W1p.gradient_negPart_ae ENNReal.ofReal_ne_top w₃,
        TauCeti.W1p.value_negPart_ae ENNReal.ofReal_ne_top w₃, hw₃_val, hw₃_grad]
        with x hsmul hg hv hval hgrad
      rw [hsmul, hg, hv, hval]
      have hind_eq : {y | TauCeti.W1p.value w₃ y < 0}.indicator
          (⇑(TauCeti.W1p.gradient w₃)) x = negGrad x := by
        dsimp only [negGrad, embU, gradU]
        by_cases hlt : (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x < 0
        · rw [indicator_of_mem (by rw [mem_ofPred_eq, hval]; exact hlt),
            indicator_of_mem (by rw [mem_ofPred_eq]; exact hlt), hgrad]
        · rw [indicator_of_notMem (by rw [mem_ofPred_eq, hval]; exact hlt),
            indicator_of_notMem (by rw [mem_ofPred_eq]; exact hlt)]
      rw [hind_eq, smul_neg]
      dsimp only [embU]
      abel
    have h2 := (ae_restrict_iff' B₃.isOpen.measurableSet).mp h2a
    filter_upwards [neg_w1p0ToD1p0Top_coe_ae B₃ z_R, h2] with x hx1 hx2
    dsimp only [B₃, Opens.coe_mk] at hx1 hx2
    rw [hx1]
    by_cases hxB : x ∈ Metric.ball (0 : Rn N) (3 * R)
    · simp only [indicator_of_mem hxB, hx2 hxB, neg_neg]; rfl
    · simp only [indicator_of_notMem hxB, neg_zero]

private lemma negGrad_ball_step_le
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (u : D1p0Top N p)
    (hneg_test : ∀ v : D1p0Top N p,
      (TauCeti.D1p0.sobolevEmbeddingL hexp v : Rn N → ℝ) ≤ᵐ[volume] 0 →
      ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x) ((u : GradLp N p) x),
        ((v : GradLp N p) x)⟫_ℝ ∂volume ≤ 0)
    {r R C_cut : ℝ} (hrR : r ≤ R) (hR : 0 < R) (hC_cut : 0 ≤ C_cut)
    (hH_int : Integrable (fun x ↦ (2 * C_cut * C₂) *
      (‖(TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x‖ / ‖x‖) *
      ‖((u : GradLp N p) x)‖ ^ (p - 1)) volume)
    {η : Rn N → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_rng : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hη_one : ∀ x ∈ Metric.closedBall (0 : Rn N) R, η x = 1)
    (hη_zero : ∀ x, 2 * R < dist x 0 → η x = 0)
    (hη_grad : ∀ x, ‖∇ η x‖ ≤ C_cut * R⁻¹) :
    C₁ * ∫ x in Metric.ball (0 : Rn N) r,
      ‖({z | (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) z < 0}.indicator
        ((u : GradLp N p) : Rn N → Rn N)) x‖ ^ p ∂volume ≤
      ∫ x, (Metric.closedBall (0 : Rn N) (2 * R) \ Metric.ball 0 R).indicator
        (fun y ↦ (2 * C_cut * C₂) *
          (‖(TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) y‖ / ‖y‖) *
          ‖((u : GradLp N p) y)‖ ^ (p - 1)) x ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let embU : Rn N → ℝ := (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ)
  let gradU : Rn N → Rn N := ((u : GradLp N p) : Rn N → Rn N)
  let negGrad : Rn N → Rn N := {z | embU z < 0}.indicator gradU
  let H : Rn N → ℝ := fun x ↦ (2 * C_cut * C₂) * (‖embU x‖ / ‖x‖) * ‖gradU x‖ ^ (p - 1)
  obtain ⟨v_R, hv_nonpos, hv_grad_ae⟩ :=
    negPart_cutoff_test hpstar hexp u hR hC_cut hη_cd hη_rng hη_zero hη_grad
  have htest := hneg_test v_R hv_nonpos
  have hint_v : ∫ x, ⟪A x (embU x) (gradU x), ((v_R : GradLp N p) x)⟫_ℝ ∂volume =
      ∫ x, ⟪A x (embU x) (gradU x), (Metric.ball (0 : Rn N) (3 * R)).indicator
        (fun y ↦ η y • negGrad y - max (-embU y) 0 • ∇ η y) x⟫_ℝ ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hv_grad_ae] with x hx; rw [hx]
  rw [hint_v] at htest
  have hmem_neg : MemLp negGrad (ENNReal.ofReal p) volume :=
    MemLp.indicator
      (measurableSet_lt (Lp.stronglyMeasurable (TauCeti.D1p0.sobolevEmbeddingL hexp u)).measurable
        measurable_const).nullMeasurableSet
      (gradLp_memLp u)
  have hcut_lp : MemLp ((Metric.ball (0 : Rn N) (3 * R)).indicator (fun y ↦ η y • negGrad y))
      (ENNReal.ofReal p) volume :=
    MemLp.indicator measurableSet_ball.nullMeasurableSet
      (MemLp.mono hmem_neg
        (hη_cd.continuous.aestronglyMeasurable.smul hmem_neg.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hη_rng y).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hη_rng y).2))
  have : ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) :=
    holderTriple_ofReal_conj hp1
  have hint_T₁ : Integrable (fun x ↦ ⟪A x (embU x) (gradU x),
      (Metric.ball (0 : Rn N) (3 * R)).indicator (fun y ↦ η y • negGrad y) x⟫_ℝ) volume :=
    ((memLp_comp_d1p0 hAc hAp hexp u u).continuousLinearMap_comp (innerSL ℝ)).integrable_apply
      hcut_lp
  have hlow : C₁ * ∫ x in Metric.ball (0 : Rn N) r, ‖negGrad x‖ ^ p ∂volume ≤
      ∫ x, ⟪A x (embU x) (gradU x), (Metric.ball (0 : Rn N) (3 * R)).indicator
        (fun y ↦ η y • negGrad y) x⟫_ℝ ∂volume := by
    have hk_sub : Metric.ball (0 : Rn N) r ⊆ Metric.ball (0 : Rn N) (3 * R) :=
      Metric.ball_subset_ball (by linarith)
    have hint_ball : Integrable (fun x ↦ (Metric.ball (0 : Rn N) r).indicator
        (fun y ↦ C₁ * ‖negGrad y‖ ^ p) x) volume := by
      have hi := (hmem_neg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top).const_mul C₁
      rw [ENNReal.toReal_ofReal hp0.le] at hi
      exact hi.indicator measurableSet_ball
    rw [← integral_indicator measurableSet_ball, ← integral_const_mul]
    refine integral_mono_ae (by simpa only [indicator_mul_right] using hint_ball) hint_T₁ ?_
    filter_upwards [hAp.2.2.2] with x hx
    by_cases hxb : x ∈ Metric.ball (0 : Rn N) r
    · have hxR : x ∈ Metric.closedBall (0 : Rn N) R :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball hrR hxb)
      rw [indicator_of_mem hxb, indicator_of_mem (hk_sub hxb), hη_one x hxR, one_smul]
      by_cases hlt : embU x < 0
      · dsimp only [negGrad]
        rw [indicator_of_mem (by rw [mem_ofPred_eq]; exact hlt), real_inner_comm]
        exact (hx (embU x) (gradU x)).1
      · dsimp only [negGrad]
        rw [indicator_of_notMem (by rw [mem_ofPred_eq]; exact hlt),
          norm_zero, Real.zero_rpow hp0.ne', mul_zero, inner_zero_right]
    · rw [indicator_of_notMem hxb, mul_zero]
      by_cases hxB : x ∈ Metric.ball (0 : Rn N) (3 * R)
      · rw [indicator_of_mem hxB, real_inner_smul_right]
        refine mul_nonneg (hη_rng x).1 ?_
        by_cases hlt : embU x < 0
        · dsimp only [negGrad]
          rw [indicator_of_mem (by rw [mem_ofPred_eq]; exact hlt), real_inner_comm]
          exact (mul_nonneg hAp.1.le (Real.rpow_nonneg (norm_nonneg _) _)).trans
            (hx (embU x) (gradU x)).1
        · dsimp only [negGrad]
          rw [indicator_of_notMem (by rw [mem_ofPred_eq]; exact hlt), inner_zero_right]
      · rw [indicator_of_notMem hxB, inner_zero_right]
  have hT₂_lp : MemLp ((Metric.ball (0 : Rn N) (3 * R)).indicator
      (fun y ↦ max (-embU y) 0 • ∇ η y)) (ENNReal.ofReal p) volume := by
    refine (hcut_lp.sub (gradLp_memLp v_R)).ae_eq ?_
    filter_upwards [hv_grad_ae] with x hx
    rw [Pi.sub_apply, hx]
    by_cases hxB : x ∈ Metric.ball (0 : Rn N) (3 * R) <;> simp [hxB, negGrad, embU, gradU]
  have hint_T₂ : Integrable (fun x ↦ ⟪A x (embU x) (gradU x),
      (Metric.ball (0 : Rn N) (3 * R)).indicator (fun y ↦ max (-embU y) 0 • ∇ η y) x⟫_ℝ) volume :=
    ((memLp_comp_d1p0 hAc hAp hexp u u).continuousLinearMap_comp (innerSL ℝ)).integrable_apply
      hT₂_lp
  have hsplit_v : ∫ x, ⟪A x (embU x) (gradU x), (Metric.ball (0 : Rn N) (3 * R)).indicator
        (fun y ↦ η y • negGrad y - max (-embU y) 0 • ∇ η y) x⟫_ℝ ∂volume =
      (∫ x, ⟪A x (embU x) (gradU x), (Metric.ball (0 : Rn N) (3 * R)).indicator
        (fun y ↦ η y • negGrad y) x⟫_ℝ ∂volume) -
      ∫ x, ⟪A x (embU x) (gradU x), (Metric.ball (0 : Rn N) (3 * R)).indicator
        (fun y ↦ max (-embU y) 0 • ∇ η y) x⟫_ℝ ∂volume := by
    rw [← integral_sub hint_T₁ hint_T₂]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxB : x ∈ Metric.ball (0 : Rn N) (3 * R)
    · simp [hxB, inner_sub_right]
    · simp [hxB]
  have hup : ∫ x, ⟪A x (embU x) (gradU x), (Metric.ball (0 : Rn N) (3 * R)).indicator
        (fun y ↦ max (-embU y) 0 • ∇ η y) x⟫_ℝ ∂volume ≤
      ∫ x, (Metric.closedBall (0 : Rn N) (2 * R) \ Metric.ball 0 R).indicator H x ∂volume := by
    have hind_int : Integrable (fun x ↦
        (Metric.closedBall (0 : Rn N) (2 * R) \ Metric.ball 0 R).indicator H x) volume :=
      hH_int.indicator (measurableSet_closedBall.diff measurableSet_ball)
    refine integral_mono_ae hint_T₂ hind_int ?_
    filter_upwards [hAp.2.2.2] with x hx
    by_cases hxAnn : x ∈ Metric.closedBall (0 : Rn N) (2 * R) \ Metric.ball 0 R
    · have hxB₃ : x ∈ Metric.ball (0 : Rn N) (3 * R) :=
        Metric.closedBall_subset_ball (by linarith) hxAnn.1
      have hx_le2R : ‖x‖ ≤ 2 * R := mem_closedBall_zero_iff.mp hxAnn.1
      have hx_geR : R ≤ ‖x‖ := not_lt.mp (mem_ball_zero_iff.not.mp hxAnn.2)
      have hx_pos : 0 < ‖x‖ := hR.trans_le hx_geR
      have hRinv : R⁻¹ ≤ 2 / ‖x‖ := by
        rw [le_div_iff₀ hx_pos]
        have h1 : R⁻¹ * ‖x‖ ≤ 2 := (inv_mul_le_iff₀ hR).mpr (by linarith [hx_le2R])
        linarith
      have hmax_le : max (-embU x) 0 ≤ ‖embU x‖ := by
        rw [Real.norm_eq_abs]; exact max_le (neg_le_abs _) (abs_nonneg _)
      rw [indicator_of_mem hxAnn, indicator_of_mem hxB₃, real_inner_smul_right]
      have hC2g : 0 ≤ C₂ * ‖gradU x‖ ^ (p - 1) :=
        mul_nonneg hAp.2.1.le (Real.rpow_nonneg (norm_nonneg _) _)
      have hinner_le : ⟪A x (embU x) (gradU x), ∇ η x⟫_ℝ ≤
          (C₂ * ‖gradU x‖ ^ (p - 1)) * (C_cut * (2 / ‖x‖)) :=
        (real_inner_le_norm _ _).trans (mul_le_mul ((hx _ _).2)
          ((hη_grad x).trans (mul_le_mul_of_nonneg_left hRinv hC_cut))
          (norm_nonneg _) hC2g)
      calc max (-embU x) 0 * ⟪A x (embU x) (gradU x), ∇ η x⟫_ℝ
          ≤ max (-embU x) 0 * ((C₂ * ‖gradU x‖ ^ (p - 1)) * (C_cut * (2 / ‖x‖))) :=
            mul_le_mul_of_nonneg_left hinner_le (le_max_right _ _)
        _ ≤ ‖embU x‖ * ((C₂ * ‖gradU x‖ ^ (p - 1)) * (C_cut * (2 / ‖x‖))) :=
            mul_le_mul_of_nonneg_right hmax_le
              (mul_nonneg hC2g (mul_nonneg hC_cut (div_nonneg zero_le_two hx_pos.le)))
        _ = H x := by dsimp only [H]; ring
    · rw [indicator_of_notMem hxAnn]
      have hgrad_zero : ∇ η x = 0 := by
        rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff,
          not_and_or, not_le, not_not] at hxAnn
        rcases hxAnn with hgt | hlt
        · have hev : η =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
            have hopen : IsOpen {y : Rn N | 2 * R < dist y 0} :=
              isOpen_lt continuous_const (continuous_id.dist continuous_const)
            have hxmem : x ∈ {y : Rn N | 2 * R < dist y 0} := by
              rw [mem_ofPred_eq, dist_zero_right]; exact hgt
            exact Filter.eventually_of_mem (hopen.mem_nhds hxmem) hη_zero
          rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
        · have hev : η =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds
              (mem_ball_zero_iff.mpr hlt)) fun y hy ↦
              hη_one y (Metric.ball_subset_closedBall hy)
          rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
      by_cases hxB₃ : x ∈ Metric.ball (0 : Rn N) (3 * R) <;> simp [hxB₃, hgrad_zero]
  linarith

private lemma negGrad_ball_integral_eq_zero
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (u : D1p0Top N p)
    (hneg_test : ∀ v : D1p0Top N p,
      (TauCeti.D1p0.sobolevEmbeddingL hexp v : Rn N → ℝ) ≤ᵐ[volume] 0 →
      ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x) ((u : GradLp N p) x),
        ((v : GradLp N p) x)⟫_ℝ ∂volume ≤ 0)
    (k : ℕ) :
    ∫ x in Metric.ball (0 : Rn N) ((k : ℝ) + 1),
      ‖({z | (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) z < 0}.indicator
        ((u : GradLp N p) : Rn N → Rn N)) x‖ ^ p ∂volume = 0 := by
  let embU : Rn N → ℝ := (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ)
  let gradU : Rn N → Rn N := ((u : GradLp N p) : Rn N → Rn N)
  let negGrad : Rn N → Rn N := {z | embU z < 0}.indicator gradU
  obtain ⟨C_cut, hC_cut, hcut⟩ := TauCeti.exists_cutoff_fderiv_bound (E := Rn N)
  let H : Rn N → ℝ := fun x ↦ (2 * C_cut * C₂) * (‖embU x‖ / ‖x‖) * ‖gradU x‖ ^ (p - 1)
  have hH_int : Integrable H volume := integrable_hardy_bound hp1 hpstar hexp u C_cut
  have hnonneg : 0 ≤ ∫ x in Metric.ball (0 : Rn N) ((k : ℝ) + 1), ‖negGrad x‖ ^ p ∂volume :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hnonpos :
      C₁ * ∫ x in Metric.ball (0 : Rn N) ((k : ℝ) + 1), ‖negGrad x‖ ^ p ∂volume ≤ 0 := by
    have hstep : ∀ m : ℕ,
        C₁ * ∫ x in Metric.ball (0 : Rn N) ((k : ℝ) + 1), ‖negGrad x‖ ^ p ∂volume ≤
        ∫ x, (Metric.closedBall (0 : Rn N) (2 * (((k + m : ℕ) : ℝ) + 1)) \
          Metric.ball 0 (((k + m : ℕ) : ℝ) + 1)).indicator H x ∂volume := fun m ↦ by
      set R : ℝ := ((k + m : ℕ) : ℝ) + 1
      have hR : 0 < R := by positivity
      obtain ⟨η, η', hη_cd, hη_rng, hη_one, hη_zero, hη_fd, hη_bd⟩ := hcut 0 R hR
      have hrR : (k : ℝ) + 1 ≤ R := by
        have : (k : ℝ) ≤ ((k + m : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right k m)
        dsimp only [R]; linarith
      exact negGrad_ball_step_le hp1 hAc hAp hpstar hexp u hneg_test hrR hR hC_cut hH_int
        (hη_cd ⊤) hη_rng hη_one hη_zero fun x ↦ by
          rw [_root_.gradient, LinearIsometryEquiv.norm_map, (hη_fd x).fderiv]; exact hη_bd x
    have htend_rhs : Tendsto (fun m : ℕ ↦
        ∫ x, (Metric.closedBall (0 : Rn N) (2 * (((k + m : ℕ) : ℝ) + 1)) \
          Metric.ball 0 (((k + m : ℕ) : ℝ) + 1)).indicator H x ∂volume) atTop (𝓝 0) := by
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
        (f := fun _ ↦ (0 : ℝ)) (fun x ↦ ‖H x‖)
        (fun m ↦ (hH_int.indicator
          (measurableSet_closedBall.diff measurableSet_ball)).aestronglyMeasurable)
        hH_int.norm
        (fun _ ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self H x)
        (Eventually.of_forall fun x ↦ by
          obtain ⟨M_x, hMx⟩ := exists_nat_gt ‖x‖
          refine tendsto_atTop_of_eventually_const (i₀ := M_x) fun m hm ↦ ?_
          have hx_in : x ∈ Metric.ball (0 : Rn N) (((k + m : ℕ) : ℝ) + 1) := by
            rw [mem_ball_zero_iff]
            have : (M_x : ℝ) ≤ ((k + m : ℕ) : ℝ) :=
              Nat.cast_le.mpr (hm.trans (Nat.le_add_left m k))
            linarith
          exact indicator_of_notMem
            (s := Metric.closedBall (0 : Rn N) (2 * (((k + m : ℕ) : ℝ) + 1)) \
              Metric.ball 0 (((k + m : ℕ) : ℝ) + 1)) (fun h ↦ absurd hx_in h.2) H)
    exact ge_of_tendsto'
      (b := C₁ * ∫ x in Metric.ball (0 : Rn N) ((k : ℝ) + 1), ‖negGrad x‖ ^ p ∂volume)
      htend_rhs hstep
  have hle0 : ∫ x in Metric.ball (0 : Rn N) ((k : ℝ) + 1), ‖negGrad x‖ ^ p ∂volume ≤ 0 :=
    nonpos_of_mul_nonpos_right hnonpos hAp.1
  exact le_antisymm hle0 hnonneg

private lemma ae_nonneg_of_d1p0_weakQuasilinearSol [NeZero N]
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    {A : Rn N → ℝ → Rn N → Rn N} (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ (Rn N) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (u : D1p0Top N p)
    (hneg_test : ∀ v : D1p0Top N p,
      (TauCeti.D1p0.sobolevEmbeddingL hexp v : Rn N → ℝ) ≤ᵐ[volume] 0 →
      ∫ x, ⟪A x ((TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) x) ((u : GradLp N p) x),
        ((v : GradLp N p) x)⟫_ℝ ∂volume ≤ 0) :
    0 ≤ᵐ[volume] (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let embU : Rn N → ℝ := (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ)
  let gradU : Rn N → Rn N := ((u : GradLp N p) : Rn N → Rn N)
  let negGrad : Rn N → Rn N := {z | embU z < 0}.indicator gradU
  have hnegGrad_ball : ∀ k : ℕ,
      ∫ x in Metric.ball (0 : Rn N) ((k : ℝ) + 1), ‖negGrad x‖ ^ p ∂volume = 0 :=
    negGrad_ball_integral_eq_zero hp1 hAc hAp hpstar hexp u hneg_test
  have hnegGrad_ae : ∀ᵐ x ∂volume, negGrad x = 0 := by
    have hmem_neg : MemLp negGrad (ENNReal.ofReal p) volume :=
      (gradLp_memLp u).indicator
        (measurableSet_lt (Lp.stronglyMeasurable (TauCeti.D1p0.sobolevEmbeddingL hexp u)).measurable
          measurable_const).nullMeasurableSet
    have hball_ae : ∀ k : ℕ, ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : Rn N) ((k : ℝ) + 1) →
        negGrad x = 0 := fun k ↦ by
      have hi : IntegrableOn (fun x ↦ ‖negGrad x‖ ^ p)
          (Metric.ball (0 : Rn N) ((k : ℝ) + 1)) volume := by
        have h1 := (hmem_neg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top).integrableOn (s := Metric.ball (0 : Rn N) ((k : ℝ) + 1))
        rwa [ENNReal.toReal_ofReal hp0.le] at h1
      have h0 := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hi).mp (hnegGrad_ball k)
      refine (ae_restrict_iff' measurableSet_ball).mp (h0.mono fun x hx ↦ ?_)
      exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp0.ne').mp hx)
    filter_upwards [ae_all_iff.mpr hball_ae] with x hx
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact hx k (mem_ball_zero_iff.mpr (by linarith))
  have hconst_ball : ∀ k : ℕ, ∃ c : ℝ,
      ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Rn N) ((k : ℝ) + 1)),
        max (-embU x) 0 = c := by
    intro k
    let B_k : Opens (Rn N) := ⟨Metric.ball 0 ((k : ℝ) + 1), Metric.isOpen_ball⟩
    obtain ⟨w_k, hwk_val, hwk_grad⟩ := (HasWeakGradLoc.of_d1p0 hpstar hexp u).exists_w1p
      (V := B_k)
      ((isCompact_closedBall (0 : Rn N) ((k : ℝ) + 1)).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall) (subset_univ _)
    let w_k_neg := TauCeti.W1p.negPart ENNReal.ofReal_ne_top w_k
    have hval_k : (TauCeti.W1p.value w_k_neg : Rn N → ℝ)
        =ᵐ[volume.restrict (B_k : Set (Rn N))] fun x ↦ max (-embU x) 0 := by
      filter_upwards [TauCeti.W1p.value_negPart_ae ENNReal.ofReal_ne_top w_k, hwk_val] with x h1 h2
      rw [h1, h2]
    have hgrad_k : (TauCeti.W1p.gradient w_k_neg : Rn N → Rn N)
        =ᵐ[volume.restrict (B_k : Set (Rn N))] 0 := by
      filter_upwards [TauCeti.W1p.gradient_negPart_ae ENNReal.ofReal_ne_top w_k, hwk_val, hwk_grad,
        ae_restrict_of_ae hnegGrad_ae] with x h1 h2 h3 h4
      rw [h1, Pi.zero_apply, neg_eq_zero]
      have hind_eq : {y | TauCeti.W1p.value w_k y < 0}.indicator
          (⇑(TauCeti.W1p.gradient w_k)) x = negGrad x := by
        dsimp only [negGrad]
        by_cases hlt : embU x < 0
        · rw [indicator_of_mem (by rw [mem_ofPred_eq, h2]; exact hlt),
            indicator_of_mem (by rw [mem_ofPred_eq]; exact hlt), h3]
        · rw [indicator_of_notMem (by rw [mem_ofPred_eq, h2]; exact hlt),
            indicator_of_notMem (by rw [mem_ofPred_eq]; exact hlt)]
      rw [hind_eq, h4]
    have hweak_zero : HasWeakFDerivOn volume B_k (fun x ↦ max (-embU x) 0) 0 := by
      refine (((TauCeti.W1p.hasWeakFDerivOn w_k_neg).congr_ae hval_k).congr_ae_deriv ?_)
      filter_upwards [hgrad_k] with x hx
      rw [hx, Pi.zero_apply, Pi.zero_apply, map_zero]
    obtain ⟨f_k, _, hf_k_ae, hf_k_fd⟩ := hweak_zero.exists_contDiffOn_one_ae_eq continuousOn_const
    refine ⟨f_k 0, ?_⟩
    filter_upwards [hf_k_ae, ae_restrict_mem B_k.isOpen.measurableSet] with x hx hxB
    have h0B : (0 : Rn N) ∈ (B_k : Set (Rn N)) := by
      simp only [B_k, Opens.coe_mk, Metric.mem_ball, dist_self]
      positivity
    have hfx : f_k x = f_k 0 :=
      (convex_ball (0 : Rn N) ((k : ℝ) + 1)).is_const_of_fderivWithin_eq_zero
        (fun y hy ↦ (hf_k_fd y hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ by
          have hyB : y ∈ (B_k : Set (Rn N)) := hy
          rw [(hf_k_fd y hyB).differentiableAt.fderivWithin
            (Metric.isOpen_ball.uniqueDiffWithinAt hy), (hf_k_fd y hyB).fderiv]
          rfl)
        hxB h0B
    exact hx.trans hfx
  choose c hc using hconst_ball
  have hc_eq : ∀ k : ℕ, c k = c 0 := fun k ↦ by
    have hsub : Metric.ball (0 : Rn N) 1 ⊆ Metric.ball (0 : Rn N) ((k : ℝ) + 1) :=
      Metric.ball_subset_ball (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hc0 : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Rn N) 1), max (-embU x) 0 = c 0 := by
      simpa only [Nat.cast_zero, zero_add] using hc 0
    have hae1 : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Rn N) 1), c k = c 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hc k), hc0] with x hx1 hx0
      exact hx1.symm.trans hx0
    have : NeZero (volume.restrict (Metric.ball (0 : Rn N) 1)) :=
      ⟨fun h0 ↦ (measure_ball_pos volume (0 : Rn N) zero_lt_one).ne' (by
        have h1 := congrArg (fun m ↦ m Set.univ) h0
        simpa only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] using h1)⟩
    exact hae1.exists.choose_spec
  have hglobal_const : ∀ᵐ x ∂volume, max (-embU x) 0 = c 0 := by
    have hball_ae : ∀ k : ℕ, ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : Rn N) ((k : ℝ) + 1) →
        max (-embU x) 0 = c 0 := fun k ↦ by
      refine (ae_restrict_iff' measurableSet_ball).mp ((hc k).mono fun x hx ↦ ?_)
      rw [hx, hc_eq k]
    filter_upwards [ae_all_iff.mpr hball_ae] with x hx
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact hx k (mem_ball_zero_iff.mpr (by linarith))
  have hpstar_ne0 : pstar ≠ 0 := by
    intro h0
    rw [h0, ENNReal.inv_zero, top_add] at hexp
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp0).ne' hexp.symm
  have hc0_le : c 0 ≤ 0 := by
    have hmemU : MemLp (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) pstar volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp u)
    refine nonpos_of_ae_le_memLp hpstar_ne0 hpstar hmemU (hglobal_const.mono fun x hx ↦ ?_)
    rw [← hx, Real.norm_eq_abs]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hc0_ge : 0 ≤ c 0 := by
    have hae_nn : ∀ᵐ x ∂volume, 0 ≤ c 0 := hglobal_const.mono fun x hx ↦ by
      rw [← hx]; exact le_max_right _ _
    exact hae_nn.exists.choose_spec
  have hc0_zero : c 0 = 0 := le_antisymm hc0_le hc0_ge
  filter_upwards [hglobal_const] with x hx
  rw [hc0_zero, max_eq_right_iff, neg_nonpos] at hx
  exact hx

/-- **Nonnegativity and vanishing global essential infimum in `D^{1,p}_0(ℝ^N)`**: for `N ≥ 1`,
`1 < p < N`, a Carathéodory monotone `p`-structure operator `A`, a locally integrable source
`g : ℝ^N → ℝ`, and `F ∈ D^{1,p}_0(ℝ^N)^*` representing `g` on `C_c^∞(ℝ^N)` with `F v ≤ 0`
whenever `v ≤ 0` a.e., there exists `u ∈ D^{1,p}_0(ℝ^N)` whose Sobolev representative
`u₀ = sobolevEmbeddingL hexp u` belongs to `W^{1,p}_loc(ℝ^N)`, solves `-div A(x, u₀, ∇u₀) = g`
weakly on `ℝ^N`, satisfies `0 ≤ u₀` a.e., and has global essential infimum `essInf u₀ = 0`. -/
theorem exists_d1p0_weakQuasilinearSol_nonneg_of_rhs [NeZero N]
    {p C₁ C₂ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p) (hpN : p < (N : ℝ))
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hAc : IsCaratheodoryOp A) (hAm : IsMonotonePStructure p C₁ C₂ A)
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_loc : LocallyIntegrable g volume)
    (F : StrongDual ℝ (TauCeti.D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
      (ENNReal.ofReal p)))
    (hF_test : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
      F (TauCeti.D1p0.ofTestFunctionₗ volume (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
        (ENNReal.ofReal p) φ) = ∫ x, g x * φ x ∂volume)
    (hF_nonpos : ∀ v : TauCeti.D1p0 volume
      (⊤ : Opens (EuclideanSpace ℝ (Fin N))) (ENNReal.ofReal p),
      (TauCeti.D1p0.sobolevEmbeddingL hexp v : EuclideanSpace ℝ (Fin N) → ℝ) ≤ᵐ[volume] 0 →
      F v ≤ 0) :
    ∃ u : TauCeti.D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) (ENNReal.ofReal p),
      let u₀ : EuclideanSpace ℝ (Fin N) → ℝ := TauCeti.D1p0.sobolevEmbeddingL hexp u
      HasWeakGradLoc p (⊤ : Opens (EuclideanSpace ℝ (Fin N))) u₀
        (u : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
          (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
            Set (EuclideanSpace ℝ (Fin N))))) ∧
      IsWeakQuasilinearSol p (⊤ : Opens (EuclideanSpace ℝ (Fin N))) A g u₀ ∧
      (0 ≤ᵐ[volume] u₀) ∧
      essInf (fun x ↦ (u₀ x : EReal)) volume = (0 : EReal) := by
  obtain ⟨u, hu_eq⟩ := exists_d1p0_weakQuasilinearSol_of_dual hp1 hpN hAc hAm hpstar hexp F
  let u₀ : Rn N → ℝ := TauCeti.D1p0.sobolevEmbeddingL hexp u
  let gradU : GradLp N p := u
  have hgu : HasWeakGradLoc p (TopRn N) u₀ gradU := HasWeakGradLoc.of_d1p0 hpstar hexp u
  have hsol : IsWeakQuasilinearSol p (TopRn N) A g u₀ := by
    refine ⟨gradU, hgu, ?_, fun φ ↦ ?_⟩
    · simpa only [Opens.coe_top, Measure.restrict_univ] using hg_loc.locallyIntegrableOn _
    · simp only [Opens.coe_top, Measure.restrict_univ]
      have h1 := hu_eq (TauCeti.D1p0.ofTestFunctionₗ volume (TopRn N) (ENNReal.ofReal p) φ)
      rw [hF_test φ] at h1
      refine (integral_congr_ae ?_).symm.trans h1
      have hgrad_test := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (ENNReal.ofReal p) φ
      simp only [Opens.coe_top, Measure.restrict_univ] at hgrad_test
      filter_upwards [hgrad_test] with x hx
      change ⟪A x (u₀ x) (gradU x), (TauCeti.D1p0.ofTestFunctionₗ volume (TopRn N)
        (ENNReal.ofReal p) φ : GradLp N p) x⟫_ℝ =
        ⟪A x (u₀ x) (gradU x), gradient (φ : _ → ℝ) x⟫_ℝ
      rw [TauCeti.D1p0.coe_ofTestFunctionₗ, hx]
  have hu₀_nn : 0 ≤ᵐ[volume] u₀ :=
    ae_nonneg_of_d1p0_weakQuasilinearSol hp1 hAc hAm.1 hpstar hexp u fun v hv ↦
      (hu_eq v).trans_le (hF_nonpos v hv)
  have hpstar_ne0 : pstar ≠ 0 := by
    intro h0
    rw [h0, ENNReal.inv_zero, top_add] at hexp
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp1)).ne' hexp.symm
  have hess : essInf (fun x ↦ (u₀ x : EReal)) volume = (0 : EReal) := by
    rw [essInf_eq_sSup]
    have ha_ae : ∀ a : EReal,
        volume {x | (u₀ x : EReal) < a} = 0 ↔ ∀ᵐ x ∂volume, a ≤ (u₀ x : EReal) := fun a ↦ by
      simp only [ae_iff, not_le]
    simp_rw [ha_ae]
    refine le_antisymm (sSup_le fun a ha ↦ ?_)
      (le_sSup (hu₀_nn.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx))
    cases a with
    | bot => exact bot_le
    | top =>
      simp [ae_iff] at ha
    | coe c =>
      have hmemU : MemLp (TauCeti.D1p0.sobolevEmbeddingL hexp u : Rn N → ℝ) pstar volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp u)
      refine EReal.coe_le_coe_iff.mpr (nonpos_of_ae_le_memLp hpstar_ne0 hpstar hmemU ?_)
      filter_upwards [ha, hu₀_nn] with x hcx hx0
      have hc_le : c ≤ u₀ x := EReal.coe_le_coe_iff.mp hcx
      rw [Real.norm_of_nonneg hx0]
      exact hc_le
  exact ⟨u, hgu, hsol, hu₀_nn, hess⟩

end Nonnegativity

end PDE
