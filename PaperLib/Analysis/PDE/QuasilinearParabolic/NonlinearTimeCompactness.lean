/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.QuasilinearParabolic.TimeStepInterp

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Subsequence
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Nonlinear Space–Time Compactness and Sharp Rademacher Counterexample

This module proves the Andreianov–Cancès–Moussa (`[ACM17, Theorem 3.9]`) nonlinear space–time
compactness and Minty monotone identification theorem for piecewise-constant sequences on bounded
cylindrical domains `Q = (0, T) × U ⊆ ℝ × EuclideanSpace ℝ (Fin d)` under standard Lean axioms,
together with a sharp negative (Rademacher temporal-oscillation) witness on `(0, 1) × B(0, 1)`.

## Main declarations

* `PaperLib.PDE.exists_subseq_ae_tendsto_nonlinear_time_compactness`: the nonlinear space–time
  compactness and monotone identification theorem on `(0, T) × U`.
* `PaperLib.PDE.exists_rademacher_no_subseq_without_time_bound`: sharp negative witness on
  `(0, 1) × B(0, 1)` (for any `d ≥ 1`) via dyadic Rademacher temporal oscillations showing that
  dropping the dual time-variation estimate breaks both `L¹(Q)` and a.e. precompactness.

## References

* H. W. Alt and S. Luckhaus, *Quasilinear elliptic-parabolic differential equations*, Math. Z.
  183 (1983), no. 3, 311–341, doi:10.1007/bf01176474.
* B. Andreianov, C. Cancès, and A. Moussa, *A nonlinear time compactness result and applications
  to discretization of degenerate parabolic–elliptic PDEs*, J. Funct. Anal. 273 (2017), no. 12,
  3633–3670, doi:10.1016/j.jfa.2017.08.010.
* S. Bassetto, C. Cancès, G. Enchéry, and Q.-H. Tran, *On several numerical strategies to solve
  Richards' equation in heterogeneous media with finite volumes*, arXiv:2101.08077.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer
  New York, 2010, doi:10.1007/978-0-387-70914-7.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  doi:10.1142/3302.
* J. Simon, *Compact sets in the space $L^p(0,T; B)$*, Ann. Mat. Pura Appl. (4) 146 (1986),
  65–96, doi:10.1007/bf01762360.
* S. Sturm, *Existence of weak solutions of doubly nonlinear parabolic equations*, J. Math. Anal.
  Appl. 455 (2017), no. 1, 842–863, doi:10.1016/j.jmaa.2017.06.024.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal Pointwise Topology

namespace PaperLib.PDE

open TauCeti

/-! ### Private measure-theoretic helpers -/

section Helpers

private lemma exists_radius_add_closedBall_subset' {E : Type*} [NormedAddCommGroup E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ z ∈ closedBall (0 : E) r, x + z ∈ U := by
  obtain ⟨V, hV, hKV⟩ := compact_open_separated_add_right hK hU hKU
  rcases Metric.mem_nhds_iff.mp hV with ⟨R, hR, hRV⟩
  exact ⟨R / 2, half_pos hR, fun x hx z hz ↦ hKV (Set.add_mem_add hx
    (hRV (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (half_lt_self hR)))))⟩

private lemma aestronglyMeasurable_comp_add_right_restrict' {G : Type*} [MeasurableSpace G]
    [AddCommGroup G] [TopologicalSpace G] [BorelSpace G]
    [IsTopologicalAddGroup G] {μ : Measure G} [μ.IsAddHaarMeasure]
    {A B : Set G} {h : G} (hmap : MapsTo (· + h) A B)
    {f : G → ℝ} (hf : AEStronglyMeasurable f (μ.restrict B)) :
    AEStronglyMeasurable (fun x ↦ f (x + h)) (μ.restrict A) :=
  (hf.comp_quasiMeasurePreserving ((measurePreserving_add_right μ h).restrict_preimage_emb
    (measurableEmbedding_addRight h) B).quasiMeasurePreserving).mono_measure
    (Measure.restrict_mono hmap.subset_preimage le_rfl)

private lemma setIntegral_comp_add_right_le' {G : Type*} [MeasurableSpace G] [AddCommGroup G]
    [TopologicalSpace G] [BorelSpace G]
    [IsTopologicalAddGroup G] {μ : Measure G} [μ.IsAddHaarMeasure]
    {A B : Set G} {h : G} (hmap : MapsTo (· + h) A B)
    {f : G → ℝ} (hf : IntegrableOn f B μ) (hf0 : ∀ x, 0 ≤ f x) :
    ∫ x in A, f (x + h) ∂μ ≤ ∫ x in B, f x ∂μ := by
  have hmp := (measurePreserving_add_right μ h).setIntegral_preimage_emb
    (measurableEmbedding_addRight h) f B
  have hpre := ((measurePreserving_add_right μ h).integrableOn_comp_preimage
    (measurableEmbedding_addRight h)).mpr hf
  exact (setIntegral_mono_set hpre (Eventually.of_forall fun _ ↦ hf0 _)
    (Eventually.of_forall fun _ hx ↦ hmap.subset_preimage hx)).trans_eq hmp

private lemma integrableOn_of_bdd' {α : Type*} [MeasureSpace α] {A : Set α} (hA : volume A < ∞)
    {f : α → ℝ} (hf : AEStronglyMeasurable f (volume.restrict A)) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    IntegrableOn f A volume :=
  (integrableOn_const hA.ne (C := C)).mono' hf
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

end Helpers

/-! ### Main nonlinear space–time compactness theorem -/

section NonlinearTimeCompactness

/-- **Andreianov–Cancès–Moussa nonlinear space–time compactness and Minty monotone identification**
(`\[ACM17, Theorem 3.9\]`): on a bounded cylinder `Q = (0, T) × U`, if piecewise-constant sequences
`uₘ` and `sₘ =ᵐ β ∘ uₘ` satisfy a uniform `L²(Q)` bound on `uₘ`, uniform interior spatial `L¹`
translation equicontinuity of `uₘ`, and a dual discrete time-variation bound on `sₘ` against
`C_c^∞(Q)` test functions with `maxDt → 0`, then a subsequence converges weakly in `L²(Q)` for `u`
and strongly in `L¹(Q)` and a.e. on `Q` for `s` to limits satisfying
`s₀ =ᵐ[volume.restrict Q] β ∘ u₀`. -/
theorem exists_subseq_ae_tendsto_nonlinear_time_compactness {d : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hbddU : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d)))) {T : ℝ}
    {N : ℕ → ℕ} {tGrid : ∀ m, Fin (N m + 1) → ℝ}
    (htGrid : ∀ m, IsTimeGrid T (N m) (tGrid m))
    (hmaxDt : Tendsto (fun m ↦ maxDt (tGrid m)) atTop (𝓝 0))
    {uStep sStep : ∀ m, Fin (N m) → EuclideanSpace ℝ (Fin d) → ℝ}
    {sInit : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {β : ℝ → ℝ} (hβ_cont : Continuous β) (hβ_mono : Monotone β) {M : ℝ} (hβ_bdd : ∀ r, |β r| ≤ M)
    (hu_meas : ∀ m n, AEStronglyMeasurable (uStep m n) (volume.restrict (U : Set _)))
    (hs_meas : ∀ m n, AEStronglyMeasurable (sStep m n) (volume.restrict (U : Set _)))
    (hsStep : ∀ m n, sStep m n =ᵐ[volume.restrict (U : Set _)] fun x ↦ β (uStep m n x))
    (hu_mem : ∀ m, MemLp (timeStepInterp (N m) (tGrid m) (uStep m)) 2
      (volume.restrict (Ioo 0 T ×ˢ (U : Set _))))
    {C_u : ℝ} (hCu : ∀ m, ∫ p in Ioo 0 T ×ˢ (U : Set _),
      (timeStepInterp (N m) (tGrid m) (uStep m) p) ^ 2 ≤ C_u)
    (h_equi : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ (U : Set _) →
      Tendsto (fun ξ ↦ ⨆ m : ℕ, ∫ p in Ioo 0 T ×ˢ K,
        |timeStepInterp (N m) (tGrid m) (uStep m) (p.1, p.2 + ξ) -
          timeStepInterp (N m) (tGrid m) (uStep m) p|) (𝓝 0) (𝓝 0))
    {C_t : ℝ}
    (h_dual : ∀ m (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T ×ˢ (U : Set _) →
      (∑ n : Fin (N m), ∫ x in (U : Set _),
        (sStep m n x - (if _ : n.1 = 0 then sInit m x else sStep m ⟨n.1 - 1, by omega⟩ x)) *
          φ (tGrid m n.succ, x)) ≤
        C_t * sSup (range fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ‖fderiv ℝ (fun y ↦ φ (p.1, y)) p.2‖)) :
    let Q := Ioo 0 T ×ˢ (U : Set (EuclideanSpace ℝ (Fin d)))
    ∃ (u₀ : Lp ℝ 2 (volume.restrict Q)) (s₀ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (ψ : ℕ → ℕ),
      StrictMono ψ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict Q)) ((hu_mem (ψ k)).toLp _))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict Q)) u₀)) ∧
      Tendsto (fun k ↦ eLpNorm (timeStepInterp (N (ψ k)) (tGrid (ψ k)) (sStep (ψ k)) - s₀)
        1 (volume.restrict Q)) atTop (𝓝 0) ∧
      (∀ᵐ p ∂(volume.restrict Q),
        Tendsto (fun k ↦ timeStepInterp (N (ψ k)) (tGrid (ψ k)) (sStep (ψ k)) p)
          atTop (𝓝 (s₀ p))) ∧
      (s₀ =ᵐ[volume.restrict Q] fun p ↦ β (u₀ p)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × E)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let Q : Set (ℝ × E) := Ioo 0 T ×ˢ (U : Set E)
  have hQ_open : IsOpen Q := isOpen_Ioo.prod U.isOpen
  have hQ_fin : volume Q < ∞ := (Bornology.IsBounded.prod (isBounded_Ioo 0 T) hbddU).measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa [Measure.restrict_apply_univ]⟩
  have hT_pos : 0 < T := (htGrid 0).pos_T
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  let sStep' : ∀ m, Fin (N m) → E → ℝ := fun m n x ↦ β (uStep m n x)
  let s' : ℕ → ℝ × E → ℝ := fun m ↦ timeStepInterp (N m) (tGrid m) (sStep' m)
  let s : ℕ → ℝ × E → ℝ := fun m ↦ timeStepInterp (N m) (tGrid m) (sStep m)
  have hs'_meas_step : ∀ m n, AEStronglyMeasurable (sStep' m n) (volume.restrict (U : Set E)) :=
    fun m n ↦ hβ_cont.comp_aestronglyMeasurable (hu_meas m n)
  have hs'_bdd_step : ∀ m n x, |sStep' m n x| ≤ M := fun _ _ _ ↦ hβ_bdd _
  have hs'_abs : ∀ m p, |s' m p| ≤ M₀ := fun m ↦
    timeStepInterp_abs_le (htGrid m) (sStep' m) (hs'_bdd_step m)
  have hs'_meas_Q : ∀ m, AEStronglyMeasurable (s' m) (volume.restrict Q) :=
    fun m ↦ aestronglyMeasurable_timeStepInterp (tGrid m) (hs'_meas_step m)
  have hs_meas_Q : ∀ m, AEStronglyMeasurable (s m) (volume.restrict Q) :=
    fun m ↦ aestronglyMeasurable_timeStepInterp (tGrid m) (hs_meas m)
  have hs_ae_s' : ∀ m, s m =ᵐ[volume.restrict Q] s' m := fun m ↦
    (timeStepInterp_ae_eq_comp U.isOpen.measurableSet (htGrid m) (hsStep m)).trans
      (timeStepInterp_ae_eq_comp U.isOpen.measurableSet (htGrid m)
        (fun _ ↦ EventuallyEq.rfl)).symm
  let sInit' : ℕ → E → ℝ := fun m x ↦
    sStep' m ⟨0, (htGrid m).pos_N⟩ x - (sStep m ⟨0, (htGrid m).pos_N⟩ x - sInit m x)
  have h_dual' : ∀ m (φ : ℝ × E → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      (∑ n : Fin (N m), ∫ x in (U : Set E),
        (sStep' m n x - (if _ : n.1 = 0 then sInit' m x else sStep' m ⟨n.1 - 1, by omega⟩ x)) *
          φ (tGrid m n.succ, x)) ≤
        max C_t 0 * sSup (range fun p : ℝ × E ↦ ‖fderiv ℝ (fun y ↦ φ (p.1, y)) p.2‖) := by
    intro m φ hφ_cd hφ_supp hφ_tsupp
    have hsup_nn : 0 ≤ sSup (range fun p : ℝ × E ↦ ‖fderiv ℝ (fun y ↦ φ (p.1, y)) p.2‖) :=
      Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact norm_nonneg _)
    have heq_sum : (∑ n : Fin (N m), ∫ x in (U : Set E),
        (sStep' m n x - (if _ : n.1 = 0 then sInit' m x else sStep' m ⟨n.1 - 1, by omega⟩ x)) *
          φ (tGrid m n.succ, x)) =
        ∑ n : Fin (N m), ∫ x in (U : Set E),
          (sStep m n x - (if _ : n.1 = 0 then sInit m x else sStep m ⟨n.1 - 1, by omega⟩ x)) *
            φ (tGrid m n.succ, x) := Finset.sum_congr rfl fun n _ ↦ by
      refine integral_congr_ae ?_
      by_cases hn0 : n.1 = 0
      · refine Eventually.of_forall fun x ↦ ?_
        have hn_eq : n = ⟨0, (htGrid m).pos_N⟩ := Fin.ext hn0
        subst hn_eq
        simp only [↓reduceDIte, sInit']; ring
      · filter_upwards [hsStep m n, hsStep m ⟨n.1 - 1, by omega⟩] with x hx1 hx2
        change sStep m n x = sStep' m n x at hx1
        change sStep m ⟨n.1 - 1, by omega⟩ x = sStep' m ⟨n.1 - 1, by omega⟩ x at hx2
        simp [hn0, hx1, hx2]
    rw [heq_sum]
    exact (h_dual m φ hφ_cd hφ_supp hφ_tsupp).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hsup_nn)
  have hcpt_loc : ∀ K : Set (ℝ × E), IsCompact K → K ⊆ Q →
      IsCompact (closure {f : Lp ℝ 1 (volume.restrict K) | ∃ m, f =ᵐ[volume.restrict K] s' m}) := by
    intro K hK hKQ
    by_cases hK_emp : K = ∅
    · subst hK_emp
      have hsub : ({f : Lp ℝ 1 (volume.restrict ∅) |
          ∃ m, f =ᵐ[volume.restrict ∅] s' m}).Subsingleton := fun f _ g _ ↦
        Lp.ext (ae_restrict_of_forall_mem MeasurableSet.empty fun _ h ↦ h.elim)
      exact (hsub.finite.totallyBounded.closure).isCompact_of_isClosed isClosed_closure
    have hK_ne : K.Nonempty := nonempty_iff_ne_empty.mpr hK_emp
    have hK1 : IsCompact (Prod.fst '' K) := hK.image continuous_fst
    have hK2 : IsCompact (Prod.snd '' K) := hK.image continuous_snd
    have hK1_sub : Prod.fst '' K ⊆ Ioo 0 T := by rintro _ ⟨p, hp, rfl⟩; exact (hKQ hp).1
    have hK2_sub : Prod.snd '' K ⊆ (U : Set E) := by rintro _ ⟨p, hp, rfl⟩; exact (hKQ hp).2
    let a := sInf (Prod.fst '' K)
    let b := sSup (Prod.fst '' K)
    have ha_mem : a ∈ Ioo 0 T := hK1_sub (hK1.sInf_mem (hK_ne.image _))
    have hb_mem : b ∈ Ioo 0 T := hK1_sub (hK1.sSup_mem (hK_ne.image _))
    let a' := a / 2
    let b' := (b + T) / 2
    have ha'0 : 0 < a' := half_pos ha_mem.1
    have hb'T : b' < T := by dsimp [b']; linarith [hb_mem.2]
    let Kx : Set E := Prod.snd '' K
    let B : Set (ℝ × E) := Ioo a' b' ×ˢ Kx
    have hB_meas : MeasurableSet B := measurableSet_Ioo.prod hK2.measurableSet
    have hB_bdd : Bornology.IsBounded B := (isBounded_Ioo a' b').prod hK2.isBounded
    have hKB : K ⊆ B := fun ⟨t, x⟩ hp ↦
      ⟨⟨by dsimp [a']; linarith [ha_mem.1, csInf_le hK1.bddBelow ⟨(t, x), hp, rfl⟩],
        by dsimp [b']; linarith [hb_mem.2, le_csSup hK1.bddAbove ⟨(t, x), hp, rfl⟩]⟩,
        ⟨(t, x), hp, rfl⟩⟩
    have hBQ : B ⊆ Q := prod_mono (Ioo_subset_Ioo ha'0.le hb'T.le) hK2_sub
    have hg_mem : ∀ u ∈ range s', MemLp (B.indicator u) 1 volume := by
      rintro _ ⟨m, rfl⟩
      exact memLp_one_iff_integrable.mpr ((integrable_indicator_iff hB_meas).mpr
        (integrableOn_of_bdd' hB_bdd.measure_lt_top
          ((hs'_meas_Q m).mono_measure (Measure.restrict_mono hBQ le_rfl)) (hs'_abs m)))
    let SB : Set (Lp ℝ 1 volume) := {f | ∃ u ∈ range s', f =ᵐ[volume] B.indicator u}
    have hSB_tb : TotallyBounded SB := by
      refine TauCeti.totallyBounded_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl
        ENNReal.one_ne_top hB_bdd
        (fun f ⟨_, ⟨m, rfl⟩, hf⟩ ↦ hf.mono fun p hp hpB ↦ by rw [hp, indicator_of_notMem hpB])
        (M := ENNReal.ofReal M₀ * volume B)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_bdd.measure_lt_top.ne)
        (fun f ⟨_, ⟨m, rfl⟩, hf⟩ ↦ ?_) (fun ε hε ↦ ?_)
      · rw [eLpNorm_congr_ae hf, eLpNorm_indicator_eq_eLpNorm_restrict hB_meas.nullMeasurableSet]
        refine (eLpNorm_mono (g := fun _ ↦ M₀)
          ((hs'_meas_Q m).mono_measure (Measure.restrict_mono hBQ le_rfl)) fun p ↦ by
            rw [Real.norm_eq_abs, Real.norm_of_nonneg hM₀]; exact hs'_abs m p).trans ?_
        rw [eLpNorm_const' M₀ one_ne_zero ENNReal.one_ne_top]
        simp [Real.eNorm_eq_ofReal hM₀]
      · set ε_r : ℝ := if ε = ∞ then 1 else min (ε.toReal / 2) 1
        have hε_r : 0 < ε_r := by
          dsimp [ε_r]; split_ifs with htop
          · exact zero_lt_one
          · exact lt_min (half_pos (ENNReal.toReal_pos hε.ne' htop)) zero_lt_one
        have hε_le : ENNReal.ofReal ε_r ≤ ε := by
          dsimp [ε_r]; split_ifs with htop
          · simp [htop]
          · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
              ((ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans_eq
                (ENNReal.ofReal_toReal htop))
        obtain ⟨r₁, hr₁, hr₁U⟩ := exists_radius_add_closedBall_subset' hK2 U.isOpen hK2_sub
        let K' : Set E := Kx + closedBall (0 : E) (r₁ / 2)
        have hK'_cpt : IsCompact K' := hK2.add (isCompact_closedBall 0 (r₁ / 2))
        have hr'U : ∀ x ∈ K', ∀ z ∈ closedBall (0 : E) (r₁ / 2), x + z ∈ (U : Set E) := by
          rintro _ ⟨x, hx, y, hy, rfl⟩ z hz
          rw [add_assoc]
          exact hr₁U x hx (y + z) (mem_closedBall_zero_iff.mpr ((norm_add_le y z).trans
            (by linarith [mem_closedBall_zero_iff.mp hy, mem_closedBall_zero_iff.mp hz])))
        obtain ⟨δ_sp', hδ_sp', -, h_sp_K'⟩ := spatial_trans_s_le htGrid hβ_cont hβ_mono hβ_bdd
          (fun m n ↦ EventuallyEq.rfl) hu_mem hCu h_equi hK'_cpt
          (fun x hx ↦ by simpa using hr'U x hx 0 (mem_closedBall_self (half_pos hr₁).le))
          (show 0 < ε_r / 18 by positivity)
        let r_moll : ℝ := min (r₁ / 2) δ_sp'
        have hr_moll : 0 < r_moll := lt_min (half_pos hr₁) hδ_sp'
        let φ_sp : ContDiffBump (0 : E) :=
          ⟨r_moll / 2, r_moll, half_pos hr_moll, half_lt_self hr_moll⟩
        let G_r : ℝ := ∫ z, ‖fderiv ℝ (φ_sp.normed volume) z‖
        have hG_r_nn : 0 ≤ G_r := integral_nonneg fun _ ↦ norm_nonneg _
        obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hmaxDt.eventually (ball_mem_nhds 0
          (div_pos (show 0 < ε_r / 9 by positivity)
            (by positivity : 0 < 2 * M₀ * volume.real K' + 1))))
        have h1B_mem : MemLp (B.indicator (1 : ℝ × E → ℝ)) 1 volume :=
          memLp_one_iff_integrable.mpr ((integrable_indicator_iff hB_meas).mpr
            (integrableOn_const hB_bdd.measure_lt_top.ne))
        obtain ⟨δ_ind, hδ_ind, h_ind_bd⟩ := Metric.tendsto_nhds_nhds.mp
          ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
            (h1B_mem.tendsto_eLpNorm_comp_add_sub le_rfl ENNReal.one_ne_top))
          (ε_r / (3 * (M₀ + 1))) (by positivity)
        have hfin_cont : ∀ m : ℕ, ∃ δ > 0, ∀ h : ℝ × E, ‖h‖ < δ →
            eLpNorm (fun p ↦ B.indicator (s' m) (p + h) - B.indicator (s' m) p) 1 volume ≤
              ENNReal.ofReal ε_r := fun m ↦ by
          obtain ⟨δ, hδ, hbd⟩ := Metric.tendsto_nhds_nhds.mp
            ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
              ((hg_mem _ ⟨m, rfl⟩).tendsto_eLpNorm_comp_add_sub le_rfl ENNReal.one_ne_top))
            (ε_r / 2) (half_pos hε_r)
          refine ⟨δ, hδ, fun h hh ↦ ?_⟩
          have h1 : MemLp (fun p ↦ B.indicator (s' m) (p + h) - B.indicator (s' m) p) 1 volume :=
            ((hg_mem _ ⟨m, rfl⟩).comp_measurePreserving
              (measurePreserving_add_right volume h)).sub (hg_mem _ ⟨m, rfl⟩)
          have hlt := hbd (by simpa [dist_zero_right] using hh)
          rw [Real.dist_eq, Function.comp_apply, ENNReal.toReal_zero, sub_zero,
            abs_of_nonneg ENNReal.toReal_nonneg] at hlt
          rw [← ENNReal.ofReal_toReal h1.eLpNorm_ne_top]
          exact ENNReal.ofReal_le_ofReal (hlt.le.trans (half_le_self hε_r.le))
        choose δ_f hδ_f_pos hδ_f_bd using hfin_cont
        obtain ⟨δ_fin, hδ_fin, hfin_all⟩ : ∃ δ_fin > 0, ∀ m < m₀, ∀ h : ℝ × E, ‖h‖ < δ_fin →
            eLpNorm (fun p ↦ B.indicator (s' m) (p + h) - B.indicator (s' m) p) 1 volume ≤
              ENNReal.ofReal ε_r := by
          by_cases hm0 : m₀ = 0
          · exact ⟨1, zero_lt_one, fun m hm ↦ by omega⟩
          · have hne : (Finset.range m₀).Nonempty :=
              ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hm0)⟩
            exact ⟨(Finset.range m₀).inf' hne δ_f, (Finset.lt_inf'_iff hne).2 fun m _ ↦ hδ_f_pos m,
              fun m hm h hh ↦ hδ_f_bd m h
                (hh.trans_le (Finset.inf'_le δ_f (Finset.mem_range.mpr hm)))⟩
        obtain ⟨δ_sp0, hδ_sp0, hδ_sp0_U, h_sp_Kx⟩ := spatial_trans_s_le htGrid hβ_cont hβ_mono
          hβ_bdd (fun m n ↦ EventuallyEq.rfl) hu_mem hCu h_equi hK2 hK2_sub
          (show 0 < ε_r / 3 by positivity)
        let δ_tm : ℝ := min (min a' (T - b')) (ε_r / (9 * (max C_t 0 * G_r + 1)))
        have hδ_tm : 0 < δ_tm :=
          lt_min (lt_min ha'0 (sub_pos.mpr hb'T)) (div_pos hε_r (by positivity))
        let δ_all : ℝ := min (min δ_fin δ_ind) (min (min δ_sp0 (r₁ / 2)) δ_tm)
        refine ⟨δ_all, lt_min (lt_min hδ_fin hδ_ind)
          (lt_min (lt_min hδ_sp0 (half_pos hr₁)) hδ_tm), fun f hf h hh ↦ ?_⟩
        rcases hf with ⟨_, ⟨m, rfl⟩, hf_ae⟩
        have hae_diff : (fun p ↦ f (p + h) - f p) =ᵐ[volume]
            fun p ↦ B.indicator (s' m) (p + h) - B.indicator (s' m) p := by
          filter_upwards [(measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
            hf_ae, hf_ae] with p hp1 hp2
          simp only [Function.comp_apply] at hp1
          rw [hp1, hp2]
        rw [eLpNorm_congr_ae hae_diff]
        refine le_trans ?_ hε_le
        by_cases hm : m < m₀
        · exact hfin_all m hm h (hh.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        have hm_ge : m₀ ≤ m := not_lt.mp hm
        have h_norm_1 : |h.1| < δ_tm := (Real.norm_eq_abs h.1 ▸ norm_fst_le h).trans_lt
          (hh.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        have h_norm_2 : ‖h.2‖ < min δ_sp0 (r₁ / 2) := (norm_snd_le h).trans_lt
          (hh.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        have h_ind_h : ∫ p, |B.indicator (1 : ℝ × E → ℝ) (p + h) - B.indicator 1 p| ≤
            ε_r / (3 * (M₀ + 1)) := by
          have hint1 : Integrable (fun p ↦ B.indicator (1 : ℝ × E → ℝ) (p + h) - B.indicator 1 p)
              volume := memLp_one_iff_integrable.mp
                ((h1B_mem.comp_measurePreserving (measurePreserving_add_right volume h)).sub
                  h1B_mem)
          have hlt := h_ind_bd (by
            simpa [dist_zero_right] using hh.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
          rw [Real.dist_eq, Function.comp_apply, ENNReal.toReal_zero, sub_zero,
            abs_of_nonneg ENNReal.toReal_nonneg,
            eLpNorm_one_eq_lintegral_eNorm hint1.aestronglyMeasurable,
            ← integral_norm_eq_lintegral_eNorm hint1.aestronglyMeasurable] at hlt
          simpa only [Real.norm_eq_abs] using hlt.le
        have h_tm_term : ∀ τ : ℝ, 0 < τ → τ < δ_tm →
            ∫ p in Ioc τ T ×ˢ K', |s' m p - s' m (p.1 - τ, p.2)| ≤ ε_r / 3 := fun τ hτ0 hτ_lt ↦ by
          have hτT : τ < T := hτ_lt.trans_le
            (((min_le_left _ _).trans (min_le_left _ _)).trans (by dsimp [a']; linarith [ha_mem.2]))
          have hbd := temporal_trans_s_le hbddU (htGrid m) (hs'_meas_step m) (hs'_bdd_step m)
            (le_max_right C_t 0) (h_dual' m) hK'_cpt hr_moll
            (fun x hx z hz ↦ hr'U x hx z (mem_closedBall_zero_iff.mpr
              ((mem_closedBall_zero_iff.mp hz).trans (min_le_left _ _))))
            (fun z hz ↦ h_sp_K' m z (mem_ball_zero_iff.mpr
              ((mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)))) hτ0 hτT
          have hm_dt := hm₀ m hm_ge
          rw [Real.dist_eq, sub_zero, abs_of_pos (maxDt_pos (htGrid m))] at hm_dt
          have hdt_part : 2 * M₀ * volume.real K' * maxDt (tGrid m) ≤ ε_r / 9 := by
            refine (mul_le_mul_of_nonneg_left hm_dt.le (by positivity)).trans ?_
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
          have hτ_part : max C_t 0 * (τ * G_r) ≤ ε_r / 9 := by
            refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (hτ_lt.le.trans (min_le_right _ _)) hG_r_nn) (le_max_right C_t 0)).trans ?_
            rw [show max C_t 0 * (ε_r / (9 * (max C_t 0 * G_r + 1)) * G_r) =
                (max C_t 0 * G_r * ε_r) / (9 * (max C_t 0 * G_r + 1)) by ring,
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_nonneg (le_max_right C_t 0) hG_r_nn]
          linarith
        let B_both : Set (ℝ × E) := B ∩ ((· + h) ⁻¹' B)
        have hB_both_meas : MeasurableSet B_both :=
          hB_meas.inter (hB_meas.preimage (measurable_add_const h))
        have hB_both_fin : volume B_both < ∞ :=
          lt_of_le_of_lt (measure_mono inter_subset_left) hB_bdd.measure_lt_top
        have hint_ind_s : Integrable (fun p ↦ B.indicator (s' m) (p + h) - B.indicator (s' m) p)
            volume := memLp_one_iff_integrable.mp
              (((hg_mem _ ⟨m, rfl⟩).comp_measurePreserving
                (measurePreserving_add_right volume h)).sub (hg_mem _ ⟨m, rfl⟩))
        have hint_1_diff : Integrable
            (fun p ↦ M₀ * |B.indicator (1 : ℝ × E → ℝ) (p + h) - B.indicator 1 p|) volume :=
          (memLp_one_iff_integrable.mp
            ((h1B_mem.comp_measurePreserving (measurePreserving_add_right volume h)).sub
              h1B_mem)).norm.const_mul M₀
        have h2_U : ∀ x ∈ Kx, x + h.2 ∈ (U : Set E) := fun x hx ↦
          hδ_sp0_U x hx h.2 (mem_closedBall_zero_iff.mpr (h_norm_2.le.trans (min_le_left _ _)))
        have h2_K' : ∀ x ∈ Kx, x + h.2 ∈ K' := fun x hx ↦
          ⟨x, hx, h.2, mem_closedBall_zero_iff.mpr (h_norm_2.le.trans (min_le_right _ _)), rfl⟩
        have hmeas_sm_B : AEStronglyMeasurable (s' m) (volume.restrict B_both) :=
          (hs'_meas_Q m).mono_measure (Measure.restrict_mono (inter_subset_left.trans hBQ) le_rfl)
        have hmeas_sh_B : AEStronglyMeasurable (fun p : ℝ × E ↦ s' m (p + h))
            (volume.restrict B_both) :=
          aestronglyMeasurable_comp_add_right_restrict' (A := B_both) (B := Q)
            (fun _ hp ↦ hBQ hp.2) (hs'_meas_Q m)
        have hmeas_mid_B : AEStronglyMeasurable (fun p : ℝ × E ↦ s' m (p.1, p.2 + h.2))
            (volume.restrict B_both) :=
          (aestronglyMeasurable_comp_add_right_restrict' (A := B_both) (B := Q) (h := (0, h.2))
            (fun ⟨t, x⟩ ⟨⟨ht, hx⟩, _⟩ ↦ ⟨by simpa using Ioo_subset_Ioo ha'0.le hb'T.le ht,
              h2_U x hx⟩) (hs'_meas_Q m)).congr
            (Eventually.of_forall fun ⟨t, x⟩ ↦ congrArg (s' m) (Prod.ext (add_zero t) rfl))
        have hint_both : Integrable (B_both.indicator fun p ↦ |s' m (p + h) - s' m p|) volume :=
          IntegrableOn.integrable_indicator
            (integrableOn_of_bdd' hB_both_fin (hmeas_sh_B.sub hmeas_sm_B).norm (C := 2 * M₀) fun p ↦
              (abs_abs _).trans_le ((abs_sub _ _).trans
                (by linarith [hs'_abs m (p + h), hs'_abs m p])))
            hB_both_meas
        have hpt_split : ∀ p : ℝ × E, |B.indicator (s' m) (p + h) - B.indicator (s' m) p| ≤
            B_both.indicator (fun q ↦ |s' m (q + h) - s' m q|) p +
              M₀ * |B.indicator (1 : ℝ × E → ℝ) (p + h) - B.indicator 1 p| := fun p ↦ by
          by_cases hp1 : p ∈ B <;> by_cases hp2 : p + h ∈ B
          · simp [B_both, hp1, hp2]
          · have hpb : p ∉ B_both := fun hc ↦ hp2 hc.2
            simp only [indicator_of_mem hp1, indicator_of_notMem hp2, indicator_of_notMem hpb,
              zero_sub, abs_neg, zero_add, Pi.one_apply, abs_one, mul_one]
            exact hs'_abs m p
          · have hpb : p ∉ B_both := fun hc ↦ hp1 hc.1
            simp only [indicator_of_notMem hp1, indicator_of_mem hp2, indicator_of_notMem hpb,
              sub_zero, zero_add, Pi.one_apply, abs_one, mul_one]
            exact hs'_abs m (p + h)
          · have hpb : p ∉ B_both := fun hc ↦ hp1 hc.1
            simp [hp1, hp2, indicator_of_notMem hpb]
        have h_sp_sub : ∫ p in B_both, |s' m (p.1, p.2 + h.2) - s' m p| ≤ ε_r / 3 := by
          have hint_sp_Kx : IntegrableOn (fun p : ℝ × E ↦ |s' m (p.1, p.2 + h.2) - s' m p|)
              (Ioo 0 T ×ˢ Kx) volume := by
            have hm1 : AEStronglyMeasurable (fun p : ℝ × E ↦ s' m (p.1, p.2 + h.2))
                (volume.restrict (Ioo 0 T ×ˢ Kx)) :=
              (aestronglyMeasurable_comp_add_right_restrict' (A := Ioo 0 T ×ˢ Kx)
                (B := Q) (h := (0, h.2))
                (fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ⟨by simpa using ht, h2_U x hx⟩) (hs'_meas_Q m)).congr
                (Eventually.of_forall fun ⟨t, x⟩ ↦ congrArg (s' m) (Prod.ext (add_zero t) rfl))
            have hm2 := (hs'_meas_Q m).mono_measure
              (Measure.restrict_mono (prod_mono_right hK2_sub) le_rfl)
            exact integrableOn_of_bdd' ((isBounded_Ioo 0 T).prod hK2.isBounded).measure_lt_top
              (hm1.sub hm2).norm (C := 2 * M₀) fun p ↦ (abs_abs _).trans_le
                ((abs_sub _ _).trans (by linarith [hs'_abs m (p.1, p.2 + h.2), hs'_abs m p]))
          exact (setIntegral_mono_set hint_sp_Kx (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun _ hp ↦ inter_subset_left.trans
              (prod_mono_left (Ioo_subset_Ioo ha'0.le hb'T.le)) hp)).trans
            (h_sp_Kx m h.2 (mem_ball_zero_iff.mpr (h_norm_2.trans_le (min_le_left _ _))))
        have h_tm_sub : ∫ p in B_both, |s' m (p + h) - s' m (p.1, p.2 + h.2)| ≤ ε_r / 3 := by
          have hint_tm_K' : ∀ τ : ℝ, 0 < τ → τ < δ_tm → IntegrableOn
              (fun p : ℝ × E ↦ |s' m p - s' m (p.1 - τ, p.2)|) (Ioc τ T ×ˢ K') volume :=
            fun τ hτ0 _ ↦ by
              have hmapK' : MapsTo (· + (0 : E)) K' (U : Set E) := fun x hx ↦
                hr'U x hx 0 (mem_closedBall_self (half_pos hr₁).le)
              have hm1 : AEStronglyMeasurable (s' m) (volume.restrict (Ioc τ T ×ˢ K')) := by
                simpa only [sub_zero, add_zero] using
                  aestronglyMeasurable_timeStepInterp_shifted (hs'_meas_step m) hmapK'
                    hτ0.le le_rfl le_rfl
              have hm2 : AEStronglyMeasurable (fun p : ℝ × E ↦ s' m (p.1 - τ, p.2))
                  (volume.restrict (Ioc τ T ×ˢ K')) := by
                simpa only [add_zero] using
                  aestronglyMeasurable_timeStepInterp_shifted (hs'_meas_step m) hmapK'
                    le_rfl le_rfl hτ0.le
              exact integrableOn_of_bdd' ((isBounded_Ioc τ T).prod hK'_cpt.isBounded).measure_lt_top
                (hm1.sub hm2).norm (C := 2 * M₀) fun p ↦ (abs_abs _).trans_le
                  ((abs_sub _ _).trans (by linarith [hs'_abs m p, hs'_abs m (p.1 - τ, p.2)]))
          rcases lt_trichotomy h.1 0 with hh_neg | hh_zero | hh_pos
          · set τ := -h.1
            have hτ0 : 0 < τ := neg_pos.mpr hh_neg
            have hτ_lt : τ < δ_tm := by simpa [τ, abs_of_neg hh_neg] using h_norm_1
            have hτ_a' : τ < a' :=
              hτ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
            rw [setIntegral_congr_fun hB_both_meas
              (g := fun p : ℝ × E ↦ (fun q : ℝ × E ↦ |s' m q - s' m (q.1 - τ, q.2)|) (p + (0, h.2)))
              fun ⟨t, x⟩ _ ↦ by
                dsimp only [τ]; rw [abs_sub_comm]; congr 2
                · exact congrArg (s' m) (Prod.ext (by simp) rfl)
                · exact congrArg (s' m) (Prod.ext (by simp [sub_eq_add_neg]) rfl)]
            exact (setIntegral_comp_add_right_le' (A := B_both) (B := Ioc τ T ×ˢ K') (h := (0, h.2))
              (fun ⟨t, x⟩ ⟨⟨ht, hx⟩, _⟩ ↦ ⟨⟨by simpa using hτ_a'.trans ht.1,
                by simpa using ht.2.le.trans hb'T.le⟩, h2_K' x hx⟩)
              (hint_tm_K' τ hτ0 hτ_lt) fun _ ↦ abs_nonneg _).trans (h_tm_term τ hτ0 hτ_lt)
          · rw [setIntegral_congr_fun hB_both_meas (g := fun _ ↦ (0 : ℝ)) fun ⟨t, x⟩ _ ↦ by
                rw [show (t, x) + h = (t, x + h.2) from Prod.ext (by simp [hh_zero]) rfl,
                  sub_self, abs_zero],
              integral_zero]
            positivity
          · set τ := h.1
            have hτ_lt : τ < δ_tm := by simpa [τ, abs_of_pos hh_pos] using h_norm_1
            have hτ_Tb' : b' + τ < T := by
              have := hτ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)); linarith
            rw [setIntegral_congr_fun hB_both_meas (g := fun p : ℝ × E ↦
              (fun q : ℝ × E ↦ |s' m q - s' m (q.1 - τ, q.2)|) (p + h)) fun ⟨t, x⟩ _ ↦ by
                dsimp only [τ]; simp [add_sub_cancel_right]]
            exact (setIntegral_comp_add_right_le' (A := B_both) (B := Ioc τ T ×ˢ K') (h := h)
              (fun ⟨t, x⟩ ⟨⟨ht, hx⟩, _⟩ ↦ ⟨⟨by dsimp [τ]; linarith [ht.1, ha'0],
                by dsimp [τ]; linarith [ht.2, hτ_Tb']⟩, h2_K' x hx⟩)
              (hint_tm_K' τ hh_pos hτ_lt) fun _ ↦ abs_nonneg _).trans (h_tm_term τ hh_pos hτ_lt)
        have h_both_le : ∫ p, B_both.indicator (fun q ↦ |s' m (q + h) - s' m q|) p ≤
            2 * ε_r / 3 := by
          rw [integral_indicator hB_both_meas]
          have he1 : IntegrableOn (fun p : ℝ × E ↦ |s' m (p + h) - s' m (p.1, p.2 + h.2)|)
              B_both volume := integrableOn_of_bdd' hB_both_fin (hmeas_sh_B.sub hmeas_mid_B).norm
            (C := 2 * M₀) fun p ↦ (abs_abs _).trans_le
              ((abs_sub _ _).trans (by linarith [hs'_abs m (p + h), hs'_abs m (p.1, p.2 + h.2)]))
          have he2 : IntegrableOn (fun p : ℝ × E ↦ |s' m (p.1, p.2 + h.2) - s' m p|)
              B_both volume := integrableOn_of_bdd' hB_both_fin (hmeas_mid_B.sub hmeas_sm_B).norm
            (C := 2 * M₀) fun p ↦ (abs_abs _).trans_le
              ((abs_sub _ _).trans (by linarith [hs'_abs m (p.1, p.2 + h.2), hs'_abs m p]))
          have htri : ∫ p in B_both, |s' m (p + h) - s' m p| ≤
              (∫ p in B_both, |s' m (p + h) - s' m (p.1, p.2 + h.2)|) +
                ∫ p in B_both, |s' m (p.1, p.2 + h.2) - s' m p| := by
            rw [← integral_add he1 he2]
            exact integral_mono (integrableOn_of_bdd' hB_both_fin (hmeas_sh_B.sub hmeas_sm_B).norm
              (C := 2 * M₀) fun p ↦ (abs_abs _).trans_le ((abs_sub _ _).trans
                (by linarith [hs'_abs m (p + h), hs'_abs m p])))
              (he1.add he2) fun p ↦ abs_sub_le (s' m (p + h)) (s' m (p.1, p.2 + h.2)) (s' m p)
          linarith
        have h_tot_int : ∫ p, |B.indicator (s' m) (p + h) - B.indicator (s' m) p| ≤ ε_r := by
          have h1 : ∫ p, |B.indicator (s' m) (p + h) - B.indicator (s' m) p| ≤
              (∫ p, B_both.indicator (fun q ↦ |s' m (q + h) - s' m q|) p) +
                M₀ * ∫ p, |B.indicator (1 : ℝ × E → ℝ) (p + h) - B.indicator 1 p| := by
            refine (integral_mono hint_ind_s.norm (hint_both.add hint_1_diff) hpt_split).trans_eq ?_
            simp only [Pi.add_apply]
            rw [integral_add hint_both hint_1_diff, integral_const_mul]
          have h2 : M₀ * ∫ p, |B.indicator (1 : ℝ × E → ℝ) (p + h) - B.indicator 1 p| ≤
              ε_r / 3 := by
            refine (mul_le_mul_of_nonneg_left h_ind_h hM₀).trans ?_
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) three_pos]; nlinarith
          linarith
        rw [eLpNorm_one_eq_lintegral_eNorm hint_ind_s.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hint_ind_s]
        simpa only [Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal h_tot_int
    have hK_tb := TauCeti.totallyBounded_restrict_of_forall_eqOn (p := 1) hK.measurableSet hg_mem
      (by rintro _ ⟨m, rfl⟩ p hp; exact indicator_of_mem (hKB hp) _) hSB_tb
    refine ((hK_tb.subset ?_).closure).isCompact_of_isClosed isClosed_closure
    rintro f ⟨m, hf⟩
    exact ⟨s' m, ⟨m, rfl⟩, hf⟩
  obtain ⟨s₁, hs₁_loc, φ₁, hφ₁_mono, hs₁_loc_conv⟩ :=
    TauCeti.exists_subseq_tendsto_eLpNorm_sub_of_isCompact_closure (p := 1) hQ_open
      (fun m K hK hKQ ↦
        let _ : IsFiniteMeasure (volume.restrict K) :=
          ⟨by simpa [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
        MemLp.of_bound ((hs'_meas_Q m).mono_measure (Measure.restrict_mono hKQ le_rfl)) M₀
          (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hs'_abs m p))
      hcpt_loc
  let s₀ : ℝ × E → ℝ := Q.indicator (fun p ↦ max (-M₀) (min M₀ (s₁ p)))
  have hs₀_abs : ∀ p, |s₀ p| ≤ M₀ := fun p ↦ by
    by_cases hp : p ∈ Q
    · simp only [s₀, indicator_of_mem hp, abs_le]
      exact ⟨le_max_left _ _, max_le (neg_le_self hM₀) (min_le_left _ _)⟩
    · simp [s₀, hp, hM₀]
  have hs₁_meas_Q : AEStronglyMeasurable s₁ (volume.restrict Q) :=
    ((locallyIntegrableOn_iff hQ_open.isLocallyClosed).mpr
      fun K hKQ hK ↦ memLp_one_iff_integrable.mp (hs₁_loc K hK hKQ)).aestronglyMeasurable
  have hs₀_meas_Q : AEStronglyMeasurable s₀ (volume.restrict Q) :=
    ((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      hs₁_meas_Q).indicator hQ_open.measurableSet
  have hs₁_ae_s₀_K : ∀ K : Set (ℝ × E), IsCompact K → K ⊆ Q →
      s₁ =ᵐ[volume.restrict K] s₀ := fun K hK hKQ ↦ by
    obtain ⟨ψ_loc, _, hψ_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
        (hs₁_loc_conv K hK hKQ)).exists_seq_tendsto_ae
    filter_upwards [hψ_ae, ae_restrict_mem hK.measurableSet] with p hp hpK
    have hb1 : -M₀ ≤ s₁ p := ge_of_tendsto hp
      (Eventually.of_forall fun j ↦ (abs_le.mp (hs'_abs _ p)).1)
    have hb2 : s₁ p ≤ M₀ := le_of_tendsto hp
      (Eventually.of_forall fun j ↦ (abs_le.mp (hs'_abs _ p)).2)
    simp [s₀, indicator_of_mem (hKQ hpK), min_eq_right hb2, max_eq_right hb1]
  have hs'_L1_Q : Tendsto (fun j ↦ eLpNorm (s' (φ₁ j) - s₀) 1 (volume.restrict Q))
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨K, hKQ, hKc, hdiff⟩ := hQ_open.measurableSet.exists_isCompact_sdiff_lt hQ_fin.ne
      (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) ENNReal.ofReal_ne_top,
          ENNReal.one_ne_top⟩)).ne'
    have hconv_K : Tendsto (fun j ↦ eLpNorm (s' (φ₁ j) - s₀) 1 (volume.restrict K))
        atTop (𝓝 0) := (hs₁_loc_conv K hKc hKQ).congr fun j ↦
      eLpNorm_congr_ae (EventuallyEq.rfl.sub (hs₁_ae_s₀_K K hKc hKQ))
    obtain ⟨j₀, hj₀⟩ := (ENNReal.tendsto_atTop_zero.mp hconv_K) (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨j₀, fun j hj ↦ ?_⟩
    have htail : eLpNorm (s' (φ₁ j) - s₀) 1 (volume.restrict (Q \ K)) ≤ ε / 2 := by
      have h1 : eLpNorm (s' (φ₁ j) - s₀) 1 (volume.restrict (Q \ K)) ≤
          (2 * ENNReal.ofReal M₀) * volume (Q \ K) := by
        refine (eLpNorm_mono (g := fun _ ↦ 2 * M₀)
          (((hs'_meas_Q (φ₁ j)).sub hs₀_meas_Q).mono_measure
            (Measure.restrict_mono sdiff_subset le_rfl)) fun p ↦ by
            rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
            exact (abs_sub _ _).trans (by linarith [hs'_abs (φ₁ j) p, hs₀_abs p])).trans ?_
        rw [eLpNorm_const' (2 * M₀) one_ne_zero ENNReal.one_ne_top]
        simp [Real.eNorm_eq_ofReal (by positivity : 0 ≤ 2 * M₀), ENNReal.ofReal_mul zero_le_two]
      exact h1.trans ((mul_le_mul_of_nonneg_right (le_self_add :
        2 * ENNReal.ofReal M₀ ≤ 2 * ENNReal.ofReal M₀ + 1) bot_le).trans
        (ENNReal.mul_le_of_le_div' hdiff.le))
    have hsplit_Q : Q = K ∪ (Q \ K) := (union_sdiff_cancel hKQ).symm
    have hle_sum : eLpNorm (s' (φ₁ j) - s₀) 1 (volume.restrict Q) ≤
        eLpNorm (s' (φ₁ j) - s₀) 1 (volume.restrict K) +
          eLpNorm (s' (φ₁ j) - s₀) 1 (volume.restrict (Q \ K)) := by
      rw [← eLpNorm_one_add_measure]
      exact eLpNorm_mono_measure _ (by
        conv_lhs => rw [hsplit_Q]
        exact Measure.restrict_union_le K (Q \ K))
    exact hle_sum.trans ((add_le_add (hj₀ j hj) htail).trans_eq (ENNReal.add_halves ε))
  have hs_L1_Q : Tendsto (fun j ↦ eLpNorm (s (φ₁ j) - s₀) 1 (volume.restrict Q))
      atTop (𝓝 0) := hs'_L1_Q.congr fun j ↦
    eLpNorm_congr_ae ((hs_ae_s' (φ₁ j)).symm.sub EventuallyEq.rfl)
  obtain ⟨ψ₂, hψ₂_mono, hs_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hs_L1_Q).exists_seq_tendsto_ae
  let R_u : ℝ := Real.sqrt (max C_u 0)
  have hu_ball : ∀ m, (hu_mem m).toLp _ ∈ closedBall (0 : Lp ℝ 2 (volume.restrict Q)) R_u :=
    fun m ↦ by
      rw [mem_closedBall_zero_iff]
      refine Real.le_sqrt_of_sq_le ?_
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine (integral_congr_ae ((hu_mem m).coeFn_toLp.mono fun p hp ↦ ?_)).trans_le
        ((hCu m).trans (le_max_left _ _))
      rw [RCLike.inner_apply, conj_trivial, hp, sq]
  have hball_wk : IsCompact (toWeakSpace ℝ (Lp ℝ 2 (volume.restrict Q)) ''
      closedBall (0 : Lp ℝ 2 (volume.restrict Q)) R_u) :=
    TauCeti.isCompact_toWeakSpace_closedBall
      (MeasureTheory.Lp.surjective_inclusionInDoubleDual (p := 2) (by norm_num)
        ENNReal.ofNat_ne_top)
      0 R_u
  obtain ⟨_, ⟨u₀, -, rfl⟩, ψ₃, hψ₃_mono, hu_wk⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hball_wk
      (x := fun k ↦ toWeakSpace ℝ (Lp ℝ 2 (volume.restrict Q)) ((hu_mem (φ₁ (ψ₂ k))).toLp _))
      (fun k ↦ mem_image_of_mem _ (hu_ball _))
  let ψ : ℕ → ℕ := fun k ↦ φ₁ (ψ₂ (ψ₃ k))
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp (hψ₂_mono.comp hψ₃_mono)
  have hs_ae_ψ : ∀ᵐ p ∂(volume.restrict Q), Tendsto (fun k ↦ s (ψ k) p) atTop (𝓝 (s₀ p)) :=
    hs_ae.mono fun p hp ↦ hp.comp hψ₃_mono.tendsto_atTop
  refine ⟨u₀, s₀, ψ, hψ_mono, hu_wk,
    hs_L1_Q.comp (hψ₂_mono.comp hψ₃_mono).tendsto_atTop, hs_ae_ψ, ?_⟩
  exact ae_eq_comp_of_tendsto_toWeakSpace_of_ae_tendsto hu_wk hβ_cont hβ_mono hβ_bdd
    (fun k ↦ hs_meas_Q (ψ k))
    (fun k ↦ (timeStepInterp_ae_eq_comp U.isOpen.measurableSet (htGrid (ψ k)) (hsStep (ψ k))).trans
      ((hu_mem (ψ k)).coeFn_toLp.symm.mono fun p hp ↦ congrArg β hp))
    hs_ae_ψ

end NonlinearTimeCompactness

/-! ### Non-vacuity and sharp Rademacher counterexample witnesses on `(0, 1) × B(0, 1)` -/

section Witnesses

private lemma isTimeGrid_uniform {n : ℕ} (hn : 0 < n) :
    IsTimeGrid 1 n (fun j : Fin (n + 1) ↦ (j.1 : ℝ) / (n : ℝ)) where
  pos_N := hn
  zero_eq := by simp
  last_eq := by simp [div_self (Nat.cast_ne_zero (R := ℝ).mpr hn.ne')]
  strictMono := fun _ _ hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hn)

private lemma dt_uniform {n : ℕ} (k : Fin n) :
    dt (fun j : Fin (n + 1) ↦ (j.1 : ℝ) / (n : ℝ)) k = 1 / (n : ℝ) := by
  rw [dt_def]; simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring

private lemma timeStepInterp_spatial_const_eq {E : Type*} {T : ℝ} {N : ℕ}
    {tGrid : Fin (N + 1) → ℝ} (ht : IsTimeGrid T N tGrid) (c : Fin N → ℝ)
    (t : ℝ) (x y : E) :
    timeStepInterp N tGrid (fun n _ ↦ c n) (t, x) =
      timeStepInterp N tGrid (fun n _ ↦ c n) (t, y) := by
  by_cases h : t ∈ Ioc 0 T
  · obtain ⟨n, hn, _⟩ := exists_mem_Ioc_of_mem_Ioc ht h
    rw [timeStepInterp_apply_of_mem ht _ hn, timeStepInterp_apply_of_mem ht _ hn]
  · rw [timeStepInterp_apply_of_not_mem ht _ h, timeStepInterp_apply_of_not_mem ht _ h]

private lemma abs_le_two_mul_sSup_fderiv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e₀ : E} (he₀ : ‖e₀‖ = 1)
    {φ : ℝ × E → ℝ} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_supp : HasCompactSupport φ)
    (hφ_tsupp : tsupport φ ⊆ Ioo 0 1 ×ˢ ball (0 : E) 1)
    {t : ℝ} {x : E} (hx : x ∈ ball (0 : E) 1) :
    |φ (t, x)| ≤ 2 * sSup (range fun p : ℝ × E ↦ ‖fderiv ℝ (fun y ↦ φ (p.1, y)) p.2‖) := by
  let g : ℝ × E → ℝ := fun p ↦ ‖fderiv ℝ (fun y ↦ φ (p.1, y)) p.2‖
  have htop_ne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr WithTop.top_ne_zero
  have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable htop_ne
  have hfderiv_le : ∀ p : ℝ × E, g p ≤ ‖fderiv ℝ φ p‖ := fun p ↦ by
    have h1 : HasFDerivAt (fun y ↦ φ (p.1, y))
        ((fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 :=
      hφ_diff.differentiableAt.hasFDerivAt.comp p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
    rw [show g p = ‖(fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ E)‖ by
      dsimp only [g]; rw [h1.fderiv]]
    exact ((fderiv ℝ φ p).opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E))
  obtain ⟨B_g, hB_g⟩ :=
    (hφ_supp.fderiv ℝ).exists_bound_of_continuous (hφ_cd.continuous_fderiv htop_ne)
  have hbdd : BddAbove (range g) := ⟨B_g, by
    rintro _ ⟨p, rfl⟩
    exact (hfderiv_le p).trans (hB_g p)⟩
  have hout : (t, x + (2 : ℝ) • e₀) ∉ tsupport φ := fun hmem ↦ by
    have hlt : ‖x + (2 : ℝ) • e₀‖ < 1 := mem_ball_zero_iff.mp (hφ_tsupp hmem).2
    have hxlt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have htri : ‖(2 : ℝ) • e₀‖ ≤ ‖x + (2 : ℝ) • e₀‖ + ‖x‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (x + (2 : ℝ) • e₀) x
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, he₀, mul_one] at htri
    linarith
  have hφ_out : φ (t, x + (2 : ℝ) • e₀) = 0 := image_eq_zero_of_notMem_tsupport hout
  have hdiff : ∀ y ∈ (univ : Set E), DifferentiableAt ℝ (fun z ↦ φ (t, z)) y := fun y _ ↦
    hφ_diff.differentiableAt.comp y ((differentiableAt_const t).prodMk differentiableAt_id)
  have hbd_y : ∀ y ∈ (univ : Set E), ‖fderiv ℝ (fun z ↦ φ (t, z)) y‖ ≤ sSup (range g) :=
    fun y _ ↦ le_csSup hbdd ⟨(t, y), rfl⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd_y convex_univ
    (mem_univ (x + (2 : ℝ) • e₀)) (mem_univ x)
  rw [hφ_out, sub_zero, Real.norm_eq_abs, sub_add_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg zero_le_two, he₀, mul_one] at hmvt
  exact hmvt.trans_eq (mul_comm _ 2)

/-- Non-vacuity witness for `exists_subseq_ae_tendsto_nonlinear_time_compactness` on the nontrivial
cylinder `(0, 1) × B(0, 1)` in `ℝ × ℝ^d` (`d ≥ 1`), realized by the time-varying piecewise-constant
ramp `u_m^n(x) = (n + 1)/(m + 1)` and clamped identity `β(r) = max (-1) (min 1 r)`. -/
private theorem exists_nonlinear_time_compactness_witness (d : ℕ) [NeZero d] :
    let E := EuclideanSpace ℝ (Fin d)
    let U : Opens E := ⟨ball 0 1, isOpen_ball⟩
    let Q : Set (ℝ × E) := Ioo 0 1 ×ˢ (U : Set E)
    let β : ℝ → ℝ := fun r ↦ max (-1) (min 1 r)
    let N : ℕ → ℕ := fun m ↦ m + 1
    let tGrid : ∀ m, Fin (N m + 1) → ℝ := fun m j ↦ (j.1 : ℝ) / (N m : ℝ)
    let uStep : ∀ m, Fin (N m) → E → ℝ := fun m n _ ↦ ((n.1 : ℝ) + 1) / (N m : ℝ)
    let sStep : ∀ m, Fin (N m) → E → ℝ := fun m n x ↦ β (uStep m n x)
    ∃ (u₀ : Lp ℝ 2 (volume.restrict Q)) (s₀ : ℝ × E → ℝ) (ψ : ℕ → ℕ),
      StrictMono ψ ∧
      Tendsto (fun k ↦ eLpNorm (timeStepInterp (N (ψ k)) (tGrid (ψ k)) (sStep (ψ k)) - s₀)
        1 (volume.restrict Q)) atTop (𝓝 0) ∧
      (∀ᵐ p ∂(volume.restrict Q),
        Tendsto (fun k ↦ timeStepInterp (N (ψ k)) (tGrid (ψ k)) (sStep (ψ k)) p)
          atTop (𝓝 (s₀ p))) ∧
      (s₀ =ᵐ[volume.restrict Q] fun p ↦ β (u₀ p)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let U : Opens E := ⟨ball 0 1, isOpen_ball⟩
  let Q : Set (ℝ × E) := Ioo 0 1 ×ˢ (U : Set E)
  let β : ℝ → ℝ := fun r ↦ max (-1) (min 1 r)
  let N : ℕ → ℕ := fun m ↦ m + 1
  let tGrid : ∀ m, Fin (N m + 1) → ℝ := fun m j ↦ (j.1 : ℝ) / (N m : ℝ)
  let uStep : ∀ m, Fin (N m) → E → ℝ := fun m n _ ↦ ((n.1 : ℝ) + 1) / (N m : ℝ)
  let sStep : ∀ m, Fin (N m) → E → ℝ := fun m n x ↦ β (uStep m n x)
  have hQ_fin : volume Q < ∞ :=
    (Bornology.IsBounded.prod (isBounded_Ioo 0 1) isBounded_ball).measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa [Measure.restrict_apply_univ]⟩
  have htGrid : ∀ m, IsTimeGrid 1 (N m) (tGrid m) := fun m ↦ isTimeGrid_uniform (Nat.succ_pos m)
  have hmaxDt : Tendsto (fun m ↦ maxDt (tGrid m)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun m ↦ (maxDt_pos (htGrid m)).le)
      (fun m ↦ maxDt_le (htGrid m) fun n ↦ by
        rw [dt_uniform]; exact le_of_eq (by simp [N]))
  have hβ_cont : Continuous β := continuous_const.max (continuous_const.min continuous_id)
  have hβ_mono : Monotone β := fun _ _ hab ↦ max_le_max_left (-1) (min_le_min_left 1 hab)
  have hβ_bdd : ∀ r, |β r| ≤ 1 := fun r ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hu_bdd : ∀ m n x, |uStep m n x| ≤ 1 := fun m n _ ↦ by
    rw [abs_of_nonneg (by dsimp [uStep, N]; positivity)]
    exact (div_le_one (by exact_mod_cast Nat.succ_pos m)).mpr (by
      dsimp [N]; exact_mod_cast Nat.succ_le_of_lt n.2)
  have hs_eq_u : ∀ m n x, sStep m n x = uStep m n x := fun m n x ↦ by
    have h0 : 0 ≤ uStep m n x := by dsimp [uStep, N]; positivity
    have h1 : uStep m n x ≤ 1 := (abs_le.mp (hu_bdd m n x)).2
    simp [sStep, β, min_eq_right h1, max_eq_right (by linarith : -1 ≤ uStep m n x)]
  have hu_mem : ∀ m, MemLp (timeStepInterp (N m) (tGrid m) (uStep m)) 2 (volume.restrict Q) :=
    fun m ↦ MemLp.of_bound
      (aestronglyMeasurable_timeStepInterp (tGrid m) fun _ ↦ aestronglyMeasurable_const) 1
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]
        exact (timeStepInterp_abs_le (htGrid m) (uStep m) (hu_bdd m) p).trans_eq
          (max_eq_left zero_le_one))
  have hCu : ∀ m, ∫ p in Q, (timeStepInterp (N m) (tGrid m) (uStep m) p) ^ 2 ≤ volume.real Q :=
    fun m ↦ by
      calc ∫ p in Q, (timeStepInterp (N m) (tGrid m) (uStep m) p) ^ 2
          ≤ ∫ _ in Q, (1 : ℝ) := setIntegral_mono_on (hu_mem m).integrable_sq
            (integrableOn_const hQ_fin.ne) (measurableSet_Ioo.prod isOpen_ball.measurableSet)
            fun p _ ↦ by
              have h1 := (timeStepInterp_abs_le (htGrid m) (uStep m) (hu_bdd m) p).trans_eq
                (max_eq_left zero_le_one)
              nlinarith [sq_abs (timeStepInterp (N m) (tGrid m) (uStep m) p),
                abs_nonneg (timeStepInterp (N m) (tGrid m) (uStep m) p)]
        _ = volume.real Q := by simp
  have h_equi : ∀ K : Set E, IsCompact K → K ⊆ (U : Set E) →
      Tendsto (fun ξ ↦ ⨆ m : ℕ, ∫ p in Ioo 0 1 ×ˢ K,
        |timeStepInterp (N m) (tGrid m) (uStep m) (p.1, p.2 + ξ) -
          timeStepInterp (N m) (tGrid m) (uStep m) p|) (𝓝 0) (𝓝 0) := fun K _ _ ↦ by
    have hzero : ∀ ξ : E, (⨆ m : ℕ, ∫ p in Ioo 0 1 ×ˢ K,
        |timeStepInterp (N m) (tGrid m) (uStep m) (p.1, p.2 + ξ) -
          timeStepInterp (N m) (tGrid m) (uStep m) p|) = 0 := fun ξ ↦ by
      simp_rw [show ∀ m p, timeStepInterp (N m) (tGrid m) (uStep m) (p.1, p.2 + ξ) =
          timeStepInterp (N m) (tGrid m) (uStep m) p from
        fun m ⟨t, x⟩ ↦ timeStepInterp_spatial_const_eq (htGrid m) _ t (x + ξ) x,
        sub_self, abs_zero, integral_zero, ciSup_const]
    simp_rw [hzero]; exact tendsto_const_nhds
  have h_dual : ∀ m (φ : ℝ × E → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Q →
      (∑ n : Fin (N m), ∫ x in (U : Set E),
        (sStep m n x - (if _ : n.1 = 0 then (0 : ℝ) else sStep m ⟨n.1 - 1, by omega⟩ x)) *
          φ (tGrid m n.succ, x)) ≤
        (2 * volume.real (ball (0 : E) 1)) *
          sSup (range fun p : ℝ × E ↦ ‖fderiv ℝ (fun y ↦ φ (p.1, y)) p.2‖) := by
    intro m φ hφ_cd hφ_supp hφ_tsupp
    set G := sSup (range fun p : ℝ × E ↦ ‖fderiv ℝ (fun y ↦ φ (p.1, y)) p.2‖)
    have hstep_diff : ∀ (n : Fin (N m)) (x : E),
        sStep m n x - (if _ : n.1 = 0 then (0 : ℝ) else sStep m ⟨n.1 - 1, by omega⟩ x) =
          1 / (N m : ℝ) := fun n x ↦ by
      by_cases h0 : n.1 = 0
      · simp [h0, hs_eq_u, uStep]
      · simp only [h0, ↓reduceDIte, hs_eq_u, uStep]
        have : ((n.1 - 1 : ℕ) : ℝ) + 1 = (n.1 : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
        rw [this]; ring
    have hterm_le : ∀ n : Fin (N m),
        ∫ x in (U : Set E),
          (sStep m n x - (if _ : n.1 = 0 then (0 : ℝ) else sStep m ⟨n.1 - 1, by omega⟩ x)) *
            φ (tGrid m n.succ, x) ≤
          (1 / (N m : ℝ)) * (2 * G * volume.real (ball (0 : E) 1)) := fun n ↦ by
      simp_rw [hstep_diff n, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∫ x in (U : Set E), φ (tGrid m n.succ, x)
          ≤ ∫ _ in (U : Set E), (2 * G) := setIntegral_mono_on
            (((hφ_cd.continuous.comp
              (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
              (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)
            (integrableOn_const isBounded_ball.measure_lt_top.ne) isOpen_ball.measurableSet
            fun x hx ↦ (le_abs_self _).trans
              (abs_le_two_mul_sSup_fderiv_snd
                (EuclideanSpace.orthonormal_single.1 ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)
                hφ_cd hφ_supp hφ_tsupp hx)
        _ = 2 * G * volume.real (ball (0 : E) 1) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    calc ∑ n : Fin (N m), ∫ x in (U : Set E),
          (sStep m n x - (if _ : n.1 = 0 then (0 : ℝ) else sStep m ⟨n.1 - 1, by omega⟩ x)) *
            φ (tGrid m n.succ, x)
        ≤ ∑ _n : Fin (N m), (1 / (N m : ℝ)) * (2 * G * volume.real (ball (0 : E) 1)) :=
          Finset.sum_le_sum fun n _ ↦ hterm_le n
      _ = 2 * volume.real (ball (0 : E) 1) * G := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), one_mul]; ring
  obtain ⟨u₀, s₀, ψ, hψ_mono, _, hs_L1, hs_ae, hs_id⟩ :=
    exists_subseq_ae_tendsto_nonlinear_time_compactness (U := U) isBounded_ball htGrid hmaxDt
      hβ_cont hβ_mono hβ_bdd (fun _ _ ↦ aestronglyMeasurable_const)
      (fun _ _ ↦ hβ_cont.comp_aestronglyMeasurable aestronglyMeasurable_const)
      (fun _ _ ↦ EventuallyEq.rfl) hu_mem hCu h_equi (sInit := fun _ _ ↦ 0) h_dual
  exact ⟨u₀, s₀, ψ, hψ_mono, hs_L1, hs_ae, hs_id⟩

private lemma sum_range_two_mul_rademacher (c n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), (-1 : ℝ) ^ (j / (2 * c)) * (-1 : ℝ) ^ j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, zero_add]
    have hdiv : (2 * n + 1) / (2 * c) = (2 * n) / (2 * c) := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        show (2 * n + 1) / 2 = n by omega, show (2 * n) / 2 = n by omega]
    rw [hdiv, pow_succ]; ring

private lemma setIntegral_Ioc_dyadic_sum {N : ℕ} {tGrid : Fin (N + 1) → ℝ}
    (ht : IsTimeGrid 1 N tGrid) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 1) volume) :
    ∫ t in Ioc 0 1, f t =
      ∑ j : Fin N, ∫ t in Ioc (tGrid j.castSucc) (tGrid j.succ), f t := by
  have hcov : ∀ m : ℕ, (hm : m ≤ N) →
      ∫ t in Ioc 0 (tGrid ⟨m, Nat.lt_succ_of_le hm⟩), f t =
        ∑ j ∈ Finset.range m,
          if hj : j < N then ∫ t in Ioc (tGrid ⟨j, by omega⟩) (tGrid ⟨j + 1, by omega⟩), f t
          else 0 := fun m ↦ by
    induction m with
    | zero => intro _; simp [ht.zero_eq]
    | succ m ih =>
      intro hm
      have hm' : m ≤ N := Nat.le_of_succ_le hm
      have hsub1 : Ioc 0 (tGrid ⟨m, Nat.lt_succ_of_le hm'⟩) ⊆ Ioc 0 1 :=
        Ioc_subset_Ioc_right (ht.mem_Icc _).2
      have hsub2 : Ioc (tGrid ⟨m, Nat.lt_succ_of_le hm'⟩) (tGrid ⟨m + 1, Nat.lt_succ_of_le hm⟩) ⊆
          Ioc 0 1 := Ioc_subset_Ioc (ht.mem_Icc _).1 (ht.mem_Icc _).2
      rw [Finset.sum_range_succ, ← ih hm',
        dite_eq_left_of_eq_true (eq_true (Nat.lt_of_succ_le hm)),
        ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
          measurableSet_Ioc (hf.mono_set hsub1) (hf.mono_set hsub2),
        Ioc_union_Ioc_eq_Ioc (ht.mem_Icc _).1
          (ht.strictMono.monotone (show (⟨m, _⟩ : Fin (N + 1)) ≤ ⟨m + 1, _⟩ by simp [Fin.le_def]))]
  have hN := hcov N le_rfl
  rw [show (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N from rfl, ht.last_eq] at hN
  rw [hN, ← Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < N then
    ∫ t in Ioc (tGrid ⟨j, by omega⟩) (tGrid ⟨j + 1, by omega⟩), f t else 0)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]; rfl

/-- **Sharp negative witness via dyadic Rademacher temporal oscillations**: on the nontrivial
cylinder `Q = (0, 1) × B(0, 1)` (`d ≥ 1`), the piecewise-constant Rademacher sequence
`u_m^n(x) = s_m^n(x) = (-1)^n` on the uniform dyadic grid with `2^(m+1)` steps satisfies EVERY
hypothesis of `exists_subseq_ae_tendsto_nonlinear_time_compactness` except the dual time-variation
estimate (`maxDt → 0`, uniform `L²(Q)` bound, exact spatial translation invariance, continuous
bounded monotone `β`), yet NO subsequence converges in `L¹(Q)` or pointwise a.e. on `Q`. -/
theorem exists_rademacher_no_subseq_without_time_bound (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    let U : Opens E := ⟨ball 0 1, isOpen_ball⟩
    let Q : Set (ℝ × E) := Ioo 0 1 ×ˢ (U : Set E)
    let β : ℝ → ℝ := fun r ↦ max (-1) (min 1 r)
    let N : ℕ → ℕ := fun m ↦ 2 ^ (m + 1)
    let tGrid : ∀ m, Fin (N m + 1) → ℝ := fun m j ↦ (j.1 : ℝ) / (N m : ℝ)
    let uStep : ∀ m, Fin (N m) → E → ℝ := fun _ n _ ↦ (-1 : ℝ) ^ n.1
    let sStep : ∀ m, Fin (N m) → E → ℝ := fun m n x ↦ β (uStep m n x)
    Bornology.IsBounded (U : Set E) ∧
    (∀ m, IsTimeGrid 1 (N m) (tGrid m)) ∧
    Tendsto (fun m ↦ maxDt (tGrid m)) atTop (𝓝 0) ∧
    Continuous β ∧ Monotone β ∧ (∀ r, |β r| ≤ 1) ∧
    (∀ m, MemLp (timeStepInterp (N m) (tGrid m) (uStep m)) 2 (volume.restrict Q)) ∧
    (∀ m, ∫ p in Q, (timeStepInterp (N m) (tGrid m) (uStep m) p) ^ 2 ≤ volume.real Q) ∧
    (∀ K : Set E, IsCompact K → K ⊆ (U : Set E) →
      Tendsto (fun ξ ↦ ⨆ m : ℕ, ∫ p in Ioo 0 1 ×ˢ K,
        |timeStepInterp (N m) (tGrid m) (uStep m) (p.1, p.2 + ξ) -
          timeStepInterp (N m) (tGrid m) (uStep m) p|) (𝓝 0) (𝓝 0)) ∧
    (∀ (s₀ : ℝ × E → ℝ) (ψ : ℕ → ℕ), StrictMono ψ →
      ¬ Tendsto (fun k ↦ eLpNorm (timeStepInterp (N (ψ k)) (tGrid (ψ k)) (sStep (ψ k)) - s₀)
          1 (volume.restrict Q)) atTop (𝓝 0) ∧
      ¬ (∀ᵐ p ∂(volume.restrict Q),
          Tendsto (fun k ↦ timeStepInterp (N (ψ k)) (tGrid (ψ k)) (sStep (ψ k)) p)
            atTop (𝓝 (s₀ p)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let U : Opens E := ⟨ball 0 1, isOpen_ball⟩
  let Q : Set (ℝ × E) := Ioo 0 1 ×ˢ (U : Set E)
  let β : ℝ → ℝ := fun r ↦ max (-1) (min 1 r)
  let N : ℕ → ℕ := fun m ↦ 2 ^ (m + 1)
  let tGrid : ∀ m, Fin (N m + 1) → ℝ := fun m j ↦ (j.1 : ℝ) / (N m : ℝ)
  let uStep : ∀ m, Fin (N m) → E → ℝ := fun _ n _ ↦ (-1 : ℝ) ^ n.1
  let sStep : ∀ m, Fin (N m) → E → ℝ := fun m n x ↦ β (uStep m n x)
  let s : ℕ → ℝ × E → ℝ := fun m ↦ timeStepInterp (N m) (tGrid m) (sStep m)
  have hQ_fin : volume Q < ∞ :=
    (Bornology.IsBounded.prod (isBounded_Ioo 0 1) isBounded_ball).measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa [Measure.restrict_apply_univ]⟩
  have htGrid : ∀ m, IsTimeGrid 1 (N m) (tGrid m) := fun m ↦ isTimeGrid_uniform (by positivity)
  have hmaxDt : Tendsto (fun m ↦ maxDt (tGrid m)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun m ↦ (maxDt_pos (htGrid m)).le)
      (fun m ↦ maxDt_le (htGrid m) fun n ↦ by
        rw [dt_uniform]
        exact one_div_le_one_div_of_le (by positivity) (by
          dsimp [N]; exact_mod_cast (Nat.lt_two_pow_self (n := m + 1)).le))
  have hβ_cont : Continuous β := continuous_const.max (continuous_const.min continuous_id)
  have hβ_mono : Monotone β := fun _ _ hab ↦ max_le_max_left (-1) (min_le_min_left 1 hab)
  have hβ_bdd : ∀ r, |β r| ≤ 1 := fun r ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hu_bdd : ∀ m n x, |uStep m n x| ≤ 1 := fun _ n _ ↦ by simp [uStep]
  have hs_eq_u : ∀ m n x, sStep m n x = (-1 : ℝ) ^ n.1 := fun _ n _ ↦ by
    rcases Nat.even_or_odd n.1 with ⟨r, hr⟩ | ⟨r, hr⟩
    · simp [sStep, uStep, β, hr, ← two_mul]
    · simp [sStep, uStep, β, hr, pow_succ]
  have hs_meas_all : ∀ j, AEStronglyMeasurable (s j) (volume.restrict Q) := fun j ↦
    aestronglyMeasurable_timeStepInterp (tGrid j) fun _ ↦
      hβ_cont.comp_aestronglyMeasurable aestronglyMeasurable_const
  have hu_mem : ∀ m, MemLp (timeStepInterp (N m) (tGrid m) (uStep m)) 2 (volume.restrict Q) :=
    fun m ↦ MemLp.of_bound
      (aestronglyMeasurable_timeStepInterp (tGrid m) fun _ ↦ aestronglyMeasurable_const) 1
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]
        exact (timeStepInterp_abs_le (htGrid m) (uStep m) (hu_bdd m) p).trans_eq
          (max_eq_left zero_le_one))
  have hCu : ∀ m, ∫ p in Q, (timeStepInterp (N m) (tGrid m) (uStep m) p) ^ 2 ≤ volume.real Q :=
    fun m ↦ by
      calc ∫ p in Q, (timeStepInterp (N m) (tGrid m) (uStep m) p) ^ 2
          ≤ ∫ _ in Q, (1 : ℝ) := setIntegral_mono_on (hu_mem m).integrable_sq
            (integrableOn_const hQ_fin.ne) (measurableSet_Ioo.prod isOpen_ball.measurableSet)
            fun p _ ↦ by
              have h1 := (timeStepInterp_abs_le (htGrid m) (uStep m) (hu_bdd m) p).trans_eq
                (max_eq_left zero_le_one)
              nlinarith [sq_abs (timeStepInterp (N m) (tGrid m) (uStep m) p),
                abs_nonneg (timeStepInterp (N m) (tGrid m) (uStep m) p)]
        _ = volume.real Q := by simp
  have h_equi : ∀ K : Set E, IsCompact K → K ⊆ (U : Set E) →
      Tendsto (fun ξ ↦ ⨆ m : ℕ, ∫ p in Ioo 0 1 ×ˢ K,
        |timeStepInterp (N m) (tGrid m) (uStep m) (p.1, p.2 + ξ) -
          timeStepInterp (N m) (tGrid m) (uStep m) p|) (𝓝 0) (𝓝 0) := fun K _ _ ↦ by
    have hzero : ∀ ξ : E, (⨆ m : ℕ, ∫ p in Ioo 0 1 ×ˢ K,
        |timeStepInterp (N m) (tGrid m) (uStep m) (p.1, p.2 + ξ) -
          timeStepInterp (N m) (tGrid m) (uStep m) p|) = 0 := fun ξ ↦ by
      simp_rw [show ∀ m p, timeStepInterp (N m) (tGrid m) (uStep m) (p.1, p.2 + ξ) =
          timeStepInterp (N m) (tGrid m) (uStep m) p from
        fun m ⟨t, x⟩ ↦ timeStepInterp_spatial_const_eq (htGrid m) _ t (x + ξ) x,
        sub_self, abs_zero, integral_zero, ciSup_const]
    simp_rw [hzero]; exact tendsto_const_nhds
  have hrad_dist : ∀ {m k : ℕ}, m < k →
      eLpNorm (s m - s k) 1 (volume.restrict Q) =
        ENNReal.ofReal (volume.real (ball (0 : E) 1)) := by
    intro m k hmk
    have hdiff_int : Integrable (s m - s k) (volume.restrict Q) :=
      integrableOn_of_bdd' hQ_fin ((hs_meas_all m).sub (hs_meas_all k)) (C := 2) fun p ↦
        (abs_sub _ _).trans (by
          linarith [(timeStepInterp_abs_le (htGrid m) (sStep m) (fun _ _ ↦ hβ_bdd _) p).trans_eq
              (max_eq_left zero_le_one),
            (timeStepInterp_abs_le (htGrid k) (sStep k) (fun _ _ ↦ hβ_bdd _) p).trans_eq
              (max_eq_left zero_le_one)])
    have h1d : ∀ x : E, ∫ t in Ioo (0 : ℝ) 1, |s m (t, x) - s k (t, x)| = 1 := fun x ↦ by
      have hae_Ioc : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc 0 1 := Ioo_ae_eq_Ioc
      rw [Measure.restrict_congr_set hae_Ioc]
      have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, |s m (t, x) - s k (t, x)| = 1 - s m (t, x) * s k (t, x) := by
        intro t ht
        obtain ⟨im, him, _⟩ := exists_mem_Ioc_of_mem_Ioc (htGrid m) ht
        obtain ⟨ik, hik, _⟩ := exists_mem_Ioc_of_mem_Ioc (htGrid k) ht
        dsimp only [s]
        rw [timeStepInterp_apply_of_mem (htGrid m) _ him,
          timeStepInterp_apply_of_mem (htGrid k) _ hik, hs_eq_u m im x, hs_eq_u k ik x]
        rcases neg_one_pow_eq_or ℝ im.1 with h1 | h1 <;>
          rcases neg_one_pow_eq_or ℝ ik.1 with h2 | h2 <;> norm_num [h1, h2]
      have hmeas_t : ∀ j, AEStronglyMeasurable (fun t : ℝ ↦ s j (t, x))
          (volume.restrict (Ioc 0 1)) := fun j ↦ by
        refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun n _ ↦
          (aestronglyMeasurable_const (b := sStep j n x)).indicator
            (s := Ioc (tGrid j n.castSucc) (tGrid j n.succ)) measurableSet_Ioc).congr
            (Eventually.of_forall fun t ↦
              (timeStepInterp_def (N j) (tGrid j) (sStep j) (t, x)).symm)
      have hint_prod : IntegrableOn (fun t : ℝ ↦ s m (t, x) * s k (t, x)) (Ioc 0 1) volume :=
        integrableOn_of_bdd' (isBounded_Ioc 0 1).measure_lt_top ((hmeas_t m).mul (hmeas_t k))
          (C := 1) fun t ↦ by
            rw [abs_mul]
            exact (mul_le_mul
              ((timeStepInterp_abs_le (htGrid m) (sStep m) (fun _ _ ↦ hβ_bdd _) _).trans_eq
                (max_eq_left zero_le_one))
              ((timeStepInterp_abs_le (htGrid k) (sStep k) (fun _ _ ↦ hβ_bdd _) _).trans_eq
                (max_eq_left zero_le_one))
              (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      rw [setIntegral_congr_fun measurableSet_Ioc hpt,
        integral_sub (integrableOn_const (isBounded_Ioc 0 1).measure_lt_top.ne) hint_prod,
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le zero_le_one, sub_zero,
        setIntegral_Ioc_dyadic_sum (htGrid k) hint_prod]
      have horth : ∑ j : Fin (N k),
          ∫ t in Ioc (tGrid k j.castSucc) (tGrid k j.succ), s m (t, x) * s k (t, x) = 0 := by
        have hstep_int : ∀ j : Fin (N k),
            ∫ t in Ioc (tGrid k j.castSucc) (tGrid k j.succ), s m (t, x) * s k (t, x) =
              (1 / (N k : ℝ)) * ((-1 : ℝ) ^ (j.1 / 2 ^ (k - m)) * (-1 : ℝ) ^ j.1) := fun j ↦ by
          have hpow : N k = N m * 2 ^ (k - m) := by
            dsimp [N]; rw [← pow_add]; congr 1; omega
          have hq_lt : j.1 / 2 ^ (k - m) < N m :=
            (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (k - m))).mpr (hpow ▸ j.2)
          let q : Fin (N m) := ⟨j.1 / 2 ^ (k - m), hq_lt⟩
          have hsub : Ioc (tGrid k j.castSucc) (tGrid k j.succ) ⊆
              Ioc (tGrid m q.castSucc) (tGrid m q.succ) := fun t ⟨ht1, ht2⟩ ↦ by
            have hscale : (N k : ℝ) = (N m : ℝ) * (2 ^ (k - m) : ℝ) := by exact_mod_cast hpow
            have hNm_pos : (0 : ℝ) < (N m : ℝ) := by dsimp [N]; positivity
            have hNk_pos : (0 : ℝ) < (N k : ℝ) := by dsimp [N]; positivity
            have hle1 : (q.1 * 2 ^ (k - m) : ℕ) ≤ j.1 := Nat.div_mul_le_self j.1 (2 ^ (k - m))
            have hle2 : j.1 + 1 ≤ (q.1 + 1) * 2 ^ (k - m) := by
              have hlt := Nat.lt_mul_div_succ j.1 (Nat.two_pow_pos (k - m))
              rw [mul_comm] at hlt
              exact Nat.succ_le_of_lt hlt
            have hL : tGrid m q.castSucc ≤ tGrid k j.castSucc := by
              dsimp [tGrid]; rw [div_le_div_iff₀ hNm_pos hNk_pos, hscale]
              have : ((q.1 * 2 ^ (k - m) : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hle1
              push_cast at this; nlinarith
            have hR : tGrid k j.succ ≤ tGrid m q.succ := by
              dsimp [tGrid]; rw [div_le_div_iff₀ hNk_pos hNm_pos, hscale]
              have : ((j.1 + 1 : ℕ) : ℝ) ≤ (((q.1 + 1) * 2 ^ (k - m) : ℕ) : ℝ) := by
                exact_mod_cast hle2
              push_cast at this ⊢; nlinarith
            exact ⟨hL.trans_lt ht1, ht2.trans hR⟩
          rw [setIntegral_congr_fun
              (g := fun _ ↦ (-1 : ℝ) ^ (j.1 / 2 ^ (k - m)) * (-1 : ℝ) ^ j.1)
              measurableSet_Ioc fun t ht ↦ by
                dsimp only [s]
                rw [timeStepInterp_apply_of_mem (htGrid m) _ (hsub ht),
                  timeStepInterp_apply_of_mem (htGrid k) _ ht, hs_eq_u m q x, hs_eq_u k j x],
            setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le
              ((htGrid k).strictMono Fin.castSucc_lt_succ).le]
          rw [show tGrid k j.succ - tGrid k j.castSucc = 1 / (N k : ℝ) from dt_uniform j]
        simp_rw [hstep_int, ← Finset.mul_sum]
        rw [Fin.sum_univ_eq_sum_range (n := N k)
          (fun j ↦ (-1 : ℝ) ^ (j / 2 ^ (k - m)) * (-1 : ℝ) ^ j),
          show N k = 2 * 2 ^ k from by dsimp [N]; rw [pow_succ, mul_comm],
          show 2 ^ (k - m) = 2 * 2 ^ (k - m - 1) from by
            rw [mul_comm, ← pow_succ]; congr 1; omega,
          sum_range_two_mul_rademacher (2 ^ (k - m - 1)) (2 ^ k), mul_zero]
      rw [horth, sub_zero]
    rw [eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hdiff_int]
    congr 1
    simp_rw [Pi.sub_apply, Real.norm_eq_abs]
    have hprod_int : Integrable (fun p : ℝ × E ↦ |s m p - s k p|)
        ((volume.restrict (Ioo 0 1)).prod (volume.restrict (U : Set E))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hdiff_int.norm
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hprod_int]
    simp_rw [h1d]
    rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
  refine ⟨isBounded_ball, htGrid, hmaxDt, hβ_cont, hβ_mono, hβ_bdd, hu_mem, hCu, h_equi, ?_⟩
  intro s₀ ψ hψ_mono
  have hnot_L1 : ¬ Tendsto (fun k ↦ eLpNorm (s (ψ k) - s₀) 1 (volume.restrict Q))
      atTop (𝓝 0) := fun hconv ↦ by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (volume.real (ball (0 : E) 1)) := by
      refine ENNReal.ofReal_pos.mpr (ENNReal.toReal_pos ?_ isBounded_ball.measure_lt_top.ne)
      exact (isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).ne'
    have hconv_pair : Tendsto (fun k ↦ eLpNorm (s (ψ k) - s (ψ (k + 1))) 1 (volume.restrict Q))
        atTop (𝓝 0) := by
      have hsum : Tendsto (fun k ↦ eLpNorm (s (ψ k) - s₀) 1 (volume.restrict Q) +
          eLpNorm (s (ψ (k + 1)) - s₀) 1 (volume.restrict Q)) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, add_zero] using
          hconv.add (hconv.comp (tendsto_add_atTop_nat 1))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ ↦ bot_le) fun k ↦ ?_
      calc eLpNorm (s (ψ k) - s (ψ (k + 1))) 1 (volume.restrict Q)
          = eLpNorm ((s (ψ k) - s₀) + (s₀ - s (ψ (k + 1)))) 1 (volume.restrict Q) := by
            congr 1; ext p; simp
        _ ≤ eLpNorm (s (ψ k) - s₀) 1 (volume.restrict Q) +
              eLpNorm (s₀ - s (ψ (k + 1))) 1 (volume.restrict Q) :=
            eLpNorm_add_le le_rfl
        _ = eLpNorm (s (ψ k) - s₀) 1 (volume.restrict Q) +
              eLpNorm (s (ψ (k + 1)) - s₀) 1 (volume.restrict Q) := by
            rw [show s₀ - s (ψ (k + 1)) = -(s (ψ (k + 1)) - s₀) by ext p; simp, eLpNorm_neg]
    have hconst : (fun k ↦ eLpNorm (s (ψ k) - s (ψ (k + 1))) 1 (volume.restrict Q)) =
        fun _ ↦ ENNReal.ofReal (volume.real (ball (0 : E) 1)) := funext fun k ↦
      hrad_dist (hψ_mono (Nat.lt_succ_self k))
    rw [hconst] at hconv_pair
    exact hpos.ne' (tendsto_nhds_unique tendsto_const_nhds hconv_pair)
  refine ⟨hnot_L1, fun hae ↦ hnot_L1 ?_⟩
  have hs_abs : ∀ j p, |s j p| ≤ 1 := fun j p ↦
    (timeStepInterp_abs_le (htGrid j) (sStep j) (fun _ _ ↦ hβ_bdd _) p).trans_eq
      (max_eq_left zero_le_one)
  have hs₀_abs : ∀ᵐ p ∂(volume.restrict Q), |s₀ p| ≤ 1 := hae.mono fun p hp ↦
    le_of_tendsto hp.abs (Eventually.of_forall fun k ↦ hs_abs (ψ k) p)
  exact (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (G := ℝ) (C := 2) ENNReal.one_ne_top
    (Eventually.of_forall fun k ↦ hs_meas_all (ψ k)) (memLp_const (1 : ℝ))
    (Eventually.of_forall fun k ↦ hs₀_abs.mono fun p hp ↦ by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ENNReal.coe_ofNat,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (by
        rw [abs_one]; linarith [hs_abs (ψ k) p])))
    hae).congr fun k ↦ rfl

end Witnesses

end PaperLib.PDE
