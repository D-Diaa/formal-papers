module

public import PaperLib.Dynamics.IteratedFunctionSystem.ParabolicIFS.Distortion
import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Logarithmic Cylinder Distortion, Mild Distortion, and Jump-Word Inducing

Stage-`n` logarithmic cylinder distortion, logarithmic mild distortion, and induced jump-word
contraction and bounded distortion for parabolic iterated function systems on `[0, 1]`.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.pifsDistortionIntegrand`: pointwise logarithmic cylinder distortion integrand.
- `PaperLib.Dynamics.pifsDistortion`: stage-`n` logarithmic cylinder distortion supremum.
- `PaperLib.Dynamics.HasMildDistortion`: finite stage-`1` distortion with sublinear stage-`n`
  growth.
- `PaperLib.Dynamics.IsJumpWord`, `PaperLib.Dynamics.JumpConcat`, `PaperLib.Dynamics.jumpLimitSet`:
  induced jump words, `m`-fold jump-word concatenations, and the jump-word limit locus.
- `PaperLib.Dynamics.wordConcatTuple`: left-to-right concatenation of a `Q`-tuple of words.

## Main results

- `PaperLib.Dynamics.deriv_ne_zero_of_pifsDistortion_one_lt_top`: nonvanishing branch derivatives
  and uniform single-step derivative ratio bounds from finite stage-`1` distortion.
- `PaperLib.Dynamics.pifsDistortion_quadConstIFS_one_eq_top`,
  `PaperLib.Dynamics.not_hasMildDistortion_quadConstIFS`: critical-point failure of mild distortion
  on `PaperLib.Dynamics.quadConstIFS`.
- `PaperLib.Dynamics.hasMildDistortion_of_finite`, `PaperLib.Dynamics.hasMildDistortion_fareyIFS`:
  mild distortion for finite non-critical $C^2$ parabolic IFSs and the Farey system.
- `PaperLib.Dynamics.exists_jumpWord_contraction`,
  `PaperLib.Dynamics.jumpConcat_deriv_and_distortion`: uniform strict contraction and bounded
  distortion for induced jump-word concatenations.
- `PaperLib.Dynamics.dimH_jumpLimitSet_inter_pifsLimitSet`,
  `PaperLib.Dynamics.exists_disjoint_jumpConcat_finset`: Hausdorff dimension preservation and
  pairwise-disjoint closed cell extraction.

## References

- R. D. Mauldin and M. Urbański, *Parabolic iterated function systems*, Ergodic Theory and
  Dynamical Systems **20** (2000), 1423–1447, doi:10.1017/S0143385700000778.
- R. D. Mauldin and M. Urbański, *Graph Directed Markov Systems: Geometry and Dynamics of Limit
  Sets*, Cambridge Tracts in Mathematics **148**, Cambridge University Press, 2003,
  doi:10.1017/CBO9780511543050.
- F. Schweiger, *Ergodic Theory of Fibred Systems and Metric Number Theory*, Oxford Science
  Publications, Oxford University Press, 1995.
-/

public section

open Set Filter Metric
open scoped NNReal ENNReal Topology

namespace PaperLib.Dynamics

open _root_.Dynamics

section Definitions

variable {ι : Type*}

/-- Pointwise logarithmic distortion integrand `log (|deriv (wordMap φ w) x| / |deriv ... y|)` in
`ℝ≥0∞`, equal to `⊤` whenever either derivative vanishes. -/
noncomputable def pifsDistortionIntegrand (φ : ι → ℝ → ℝ) (w : Word ι) (x y : ℝ) : ℝ≥0∞ :=
  if deriv (wordMap φ w) x = 0 ∨ deriv (wordMap φ w) y = 0 then ⊤
  else ENNReal.ofReal (Real.log (|deriv (wordMap φ w) x| / |deriv (wordMap φ w) y|))

lemma pifsDistortionIntegrand_def (φ : ι → ℝ → ℝ) (w : Word ι) :
    pifsDistortionIntegrand φ w = fun x y ↦
      if deriv (wordMap φ w) x = 0 ∨ deriv (wordMap φ w) y = 0 then ⊤
      else ENNReal.ofReal (Real.log (|deriv (wordMap φ w) x| / |deriv (wordMap φ w) y|)) := by
  rfl

@[grind =]
lemma pifsDistortionIntegrand_apply (φ : ι → ℝ → ℝ) (w : Word ι) (x y : ℝ) :
    pifsDistortionIntegrand φ w x y =
      if deriv (wordMap φ w) x = 0 ∨ deriv (wordMap φ w) y = 0 then ⊤
      else ENNReal.ofReal (Real.log (|deriv (wordMap φ w) x| / |deriv (wordMap φ w) y|)) := by
  rfl

/-- Stage-`n` logarithmic distortion supremum of `(φ, X)` over all words of length `n` and points
`x, y ∈ X`. -/
noncomputable def pifsDistortion (φ : ι → ℝ → ℝ) (X : Set ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (w : {w : Word ι // w.length = n}) (x : X) (y : X),
    pifsDistortionIntegrand φ w.1 x.1 y.1

lemma pifsDistortion_def (φ : ι → ℝ → ℝ) (X : Set ℝ) :
    pifsDistortion φ X = fun n ↦
      ⨆ (w : {w : Word ι // w.length = n}) (x : X) (y : X),
        pifsDistortionIntegrand φ w.1 x.1 y.1 := by
  rfl

@[grind =]
lemma pifsDistortion_apply (φ : ι → ℝ → ℝ) (X : Set ℝ) (n : ℕ) :
    pifsDistortion φ X n =
      ⨆ (w : {w : Word ι // w.length = n}) (x : X) (y : X),
        pifsDistortionIntegrand φ w.1 x.1 y.1 := by
  rfl

/-- Mild distortion: finite stage-`1` logarithmic distortion together with sublinear growth
`(pifsDistortion φ X n).toReal / n → 0` as `n → ∞`. -/
def HasMildDistortion (φ : ι → ℝ → ℝ) (X : Set ℝ) : Prop :=
  pifsDistortion φ X 1 < ⊤ ∧
    Tendsto (fun n : ℕ ↦ (pifsDistortion φ X n).toReal / (n : ℝ)) atTop (𝓝 0)

lemma hasMildDistortion_def (φ : ι → ℝ → ℝ) (X : Set ℝ) :
    HasMildDistortion φ X =
      (pifsDistortion φ X 1 < ⊤ ∧
        Tendsto (fun n : ℕ ↦ (pifsDistortion φ X n).toReal / (n : ℝ)) atTop (𝓝 0)) := by
  rfl

@[grind =]
lemma hasMildDistortion_iff {φ : ι → ℝ → ℝ} {X : Set ℝ} :
    HasMildDistortion φ X ↔
      pifsDistortion φ X 1 < ⊤ ∧
        Tendsto (fun n : ℕ ↦ (pifsDistortion φ X n).toReal / (n : ℝ)) atTop (𝓝 0) := by
  rfl

/-- Finite stage-`1` logarithmic distortion implies nonvanishing branch derivatives and uniform
single-step derivative ratio bounds on `[0, 1]`. -/
lemma deriv_ne_zero_of_pifsDistortion_one_lt_top {φ : ι → ℝ → ℝ}
    (hd1 : pifsDistortion φ (Icc 0 1) 1 < ⊤) :
    (∀ i : ι, ∀ x ∈ Icc 0 1, deriv (φ i) x ≠ 0) ∧
      ∀ i : ι, ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
        |deriv (φ i) x| ≤ Real.exp (pifsDistortion φ (Icc 0 1) 1).toReal * |deriv (φ i) y| := by
  have hle : ∀ i : ι, ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
      pifsDistortionIntegrand φ [i] x y ≤ pifsDistortion φ (Icc 0 1) 1 := fun i x hx y hy ↦ by
    rw [pifsDistortion_apply]
    exact le_iSup_of_le (⟨[i], rfl⟩ : {w : Word ι // w.length = 1})
      (le_iSup_of_le (⟨x, hx⟩ : Icc (0 : ℝ) 1)
        (le_iSup_of_le (⟨y, hy⟩ : Icc (0 : ℝ) 1) le_rfl))
  have hne0 : ∀ i : ι, ∀ x ∈ Icc 0 1, deriv (φ i) x ≠ 0 := fun i x hx h0 ↦ by
    have h1 := (hle i x hx x hx).trans_lt hd1
    rw [pifsDistortionIntegrand_apply, wordMap_singleton, h0] at h1
    simp at h1
  refine ⟨hne0, fun i x hx y hy ↦ ?_⟩
  have h1 := hle i x hx y hy
  rw [pifsDistortionIntegrand_apply, wordMap_singleton,
    ite_eq_right_iff.mpr fun h0 ↦ (not_or.mpr ⟨hne0 i x hx, hne0 i y hy⟩ h0).elim] at h1
  have hdx : 0 < |deriv (φ i) x| := abs_pos.mpr (hne0 i x hx)
  have hdy : 0 < |deriv (φ i) y| := abs_pos.mpr (hne0 i y hy)
  refine (div_le_iff₀ hdy).mp ((Real.log_le_iff_le_exp (div_pos hdx hdy)).mp ?_)
  by_cases hlog : 0 ≤ Real.log (|deriv (φ i) x| / |deriv (φ i) y|)
  · exact (ENNReal.toReal_ofReal hlog) ▸ ENNReal.toReal_mono hd1.ne h1
  · linarith [ENNReal.toReal_nonneg (a := pifsDistortion φ (Icc 0 1) 1)]

end Definitions

section QuadConstSharpness

/-- On the critical $C^2$ parabolic system `PaperLib.Dynamics.quadConstIFS`, stage-`1` logarithmic
distortion equals `⊤`. -/
theorem pifsDistortion_quadConstIFS_one_eq_top :
    pifsDistortion quadConstIFS (Icc 0 1) 1 = ⊤ := by
  rw [pifsDistortion_apply, eq_top_iff]
  refine le_iSup_of_le ⟨[0], rfl⟩
    (le_iSup_of_le ⟨1, zero_le_one, le_rfl⟩ (le_iSup_of_le ⟨1, zero_le_one, le_rfl⟩ ?_))
  rw [pifsDistortionIntegrand_apply, wordMap_singleton, quadConstIFS_deriv_zero_at_one]
  simp

/-- The critical $C^2$ parabolic system `PaperLib.Dynamics.quadConstIFS` fails mild distortion. -/
theorem not_hasMildDistortion_quadConstIFS :
    ¬ HasMildDistortion quadConstIFS (Icc 0 1) := by
  rw [hasMildDistortion_iff, pifsDistortion_quadConstIFS_one_eq_top]
  simp

end QuadConstSharpness

section MildDistortionFinite

/-- Differentiability and nonvanishing derivative of `wordMap φ w` on `[0, 1]` under nonvanishing
branch derivatives. -/
lemma wordMap_differentiableAt_and_ne_zero {ι : Type*} {φ : ι → ℝ → ℝ}
    (h : IsIntervalIFS φ (Icc 0 1)) (hne0 : ∀ i : ι, ∀ x ∈ Icc 0 1, deriv (φ i) x ≠ 0)
    (w : Word ι) {x : ℝ} (hx : x ∈ Icc 0 1) :
    DifferentiableAt ℝ (wordMap φ w) x ∧ deriv (wordMap φ w) x ≠ 0 := by
  induction w with
  | nil => rw [wordMap_nil]; exact ⟨differentiableAt_id, by simp⟩
  | cons i u ih =>
      have hux : wordMap φ u x ∈ Icc 0 1 := h.wordMap_mapsTo_X u hx
      have hdi : DifferentiableAt ℝ (φ i) (wordMap φ u x) := h.differentiableAt_X i hux
      rw [wordMap_cons]
      refine ⟨hdi.comp x ih.1, ?_⟩
      rw [deriv_comp x hdi ih.1]
      exact mul_ne_zero (hne0 i _ hux) ih.2

private lemma log_abs_deriv_wordMap_cons {ι : Type*} {φ : ι → ℝ → ℝ}
    (h : IsIntervalIFS φ (Icc 0 1)) (hne0 : ∀ i : ι, ∀ x ∈ Icc 0 1, deriv (φ i) x ≠ 0)
    (i : ι) (u : Word ι) {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    Real.log (|deriv (wordMap φ (i :: u)) x| / |deriv (wordMap φ (i :: u)) y|) =
      (Real.log |deriv (φ i) (wordMap φ u x)| - Real.log |deriv (φ i) (wordMap φ u y)|) +
        Real.log (|deriv (wordMap φ u) x| / |deriv (wordMap φ u) y|) := by
  have hux := h.wordMap_mapsTo_X u hx
  have huy := h.wordMap_mapsTo_X u hy
  have hdx := wordMap_differentiableAt_and_ne_zero h hne0 u hx
  have hdy := wordMap_differentiableAt_and_ne_zero h hne0 u hy
  have hix : deriv (φ i) (wordMap φ u x) ≠ 0 := hne0 i _ hux
  have hiy : deriv (φ i) (wordMap φ u y) ≠ 0 := hne0 i _ huy
  rw [wordMap_cons, deriv_comp x (h.differentiableAt_X i hux) hdx.1,
    deriv_comp y (h.differentiableAt_X i huy) hdy.1, abs_mul, abs_mul,
    Real.log_div (mul_ne_zero (abs_ne_zero.mpr hix) (abs_ne_zero.mpr hdx.2))
      (mul_ne_zero (abs_ne_zero.mpr hiy) (abs_ne_zero.mpr hdy.2)),
    Real.log_mul (abs_ne_zero.mpr hix) (abs_ne_zero.mpr hdx.2),
    Real.log_mul (abs_ne_zero.mpr hiy) (abs_ne_zero.mpr hdy.2),
    Real.log_div (abs_ne_zero.mpr hdx.2) (abs_ne_zero.mpr hdy.2)]
  ring

/-- Subadditivity of stage-`n` logarithmic cylinder distortion under composition:
`pifsDistortion φ (Icc 0 1) n ≤ n • pifsDistortion φ (Icc 0 1) 1`. -/
lemma pifsDistortion_le_mul_one {ι : Type*} {φ : ι → ℝ → ℝ}
    (h : IsIntervalIFS φ (Icc 0 1)) (hd1 : pifsDistortion φ (Icc 0 1) 1 < ⊤) (n : ℕ) :
    pifsDistortion φ (Icc 0 1) n ≤ n • pifsDistortion φ (Icc 0 1) 1 := by
  obtain ⟨hne0, hbd1⟩ := deriv_ne_zero_of_pifsDistortion_one_lt_top hd1
  have hlog_le : ∀ w : Word ι, ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
      Real.log (|deriv (wordMap φ w) x| / |deriv (wordMap φ w) y|) ≤
        (w.length : ℝ) * (pifsDistortion φ (Icc 0 1) 1).toReal := fun w ↦ by
    induction w with
    | nil => intro x _ y _; simp [wordMap_nil]
    | cons i u ih =>
        intro x hx y hy
        rw [log_abs_deriv_wordMap_cons h hne0 i u hx hy, List.length_cons, Nat.cast_add,
          Nat.cast_one, add_mul, one_mul, add_comm ((u.length : ℝ) * _)]
        have hux := h.wordMap_mapsTo_X u hx
        have huy := h.wordMap_mapsTo_X u hy
        have hstep : Real.log |deriv (φ i) (wordMap φ u x)| -
            Real.log |deriv (φ i) (wordMap φ u y)| ≤
              (pifsDistortion φ (Icc 0 1) 1).toReal := by
          rw [← Real.log_div (abs_ne_zero.mpr (hne0 i _ hux)) (abs_ne_zero.mpr (hne0 i _ huy))]
          exact (Real.log_le_iff_le_exp (div_pos (abs_pos.mpr (hne0 i _ hux))
            (abs_pos.mpr (hne0 i _ huy)))).mpr
            ((div_le_iff₀ (abs_pos.mpr (hne0 i _ huy))).mpr (hbd1 i _ hux _ huy))
        exact add_le_add hstep (ih x hx y hy)
  rw [pifsDistortion_apply]
  refine iSup_le fun w ↦ iSup_le fun x ↦ iSup_le fun y ↦ ?_
  rw [pifsDistortionIntegrand_apply, ite_eq_right_iff.mpr fun h0 ↦
    (not_or.mpr ⟨(wordMap_differentiableAt_and_ne_zero h hne0 w.1 x.2).2,
      (wordMap_differentiableAt_and_ne_zero h hne0 w.1 y.2).2⟩ h0).elim]
  calc ENNReal.ofReal (Real.log (|deriv (wordMap φ w.1) x.1| / |deriv (wordMap φ w.1) y.1|))
      ≤ ENNReal.ofReal ((w.1.length : ℝ) * (pifsDistortion φ (Icc 0 1) 1).toReal) :=
        ENNReal.ofReal_le_ofReal (hlog_le w.1 x.1 x.2 y.1 y.2)
    _ = n • pifsDistortion φ (Icc 0 1) 1 := by
        rw [w.2, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
          ENNReal.ofReal_toReal hd1.ne, nsmul_eq_mul]

private lemma uniform_diam_ifsCell_lt_of_finite {ι : Type*} [Finite ι] {φ : ι → ℝ → ℝ}
    (h : IsParabolicIFS φ (Icc 0 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ u : Word ι, K ≤ u.length → diam (ifsCell φ (Icc 0 1) u) < δ := by
  let _ : TopologicalSpace ι := ⊥
  have _ : DiscreteTopology ι := ⟨rfl⟩
  have hopen : ∀ m : ℕ, IsOpen {ω : ℕ → ι | diam (ifsCell φ (Icc 0 1) (seqRestrict ω m)) < δ} :=
    fun m ↦ by
      refine isOpen_iff_mem_nhds.mpr fun ω hω ↦ ?_
      have ho : IsOpen {ω' : ℕ → ι | ∀ k < m, ω' k = ω k} :=
        (show {ω' : ℕ → ι | ∀ k < m, ω' k = ω k} =
            ⋂ k ∈ Finset.range m, (fun f : ℕ → ι ↦ f k) ⁻¹' {ω k} by ext; simp) ▸
          isOpen_biInter_finset fun k _ ↦ (isOpen_discrete _).preimage (continuous_apply k)
      refine mem_of_superset (ho.mem_nhds fun _ _ ↦ rfl) fun ω' hω' ↦ ?_
      have hEq : ∀ r (f g : ℕ → ι), (∀ k < r, f k = g k) → seqRestrict f r = seqRestrict g r :=
        fun r ↦ Nat.rec (fun _ _ _ ↦ rfl) (fun r ih f g hfg ↦ by
          rw [seqRestrict_succ, seqRestrict_succ, hfg 0 r.zero_lt_succ]
          exact congr_arg _ (ih _ _ fun k hk ↦ hfg (k + 1) (Nat.succ_lt_succ hk))) r
      change diam (ifsCell φ (Icc 0 1) (seqRestrict ω' m)) < δ
      rwa [hEq m ω' ω hω']
  have hcov : (univ : Set (ℕ → ι)) ⊆
      ⋃ m : ℕ, {ω : ℕ → ι | diam (ifsCell φ (Icc 0 1) (seqRestrict ω m)) < δ} := fun ω _ ↦ by
    obtain ⟨m, hm⟩ := ((tendsto_diam_ifsCell_zero h ω).eventually (gt_mem_nhds hδ)).exists
    exact mem_iUnion.mpr ⟨m, hm⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  let K : ℕ := F.sup id
  refine ⟨K, fun u hu ↦ ?_⟩
  obtain ⟨i₀⟩ := h.nontrivial_index.to_nonempty
  let ω : ℕ → ι := seqAppendWord u (fun _ ↦ i₀)
  have hseq : seqRestrict ω u.length = u := by
    have haux : ∀ v : Word ι, seqRestrict (seqAppendWord v (fun _ ↦ i₀)) v.length = v := fun v ↦ by
      induction v with
      | nil => rfl
      | cons a v ih => simp [ih]
    exact haux u
  obtain ⟨m, hmF, hm_lt⟩ := mem_iUnion₂.mp (hF (mem_univ ω))
  have hmK : m ≤ K := Finset.le_sup (f := id) hmF
  have hsub1 : ifsCell φ (Icc 0 1) (seqRestrict ω u.length) ⊆
      ifsCell φ (Icc 0 1) (seqRestrict ω K) :=
    ifsCell_seqRestrict_antitone (fun i ↦ (h.mapsTo_X i).image_subset) ω hu
  have hsub2 : ifsCell φ (Icc 0 1) (seqRestrict ω K) ⊆
      ifsCell φ (Icc 0 1) (seqRestrict ω m) :=
    ifsCell_seqRestrict_antitone (fun i ↦ (h.mapsTo_X i).image_subset) ω hmK
  rw [← hseq]
  exact (diam_mono (hsub1.trans hsub2) (h.isCompact_ifsCell _).isBounded).trans_lt hm_lt

/-- **Mild Distortion for Finite Non-Critical $C^2$ Parabolic IFSs**: any finite $C^2$ parabolic
IFS on `[0, 1]` with nonvanishing derivatives satisfies `PaperLib.Dynamics.HasMildDistortion`. -/
theorem hasMildDistortion_of_finite {ι : Type*} [Finite ι] {φ : ι → ℝ → ℝ}
    (h : IsParabolicIFS φ (Icc 0 1))
    (hC2 : ∀ i : ι, ∃ U : Set ℝ, IsOpen U ∧ Icc 0 1 ⊆ U ∧ ContDiffOn ℝ 2 (φ i) U)
    (hne0 : ∀ i : ι, ∀ x ∈ Icc 0 1, deriv (φ i) x ≠ 0) :
    HasMildDistortion φ (Icc 0 1) := by
  classical
  cases nonempty_fintype ι
  have h01_ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have hlip_i : ∀ i : ι, ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ Icc 0 1, ∀ v ∈ Icc 0 1,
      dist (Real.log |deriv (φ i) u|) (Real.log |deriv (φ i) v|) ≤ L * |u - v| := fun i ↦ by
    obtain ⟨U, hU, hXU, hcd2⟩ := hC2 i
    have hcd1 : ContDiffOn ℝ 1 (deriv (φ i)) U :=
      hcd2.deriv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hcont_d : ContinuousOn (deriv (φ i)) (Icc 0 1) := h.continuousOn_deriv_X i
    have hd_log : ∀ x ∈ Icc 0 1, HasDerivAt (fun z ↦ Real.log |deriv (φ i) z|)
        (deriv (deriv (φ i)) x / deriv (φ i) x) x := fun x hx ↦ by
      have hd := ((hcd1.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hXU hx))).hasDerivAt
      simpa using hd.log (hne0 i x hx)
    obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMaxOn h01_ne
      (((hcd1.continuousOn_deriv_of_isOpen hU le_rfl).mono hXU).div hcont_d
        fun x hx ↦ hne0 i x hx).abs
    refine ⟨|deriv (deriv (φ i)) z / deriv (φ i) z|, abs_nonneg _, fun u hu v hv ↦ ?_⟩
    rw [Real.dist_eq]
    exact abs_sub_image_le_of_abs_deriv_le (convex_Icc 0 1)
      (fun x hx ↦ (hd_log x hx).differentiableAt)
      (fun x hx ↦ by rw [(hd_log x hx).deriv]; exact hz hx) hu hv
  let L : ℝ := Finset.univ.sup' ⟨(h.nontrivial_index.to_nonempty).some, Finset.mem_univ _⟩
    fun i ↦ (hlip_i i).choose
  have hL_nn : 0 ≤ L := by
    obtain ⟨i₀⟩ := h.nontrivial_index.to_nonempty
    exact ((hlip_i i₀).choose_spec.1).trans (Finset.le_sup' (fun i ↦ (hlip_i i).choose)
      (Finset.mem_univ i₀))
  have hlip_all : ∀ i : ι, ∀ u ∈ Icc 0 1, ∀ v ∈ Icc 0 1,
      Real.log |deriv (φ i) u| - Real.log |deriv (φ i) v| ≤ L * |u - v| := fun i u hu v hv ↦
    (le_abs_self _).trans (by
      rw [← Real.dist_eq]
      exact ((hlip_i i).choose_spec.2 u hu v hv).trans
        (mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun j ↦ (hlip_i j).choose) (Finset.mem_univ i)) (abs_nonneg _)))
  have hstep_bound : ∀ i : ι, ∀ u ∈ Icc 0 1, ∀ v ∈ Icc 0 1,
      Real.log |deriv (φ i) u| - Real.log |deriv (φ i) v| ≤ L := fun i u hu v hv ↦
    (hlip_all i u hu v hv).trans
      (mul_le_of_le_one_right hL_nn
        (abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩))
  have hd1_le : pifsDistortion φ (Icc 0 1) 1 ≤ ENNReal.ofReal L := by
    rw [pifsDistortion_apply]
    refine iSup_le fun ⟨w, hw⟩ ↦ iSup_le fun ⟨x, hx⟩ ↦ iSup_le fun ⟨y, hy⟩ ↦ ?_
    obtain ⟨i, rfl⟩ : ∃ i, w = [i] := List.length_eq_one_iff.mp hw
    rw [pifsDistortionIntegrand_apply, wordMap_singleton,
      ite_eq_right_iff.mpr fun h0 ↦ (not_or.mpr ⟨hne0 i x hx, hne0 i y hy⟩ h0).elim]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.log_div (abs_ne_zero.mpr (hne0 i x hx)) (abs_ne_zero.mpr (hne0 i y hy))]
    exact hstep_bound i x hx y hy
  refine hasMildDistortion_iff.mpr ⟨hd1_le.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let δ : ℝ := ε / (2 * (L + 1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨K, hK⟩ := uniform_diam_ifsCell_lt_of_finite h hδ
  have hword_le : ∀ w : Word ι, ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
      Real.log (|deriv (wordMap φ w) x| / |deriv (wordMap φ w) y|) ≤
        (K : ℝ) * L + (w.length : ℝ) * (ε / 2) := by
    intro w
    induction w with
    | nil => intro x _ y _; simpa [wordMap_nil] using mul_nonneg (Nat.cast_nonneg K) hL_nn
    | cons i u ih =>
        intro x hx y hy
        rw [log_abs_deriv_wordMap_cons h.toIsIntervalIFS hne0 i u hx hy, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        have hux := h.wordMap_mapsTo_X u hx
        have huy := h.wordMap_mapsTo_X u hy
        by_cases huK : K ≤ u.length
        · have hdist : |wordMap φ u x - wordMap φ u y| ≤ δ := by
            rw [← Real.dist_eq]
            exact (dist_le_diam_of_mem (h.isCompact_ifsCell u).isBounded
              (by rw [ifsCell_def]; exact mem_image_of_mem _ hx)
              (by rw [ifsCell_def]; exact mem_image_of_mem _ hy)).trans (hK u huK).le
          have hterm : Real.log |deriv (φ i) (wordMap φ u x)| -
              Real.log |deriv (φ i) (wordMap φ u y)| ≤ ε / 2 := by
            refine (hlip_all i _ hux _ huy).trans ?_
            calc L * |wordMap φ u x - wordMap φ u y| ≤ L * δ :=
                  mul_le_mul_of_nonneg_left hdist hL_nn
              _ = (L / (L + 1)) * (ε / 2) := by
                  dsimp [δ]; field_simp [(by linarith : L + 1 ≠ 0)]
              _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
                  ((div_le_one (by linarith)).mpr (by linarith)) (by linarith)
              _ = ε / 2 := one_mul _
          linarith [ih x hx y hy]
        · have huv : ∀ v : Word ι, ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1,
              Real.log (|deriv (wordMap φ v) a| / |deriv (wordMap φ v) b|) ≤
                (v.length : ℝ) * L := by
            intro v
            induction v with
            | nil => intro a _ b _; simp
            | cons j v ihv =>
                intro a ha b hb
                rw [log_abs_deriv_wordMap_cons h.toIsIntervalIFS hne0 j v ha hb,
                  List.length_cons, Nat.cast_add, Nat.cast_one]
                have h1 := hstep_bound j _ (h.wordMap_mapsTo_X v ha) _ (h.wordMap_mapsTo_X v hb)
                linarith [ihv a ha b hb]
          have hlen_le : (u.length : ℝ) + 1 ≤ K := by
            exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge huK)
          have h1 := hstep_bound i _ hux _ huy
          have h2 := huv u x hx y hy
          have h3 : ((u.length : ℝ) + 1) * L ≤ (K : ℝ) * L :=
            mul_le_mul_of_nonneg_right hlen_le hL_nn
          have h4 : 0 ≤ ((u.length : ℝ) + 1) * (ε / 2) := by positivity
          linarith
  have hdist_n : ∀ n : ℕ, pifsDistortion φ (Icc 0 1) n ≤
      ENNReal.ofReal ((K : ℝ) * L + (n : ℝ) * (ε / 2)) := fun n ↦ by
    rw [pifsDistortion_apply]
    refine iSup_le fun ⟨w, hw⟩ ↦ iSup_le fun ⟨x, hx⟩ ↦ iSup_le fun ⟨y, hy⟩ ↦ ?_
    rw [pifsDistortionIntegrand_apply, ite_eq_right_iff.mpr fun h0 ↦ (not_or.mpr
      ⟨(wordMap_differentiableAt_and_ne_zero h.toIsIntervalIFS hne0 w hx).2,
       (wordMap_differentiableAt_and_ne_zero h.toIsIntervalIFS hne0 w hy).2⟩ h0).elim]
    exact ENNReal.ofReal_le_ofReal (hw ▸ hword_le w x hx y hy)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ((K : ℝ) * L) / ε)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N₀ 1).trans hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hN_lt : 2 * ((K : ℝ) * L) / ε < n :=
    hN₀.trans_le (by exact_mod_cast (le_max_left N₀ 1).trans hn)
  have hKL_lt : (K : ℝ) * L / n < ε / 2 := by
    rw [div_lt_iff₀ hn_pos]; linarith [(div_lt_iff₀ hε).mp hN_lt]
  have htoReal_le : (pifsDistortion φ (Icc 0 1) n).toReal ≤
      (K : ℝ) * L + (n : ℝ) * (ε / 2) := by
    have hnn : 0 ≤ (K : ℝ) * L + (n : ℝ) * (ε / 2) := by positivity
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdist_n n)).trans_eq
      (ENNReal.toReal_ofReal hnn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hn_pos.le)]
  calc (pifsDistortion φ (Icc 0 1) n).toReal / n
      ≤ ((K : ℝ) * L + (n : ℝ) * (ε / 2)) / n := div_le_div_of_nonneg_right htoReal_le hn_pos.le
    _ = (K : ℝ) * L / n + ε / 2 := by rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- The Farey parabolic IFS satisfies mild distortion on `[0, 1]`. -/
theorem hasMildDistortion_fareyIFS : HasMildDistortion fareyIFS (Icc 0 1) :=
  hasMildDistortion_of_finite isParabolicIFS_fareyIFS fareyIFS_contDiffOn_two fareyIFS_deriv_ne_zero

end MildDistortionFinite

section JumpWords

/-- Mean-value comparability between `diam (ifsCell φ (Icc 0 1) w)` and `|deriv (wordMap φ w) x|`
under distortion constant `C ≥ 1`. -/
lemma diam_ifsCell_bounds_of_distortion {ι : Type*} {φ : ι → ℝ → ℝ}
    (h : IsIntervalIFS φ (Icc 0 1)) (hne0 : ∀ i : ι, ∀ x ∈ Icc 0 1, deriv (φ i) x ≠ 0)
    {C : ℝ} (hC : 1 ≤ C) (w : Word ι)
    (hbd : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |deriv (wordMap φ w) x| ≤ C * |deriv (wordMap φ w) y|) :
    0 < diam (ifsCell φ (Icc 0 1) w) ∧
      ∀ x ∈ Icc 0 1, |deriv (wordMap φ w) x| ≤ C * diam (ifsCell φ (Icc 0 1) w) ∧
        diam (ifsCell φ (Icc 0 1) w) ≤ C * |deriv (wordMap φ w) x| := by
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (wordMap φ w) zero_lt_one
    (h.wordMap_continuousOn_X w) fun z hz ↦
      (wordMap_differentiableAt_and_ne_zero h hne0 w
        (Ioo_subset_Icc_self hz)).1.differentiableWithinAt
  have hξI : ξ ∈ Icc 0 1 := Ioo_subset_Icc_self hξ
  have hslope : |wordMap φ w 1 - wordMap φ w 0| = |deriv (wordMap φ w) ξ| := by
    rw [hξ_eq]; simp
  have hd_pos : 0 < |deriv (wordMap φ w) ξ| :=
    abs_pos.mpr (wordMap_differentiableAt_and_ne_zero h hne0 w hξI).2
  have hdiam_ge : |deriv (wordMap φ w) ξ| ≤ diam (ifsCell φ (Icc 0 1) w) := by
    rw [← hslope, ← Real.dist_eq]
    exact dist_le_diam_of_mem (h.isCompact_ifsCell w).isBounded
      (by rw [ifsCell_def]; exact mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩)
      (by rw [ifsCell_def]; exact mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩)
  have hdiam_le : ∀ x ∈ Icc 0 1, diam (ifsCell φ (Icc 0 1) w) ≤ C * |deriv (wordMap φ w) x| :=
    fun x hx ↦ diam_le_of_forall_dist_le (by positivity) fun a ha b hb ↦ by
      rcases (ifsCell_def φ (Icc 0 1) w ▸ ha) with ⟨u, hu, rfl⟩
      rcases (ifsCell_def φ (Icc 0 1) w ▸ hb) with ⟨v, hv, rfl⟩
      rw [Real.dist_eq]
      exact (abs_sub_image_le_of_abs_deriv_le (convex_Icc 0 1)
        (fun z hz ↦ (wordMap_differentiableAt_and_ne_zero h hne0 w hz).1)
        (fun z hz ↦ hbd z hz x hx) hu hv).trans
        (mul_le_of_le_one_right (by positivity)
          (abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩))
  exact ⟨hd_pos.trans_le hdiam_ge, fun x hx ↦
    ⟨(hbd x hx ξ hξI).trans (mul_le_mul_of_nonneg_left hdiam_ge (by linarith)), hdiam_le x hx⟩⟩

private lemma strictMonoOn_or_strictAntiOn_of_deriv_ne_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hd : ∀ x ∈ Ioo 0 1, DifferentiableAt ℝ f x)
    (hne0 : ∀ x ∈ Ioo 0 1, deriv f x ≠ 0) :
    StrictMonoOn f (Icc 0 1) ∨ StrictAntiOn f (Icc 0 1) := by
  have hinj : InjOn f (Icc 0 1) := fun x hx y hy hxy ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope f hlt (hf.mono (Icc_subset_Icc hx.1 hy.2))
        fun z hz ↦ (hd z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩).differentiableWithinAt
      rw [hxy, sub_self, zero_div] at hξ_eq
      exact hne0 ξ ⟨hx.1.trans_lt hξ.1, hξ.2.trans_le hy.2⟩ hξ_eq
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope f hlt (hf.mono (Icc_subset_Icc hy.1 hx.2))
        fun z hz ↦ (hd z ⟨hy.1.trans_lt hz.1, hz.2.trans_le hx.2⟩).differentiableWithinAt
      rw [hxy, sub_self, zero_div] at hξ_eq
      exact hne0 ξ ⟨hy.1.trans_lt hξ.1, hξ.2.trans_le hx.2⟩ hξ_eq
  exact hf.strictMonoOn_of_injOn_Icc' zero_le_one hinj

/-- Under nonvanishing branch derivatives, every cylinder `ifsCell φ (Icc 0 1) w` is a
non-degenerate closed interval `[a, b]` whose interior `(a, b)` equals `wordMap φ w '' (0, 1)`. -/
lemma wordMap_endpoints_and_open_image {ι : Type*} {φ : ι → ℝ → ℝ}
    (h : IsIntervalIFS φ (Icc 0 1)) (hne0 : ∀ i : ι, ∀ x ∈ Icc 0 1, deriv (φ i) x ≠ 0)
    (w : Word ι) :
    ∃ a b : ℝ, a < b ∧ ifsCell φ (Icc 0 1) w = Icc a b ∧
      wordMap φ w '' Ioo 0 1 = Ioo a b := by
  have hcont : ContinuousOn (wordMap φ w) (Icc 0 1) := h.wordMap_continuousOn_X w
  have hd : ∀ x ∈ Ioo 0 1, DifferentiableAt ℝ (wordMap φ w) x := fun x hx ↦
    (wordMap_differentiableAt_and_ne_zero h hne0 w (Ioo_subset_Icc_self hx)).1
  have hne : ∀ x ∈ Ioo 0 1, deriv (wordMap φ w) x ≠ 0 := fun x hx ↦
    (wordMap_differentiableAt_and_ne_zero h hne0 w (Ioo_subset_Icc_self hx)).2
  rcases strictMonoOn_or_strictAntiOn_of_deriv_ne_zero hcont hd hne with hmono | hanti
  · refine ⟨wordMap φ w 0, wordMap φ w 1,
      hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one, ?_,
      hcont.image_Ioo_of_strictMonoOn zero_le_one hmono⟩
    rw [ifsCell_def, hcont.image_Icc_of_monotoneOn zero_le_one hmono.monotoneOn]
  · refine ⟨wordMap φ w 1, wordMap φ w 0,
      hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one, ?_,
      hcont.image_Ioo_of_strictAntiOn zero_le_one hanti⟩
    rw [ifsCell_def, hcont.image_Icc_of_antitoneOn zero_le_one hanti.antitoneOn]

/-- Prefix-incomparable words map `(0, 1)` to disjoint open intervals under nonvanishing branch
derivatives and the open set condition. -/
lemma disjoint_open_image_of_not_prefix {ι : Type*} {φ : ι → ℝ → ℝ}
    (h : IsParabolicIFS φ (Icc 0 1)) (hne0 : ∀ i : ι, ∀ x ∈ Icc 0 1, deriv (φ i) x ≠ 0)
    {u v : Word ι} (hu : ¬ u <+: v) (hv : ¬ v <+: u) :
    Disjoint (wordMap φ u '' Ioo 0 1) (wordMap φ v '' Ioo 0 1) := by
  have hmaps_open : ∀ w : Word ι, MapsTo (wordMap φ w) (Ioo 0 1) (Ioo 0 1) := fun w x hx ↦ by
    obtain ⟨a, b, _, hIcc, hIoo⟩ := wordMap_endpoints_and_open_image h.toIsIntervalIFS hne0 w
    have hsub : Icc a b ⊆ Icc 0 1 := hIcc ▸ (h.wordMap_mapsTo_X w).image_subset
    have hmem : wordMap φ w x ∈ Ioo a b := hIoo ▸ mem_image_of_mem _ hx
    exact ⟨(hsub ⟨le_rfl, hmem.1.le.trans hmem.2.le⟩).1.trans_lt hmem.1,
      hmem.2.trans_le (hsub ⟨hmem.1.le.trans hmem.2.le, le_rfl⟩).2⟩
  have hinj : ∀ i : ι, InjOn (φ i) (Icc 0 1) := fun i ↦ by
    rcases strictMonoOn_or_strictAntiOn_of_deriv_ne_zero (h.continuousOn_X i)
      (fun x hx ↦ h.differentiableAt_X i (Ioo_subset_Icc_self hx))
      (fun x hx ↦ hne0 i x (Ioo_subset_Icc_self hx)) with hm | ha
    · exact hm.injOn
    · exact ha.injOn
  induction u generalizing v with
  | nil => exact (hu List.nil_prefix).elim
  | cons a u ih =>
      cases v with
      | nil => exact (hv List.nil_prefix).elim
      | cons b v =>
          rw [wordMap_cons, wordMap_cons, image_comp, image_comp]
          by_cases hab : a = b
          · subst hab
            have hdisj := ih (fun hp ↦ hu (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))
              (fun hp ↦ hv (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))
            refine disjoint_left.mpr ?_
            rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyz⟩
            have hxy : x = y := hinj a (Ioo_subset_Icc_self (by
                rcases hx with ⟨t, ht, rfl⟩; exact hmaps_open u ht))
              (Ioo_subset_Icc_self (by
                rcases hy with ⟨t, ht, rfl⟩; exact hmaps_open v ht)) hyz.symm
            exact disjoint_left.mp hdisj hx (hxy ▸ hy)
          · have hosc : Disjoint (φ a '' Ioo 0 1) (φ b '' Ioo 0 1) := by
              simpa [interior_Icc] using satisfiesIntervalOSC_iff.mp h.osc hab
            exact hosc.mono (image_mono (hmaps_open u).image_subset)
              (image_mono (hmaps_open v).image_subset)

/-- Induced jump words of a parabolic IFS on `[0, 1]`: either a single non-parabolic letter `[i]`
or a parabolic run `List.replicate k j ++ [i]` (`k ≥ 1`, `j` parabolic, `i ≠ j`). -/
def IsJumpWord {ι : Type*} (φ : ι → ℝ → ℝ) (w : Word ι) : Prop :=
  (∃ i : ι, ¬ IsParabolicIndex φ (Icc 0 1) i ∧ w = [i]) ∨
    ∃ (j i : ι) (k : ℕ), 1 ≤ k ∧ IsParabolicIndex φ (Icc 0 1) j ∧ i ≠ j ∧
      w = List.replicate k j ++ [i]

lemma isJumpWord_def {ι : Type*} (φ : ι → ℝ → ℝ) (w : Word ι) :
    IsJumpWord φ w =
      ((∃ i : ι, ¬ IsParabolicIndex φ (Icc 0 1) i ∧ w = [i]) ∨
        ∃ (j i : ι) (k : ℕ), 1 ≤ k ∧ IsParabolicIndex φ (Icc 0 1) j ∧ i ≠ j ∧
          w = List.replicate k j ++ [i]) := by
  rfl

@[grind =]
lemma isJumpWord_iff {ι : Type*} {φ : ι → ℝ → ℝ} {w : Word ι} :
    IsJumpWord φ w ↔
      (∃ i : ι, ¬ IsParabolicIndex φ (Icc 0 1) i ∧ w = [i]) ∨
        ∃ (j i : ι) (k : ℕ), 1 ≤ k ∧ IsParabolicIndex φ (Icc 0 1) j ∧ i ≠ j ∧
          w = List.replicate k j ++ [i] := by
  rfl

/-- Every jump word is non-empty. -/
lemma isJumpWord_ne_nil {ι : Type*} {φ : ι → ℝ → ℝ} {w : Word ι}
    (hw : IsJumpWord φ w) : w ≠ [] := by
  rcases isJumpWord_iff.mp hw with ⟨i, _, rfl⟩ | ⟨j, i, k, _, _, _, rfl⟩ <;> simp

private lemma isJumpWord_prefix_free {ι : Type*} {φ : ι → ℝ → ℝ} {u v : Word ι}
    (hu : IsJumpWord φ u) (hv : IsJumpWord φ v) (hp : u <+: v) : u = v := by
  obtain ⟨t, rfl⟩ := hp
  rcases isJumpWord_iff.mp hu with ⟨i, hnp, rfl⟩ | ⟨j, i, k, hk, _, hij, rfl⟩
  · rcases isJumpWord_iff.mp hv with ⟨i', _, heq⟩ | ⟨j', i', k', hk', hpar', _, heq⟩
    · have hlen := congr_arg List.length heq
      rw [List.length_append, List.length_singleton, List.length_singleton] at hlen
      rw [List.length_eq_zero_iff.mp (by omega : t.length = 0), List.append_nil]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
      rw [Nat.add_comm 1 m, List.replicate_succ, List.cons_append] at heq
      exact (hnp ((List.cons.inj heq).1 ▸ hpar')).elim
  · rcases isJumpWord_iff.mp hv with ⟨i', _, heq⟩ | ⟨j', i', k', hk', _, hij', heq⟩
    · have hlen := congr_arg List.length heq
      rw [List.length_append, List.length_append, List.length_replicate,
        List.length_singleton, List.length_singleton] at hlen
      omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hk'
      have hj_eq : j = j' := by
        rw [Nat.add_comm 1 m, Nat.add_comm 1 m', List.replicate_succ, List.replicate_succ] at heq
        simp only [List.cons_append] at heq
        exact (List.cons.inj heq).1
      subst hj_eq
      rw [List.append_assoc] at heq
      rcases lt_trichotomy (1 + m) (1 + m') with hlt | heq_len | hgt
      · have hget := congr_arg (fun l : Word ι ↦ l[1 + m]?) heq
        rw [List.getElem?_append_right (by simp),
          show 1 + m - (List.replicate (1 + m) j).length = 0 by simp, List.cons_append,
          List.getElem?_cons_zero, List.getElem?_append_left (by simp; omega),
          List.getElem?_replicate, ite_eq_left_iff.mpr fun hnot ↦ (hnot hlt).elim] at hget
        exact (hij (Option.some.inj hget)).elim
      · rw [heq_len] at heq
        have hlen := congr_arg List.length (List.append_cancel_left heq)
        rw [List.length_append, List.length_singleton, List.length_singleton] at hlen
        rw [List.length_eq_zero_iff.mp (by omega : t.length = 0), List.append_nil]
      · have hget := congr_arg (fun l : Word ι ↦ l[1 + m']?) heq
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
          ite_eq_left_iff.mpr fun hnot ↦ (hnot hgt).elim,
          List.getElem?_append_right (by simp),
          show 1 + m' - (List.replicate (1 + m') j).length = 0 by simp,
          List.getElem?_singleton] at hget
        exact (hij' (Option.some.inj hget).symm).elim

/-- `JumpConcat φ m w` asserts that `w` is a concatenation of `m` jump words of `φ`. -/
inductive JumpConcat {ι : Type*} (φ : ι → ℝ → ℝ) : ℕ → Word ι → Prop
  | zero : JumpConcat φ 0 []
  | succ {m : ℕ} {u b : Word ι} :
      JumpConcat φ m u → IsJumpWord φ b → JumpConcat φ (m + 1) (u ++ b)

/-- Words in `JumpConcat φ m` form a prefix-free family for each fixed `m`. -/
lemma jumpConcat_prefix_free {ι : Type*} {φ : ι → ℝ → ℝ} (m : ℕ) {u v : Word ι}
    (hu : JumpConcat φ m u) (hv : JumpConcat φ m v) (hp : u <+: v) : u = v := by
  induction m generalizing u v with
  | zero => cases hu; cases hv; rfl
  | succ m ih =>
      rcases hu with _ | @⟨_, u₁, b₁, hu₁, hb₁⟩
      rcases hv with _ | @⟨_, u₂, b₂, hu₂, hb₂⟩
      obtain ⟨t, hEq⟩ := hp
      rw [List.append_assoc] at hEq
      have hu_eq : u₁ = u₂ := by
        rcases List.append_eq_append_iff.mp hEq with ⟨s, rfl, _⟩ | ⟨s, rfl, _⟩
        · exact ih hu₁ hu₂ ⟨s, rfl⟩
        · exact (ih hu₂ hu₁ ⟨s, rfl⟩).symm
      subst hu_eq
      have hb_eq : b₁ ++ t = b₂ := List.append_cancel_left hEq
      rw [isJumpWord_prefix_free hb₁ hb₂ ⟨t, hb_eq⟩]

/-- Every concatenation of `m` jump words has `ι`-word length at least `m`. -/
lemma jumpConcat_length_ge {ι : Type*} {φ : ι → ℝ → ℝ} {m : ℕ} {w : Word ι}
    (hw : JumpConcat φ m w) : m ≤ w.length := by
  induction hw with
  | zero => simp
  | succ _ hb ih =>
      rw [List.length_append]
      have hb1 : 1 ≤ _ := List.length_pos_iff.mpr (isJumpWord_ne_nil hb)
      omega

/-- Appending two jump-word concatenations adds their jump counts. -/
lemma jumpConcat_append {ι : Type*} {φ : ι → ℝ → ℝ} {m₁ m₂ : ℕ} {u v : Word ι}
    (hu : JumpConcat φ m₁ u) (hv : JumpConcat φ m₂ v) : JumpConcat φ (m₁ + m₂) (u ++ v) := by
  induction hv with
  | zero => simpa using hu
  | succ _ hb ih =>
      rw [← Nat.add_assoc, ← List.append_assoc]
      exact JumpConcat.succ ih hb

/-- Uniform strict contraction rate `ρ ∈ (0, 1)` across all jump words under finite stage-`1`
distortion. -/
theorem exists_jumpWord_contraction {ι : Type*} {φ : ι → ℝ → ℝ}
    (h : IsParabolicIFS φ (Icc 0 1)) (hd1 : pifsDistortion φ (Icc 0 1) 1 < ⊤) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ b : Word ι, IsJumpWord φ b → ∀ x ∈ Icc 0 1, |deriv (wordMap φ b) x| ≤ ρ := by
  classical
  obtain ⟨hne0, hbd1⟩ := deriv_ne_zero_of_pifsDistortion_one_lt_top hd1
  let C₁ : ℝ := Real.exp (pifsDistortion φ (Icc 0 1) 1).toReal
  have hC₁ : 1 ≤ C₁ := Real.one_le_exp ENNReal.toReal_nonneg
  have hC₁_pos : 0 < C₁ := by linarith
  have hbd1' : ∀ i : ι, ∀ u ∈ Icc 0 1, ∀ v ∈ Icc 0 1,
      |deriv (wordMap φ [i]) u| ≤ C₁ * |deriv (wordMap φ [i]) v| := fun i u hu v hv ↦ by
    rw [wordMap_singleton]; exact hbd1 i u hu v hv
  have hS₀_fin : {i : ι | 1 / (2 * C₁) ≤ diam (φ i '' Icc 0 1)}.Finite :=
    h.finite_diam_image_ge (div_pos zero_lt_one (by linarith))
  let S₀ : Finset ι := hS₀_fin.toFinset
  let P : Finset ι := h.finite_parabolicIndex.toFinset
  have h01_ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have hsmall : ∀ i : ι, i ∉ S₀ → ∀ x ∈ Icc 0 1, |deriv (φ i) x| ≤ 1 / 2 := fun i hi x hx ↦ by
    have hlt : diam (ifsCell φ (Icc 0 1) [i]) < 1 / (2 * C₁) := by
      rw [ifsCell_singleton]
      exact lt_of_not_ge fun hge ↦ hi (hS₀_fin.mem_toFinset.mpr hge)
    have hb := (diam_ifsCell_bounds_of_distortion h.toIsIntervalIFS hne0 hC₁ [i] (hbd1' i)).2 x hx
    rw [wordMap_singleton] at hb
    calc |deriv (φ i) x| ≤ C₁ * diam (ifsCell φ (Icc 0 1) [i]) := hb.1
      _ ≤ C₁ * (1 / (2 * C₁)) := mul_le_mul_of_nonneg_left hlt.le hC₁_pos.le
      _ = 1 / 2 := by field_simp [hC₁_pos.ne']
  let rNP : ι → ℝ := fun i ↦
    if IsParabolicIndex φ (Icc 0 1) i then 1 / 2
    else |deriv (φ i) (isCompact_Icc.exists_isMaxOn h01_ne (h.continuousOn_deriv_X i).abs).choose|
  have hrNP_lt : ∀ i : ι, rNP i < 1 := fun i ↦ by
    dsimp [rNP]; split_ifs with hp
    · norm_num
    · exact h.deriv_lt_one_of_not_parabolic hp
        (isCompact_Icc.exists_isMaxOn h01_ne (h.continuousOn_deriv_X i).abs).choose_spec.1
  have hrNP_ge : ∀ i : ι, ¬ IsParabolicIndex φ (Icc 0 1) i →
      ∀ x ∈ Icc 0 1, |deriv (φ i) x| ≤ rNP i := fun i hnp x hx ↦ by
    dsimp [rNP]
    rw [ite_eq_right_iff.mpr fun hp ↦ (hnp hp).elim]
    exact (isCompact_Icc.exists_isMaxOn h01_ne (h.continuousOn_deriv_X i).abs).choose_spec.2 hx
  let rPair : ι × ι → ℝ := fun p ↦
    if IsParabolicIndex φ (Icc 0 1) p.1 ∧ p.2 ≠ p.1 then
      |deriv (φ p.1) ((isCompact_Icc.image_of_continuousOn (h.continuousOn_X p.2)).exists_isMaxOn
        (h01_ne.image (φ p.2))
        ((h.continuousOn_deriv_X p.1).mono (h.mapsTo_X p.2).image_subset).abs).choose|
    else 1 / 2
  have hrPair_lt : ∀ p : ι × ι, rPair p < 1 := fun p ↦ by
    dsimp [rPair]; split_ifs with hp
    · obtain ⟨x₀, hx₀, hfix, hder⟩ := isParabolicIndex_iff.mp hp.1
      have hdiam_pos : 0 < diam (φ p.2 '' Icc 0 1) := by
        have hb :=
          (diam_ifsCell_bounds_of_distortion h.toIsIntervalIFS hne0 hC₁ [p.2] (hbd1' p.2)).1
        rwa [ifsCell_singleton] at hb
      have hnotMem : x₀ ∉ φ p.2 '' Icc 0 1 :=
        (h.diam_zero_or_parabolic_notMem_image (Ne.symm hp.2) hx₀ hfix hder).resolve_left
          hdiam_pos.ne'
      have hspec := ((isCompact_Icc.image_of_continuousOn (h.continuousOn_X p.2)).exists_isMaxOn
        (h01_ne.image (φ p.2))
        ((h.continuousOn_deriv_X p.1).mono (h.mapsTo_X p.2).image_subset).abs).choose_spec
      exact h.deriv_lt_one_of_ne_fixed hx₀ hder
        ((h.mapsTo_X p.2).image_subset hspec.1) fun heq ↦ hnotMem (heq ▸ hspec.1)
    · norm_num
  have hrPair_ge : ∀ j i : ι, IsParabolicIndex φ (Icc 0 1) j → i ≠ j →
      ∀ y ∈ φ i '' Icc 0 1, |deriv (φ j) y| ≤ rPair (j, i) := fun j i hj hij y hy ↦ by
    dsimp [rPair]
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hj, hij⟩).elim]
    exact ((isCompact_Icc.image_of_continuousOn (h.continuousOn_X i)).exists_isMaxOn
      (h01_ne.image (φ i))
      ((h.continuousOn_deriv_X j).mono (h.mapsTo_X i).image_subset).abs).choose_spec.2 hy
  let R : Finset ℝ := insert (1 / 2 : ℝ) (S₀.image rNP ∪ (P ×ˢ S₀).image rPair)
  have hR_lt : ∀ r ∈ R, r < 1 := fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr12
    · norm_num
    · rcases Finset.mem_union.mp hr12 with hr1 | hr2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr1; exact hrNP_lt i
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hr2; exact hrPair_lt p
  let ρ : ℝ := R.max' ⟨1 / 2, Finset.mem_insert_self _ _⟩
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (Finset.le_max' R (1 / 2) (Finset.mem_insert_self _ _))
  have hρ_lt : ρ < 1 := (Finset.max'_lt_iff R _).mpr hR_lt
  refine ⟨ρ, hρ_pos, hρ_lt, fun b hb x hx ↦ ?_⟩
  rcases isJumpWord_iff.mp hb with ⟨i, hnp, rfl⟩ | ⟨j, i, k, hk, hpar, hij, rfl⟩
  · rw [wordMap_singleton]
    by_cases hiS : i ∈ S₀
    · exact (hrNP_ge i hnp x hx).trans (Finset.le_max' R _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem rNP hiS))))
    · exact (hsmall i hiS x hx).trans (Finset.le_max' R (1 / 2) (Finset.mem_insert_self _ _))
  · have hiter_le : ∀ m : ℕ, ∀ z ∈ Icc 0 1,
        DifferentiableAt ℝ (wordMap φ (List.replicate m j)) z ∧
          |deriv (wordMap φ (List.replicate m j)) z| ≤ 1 := fun m ↦ by
      induction m with
      | zero => intro z _; simp [wordMap_nil]
      | succ m ih =>
          intro z hz
          rw [List.replicate_succ, wordMap_cons]
          have hmz := h.wordMap_mapsTo_X (List.replicate m j) hz
          have hdj := h.differentiableAt_X j hmz
          refine ⟨hdj.comp z (ih z hz).1, ?_⟩
          rw [deriv_comp z hdj (ih z hz).1, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (ih z hz).2).trans (h.deriv_le_one j _ hmz)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm 1 m, List.replicate_succ', List.append_assoc, List.singleton_append,
      wordMap_append, wordMap_cons, wordMap_singleton]
    have hix := h.mapsTo_X i hx
    have hjix := h.mapsTo_X j hix
    have hdm := hiter_le m (φ j (φ i x)) hjix
    have hdj := h.differentiableAt_X j hix
    have hdi := h.differentiableAt_X i hx
    change |deriv (wordMap φ (List.replicate m j) ∘ (φ j ∘ φ i)) x| ≤ ρ
    rw [deriv_comp x hdm.1 (hdj.comp x hdi), deriv_comp x hdj hdi, abs_mul, abs_mul]
    by_cases hiS : i ∈ S₀
    · have hjP : j ∈ P := h.finite_parabolicIndex.mem_toFinset.mpr hpar
      have hj_le : |deriv (φ j) (φ i x)| ≤ ρ :=
        (hrPair_ge j i hpar hij _ ⟨x, hx, rfl⟩).trans (Finset.le_max' R _
          (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image_of_mem rPair (Finset.mem_product.mpr ⟨hjP, hiS⟩)))))
      calc |deriv (wordMap φ (List.replicate m j)) ((φ j ∘ φ i) x)| *
            (|deriv (φ j) (φ i x)| * |deriv (φ i) x|)
          ≤ 1 * (ρ * 1) := mul_le_mul hdm.2
            (mul_le_mul hj_le (h.deriv_le_one i x hx) (abs_nonneg _) hρ_pos.le)
            (by positivity) zero_le_one
        _ = ρ := by ring
    · have hi_le : |deriv (φ i) x| ≤ ρ :=
        (hsmall i hiS x hx).trans (Finset.le_max' R (1 / 2) (Finset.mem_insert_self _ _))
      calc |deriv (wordMap φ (List.replicate m j)) ((φ j ∘ φ i) x)| *
            (|deriv (φ j) (φ i x)| * |deriv (φ i) x|)
          ≤ 1 * (1 * ρ) := mul_le_mul hdm.2
            (mul_le_mul (h.deriv_le_one j _ hix) hi_le (abs_nonneg _) zero_le_one)
            (by positivity) zero_le_one
        _ = ρ := by ring

/-- Uniform bounded distortion across all non-empty concatenations of jump words. -/
theorem jumpConcat_deriv_and_distortion {ι : Type*} {φ : ι → ℝ → ℝ}
    (h : IsParabolicIFS φ (Icc 0 1)) (hd1 : pifsDistortion φ (Icc 0 1) 1 < ⊤) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {m : ℕ} {w : Word ι}, 1 ≤ m → JumpConcat φ m w →
        ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
          |deriv (wordMap φ w) x| ≤ C * |deriv (wordMap φ w) y| := by
  obtain ⟨_, hbd1⟩ := deriv_ne_zero_of_pifsDistortion_one_lt_top hd1
  obtain ⟨C₂, _, hbd2⟩ := h.bounded_distortion
  let C₁ : ℝ := Real.exp (pifsDistortion φ (Icc 0 1) 1).toReal
  refine ⟨max C₁ C₂, (Real.one_le_exp ENNReal.toReal_nonneg).trans (le_max_left _ _),
    fun {m w} hm hw x hx y hy ↦ ?_⟩
  rcases hw with _ | @⟨m', u, b, _, hb⟩
  · omega
  · by_cases hlen1 : (u ++ b).length = 1
    · obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp hlen1
      rw [hi, wordMap_singleton]
      exact (hbd1 i x hx y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · have hge1 : 1 ≤ (u ++ b).length := by
        rw [List.length_append]
        have := List.length_pos_iff.mpr (isJumpWord_ne_nil hb)
        omega
      have hn2 : 2 ≤ (u ++ b).length := by omega
      obtain ⟨i₀⟩ := h.nontrivial_index.to_nonempty
      let ω : ℕ → ι := seqAppendWord (u ++ b) (fun _ ↦ i₀)
      have hseq_get : ∀ (v : Word ι) (r : ℕ), r < v.length →
          some (seqAppendWord v (fun _ ↦ i₀) r) = v[r]? := fun v ↦ by
        induction v with
        | nil => intro r hr; simp at hr
        | cons a v ih =>
            intro r hr
            cases r with
            | zero => rfl
            | succ r => exact ih r (Nat.lt_of_succ_lt_succ hr)
      have hseq_eq : seqRestrict ω (u ++ b).length = u ++ b := by
        have haux : ∀ v : Word ι,
            seqRestrict (seqAppendWord v (fun _ ↦ i₀)) v.length = v := fun v ↦ by
          induction v with
          | nil => rfl
          | cons a v ih => simp [ih]
        exact haux (u ++ b)
      have hcond : ¬ IsParabolicIndex φ (Icc 0 1) (ω ((u ++ b).length - 1)) ∨
          ω ((u ++ b).length - 2) ≠ ω ((u ++ b).length - 1) := by
        rcases isJumpWord_iff.mp hb with ⟨i, hnp, rfl⟩ | ⟨j, i, k, hk, _, hij, rfl⟩
        · left
          have h1 := hseq_get (u ++ [i]) ((u ++ [i]).length - 1) (by simp)
          rw [List.getElem?_append_right (by simp),
            show (u ++ [i]).length - 1 - u.length = 0 by simp, List.getElem?_singleton] at h1
          have hω1 : ω ((u ++ [i]).length - 1) = i := Option.some.inj h1
          rwa [hω1]
        · right
          let L : Word ι := u ++ (List.replicate k j ++ [i])
          have hL_len : L.length = u.length + k + 1 := by dsimp [L]; simp [Nat.add_assoc]
          have h1 := hseq_get L (L.length - 1) (by omega)
          have h2 := hseq_get L (L.length - 2) (by omega)
          have hget1 : L[L.length - 1]? = some i := by
            dsimp [L]
            rw [← List.append_assoc, List.getElem?_append_right (by simp),
              show (u ++ List.replicate k j ++ [i]).length - 1 -
                (u ++ List.replicate k j).length = 0 by simp,
              List.getElem?_cons_zero]
          have hget2 : L[L.length - 2]? = some j := by
            dsimp [L]
            rw [← List.append_assoc, List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp; omega), List.getElem?_replicate,
              ite_eq_left_iff.mpr fun hnot ↦ (hnot (by simp; omega)).elim]
          rw [hget1] at h1; rw [hget2] at h2
          have hω1 : ω (L.length - 1) = i := Option.some.inj h1
          have hω2 : ω (L.length - 2) = j := Option.some.inj h2
          change ω (L.length - 2) ≠ ω (L.length - 1)
          rw [hω2, hω1]
          exact hij.symm
      have hb2 := hbd2 ω (u ++ b).length hn2 hcond x hx y hy
      rw [hseq_eq] at hb2
      exact hb2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

/-- Exponential derivative bound `|deriv (wordMap φ w) x| ≤ ρ ^ m` along `JumpConcat φ m w`. -/
lemma jumpConcat_deriv_pow_le {ι : Type*} {φ : ι → ℝ → ℝ}
    (h : IsIntervalIFS φ (Icc 0 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hb_le : ∀ b, IsJumpWord φ b → ∀ x ∈ Icc 0 1, |deriv (wordMap φ b) x| ≤ ρ)
    (hne0 : ∀ i : ι, ∀ x ∈ Icc 0 1, deriv (φ i) x ≠ 0)
    {m : ℕ} {w : Word ι} (hw : JumpConcat φ m w) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |deriv (wordMap φ w) x| ≤ ρ ^ m := by
  induction hw generalizing x with
  | zero => simp [wordMap_nil]
  | succ _hu hb ih =>
      rename_i m' u b
      rw [wordMap_append, pow_succ]
      have hdu := wordMap_differentiableAt_and_ne_zero h hne0 u (h.wordMap_mapsTo_X b hx)
      have hdb := wordMap_differentiableAt_and_ne_zero h hne0 b hx
      rw [deriv_comp x hdu.1 hdb.1, abs_mul]
      exact mul_le_mul (ih (h.wordMap_mapsTo_X b hx)) (hb_le b hb x hx)
        (abs_nonneg _) (pow_nonneg hρ0 m')

private lemma exists_jumpWord_prefix_or_const_parabolic {ι : Type*} {φ : ι → ℝ → ℝ}
    (ω : ℕ → ι) :
    (∃ j : ι, IsParabolicIndex φ (Icc 0 1) j ∧ ω = fun _ ↦ j) ∨
      ∃ k : ℕ, 1 ≤ k ∧ IsJumpWord φ (seqRestrict ω k) := by
  classical
  by_cases hj : IsParabolicIndex φ (Icc 0 1) (ω 0)
  · by_cases hall : ∀ n : ℕ, ω n = ω 0
    · exact Or.inl ⟨ω 0, hj, funext hall⟩
    · push Not at hall
      let k : ℕ := Nat.find hall
      have hk_ne : ω k ≠ ω 0 := Nat.find_spec hall
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ hk_ne (h0 ▸ rfl)
      have hk_eq : ∀ r < k, ω r = ω 0 := fun r hr ↦ by
        by_contra hne; exact Nat.find_min hall hr hne
      have hrep : seqRestrict ω k = List.replicate k (ω 0) := by
        have haux : ∀ r ≤ k, seqRestrict ω r = List.replicate r (ω 0) := fun r ↦ by
          induction r with
          | zero => intro _; rfl
          | succ r ih =>
              intro hr
              rw [seqRestrict_succ_append, ih (Nat.le_of_succ_le hr),
                hk_eq r (Nat.lt_of_succ_le hr), List.replicate_succ']
        exact haux k le_rfl
      refine Or.inr ⟨k + 1, by omega, isJumpWord_iff.mpr
        (Or.inr ⟨ω 0, ω k, k, hk_pos, hj, hk_ne, ?_⟩)⟩
      rw [seqRestrict_succ_append, hrep]
  · exact Or.inr ⟨1, le_rfl, isJumpWord_iff.mpr (Or.inl ⟨ω 0, hj, by simp⟩)⟩

/-- Every infinite coding sequence is either eventually constant at a parabolic index or admits an
`m`-fold jump-word prefix for every `m : ℕ`. -/
lemma exists_jumpConcat_prefix_or_eventually_parabolic {ι : Type*} {φ : ι → ℝ → ℝ}
    (ω : ℕ → ι) :
    (∃ (u : Word ι) (j : ι), IsParabolicIndex φ (Icc 0 1) j ∧
      ω = seqAppendWord u (fun _ ↦ j)) ∨
      ∀ m : ℕ, ∃ n : ℕ, JumpConcat φ m (seqRestrict ω n) := by
  by_cases hev : ∃ (u : Word ι) (j : ι), IsParabolicIndex φ (Icc 0 1) j ∧
      ω = seqAppendWord u (fun _ ↦ j)
  · exact Or.inl hev
  · right
    have hstep : ∀ m : ℕ, ∃ n : ℕ, JumpConcat φ m (seqRestrict ω n) := fun m ↦ by
      induction m with
      | zero => exact ⟨0, JumpConcat.zero⟩
      | succ m ih =>
          obtain ⟨n, hn⟩ := ih
          rcases exists_jumpWord_prefix_or_const_parabolic (φ := φ) (seqShift^[n] ω) with
            ⟨j, hj, hconst⟩ | ⟨k, _, hk⟩
          · exfalso
            refine hev ⟨seqRestrict ω n, j, hj, ?_⟩
            rw [← hconst, seqAppendWord_seqRestrict_seqShift]
          · refine ⟨n + k, ?_⟩
            have hadd : ∀ r (τ : ℕ → ι),
                seqRestrict τ (r + k) = seqRestrict τ r ++ seqRestrict (seqShift^[r] τ) k :=
              fun r ↦ Nat.rec (by simp) (fun r ihr τ ↦ by
                rw [Nat.succ_add, seqRestrict_succ, seqRestrict_succ, List.cons_append,
                  Function.iterate_succ_apply, ihr (seqShift τ)]) r
            rw [hadd n ω]
            exact JumpConcat.succ hn hk
    exact hstep

/-- The induced jump-word intersection locus
`⋂ (m ≥ 1), ⋃ (w : JumpConcat φ m), ifsCell φ (Icc 0 1) w`. -/
def jumpLimitSet {ι : Type*} (φ : ι → ℝ → ℝ) : Set ℝ :=
  ⋂ (m : ℕ) (_ : 1 ≤ m), ⋃ w : {w : Word ι // JumpConcat φ m w}, ifsCell φ (Icc 0 1) w.1

lemma jumpLimitSet_def {ι : Type*} (φ : ι → ℝ → ℝ) :
    jumpLimitSet φ =
      ⋂ (m : ℕ) (_ : 1 ≤ m), ⋃ w : {w : Word ι // JumpConcat φ m w}, ifsCell φ (Icc 0 1) w.1 := by
  rfl

/-- Removing the countable set of pre-parabolic points leaves Hausdorff dimension unchanged:
`dimH (jumpLimitSet φ ∩ pifsLimitSet φ (Icc 0 1)) = dimH (pifsLimitSet φ (Icc 0 1))`. -/
theorem dimH_jumpLimitSet_inter_pifsLimitSet {ι : Type*} {φ : ι → ℝ → ℝ}
    (h : IsParabolicIFS φ (Icc 0 1)) :
    dimH (jumpLimitSet φ ∩ pifsLimitSet φ (Icc 0 1)) = dimH (pifsLimitSet φ (Icc 0 1)) := by
  classical
  have _ : Countable ι := h.countable_index
  let P : Set ι := {j : ι | IsParabolicIndex φ (Icc 0 1) j}
  have _ : Countable P := h.finite_parabolicIndex.countable.to_subtype
  let E : Set ℝ := ⋃ (u : Word ι) (j : P),
    {pifsCodingMap φ (Icc 0 1) (seqAppendWord u (fun _ ↦ j.1))}
  have hE_cnt : E.Countable :=
    countable_iUnion fun u ↦ countable_iUnion fun j ↦ countable_singleton _
  have hsub : pifsLimitSet φ (Icc 0 1) ⊆
      (jumpLimitSet φ ∩ pifsLimitSet φ (Icc 0 1)) ∪ E := fun x hx ↦ by
    obtain ⟨ω, rfl⟩ := mem_pifsLimitSet_iff.mp hx
    rcases exists_jumpConcat_prefix_or_eventually_parabolic (φ := φ) ω with
      ⟨u, j, hj, hω⟩ | hall
    · right; rw [hω]; exact mem_iUnion₂.mpr ⟨u, ⟨j, hj⟩, mem_singleton _⟩
    · left
      rw [jumpLimitSet_def]
      refine ⟨mem_iInter₂.mpr fun m _ ↦ ?_, hx⟩
      obtain ⟨n, hn⟩ := hall m
      exact mem_iUnion.mpr ⟨⟨seqRestrict ω n, hn⟩, pifsCodingMap_mem_ifsCell h ω n⟩
  refine le_antisymm (dimH_mono inter_subset_right) ?_
  calc dimH (pifsLimitSet φ (Icc 0 1))
      ≤ dimH ((jumpLimitSet φ ∩ pifsLimitSet φ (Icc 0 1)) ∪ E) := dimH_mono hsub
    _ = max (dimH (jumpLimitSet φ ∩ pifsLimitSet φ (Icc 0 1))) (dimH E) := dimH_union _ _
    _ = max (dimH (jumpLimitSet φ ∩ pifsLimitSet φ (Icc 0 1))) 0 := by rw [hE_cnt.dimH_zero]
    _ = dimH (jumpLimitSet φ ∩ pifsLimitSet φ (Icc 0 1)) := max_eq_left zero_le

private lemma exists_two_color_closed_disjoint {α : Type*} [DecidableEq α] (F : Finset α)
    (a b : α → ℝ) (hab : ∀ w ∈ F, a w < b w)
    (hopen : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → Disjoint (Ioo (a u) (b u)) (Ioo (a v) (b v))) :
    ∃ A B : Finset α, A ⊆ F ∧ B ⊆ F ∧ F ⊆ A ∪ B ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → Disjoint (Icc (a u) (b u)) (Icc (a v) (b v))) ∧
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v → Disjoint (Icc (a u) (b u)) (Icc (a v) (b v))) := by
  classical
  have haux : ∀ n : ℕ, ∀ G : Finset α, G.card = n → G ⊆ F →
      ∃ A B : Finset α, A ⊆ G ∧ B ⊆ G ∧ G ⊆ A ∪ B ∧
        (∀ u ∈ A, ∀ v ∈ A, u ≠ v → Disjoint (Icc (a u) (b u)) (Icc (a v) (b v))) ∧
        (∀ u ∈ B, ∀ v ∈ B, u ≠ v → Disjoint (Icc (a u) (b u)) (Icc (a v) (b v))) := fun n ↦ by
    induction n with
    | zero =>
        intro G hG _
        rw [Finset.card_eq_zero.mp hG]
        exact ⟨∅, ∅, Subset.rfl, Subset.rfl, Subset.rfl, by simp, by simp⟩
    | succ n ih =>
        intro G hG hGF
        have hG_ne : G.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨w₀, hw₀G, hw₀_min⟩ := G.exists_min_image a hG_ne
        let G' : Finset α := G.erase w₀
        have hG'_card : G'.card = n := by rw [Finset.card_erase_of_mem hw₀G, hG]; rfl
        have hG'_sub : G' ⊆ F := (Finset.erase_subset w₀ G).trans hGF
        obtain ⟨A', B', hA'G, hB'G, hcov', hdisjA', hdisjB'⟩ := ih G' hG'_card hG'_sub
        have hb_le : ∀ w ∈ G', b w₀ ≤ a w := fun w hw ↦ by
          by_contra hlt; push Not at hlt
          have hne : w₀ ≠ w := fun heq ↦ (Finset.mem_erase.mp hw).1 heq.symm
          have haw : a w₀ ≤ a w := hw₀_min w (Finset.mem_erase.mp hw).2
          let m : ℝ := (a w + min (b w₀) (b w)) / 2
          have hlo : a w < min (b w₀) (b w) := lt_min hlt (hab w (hG'_sub hw))
          have hm1 : m ∈ Ioo (a w₀) (b w₀) :=
            ⟨by dsimp [m]; linarith, by dsimp [m]; linarith [min_le_left (b w₀) (b w)]⟩
          have hm2 : m ∈ Ioo (a w) (b w) :=
            ⟨by dsimp [m]; linarith, by dsimp [m]; linarith [min_le_right (b w₀) (b w)]⟩
          exact disjoint_left.mp (hopen w₀ (hGF hw₀G) w (hG'_sub hw) hne) hm1 hm2
        have htouch_unique : ∀ u ∈ G', ∀ v ∈ G', a u = b w₀ → a v = b w₀ → u = v :=
          fun u hu v hv hau hav ↦ by
            by_contra huv
            let m : ℝ := (b w₀ + min (b u) (b v)) / 2
            have hbu : b w₀ < b u := hau ▸ hab u (hG'_sub hu)
            have hbv : b w₀ < b v := hav ▸ hab v (hG'_sub hv)
            have hmin : b w₀ < min (b u) (b v) := lt_min hbu hbv
            have hm1 : m ∈ Ioo (a u) (b u) :=
              ⟨by dsimp [m]; linarith, by dsimp [m]; linarith [min_le_left (b u) (b v)]⟩
            have hm2 : m ∈ Ioo (a v) (b v) :=
              ⟨by dsimp [m]; linarith, by dsimp [m]; linarith [min_le_right (b u) (b v)]⟩
            exact disjoint_left.mp (hopen u (hG'_sub hu) v (hG'_sub hv) huv) hm1 hm2
        have hdisj_of_lt : ∀ w ∈ G', b w₀ < a w →
            Disjoint (Icc (a w₀) (b w₀)) (Icc (a w) (b w)) := fun w _ hlt ↦
          disjoint_left.mpr fun z hz1 hz2 ↦ by linarith [hz1.2, hz2.1]
        by_cases htouchA : ∃ u ∈ A', a u = b w₀
        · obtain ⟨u₀, hu₀A, hu₀_eq⟩ := htouchA
          have hnoB : ∀ v ∈ B' \ {u₀}, b w₀ < a v := fun v hv ↦ by
            have hvG' : v ∈ G' := hB'G (Finset.mem_sdiff.mp hv).1
            refine lt_of_le_of_ne (hb_le v hvG') fun heq ↦ ?_
            exact Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hv).2
              (htouch_unique v hvG' u₀ (hA'G hu₀A) heq.symm hu₀_eq)
          let B'' : Finset α := B' \ {u₀}
          refine ⟨A', insert w₀ B'', hA'G.trans (Finset.erase_subset _ _),
            Finset.insert_subset hw₀G ((Finset.sdiff_subset).trans
              (hB'G.trans (Finset.erase_subset _ _))),
            fun x hx ↦ ?_, hdisjA', fun u hu v hv huv ↦ ?_⟩
          · by_cases hxw : x = w₀
            · subst hxw; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
            · by_cases hxu : x = u₀
              · subst hxu; exact Finset.mem_union_left _ hu₀A
              · rcases Finset.mem_union.mp (hcov' (Finset.mem_erase.mpr ⟨hxw, hx⟩)) with hxA | hxB
                · exact Finset.mem_union_left _ hxA
                · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
                    (Finset.mem_sdiff.mpr ⟨hxB, Finset.notMem_singleton.mpr hxu⟩))
          · rcases Finset.mem_insert.mp hu with rfl | hu'
            · rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact (huv rfl).elim
              · exact hdisj_of_lt v (hB'G (Finset.sdiff_subset hv')) (hnoB v hv')
            · rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact (hdisj_of_lt u (hB'G (Finset.sdiff_subset hu')) (hnoB u hu')).symm
              · exact hdisjB' u (Finset.sdiff_subset hu') v (Finset.sdiff_subset hv') huv
        · push Not at htouchA
          have hnoA : ∀ u ∈ A', b w₀ < a u := fun u hu ↦
            lt_of_le_of_ne (hb_le u (hA'G hu)) fun heq ↦ htouchA u hu heq.symm
          refine ⟨insert w₀ A', B',
            Finset.insert_subset hw₀G (hA'G.trans (Finset.erase_subset _ _)),
            hB'G.trans (Finset.erase_subset _ _), fun x hx ↦ ?_, fun u hu v hv huv ↦ ?_, hdisjB'⟩
          · by_cases hxw : x = w₀
            · subst hxw; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
            · rcases Finset.mem_union.mp (hcov' (Finset.mem_erase.mpr ⟨hxw, hx⟩)) with hxA | hxB
              · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxA)
              · exact Finset.mem_union_right _ hxB
          · rcases Finset.mem_insert.mp hu with rfl | hu'
            · rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact (huv rfl).elim
              · exact hdisj_of_lt v (hA'G hv') (hnoA v hv')
            · rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact (hdisj_of_lt u (hA'G hu') (hnoA u hu')).symm
              · exact hdisjA' u hu' v hv' huv
  exact haux F.card F rfl Subset.rfl

/-- Extraction of a finite pairwise-closed-disjoint collection of `m`-fold jump words with
`s`-dimensional diameter sum exceeding `2 * C ^ s` whenever `0 < s < dimH A` for some
`A ⊆ jumpLimitSet φ ∩ Icc 0 1`. -/
theorem exists_disjoint_jumpConcat_finset {ι : Type*} {φ : ι → ℝ → ℝ}
    (h : IsParabolicIFS φ (Icc 0 1)) (hd1 : pifsDistortion φ (Icc 0 1) 1 < ⊤)
    {C ρ : ℝ} (hC : 1 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hb_le : ∀ b, IsJumpWord φ b → ∀ x ∈ Icc 0 1, |deriv (wordMap φ b) x| ≤ ρ)
    (hbd_jc : ∀ {m : ℕ} {w : Word ι}, 1 ≤ m → JumpConcat φ m w →
      ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |deriv (wordMap φ w) x| ≤ C * |deriv (wordMap φ w) y|)
    {A : Set ℝ} (hA_sub : A ⊆ jumpLimitSet φ ∩ Icc 0 1)
    {s : ℝ} (hs0 : 0 < s) (hs_lt : ENNReal.ofReal s < dimH A) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ F' : Finset (Word ι), 2 ≤ F'.card ∧
      (∀ w ∈ F', JumpConcat φ m w) ∧
      (∀ u ∈ F', ∀ v ∈ F', u ≠ v → Disjoint (ifsCell φ (Icc 0 1) u) (ifsCell φ (Icc 0 1) v)) ∧
      2 * C ^ s < ∑ w ∈ F', diam (ifsCell φ (Icc 0 1) w) ^ s := by
  classical
  have _ : Countable ι := h.countable_index
  obtain ⟨hne0, _⟩ := deriv_ne_zero_of_pifsDistortion_one_lt_top hd1
  have hdim_ne_top : dimH A ≠ ⊤ :=
    ((dimH_le_one _).trans_lt ENNReal.one_lt_top).ne
  have hs_lt' : s < (dimH A).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal hs0.le hdim_ne_top).mp hs_lt
  let s' : ℝ := (s + (dimH A).toReal) / 2
  have hss' : s < s' := by dsimp [s']; linarith
  have hs'0 : 0 < s' := hs0.trans hss'
  have hs'_lt : ENNReal.ofReal s' < dimH A :=
    (ENNReal.ofReal_lt_iff_lt_toReal hs'0.le hdim_ne_top).mpr (by dsimp [s']; linarith)
  have hdiam_pow_le : ∀ {m : ℕ} {w : Word ι}, JumpConcat φ m w →
      diam (ifsCell φ (Icc 0 1) w) ≤ ρ ^ m := fun {m w} hw ↦ by
    refine diam_le_of_forall_dist_le (pow_nonneg hρ0.le m) fun a ha b hb ↦ ?_
    rcases (ifsCell_def φ (Icc 0 1) w ▸ ha) with ⟨u, hu, rfl⟩
    rcases (ifsCell_def φ (Icc 0 1) w ▸ hb) with ⟨v, hv, rfl⟩
    rw [Real.dist_eq]
    exact (abs_sub_image_le_of_abs_deriv_le (convex_Icc 0 1)
      (fun z hz ↦ (wordMap_differentiableAt_and_ne_zero h.toIsIntervalIFS hne0 w hz).1)
      (fun z hz ↦ jumpConcat_deriv_pow_le h.toIsIntervalIFS hρ0.le hb_le hne0 hw hz) hu hv).trans
      (mul_le_of_le_one_right (pow_nonneg hρ0.le m)
        (abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩))
  have hex_large_m : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ 1 ≤ m ∧
      1 < ∑' w : {w : Word ι // JumpConcat φ m w},
        ediam (ifsCell φ (Icc 0 1) w.1) ^ s' := fun N ↦ by
    by_contra hall; push Not at hall
    let K : ℕ := max N 1
    have hle_dim : dimH A ≤ ENNReal.ofReal s' := by
      refine dimH_le_of_forall_ediam_le_tsum (X := ℝ) (ι := fun n ↦
        {w : Word ι // JumpConcat φ (n + K) w}) hs'0.le
        (r := fun n ↦ ENNReal.ofReal (ρ ^ (n + K))) ?_
        (fun n w ↦ ifsCell φ (Icc 0 1) w.1) ENNReal.one_ne_top ?_ ?_ ?_
      · rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp (tendsto_add_atTop_nat K))
      · intro n w
        rw [← ENNReal.ofReal_toReal (h.isCompact_ifsCell w.1).isBounded.ediam_ne_top]
        exact ENNReal.ofReal_le_ofReal (hdiam_pow_le w.2)
      · intro n x hx
        have hmem := (hA_sub hx).1
        rw [jumpLimitSet_def] at hmem
        exact mem_iInter₂.mp hmem (n + K) (by have := le_max_right N 1; omega)
      · intro n
        exact hall (n + K) ((le_max_left N 1).trans (Nat.le_add_left K n))
          (by have := le_max_right N 1; omega)
    exact hs'_lt.not_ge hle_dim
  have htend_zero : Tendsto (fun m : ℕ ↦ (ρ ^ (s' - s)) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hρ0.le _)
      (Real.rpow_lt_one hρ0.le hρ1 (sub_pos.mpr hss'))
  let target : ℝ := 4 * C ^ s
  have htarget_pos : 0 < target := by positivity
  obtain ⟨N₁, hN₁⟩ := (htend_zero.eventually
    (gt_mem_nhds (inv_pos.mpr (lt_max_of_lt_left htarget_pos)))).exists
  obtain ⟨N₂, hN₂⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  obtain ⟨m, hmN, hm1, hsum_gt⟩ := hex_large_m (max N₁ N₂)
  have hρm_lt1 : ρ ^ m < 1 :=
    (pow_le_pow_of_le_one hρ0.le hρ1.le ((le_max_right N₁ N₂).trans hmN)).trans_lt hN₂
  have hpow_lt : (ρ ^ (s' - s)) ^ m < (max target 2)⁻¹ :=
    (pow_le_pow_of_le_one (Real.rpow_nonneg hρ0.le _)
      (Real.rpow_le_one hρ0.le hρ1.le (sub_nonneg.mpr hss'.le))
      ((le_max_left N₁ N₂).trans hmN)).trans_lt hN₁
  rw [tsum_eq_iSup_sum, lt_iSup_iff] at hsum_gt
  obtain ⟨G, hG_gt⟩ := hsum_gt
  let F : Finset (Word ι) := G.image Subtype.val
  have hF_jc : ∀ w ∈ F, JumpConcat φ m w := by
    intro w hw; obtain ⟨⟨w, hwc⟩, _, rfl⟩ := Finset.mem_image.mp hw; exact hwc
  have hG_sum_eq : (∑ x ∈ G, ediam (ifsCell φ (Icc 0 1) x.1) ^ s') =
      ENNReal.ofReal (∑ w ∈ F, diam (ifsCell φ (Icc 0 1) w) ^ s') := by
    rw [Finset.sum_image fun a _ b _ hab ↦ Subtype.ext hab,
      ENNReal.ofReal_sum_of_nonneg fun x _ ↦ Real.rpow_nonneg diam_nonneg s']
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← ENNReal.ofReal_toReal (h.isCompact_ifsCell x.1).isBounded.ediam_ne_top,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs'0.le, Metric.diam]
  rw [hG_sum_eq] at hG_gt
  have hsum_s' : 1 < ∑ w ∈ F, diam (ifsCell φ (Icc 0 1) w) ^ s' := by
    by_contra hle; push Not at hle
    exact hG_gt.not_ge ((ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_one)
  have hsum_s_rel : ∑ w ∈ F, diam (ifsCell φ (Icc 0 1) w) ^ s' ≤
      (ρ ^ (s' - s)) ^ m * ∑ w ∈ F, diam (ifsCell φ (Icc 0 1) w) ^ s := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hd_pos : 0 < diam (ifsCell φ (Icc 0 1) w) :=
      (diam_ifsCell_bounds_of_distortion h.toIsIntervalIFS hne0 hC w (hbd_jc hm1 (hF_jc w hw))).1
    have hd_le : diam (ifsCell φ (Icc 0 1) w) ≤ ρ ^ m := hdiam_pow_le (hF_jc w hw)
    have hrw1 : diam (ifsCell φ (Icc 0 1) w) ^ s' =
        diam (ifsCell φ (Icc 0 1) w) ^ (s' - s) * diam (ifsCell φ (Icc 0 1) w) ^ s := by
      rw [← Real.rpow_add hd_pos]; congr 1; ring
    have hrw2 : (ρ ^ (s' - s)) ^ m = (ρ ^ m) ^ (s' - s) := by
      rw [← Real.rpow_natCast (ρ ^ (s' - s)) m, ← Real.rpow_mul hρ0.le,
        ← Real.rpow_natCast ρ m, ← Real.rpow_mul hρ0.le, mul_comm]
    rw [hrw1, hrw2]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hd_pos.le hd_le (sub_nonneg.mpr hss'.le))
      (Real.rpow_nonneg hd_pos.le s)
  have hsum_F_gt : max target 2 < ∑ w ∈ F, diam (ifsCell φ (Icc 0 1) w) ^ s := by
    have hpos_sum : 0 < ∑ w ∈ F, diam (ifsCell φ (Icc 0 1) w) ^ s := by
      by_contra hle; push Not at hle
      have h0 : ∑ w ∈ F, diam (ifsCell φ (Icc 0 1) w) ^ s = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg diam_nonneg s)
      rw [h0, mul_zero] at hsum_s_rel
      linarith
    have h1 : 1 < (max target 2)⁻¹ * ∑ w ∈ F, diam (ifsCell φ (Icc 0 1) w) ^ s :=
      hsum_s'.trans_le (hsum_s_rel.trans (mul_le_mul_of_nonneg_right hpow_lt.le hpos_sum.le))
    have hmax_pos : 0 < max target 2 := lt_max_of_lt_right zero_lt_two
    calc max target 2 = max target 2 * 1 := (mul_one _).symm
      _ < max target 2 * ((max target 2)⁻¹ * ∑ w ∈ F, diam (ifsCell φ (Icc 0 1) w) ^ s) :=
          mul_lt_mul_of_pos_left h1 hmax_pos
      _ = ∑ w ∈ F, diam (ifsCell φ (Icc 0 1) w) ^ s := mul_inv_cancel_left₀ hmax_pos.ne' _
  let a : Word ι → ℝ := fun w ↦ (wordMap_endpoints_and_open_image h.toIsIntervalIFS hne0 w).choose
  let b : Word ι → ℝ := fun w ↦
    (wordMap_endpoints_and_open_image h.toIsIntervalIFS hne0 w).choose_spec.choose
  have hab_spec : ∀ w : Word ι, a w < b w ∧ ifsCell φ (Icc 0 1) w = Icc (a w) (b w) ∧
      wordMap φ w '' Ioo 0 1 = Ioo (a w) (b w) := fun w ↦
    (wordMap_endpoints_and_open_image h.toIsIntervalIFS hne0 w).choose_spec.choose_spec
  have hopen_disj : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → Disjoint (Ioo (a u) (b u)) (Ioo (a v) (b v)) :=
    fun u hu v hv huv ↦ by
      rw [← (hab_spec u).2.2, ← (hab_spec v).2.2]
      exact disjoint_open_image_of_not_prefix h hne0
        (fun hp ↦ huv (jumpConcat_prefix_free m (hF_jc u hu) (hF_jc v hv) hp))
        (fun hp ↦ huv (jumpConcat_prefix_free m (hF_jc v hv) (hF_jc u hu) hp).symm)
  obtain ⟨A, B, hAF, hBF, hcovAB, hdisjA, hdisjB⟩ :=
    exists_two_color_closed_disjoint F a b (fun w _ ↦ (hab_spec w).1) hopen_disj
  have hsum_AB : ∑ w ∈ F, diam (ifsCell φ (Icc 0 1) w) ^ s ≤
      (∑ w ∈ A, diam (ifsCell φ (Icc 0 1) w) ^ s) +
        ∑ w ∈ B, diam (ifsCell φ (Icc 0 1) w) ^ s := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w ↦ diam (ifsCell φ (Icc 0 1) w) ^ s)
      hcovAB fun w _ _ ↦ Real.rpow_nonneg (diam_nonneg (s := ifsCell φ (Icc 0 1) w)) s
    have h2 := Finset.sum_union_inter (s₁ := A) (s₂ := B)
      (f := fun w ↦ diam (ifsCell φ (Icc 0 1) w) ^ s)
    have h3 : 0 ≤ ∑ w ∈ A ∩ B, diam (ifsCell φ (Icc 0 1) w) ^ s :=
      Finset.sum_nonneg fun w _ ↦ Real.rpow_nonneg (diam_nonneg (s := ifsCell φ (Icc 0 1) w)) s
    linarith
  let F' : Finset (Word ι) :=
    if ∑ w ∈ A, diam (ifsCell φ (Icc 0 1) w) ^ s ≤ ∑ w ∈ B, diam (ifsCell φ (Icc 0 1) w) ^ s
    then B else A
  have hF'_sub : F' ⊆ F := by dsimp [F']; split_ifs <;> assumption
  have hF'_disj : ∀ u ∈ F', ∀ v ∈ F', u ≠ v →
      Disjoint (ifsCell φ (Icc 0 1) u) (ifsCell φ (Icc 0 1) v) := by
    intro u hu v hv huv
    rw [(hab_spec u).2.1, (hab_spec v).2.1]
    dsimp [F'] at hu hv; split_ifs at hu hv
    · exact hdisjB u hu v hv huv
    · exact hdisjA u hu v hv huv
  have hF'_sum : max (2 * C ^ s) 1 < ∑ w ∈ F', diam (ifsCell φ (Icc 0 1) w) ^ s := by
    have h2 : 2 * max (2 * C ^ s) 1 <
        (∑ w ∈ A, diam (ifsCell φ (Icc 0 1) w) ^ s) +
          ∑ w ∈ B, diam (ifsCell φ (Icc 0 1) w) ^ s := by
      have hmax_eq : 2 * max (2 * C ^ s) 1 = max target 2 := by
        dsimp [target]; rw [mul_max_of_nonneg _ _ zero_le_two, ← mul_assoc, mul_one]; norm_num
      linarith
    dsimp [F']; split_ifs with hle <;> linarith
  have hF'_card : 2 ≤ F'.card := by
    have hterm_lt1 : ∀ w ∈ F', diam (ifsCell φ (Icc 0 1) w) ^ s < 1 := fun w hw ↦
      Real.rpow_lt_one diam_nonneg
        ((hdiam_pow_le (hF_jc w (hF'_sub hw))).trans_lt hρm_lt1) hs0
    have h1_lt : 1 < ∑ w ∈ F', diam (ifsCell φ (Icc 0 1) w) ^ s :=
      (le_max_right _ _).trans_lt hF'_sum
    have hlt_card : ∑ w ∈ F', diam (ifsCell φ (Icc 0 1) w) ^ s ≤ F'.card := by
      calc ∑ w ∈ F', diam (ifsCell φ (Icc 0 1) w) ^ s
          ≤ ∑ _w ∈ F', (1 : ℝ) := Finset.sum_le_sum fun w hw ↦ (hterm_lt1 w hw).le
        _ = F'.card := by simp
    by_contra hlt2
    have hcard_le1 : (F'.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : F'.card ≤ 1)
    linarith
  exact ⟨m, hm1, F', hF'_card, fun w hw ↦ hF_jc w (hF'_sub hw), hF'_disj,
    (le_max_left _ _).trans_lt hF'_sum⟩

/-- Exponential growth `M * (Q * L + 1) < 2 ^ Q` for sufficiently large `Q ≥ 2`. -/
lemma pow_two_gt_mul_linear (L : ℕ) (M : ℝ) :
    ∃ Q : ℕ, 2 ≤ Q ∧ M * ((Q * L + 1 : ℕ) : ℝ) < (2 : ℝ) ^ Q := by
  have hsq : ∀ d : ℕ, ((d + 4 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (d + 4) := fun d ↦ by
    induction d with
    | zero => norm_num
    | succ d ih =>
        have hlin_d : 2 * ((d + 4 : ℕ) : ℝ) + 1 ≤ ((d + 4 : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        have hexp : (((d + 4) + 1 : ℕ) : ℝ) ^ 2 =
            ((d + 4 : ℕ) : ℝ) ^ 2 + (2 * ((d + 4 : ℕ) : ℝ) + 1) := by push_cast; ring
        rw [show d + 1 + 4 = (d + 4) + 1 by omega, hexp, pow_succ (2 : ℝ) (d + 4)]
        linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 1 * ((L + 1 : ℕ) : ℝ))
  let Q : ℕ := N + 4
  refine ⟨Q, by omega, ?_⟩
  have hQ_pos : (0 : ℝ) < Q := by positivity
  have hQL : ((Q * L + 1 : ℕ) : ℝ) ≤ (Q : ℝ) * ((L + 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
    push_cast; nlinarith
  have hlt_Q : max M 1 * ((L + 1 : ℕ) : ℝ) < Q :=
    hN.trans_le (by exact_mod_cast (Nat.le_add_right N 4))
  calc M * ((Q * L + 1 : ℕ) : ℝ)
      ≤ max M 1 * ((Q : ℝ) * ((L + 1 : ℕ) : ℝ)) :=
        (mul_le_mul_of_nonneg_right (le_max_left M 1) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hQL (zero_le_one.trans (le_max_right M 1)))
    _ = (Q : ℝ) * (max M 1 * ((L + 1 : ℕ) : ℝ)) := by ring
    _ < (Q : ℝ) * Q := mul_lt_mul_of_pos_left hlt_Q hQ_pos
    _ = ((N + 4 : ℕ) : ℝ) ^ 2 := by dsimp [Q]; ring
    _ ≤ (2 : ℝ) ^ Q := hsq N

/-- Left-to-right concatenation of a `Q`-tuple of words. -/
@[expose]
def wordConcatTuple {ι : Type*} : ∀ {Q : ℕ}, (Fin Q → Word ι) → Word ι
  | 0, _ => []
  | Q + 1, g => wordConcatTuple (fun r : Fin Q ↦ g r.castSucc) ++ g (Fin.last Q)

lemma wordConcatTuple_zero {ι : Type*} (g : Fin 0 → Word ι) : wordConcatTuple g = [] := by
  rfl

lemma wordConcatTuple_succ {ι : Type*} {Q : ℕ} (g : Fin (Q + 1) → Word ι) :
    wordConcatTuple g = wordConcatTuple (fun r : Fin Q ↦ g r.castSucc) ++ g (Fin.last Q) := by
  rfl

/-- Injectivity of `wordConcatTuple` on tuples drawn from a prefix-free word family. -/
lemma wordConcatTuple_injective {ι : Type*} {F : Finset (Word ι)}
    (hpf : ∀ u ∈ F, ∀ v ∈ F, u <+: v → u = v) :
    ∀ {Q : ℕ} {f g : Fin Q → Word ι}, (∀ r, f r ∈ F) → (∀ r, g r ∈ F) →
      wordConcatTuple f = wordConcatTuple g → f = g
  | 0, f, g, _, _, _ => funext fun r ↦ Fin.elim0 r
  | Q + 1, f, g, hf, hg, heq => by
      have hind : ∀ (k : ℕ) (u v : Fin k → Word ι), (∀ r, u r ∈ F) → (∀ r, v r ∈ F) →
          ∀ s t : Word ι, wordConcatTuple u ++ s = wordConcatTuple v ++ t → u = v := by
        intro k; induction k with
        | zero => intro _ _ _ _ _ _ _; exact funext fun r ↦ Fin.elim0 r
        | succ k ih =>
            intro u v hu hv s t hEq
            rw [wordConcatTuple_succ, wordConcatTuple_succ, List.append_assoc,
              List.append_assoc] at hEq
            have hinit := ih _ _ (fun r ↦ hu r.castSucc) (fun r ↦ hv r.castSucc) _ _ hEq
            rw [hinit] at hEq
            have hlast : u (Fin.last k) = v (Fin.last k) := by
              rcases List.append_eq_append_iff.mp (List.append_cancel_left hEq) with
                ⟨c, h1, _⟩ | ⟨c, h1, _⟩
              · exact hpf _ (hu _) _ (hv _) ⟨c, h1.symm⟩
              · exact (hpf _ (hv _) _ (hu _) ⟨c, h1.symm⟩).symm
            exact funext (Fin.lastCases hlast fun i ↦ congr_fun hinit i)
      exact hind (Q + 1) f g hf hg [] [] (by simpa using heq)

/-- Jump-concatenation structure, diameter lower bound, and pairwise closed-cell disjointness of
`wordConcatTuple` over a closed-disjoint jump-word family. -/
lemma wordConcatTuple_properties {ι : Type*} {φ : ι → ℝ → ℝ}
    (h : IsParabolicIFS φ (Icc 0 1)) (hne0 : ∀ i : ι, ∀ x ∈ Icc 0 1, deriv (φ i) x ≠ 0)
    {C : ℝ} (hC : 1 ≤ C) {m : ℕ} (hm1 : 1 ≤ m) {F' : Finset (Word ι)}
    (hF'_jc : ∀ w ∈ F', JumpConcat φ m w)
    (hF'_disj : ∀ u ∈ F', ∀ v ∈ F', u ≠ v →
      Disjoint (ifsCell φ (Icc 0 1) u) (ifsCell φ (Icc 0 1) v))
    (hbd_jc : ∀ {k : ℕ} {w : Word ι}, 1 ≤ k → JumpConcat φ k w →
      ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |deriv (wordMap φ w) x| ≤ C * |deriv (wordMap φ w) y|) :
    ∀ {Q : ℕ}, 1 ≤ Q → ∀ f : Fin Q → Word ι, (∀ r, f r ∈ F') →
      JumpConcat φ (Q * m) (wordConcatTuple f) ∧
        C ^ (- (Q : ℝ)) * (∏ r : Fin Q, diam (ifsCell φ (Icc 0 1) (f r))) ≤
          diam (ifsCell φ (Icc 0 1) (wordConcatTuple f)) ∧
        ∀ g : Fin Q → Word ι, (∀ r, g r ∈ F') → f ≠ g →
          Disjoint (ifsCell φ (Icc 0 1) (wordConcatTuple f))
            (ifsCell φ (Icc 0 1) (wordConcatTuple g)) := by
  have hinj_w : ∀ w : Word ι, InjOn (wordMap φ w) (Icc 0 1) := fun w x hx y hy hxy ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (wordMap φ w) hlt
        ((h.wordMap_continuousOn_X w).mono (Icc_subset_Icc hx.1 hy.2)) fun z hz ↦
          (wordMap_differentiableAt_and_ne_zero h.toIsIntervalIFS hne0 w
            ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩).1.differentiableWithinAt
      rw [hxy, sub_self, zero_div] at hξ_eq
      exact (wordMap_differentiableAt_and_ne_zero h.toIsIntervalIFS hne0 w
        ⟨hx.1.trans hξ.1.le, hξ.2.le.trans hy.2⟩).2 hξ_eq
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (wordMap φ w) hlt
        ((h.wordMap_continuousOn_X w).mono (Icc_subset_Icc hy.1 hx.2)) fun z hz ↦
          (wordMap_differentiableAt_and_ne_zero h.toIsIntervalIFS hne0 w
            ⟨hy.1.trans hz.1.le, hz.2.le.trans hx.2⟩).1.differentiableWithinAt
      rw [hxy, sub_self, zero_div] at hξ_eq
      exact (wordMap_differentiableAt_and_ne_zero h.toIsIntervalIFS hne0 w
        ⟨hy.1.trans hξ.1.le, hξ.2.le.trans hx.2⟩).2 hξ_eq
  have hC_pos : 0 < C := by linarith
  have hjc_all : ∀ {Q : ℕ} (f : Fin Q → Word ι), (∀ r, f r ∈ F') →
      JumpConcat φ (Q * m) (wordConcatTuple f) := by
    intro Q; induction Q with
    | zero => intro _ _; simpa [wordConcatTuple_zero] using JumpConcat.zero
    | succ Q ih =>
        intro f hf; rw [Nat.succ_mul, wordConcatTuple_succ]
        exact jumpConcat_append (ih (fun r ↦ f r.castSucc) fun r ↦ hf r.castSucc)
          (hF'_jc _ (hf (Fin.last Q)))
  have hprod_deriv : ∀ {Q : ℕ} (f : Fin Q → Word ι), (∀ r, f r ∈ F') →
      ∀ x ∈ Icc 0 1, C ^ (- (Q : ℝ)) * (∏ r : Fin Q, diam (ifsCell φ (Icc 0 1) (f r))) ≤
        |deriv (wordMap φ (wordConcatTuple f)) x| := by
    intro Q; induction Q with
    | zero => intro _ _ _ _; simp [wordConcatTuple_zero, wordMap_nil]
    | succ Q ih =>
        intro f hf x hx; rw [wordConcatTuple_succ]
        let u := wordConcatTuple (fun r : Fin Q ↦ f r.castSucc)
        let b := f (Fin.last Q)
        have hbx : wordMap φ b x ∈ Icc 0 1 := h.wordMap_mapsTo_X b hx
        have hdu := wordMap_differentiableAt_and_ne_zero h.toIsIntervalIFS hne0 u hbx
        have hdb := wordMap_differentiableAt_and_ne_zero h.toIsIntervalIFS hne0 b hx
        rw [wordMap_append, deriv_comp x hdu.1 hdb.1, abs_mul, Fin.prod_univ_castSucc,
          Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add hC_pos, Real.rpow_neg_one]
        have hb_ge : C⁻¹ * diam (ifsCell φ (Icc 0 1) b) ≤ |deriv (wordMap φ b) x| :=
          (inv_mul_le_iff₀ hC_pos).mpr ((diam_ifsCell_bounds_of_distortion h.toIsIntervalIFS hne0 hC
            b (hbd_jc hm1 (hF'_jc b (hf (Fin.last Q))))).2 x hx).2
        have hu_ge := ih (fun r ↦ f r.castSucc) (fun r ↦ hf r.castSucc) (wordMap φ b x) hbx
        calc C ^ (- (Q : ℝ)) * C⁻¹ *
              ((∏ i : Fin Q, diam (ifsCell φ (Icc 0 1) (f i.castSucc))) *
                diam (ifsCell φ (Icc 0 1) b))
            = (C ^ (- (Q : ℝ)) * ∏ i : Fin Q, diam (ifsCell φ (Icc 0 1) (f i.castSucc))) *
                (C⁻¹ * diam (ifsCell φ (Icc 0 1) b)) := by ring
          _ ≤ |deriv (wordMap φ u) (wordMap φ b x)| * |deriv (wordMap φ b) x| :=
              mul_le_mul hu_ge hb_ge (by positivity) (abs_nonneg _)
  have hdisj_all : ∀ {Q : ℕ} (f g : Fin Q → Word ι), (∀ r, f r ∈ F') → (∀ r, g r ∈ F') →
      f ≠ g → Disjoint (ifsCell φ (Icc 0 1) (wordConcatTuple f))
        (ifsCell φ (Icc 0 1) (wordConcatTuple g)) := by
    intro Q; induction Q with
    | zero => intro _ _ _ _ hne; exact (hne (funext fun r ↦ Fin.elim0 r)).elim
    | succ Q ih =>
        intro f g hf hg hne; rw [wordConcatTuple_succ, wordConcatTuple_succ]
        let f' : Fin Q → Word ι := fun r ↦ f r.castSucc
        let g' : Fin Q → Word ι := fun r ↦ g r.castSucc
        by_cases hinit : f' = g'
        · have hlast_ne : f (Fin.last Q) ≠ g (Fin.last Q) := fun hlast ↦
            hne (funext (Fin.lastCases hlast fun i ↦ congr_fun hinit i))
          have hd_last := hF'_disj _ (hf _) _ (hg _) hlast_ne
          change (fun r : Fin Q ↦ f r.castSucc) = (fun r : Fin Q ↦ g r.castSucc) at hinit
          rw [ifsCell_def, ifsCell_def, wordMap_append, wordMap_append, hinit, image_comp,
            image_comp, ← ifsCell_def, ← ifsCell_def]
          refine disjoint_left.mpr ?_
          rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyz⟩
          have hxy : x = y := hinj_w (wordConcatTuple fun r : Fin Q ↦ g r.castSucc)
            ((h.wordMap_mapsTo_X _).image_subset (ifsCell_def φ (Icc 0 1) _ ▸ hx))
            ((h.wordMap_mapsTo_X _).image_subset (ifsCell_def φ (Icc 0 1) _ ▸ hy)) hyz.symm
          exact disjoint_left.mp hd_last hx (hxy ▸ hy)
        · have hd_init := ih f' g' (fun r ↦ hf r.castSucc) (fun r ↦ hg r.castSucc) hinit
          have hsub : ∀ u v, ifsCell φ (Icc 0 1) (u ++ v) ⊆ ifsCell φ (Icc 0 1) u := fun u v ↦ by
            rw [ifsCell_def, ifsCell_def, wordMap_append, image_comp]
            exact image_mono (h.wordMap_mapsTo_X _).image_subset
          exact hd_init.mono (hsub _ _) (hsub _ _)
  intro Q _ f hf
  refine ⟨hjc_all f hf, ?_, fun g hg hne ↦ hdisj_all f g hf hg hne⟩
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (wordMap φ (wordConcatTuple f)) zero_lt_one
    (h.wordMap_continuousOn_X _) fun z hz ↦
      (wordMap_differentiableAt_and_ne_zero h.toIsIntervalIFS hne0 _
        (Ioo_subset_Icc_self hz)).1.differentiableWithinAt
  have hslope : |deriv (wordMap φ (wordConcatTuple f)) ξ| ≤
      diam (ifsCell φ (Icc 0 1) (wordConcatTuple f)) := by
    have h1 : |wordMap φ (wordConcatTuple f) 1 - wordMap φ (wordConcatTuple f) 0| =
        |deriv (wordMap φ (wordConcatTuple f)) ξ| := by rw [hξ_eq]; simp
    rw [← h1, ← Real.dist_eq]
    exact dist_le_diam_of_mem (h.isCompact_ifsCell _).isBounded
      (by rw [ifsCell_def]; exact mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩)
      (by rw [ifsCell_def]; exact mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩)
  exact (hprod_deriv f hf ξ (Ioo_subset_Icc_self hξ)).trans hslope

end JumpWords

end PaperLib.Dynamics
