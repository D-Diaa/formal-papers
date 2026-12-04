module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Normed.HomogeneousPoly.Derivative
import PaperLib.Analysis.Sobolev.CubeMorrey
import PaperLib.Geometry.Manifold.BundleJet.SymModel
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Convex.Measure
import Mathlib.Data.Finsupp.Multiset
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Bramble--Hilbert Polynomial Approximation Estimates in $W^{k,2}$

Bramble--Hilbert polynomial approximation bounds in the supercritical Sobolev regime $d < 2k$
under standard Lean axioms, giving pointwise $L^\infty$ error bounds in terms of order-$k$ $L^2$
derivative seminorms on compact convex bodies, closed balls, closed cubes, and coordinate
rectangles.

## Main declarations

* `Sobolev.ballAveragedTaylorPoly`, `Sobolev.ballAveragedTaylorPoly_def`,
  `Sobolev.ballAveragedTaylorPoly_apply`, `Sobolev.ballAveragedTaylorPoly_zero`,
  `Sobolev.ballAveragedTaylorPoly_const`: the ball-averaged Taylor polynomial of degree $< k$.
* `Sobolev.contDiff_ballAveragedTaylorPoly`,
  `Sobolev.iteratedFDeriv_ballAveragedTaylorPoly_eq_zero`,
  `Sobolev.iteratedFDeriv_ballAveragedTaylorPoly_of_lt`: smoothness and derivative identities.
* `Sobolev.exists_mvPolynomial_ballAveragedTaylorPoly_pi`,
  `Sobolev.exists_mvPolynomial_ballAveragedTaylorPoly_euclideanSpace`: multivariate polynomial
  realization of real-valued ball-averaged Taylor polynomials.
* `Sobolev.brambleHilbert_of_isCompact_convex`, `Sobolev.brambleHilbert_closedBall`,
  `Sobolev.brambleHilbert_closedBall_mvPolynomial`: Bramble--Hilbert estimates on compact convex
  bodies and closed balls with scale-optimal exponent $h^{k - d/2}$.
* `Sobolev.brambleHilbert_rectangle_pi`, `Sobolev.brambleHilbert_rectangle_pi_mvPolynomial`,
  `Sobolev.brambleHilbert_rectangle_euclideanSpace`, `Sobolev.brambleHilbert_cube_euclideanSpace`,
  `Sobolev.brambleHilbert_coordPartial_rectangle_pi`: uniform estimates on aspect-ratio-bounded
  rectangles and cubes, including coordinate partial-derivative form.
* `Sobolev.brambleHilbert_mvPolynomial_exact`,
  `Sobolev.brambleHilbert_unitInterval_linear_witness`, `Sobolev.not_exists_brambleHilbert_zero`:
  exact polynomial vanishing, positive $d=1$ witness, and $k=0$ sharpness counterexample.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Nat BigOperators ContDiff

namespace Sobolev

/-! ### Section 1: Ball-Averaged Taylor Polynomial and Basic Properties -/

private lemma measureReal_closedBall_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (z₀ : E) {r : ℝ} (hr : 0 < r) :
    0 < μ.real (closedBall z₀ r) :=
  ENNReal.toReal_pos ((isOpen_ball.measure_pos μ (nonempty_ball.2 hr)).trans_le
    (measure_mono ball_subset_closedBall)).ne' (isCompact_closedBall z₀ r).measure_lt_top.ne

section BallAveragedTaylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E]

/-- The ball-averaged Taylor polynomial of degree `< k` of `g : E → F` over `closedBall z₀ r`
with respect to a measure `μ`. -/
def ballAveragedTaylorPoly (k : ℕ) (μ : Measure E) (z₀ : E) (r : ℝ) (g : E → F) (x : E) : F :=
  (μ.real (closedBall z₀ r))⁻¹ • ∫ y in closedBall z₀ r,
    ∑ j ∈ Finset.range k, (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j g y (fun _ : Fin j ↦ x - y) ∂μ

/-- Definitional formula for `Sobolev.ballAveragedTaylorPoly`. -/
theorem ballAveragedTaylorPoly_def (k : ℕ) (μ : Measure E) (z₀ : E) (r : ℝ) (g : E → F) :
    ballAveragedTaylorPoly k μ z₀ r g = fun x ↦ (μ.real (closedBall z₀ r))⁻¹ •
      ∫ y in closedBall z₀ r, ∑ j ∈ Finset.range k,
        (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j g y (fun _ : Fin j ↦ x - y) ∂μ := by
  ext x; rw [ballAveragedTaylorPoly]

/-- Pointwise evaluation formula for `Sobolev.ballAveragedTaylorPoly`. -/
@[simp, grind =]
theorem ballAveragedTaylorPoly_apply (k : ℕ) (μ : Measure E) (z₀ : E) (r : ℝ) (g : E → F)
    (x : E) :
    ballAveragedTaylorPoly k μ z₀ r g x = (μ.real (closedBall z₀ r))⁻¹ •
      ∫ y in closedBall z₀ r, ∑ j ∈ Finset.range k,
        (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j g y (fun _ : Fin j ↦ x - y) ∂μ := by
  rw [ballAveragedTaylorPoly]

/-- At order `k = 0`, the ball-averaged Taylor polynomial vanishes identically. -/
theorem ballAveragedTaylorPoly_zero (μ : Measure E) (z₀ : E) (r : ℝ) (g : E → F)
    (x : E) : ballAveragedTaylorPoly 0 μ z₀ r g x = 0 := by simp [ballAveragedTaylorPoly]

/-- For `1 ≤ k` and a positive-radius ball under a finite-dimensional Haar measure, the
ball-averaged Taylor polynomial reproduces constant functions identically. -/
theorem ballAveragedTaylorPoly_const [FiniteDimensional ℝ E] [CompleteSpace F]
    {μ : Measure E} [μ.IsAddHaarMeasure] {k : ℕ} (hk : 1 ≤ k) (z₀ : E) {r : ℝ} (hr : 0 < r)
    (c : F) (x : E) :
    ballAveragedTaylorPoly k μ z₀ r (fun _ : E ↦ c) x = c := by
  have hB := measureReal_closedBall_pos μ z₀ hr
  have hsum (y : E) : (∑ j ∈ Finset.range k, (j ! : ℝ)⁻¹ •
      iteratedFDeriv ℝ j (fun _ : E ↦ c) y (fun _ : Fin j ↦ x - y)) = c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hk), Finset.sum_eq_zero fun j hj ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_erase.1 hj).1
      simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)], add_zero]; simp
  rw [ballAveragedTaylorPoly_apply]; simp_rw [hsum]
  rw [setIntegral_const, smul_smul, inv_mul_cancel₀ hB.ne', one_smul]

end BallAveragedTaylor

/-! ### Section 2: Multilinear Binomial Expansion, Continuity, and Derivative Identities -/

section TaylorAlgebra

section TaylorPrivate

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

private theorem continuousMultilinear_map_sum_add {l : ℕ} (A : E [×l]→L[ℝ] F) (x z : E) :
    A (fun _ : Fin l ↦ x + z) = ∑ S : Finset (Fin l), A (fun r ↦ if r ∈ S then x else z) := by
  rw [show (fun _ : Fin l ↦ x + z) = fun _ ↦ ∑ b : Bool, if b then x else z by funext _; simp]
  change A.toMultilinearMap _ = _; rw [A.toMultilinearMap.map_sum]
  let e : (Fin l → Bool) ≃ Finset (Fin l) := ⟨fun f ↦ Finset.univ.filter (f ·),
    fun S r ↦ decide (r ∈ S), fun f ↦ funext fun r ↦ by cases h : f r <;> simp [h],
    fun S ↦ by ext r; simp⟩
  exact Fintype.sum_equiv e _ _ fun f ↦
    congrArg A <| funext fun r ↦ by cases h : f r <;> simp [e, h]

private theorem continuousMultilinear_diag_add_of_symm {l : ℕ} (A : E [×l]→L[ℝ] F)
    (hsym : ∀ σ : Equiv.Perm (Fin l), A.domDomCongr σ = A) (x z : E) :
    A (fun _ : Fin l ↦ x + z) = ∑ s : Fin (l + 1), (Nat.choose l s.1 : ℝ) •
      (PaperLib.ContinuousMultilinearMap.curryConstLeft
        (Nat.le_of_lt_succ s.2) A z) (fun _ : Fin s.1 ↦ x) := by
  classical
  have hterm {s : ℕ} (hs : s ≤ l) (S : Finset (Fin l)) (hs_eq : S.card = s) :
      A (fun r ↦ if r ∈ S then x else z) =
        (PaperLib.ContinuousMultilinearMap.curryConstLeft hs A z) (fun _ : Fin s ↦ x) := by
    let eC := (Fintype.equivFinOfCardEq (show Fintype.card {r : Fin l // ¬ r ∈ S} = l - s by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hs_eq])).symm
    let τ : Fin ((l - s) + s) ≃ Fin l := finSumFinEquiv.symm.trans ((Equiv.sumCongr eC
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs_eq])).symm).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ S))))
    nth_rw 1 [← hsym ((finCongr (Nat.sub_add_cancel hs).symm).trans τ)]
    rw [ContinuousMultilinearMap.domDomCongr_apply,
      PaperLib.ContinuousMultilinearMap.curryConstLeft_apply]; congr 1; ext idx
    change (if τ (Fin.cast (Nat.sub_add_cancel hs).symm idx) ∈ S then x else z) =
      Fin.append (fun _ : Fin (l - s) ↦ z) (fun _ : Fin s ↦ x)
        (Fin.cast (Nat.sub_add_cancel hs).symm idx)
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) (Fin.cast (Nat.sub_add_cancel hs).symm idx)
    · rw [Fin.append_left]; split_ifs with h
      · exact absurd h (by simpa [τ] using (eC a).2)
      · rfl
    · rw [Fin.append_right]; split_ifs with h <;> first | rfl | exact absurd (by simp [τ]) h
  rw [continuousMultilinear_map_sum_add A x z, ← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.range (l + 1)) (g := Finset.card) (fun S _ ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le
        ((Finset.card_le_univ S).trans_eq (Fintype.card_fin l)))), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [show (Finset.univ.filter fun S : Finset (Fin l) ↦ S.card = s.1) =
      (Finset.univ : Finset (Fin l)).powersetCard s.1 from by ext S; simp,
    Finset.sum_congr rfl (fun S hS ↦ hterm (Nat.le_of_lt_succ s.2) S
      (Finset.mem_powersetCard.1 hS).2), Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]

private lemma iteratedFDeriv_eq_cast {n n' : ℕ} (h : n = n') (f : E → F) (y : E) (v : Fin n → E) :
    iteratedFDeriv ℝ n f y v = iteratedFDeriv ℝ n' f y (v ∘ Fin.cast h.symm) := by subst h; rfl

private lemma iteratedFDeriv_domDomCongr {U : Set E} (hU : IsOpen U) {g : E → F} {k l : ℕ}
    (hg : ContDiffOn ℝ k g U) (hl : l ≤ k) {y : E} (hy : y ∈ U) (σ : Equiv.Perm (Fin l)) :
    (iteratedFDeriv ℝ l g y).domDomCongr σ = iteratedFDeriv ℝ l g y :=
  ContinuousMultilinearMap.ext fun v ↦ PaperLib.Manifold.iteratedFDeriv_symmetric
    ((hg.contDiffAt (hU.mem_nhds hy)).of_le (by exact_mod_cast hl)) σ v

private lemma iteratedFDeriv_iteratedFDeriv_apply {U : Set E} (hU : IsOpen U) {g : E → F}
    {k m j : ℕ} (hg : ContDiffOn ℝ k g U) (hjm : j + m ≤ k) {y : E} (hy : y ∈ U)
    (u : Fin j → E) (w : Fin m → E) :
    iteratedFDeriv ℝ j (iteratedFDeriv ℝ m g) y u w =
      iteratedFDeriv ℝ (j + m) g y (Fin.append u w) := by
  induction j generalizing y with
  | zero =>
    rw [iteratedFDeriv_zero_apply, show Fin.append u w = w ∘ Fin.cast (Nat.zero_add m) from
      funext fun ⟨i, hi⟩ ↦ by simp [Fin.append, Fin.addCases],
      ← iteratedFDeriv_eq_cast (Nat.zero_add m).symm]
  | succ j ih =>
    have hcd z (hz : z ∈ U) : ContDiffAt ℝ (j + 1 + m) g z :=
      (hg.contDiffAt (hU.mem_nhds hz)).of_le (by exact_mod_cast hjm)
    have hdiff_j := ((hcd y hy).iteratedFDeriv_right (m := ((j + 1 : ℕ) : WithTop ℕ∞)) (i := m)
      (by norm_cast)).differentiableAt_iteratedFDeriv (by norm_cast; exact Nat.lt_succ_self j)
    rw [hdiff_j.iteratedFDeriv_succ_apply_left']
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) F w
    have hdiff := (differentiableAt_const (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E)
      (E [×m]→L[ℝ] F) (Fin.tail u))).clm_apply hdiff_j
    have hfderiv_L : fderiv ℝ (fun z ↦ iteratedFDeriv ℝ j (iteratedFDeriv ℝ m g) z (Fin.tail u))
        y (u 0) w = fderiv ℝ (L ∘ fun z ↦
          iteratedFDeriv ℝ j (iteratedFDeriv ℝ m g) z (Fin.tail u)) y (u 0) :=
      (congrArg (fun T ↦ T (u 0)) (L.hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv).symm
    have hev : (L ∘ fun z ↦ iteratedFDeriv ℝ j (iteratedFDeriv ℝ m g) z (Fin.tail u)) =ᶠ[𝓝 y]
        (fun z ↦ iteratedFDeriv ℝ (j + m) g z (Fin.append (Fin.tail u) w)) := by
      filter_upwards [hU.mem_nhds hy] with z hz; exact ih (by omega) hz (Fin.tail u)
    have hcons := ((hcd y hy).differentiableAt_iteratedFDeriv
      (by exact_mod_cast (by omega : j + m < j + 1 + m))).iteratedFDeriv_succ_apply_left'
      (m := Fin.cons (u 0) (Fin.append (Fin.tail u) w))
    simp only [Fin.cons_zero, Fin.tail_cons] at hcons
    rw [hfderiv_L, hev.fderiv_eq, ← hcons, iteratedFDeriv_eq_cast (Nat.succ_add j m).symm]
    congr 1; ext idx; refine Fin.addCases ?_ ?_ idx
    · refine Fin.cases (by simp [show Fin.cast (Nat.succ_add j m) (Fin.castAdd m 0) = 0 from rfl])
        fun a' ↦ by simp only [Function.comp_apply]; rw [show Fin.cast (Nat.succ_add j m)
        (Fin.castAdd m a'.succ) = (Fin.castAdd m a').succ from by ext; simp, Fin.cons_succ,
        Fin.append_left, Fin.append_left]; rfl
    · intro b; simp only [Function.comp_apply]
      rw [show Fin.cast (Nat.succ_add j m) (Fin.natAdd (j + 1) b) = Fin.succ (Fin.natAdd j b)
        from by ext; simp; omega, Fin.append_right, Fin.cons_succ, Fin.append_right]

private lemma append_const_left_apply {α : Type*} {a b n : ℕ} (h : a + b = n)
    (c : α) (v : Fin b → α) (i : Fin n) :
    (Fin.append (fun _ : Fin a ↦ c) v ∘ Fin.cast h.symm) i =
      if hi : i.1 < a then c else v ⟨i.1 - a, by have := i.2; omega⟩ := by
  simp only [Function.comp_apply]; split_ifs with hi
  · rw [show Fin.cast h.symm i = Fin.castAdd b ⟨i.1, hi⟩ from rfl, Fin.append_left]
  · rw [show Fin.cast h.symm i = Fin.natAdd a ⟨i.1 - a, by have := i.2; omega⟩ from
      by ext; dsimp; omega, Fin.append_right]

private lemma curryConstLeft_succ_eq {l s : ℕ} (hs : s ≤ l) (A : E [×l + 1]→L[ℝ] F) (z : E) :
    PaperLib.ContinuousMultilinearMap.curryConstLeft (Nat.le_succ_of_le hs) A z =
      PaperLib.ContinuousMultilinearMap.curryConstLeft hs (A.curryLeft z) z := by
  ext w; simp only [PaperLib.ContinuousMultilinearMap.curryConstLeft_apply,
    ContinuousMultilinearMap.curryLeft_apply]; congr 1
  ext idx; refine Fin.cases ?_ (fun i ↦ ?_) idx
  · simpa [Fin.cons_zero, show 0 < l + 1 - s by omega] using
      append_const_left_apply (Nat.sub_add_cancel (Nat.le_succ_of_le hs)) z w 0
  · rw [Fin.cons_succ, append_const_left_apply (Nat.sub_add_cancel (Nat.le_succ_of_le hs)),
      append_const_left_apply (Nat.sub_add_cancel hs)]
    simp only [Fin.val_succ]; split_ifs <;> first | rfl | omega | (congr 1; ext; dsimp; omega)

private lemma continuous_curryConstLeft_aux :
    ∀ (m : ℕ) {l s : ℕ} (hs : s ≤ l), l - s = m →
      Continuous (fun p : (E [×l]→L[ℝ] F) × E ↦
        PaperLib.ContinuousMultilinearMap.curryConstLeft hs p.1 p.2)
  | 0, l, s, hs, _ => by
    obtain rfl : s = l := by omega
    simpa [PaperLib.ContinuousMultilinearMap.curryConstLeft_self] using continuous_fst
  | m + 1, l, s, hs, _ => by
    obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    have hcont : Continuous (fun p : (E [×l'.succ]→L[ℝ] F) × E ↦ (p.1.curryLeft p.2, p.2)) :=
      (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin l'.succ ↦ E)
        F).continuous.comp continuous_fst).clm_apply continuous_snd).prodMk continuous_snd
    rw [show (fun p : (E [×l'.succ]→L[ℝ] F) × E ↦
        PaperLib.ContinuousMultilinearMap.curryConstLeft hs p.1 p.2) =
      fun p ↦ PaperLib.ContinuousMultilinearMap.curryConstLeft (by omega : s ≤ l')
        (p.1.curryLeft p.2) p.2 from
      funext fun p ↦ curryConstLeft_succ_eq (l := l') (s := s) (by omega) p.1 p.2]
    exact (continuous_curryConstLeft_aux m (by omega) (by omega)).comp hcont

private noncomputable def ballTaylorMoment [MeasurableSpace E] (μ : Measure E) (z₀ : E) (r : ℝ)
    (g : E → F) (l : ℕ) (s : Fin (l + 1)) : E [×s.1]→L[ℝ] F :=
  ∫ y in closedBall z₀ r, PaperLib.ContinuousMultilinearMap.curryConstLeft
    (Nat.le_of_lt_succ s.2) (iteratedFDeriv ℝ l g y) (-y) ∂μ

private lemma integrableOn_ballTaylorMoment [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {U : Set E} (hU : IsOpen U)
    {z₀ : E} {r : ℝ} (hB_sub : closedBall z₀ r ⊆ U) {g : E → F} {k : ℕ}
    (hg : ContDiffOn ℝ k g U) {l : ℕ} (hl : l < k) (s : Fin (l + 1)) :
    IntegrableOn (fun y ↦ PaperLib.ContinuousMultilinearMap.curryConstLeft
        (Nat.le_of_lt_succ s.2) (iteratedFDeriv ℝ l g y) (-y)) (closedBall z₀ r) μ :=
  ((continuous_curryConstLeft_aux (E := E) (F := F) (l - s.1) (Nat.le_of_lt_succ s.2)
    rfl).comp_continuousOn <| (((hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast hl.le)
    hU.uniqueDiffOn).congr fun _ hz ↦ (iteratedFDerivWithin_of_isOpen l hU hz).symm).mono
    hB_sub).prodMk continuous_neg.continuousOn).integrableOn_compact (isCompact_closedBall z₀ r)

private lemma ballAveragedTaylorPoly_eq_sum_moment [FiniteDimensional ℝ E] [CompleteSpace F]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {U : Set E}
    (hU : IsOpen U) {z₀ : E} {r : ℝ} (hB_sub : closedBall z₀ r ⊆ U) {g : E → F} {k : ℕ}
    (hg : ContDiffOn ℝ k g U) :
    ballAveragedTaylorPoly k μ z₀ r g = fun x ↦ (μ.real (closedBall z₀ r))⁻¹ •
      ∑ l ∈ Finset.range k, ∑ s : Fin (l + 1), ((l ! : ℝ)⁻¹ * (Nat.choose l s.1 : ℝ)) •
        ballTaylorMoment μ z₀ r g l s (fun _ : Fin s.1 ↦ x) := by
  ext x
  have hint_c l (hl : l ∈ Finset.range k) s :=
    integrableOn_ballTaylorMoment μ hU hB_sub hg (Finset.mem_range.1 hl) s
  have hint_t l (hl : l ∈ Finset.range k) (s : Fin (l + 1)) : IntegrableOn (fun y ↦
      ((l ! : ℝ)⁻¹ * (Nat.choose l s.1 : ℝ)) •
        (PaperLib.ContinuousMultilinearMap.curryConstLeft (Nat.le_of_lt_succ s.2)
          (iteratedFDeriv ℝ l g y) (-y)) (fun _ : Fin s.1 ↦ x)) (closedBall z₀ r) μ :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin s.1 ↦ E) F _).integrable_comp
      (hint_c l hl s)).smul _
  have hcongr : Set.EqOn (fun y ↦ ∑ j ∈ Finset.range k, (j ! : ℝ)⁻¹ •
        iteratedFDeriv ℝ j g y (fun _ : Fin j ↦ x - y))
      (fun y ↦ ∑ l ∈ Finset.range k, ∑ s : Fin (l + 1), ((l ! : ℝ)⁻¹ * (Nat.choose l s.1 : ℝ)) •
        (PaperLib.ContinuousMultilinearMap.curryConstLeft (Nat.le_of_lt_succ s.2)
          (iteratedFDeriv ℝ l g y) (-y)) (fun _ : Fin s.1 ↦ x)) (closedBall z₀ r) := fun y hy ↦
    Finset.sum_congr rfl fun l hl ↦ by
      rw [show (fun _ : Fin l ↦ x - y) = fun _ ↦ x + -y from funext fun _ ↦ sub_eq_add_neg _ _,
        continuousMultilinear_diag_add_of_symm (iteratedFDeriv ℝ l g y)
          (iteratedFDeriv_domDomCongr hU hg (Finset.mem_range.1 hl).le (hB_sub hy)) x (-y),
        Finset.smul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul]
  rw [ballAveragedTaylorPoly_apply, setIntegral_congr_fun measurableSet_closedBall hcongr,
    integral_finsetSum (Finset.range k) fun l hl ↦ integrable_finsetSum _ fun s _ ↦ hint_t l hl s]
  refine congrArg _ <| Finset.sum_congr rfl fun l hl ↦ ?_
  rw [integral_finsetSum Finset.univ fun s _ ↦ hint_t l hl s]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [integral_smul]
    exact congrArg _ <| (ContinuousMultilinearMap.apply ℝ (fun _ : Fin s.1 ↦ E) F
      (fun _ : Fin s.1 ↦ x)).integral_comp_comm (hint_c l hl s)

private lemma continuousMultilinear_diag_contDiff {s : ℕ} (A : E [×s]→L[ℝ] F)
    (n : WithTop ℕ∞) : ContDiff ℝ n (fun z : E ↦ A (fun _ : Fin s ↦ z)) :=
  A.contDiff.comp (contDiff_pi.2 fun _ ↦ contDiff_id)

end TaylorPrivate

/-- Smoothness (`ContDiff ℝ ⊤`) of the ball-averaged Taylor polynomial `ballAveragedTaylorPoly`
when `g` is `C^k` on an open neighborhood `U` of `closedBall z₀ r`. -/
theorem contDiff_ballAveragedTaylorPoly {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {U : Set E} (hU : IsOpen U) {z₀ : E} {r : ℝ} (hB_sub : closedBall z₀ r ⊆ U)
    {g : E → F} {k : ℕ} (hg : ContDiffOn ℝ k g U) :
    ContDiff ℝ ⊤ (ballAveragedTaylorPoly k μ z₀ r g) := by
  rw [ballAveragedTaylorPoly_eq_sum_moment μ hU hB_sub hg]
  exact ContDiff.smul contDiff_const <| ContDiff.sum fun _ _ ↦ ContDiff.sum fun _ _ ↦
    ContDiff.smul contDiff_const (continuousMultilinear_diag_contDiff _ _)

/-- Every `k`-th order iterated Fréchet derivative of `ballAveragedTaylorPoly k μ z₀ r g`
vanishes identically. -/
theorem iteratedFDeriv_ballAveragedTaylorPoly_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {U : Set E} (hU : IsOpen U) {z₀ : E} {r : ℝ} (hB_sub : closedBall z₀ r ⊆ U)
    {g : E → F} {k : ℕ} (hg : ContDiffOn ℝ k g U) (x : E) :
    iteratedFDeriv ℝ k (ballAveragedTaylorPoly k μ z₀ r g) x = 0 := by
  have hdiag l (s : Fin (l + 1)) : ContDiff ℝ k (fun z : E ↦
      ((l ! : ℝ)⁻¹ * (Nat.choose l s.1 : ℝ)) • ballTaylorMoment μ z₀ r g l s (fun _ ↦ z)) :=
    ContDiff.smul contDiff_const (continuousMultilinear_diag_contDiff _ _)
  rw [ballAveragedTaylorPoly_eq_sum_moment μ hU hB_sub hg, iteratedFDeriv_const_smul_apply'
      ((ContDiff.sum fun l _ ↦ ContDiff.sum fun s _ ↦ hdiag l s).contDiffAt),
    iteratedFDeriv_fun_sum_apply fun l _ ↦ (ContDiff.sum fun s _ ↦ hdiag l s).contDiffAt,
    Finset.sum_eq_zero (fun l hl ↦ by
      rw [iteratedFDeriv_fun_sum_apply fun s _ ↦ (hdiag l s).contDiffAt]
      exact Finset.sum_eq_zero fun s _ ↦ by
        rw [iteratedFDeriv_const_smul_apply' (continuousMultilinear_diag_contDiff _ _).contDiffAt,
          PaperLib.ContinuousMultilinearMap.iteratedFDeriv_diag_eq_zero_of_lt
            (lt_of_le_of_lt (Nat.le_of_lt_succ s.2) (Finset.mem_range.1 hl)) _ x, smul_zero]),
    smul_zero]

private lemma choose_mul_descFactorial_eq {j m r : ℕ} (hr : r ≤ j) :
    ((j + m)! : ℝ)⁻¹ * (Nat.choose (j + m) (r + m) : ℝ) * (Nat.descFactorial (r + m) m : ℝ) =
      (j ! : ℝ)⁻¹ * (Nat.choose j r : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : r + m ≤ j + m)
  rw [show j + m - (r + m) = j - r by omega] at h1
  have h2 := Nat.factorial_mul_descFactorial (by omega : m ≤ r + m)
  rw [show r + m - m = r by omega] at h2
  have hcast : (Nat.choose (j + m) (r + m) : ℝ) * (Nat.descFactorial (r + m) m : ℝ) * (j ! : ℝ) =
      ((j + m)! : ℝ) * (Nat.choose j r : ℝ) := by
    exact_mod_cast Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (j - r)))
      (by linear_combination j ! * h1 + Nat.choose (j + m) (r + m) * (j - r)! * j ! * h2 -
        (j + m)! * Nat.choose_mul_factorial_mul_factorial hr)
  field_simp [Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (j + m)),
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)]; linarith [hcast]

private lemma append_curryConstLeft_arg_eq {E : Type*} {j m r : ℕ} (hr : r ≤ j)
    (x neg_y : E) (w : Fin m → E) :
    Fin.append (Fin.append (fun _ : Fin (j - r) ↦ neg_y) (fun _ : Fin r ↦ x) ∘
        Fin.cast (Nat.sub_add_cancel hr).symm) w ∘ Fin.cast (Nat.add_comm j m).symm =
    Fin.append (fun _ : Fin (m + j - (m + r)) ↦ neg_y)
      (Fin.append (fun _ : Fin r ↦ x) w ∘ Fin.cast (by omega : m + r = r + m)) ∘
      Fin.cast (Nat.sub_add_cancel (by omega : m + r ≤ m + j)).symm := by
  ext ⟨i, hi⟩
  rw [append_const_left_apply (Nat.sub_add_cancel (by omega : m + r ≤ m + j)), Function.comp_apply]
  by_cases h2 : i < j
  · rw [show Fin.cast (Nat.add_comm j m).symm ⟨i, hi⟩ = Fin.castAdd m ⟨i, h2⟩ from rfl,
      Fin.append_left, append_const_left_apply (Nat.sub_add_cancel hr)]
    by_cases h1 : i < j - r
    · simp [h1, show i < m + j - (m + r) by omega]
    · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false
        (show ¬(i < m + j - (m + r)) by omega)), append_const_left_apply (by omega : r + m = m + r),
        dite_eq_left_of_eq_true (eq_true (show i - (m + j - (m + r)) < r by omega))]
  · rw [show Fin.cast (Nat.add_comm j m).symm ⟨i, hi⟩ = Fin.natAdd j ⟨i - j, by omega⟩ from
        by ext; dsimp; omega, Fin.append_right,
      dite_eq_right_of_eq_false (eq_false (show ¬(i < m + j - (m + r)) by omega)),
      append_const_left_apply (by omega : r + m = m + r),
      dite_eq_right_of_eq_false (eq_false (show ¬(i - (m + j - (m + r)) < r) by omega))]
    congr 1; ext; dsimp; omega

/-- **Derivative identity for the ball-averaged Taylor polynomial.** For any `m < k` and
`g ∈ C^k(U)` with `closedBall z₀ r ⊆ U`, the `m`-th iterated derivative of
`ballAveragedTaylorPoly k μ z₀ r g` equals the ball-averaged Taylor polynomial of degree
`< k - m` of `iteratedFDeriv ℝ m g`. -/
theorem iteratedFDeriv_ballAveragedTaylorPoly_of_lt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {U : Set E} (hU : IsOpen U) {z₀ : E} {r : ℝ} (hB_sub : closedBall z₀ r ⊆ U)
    {g : E → F} {k m : ℕ} (hg : ContDiffOn ℝ k g U) (hm : m < k) (x : E) (w : Fin m → E) :
    iteratedFDeriv ℝ m (ballAveragedTaylorPoly k μ z₀ r g) x w =
      (μ.real (closedBall z₀ r))⁻¹ •
        ∫ y in closedBall z₀ r,
          ∑ j ∈ Finset.range (k - m), (j ! : ℝ)⁻¹ •
            iteratedFDeriv ℝ j (iteratedFDeriv ℝ m g) y (fun _ : Fin j ↦ x - y) w ∂μ := by
  let B := closedBall z₀ r; let M := ballTaylorMoment μ z₀ r g
  have hint_c l (hl : l ∈ Finset.range k) s :=
    integrableOn_ballTaylorMoment μ hU hB_sub hg (Finset.mem_range.1 hl) s
  have hM_symm l (hl : l ∈ Finset.range k) (s : Fin (l + 1)) (τ : Equiv.Perm (Fin s.1)) :
      (M l s).domDomCongr τ = M l s := by
    let domCLM : (E [×s.1]→L[ℝ] F) →L[ℝ] (E [×s.1]→L[ℝ] F) := LinearMap.mkContinuous
      { toFun := (·.domDomCongr τ), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
      fun L ↦ (one_mul ‖L‖).symm ▸ ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg L) fun v ↦
        (L.le_opNorm _).trans_eq (by rw [Equiv.prod_comp τ (fun q ↦ ‖v q‖)])
    change domCLM (M l s) = M l s; dsimp only [M, ballTaylorMoment]
    rw [← domCLM.integral_comp_comm (hint_c l hl s)]
    exact setIntegral_congr_fun measurableSet_closedBall fun y hy ↦
      PaperLib.ContinuousMultilinearMap.curryConstLeft_domDomCongr (Nat.le_of_lt_succ s.2)
        (iteratedFDeriv_domDomCongr hU hg (Finset.mem_range.1 hl).le (hB_sub hy)) (-y) τ
  let diagTerm l (s : Fin (l + 1)) (z : E) : F :=
    ((l ! : ℝ)⁻¹ * (Nat.choose l s.1 : ℝ)) • (M l s) (fun _ : Fin s.1 ↦ z)
  have hdiag_cd l s : ContDiff ℝ m (diagTerm l s) :=
    ContDiff.smul contDiff_const (continuousMultilinear_diag_contDiff _ _)
  let rhsTerm j (r : Fin (j + 1)) (y : E) : F :=
    (PaperLib.ContinuousMultilinearMap.curryConstLeft (by omega : m + r.1 ≤ m + j)
      (iteratedFDeriv ℝ (m + j) g y) (-y))
      (Fin.append (fun _ : Fin r.1 ↦ x) w ∘ Fin.cast (by omega : m + r.1 = r.1 + m))
  rw [ballAveragedTaylorPoly_eq_sum_moment μ hU hB_sub hg, iteratedFDeriv_const_smul_apply'
      ((ContDiff.sum fun l _ ↦ ContDiff.sum fun s _ ↦ hdiag_cd l s).contDiffAt),
    iteratedFDeriv_fun_sum_apply fun l _ ↦ (ContDiff.sum fun s _ ↦ hdiag_cd l s).contDiffAt,
    smul_apply, sum_apply]
  have hlhs_split :
      (∑ l ∈ Finset.range k, iteratedFDeriv ℝ m (fun z ↦ ∑ s : Fin (l + 1), diagTerm l s z) x w) =
      ∑ j ∈ Finset.range (k - m), ∑ r : Fin (j + 1), ((j ! : ℝ)⁻¹ * (Nat.choose j r.1 : ℝ)) •
        ∫ y in B, rhsTerm j r y ∂μ := by
    conv_lhs => rw [show k = m + (k - m) by omega, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun l hl ↦ by
      rw [iteratedFDeriv_fun_sum_apply fun s _ ↦ (hdiag_cd l s).contDiffAt, sum_apply]
      exact Finset.sum_eq_zero fun s _ ↦ by
        rw [iteratedFDeriv_const_smul_apply' (continuousMultilinear_diag_contDiff _ _).contDiffAt,
          PaperLib.ContinuousMultilinearMap.iteratedFDeriv_diag_eq_zero_of_lt
            (lt_of_le_of_lt (Nat.le_of_lt_succ s.2) (Finset.mem_range.1 hl)) (M l s) x,
          smul_zero, zero_apply]), zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hmj : m + j ∈ Finset.range k :=
      Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega)
    rw [iteratedFDeriv_fun_sum_apply fun s _ ↦ (hdiag_cd (m + j) s).contDiffAt, sum_apply]
    let eSum := finSumFinEquiv.trans (finCongr (by omega : m + (j + 1) = m + j + 1))
    let term : Fin (m + j + 1) → F := fun s ↦ iteratedFDeriv ℝ m (diagTerm (m + j) s) x w
    have hsplit : (∑ s : Fin (m + j + 1), term s) =
        ∑ r : Fin (j + 1), term ⟨m + r.1, by omega⟩ := by
      rw [Fintype.sum_equiv eSum.symm term (fun t ↦ term (eSum t)) (fun _ ↦ by simp [term]),
        Fintype.sum_sum_type, Finset.sum_eq_zero (fun a _ ↦ by
          dsimp only [term, diagTerm]
          rw [iteratedFDeriv_const_smul_apply' (continuousMultilinear_diag_contDiff _ _).contDiffAt,
            PaperLib.ContinuousMultilinearMap.iteratedFDeriv_diag_eq_zero_of_lt
              (by simp [eSum]) _ x, smul_zero, zero_apply]), zero_add]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [show eSum (Sum.inr r) = ⟨m + r.1, by omega⟩ from by ext; simp [eSum]]
    change (∑ s : Fin (m + j + 1), term s) = _; rw [hsplit]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let s : Fin (m + j + 1) := ⟨m + r.1, by omega⟩; have hm_le : m ≤ s.1 := by simp [s]
    have hfac := choose_mul_descFactorial_eq (j := j) (m := m) (Nat.le_of_lt_succ r.2)
    rw [Nat.add_comm j m, Nat.add_comm r.1 m] at hfac
    have harg : Fin.append (fun _ : Fin (s.1 - m) ↦ x) w ∘
          Fin.cast (Nat.sub_add_cancel hm_le).symm =
        Fin.append (fun _ : Fin r.1 ↦ x) w ∘ Fin.cast (by omega : m + r.1 = r.1 + m) := by
      ext ⟨i, hi⟩; rw [append_const_left_apply (Nat.sub_add_cancel hm_le),
        append_const_left_apply (by omega : r.1 + m = m + r.1)]
      simp only [show s.1 - m = r.1 by dsimp [s]; omega]
    dsimp only [term, diagTerm]
    rw [iteratedFDeriv_const_smul_apply' (continuousMultilinear_diag_contDiff _ _).contDiffAt,
      PaperLib.ContinuousMultilinearMap.iteratedFDeriv_diag_of_symm hm_le (hM_symm _ hmj s) x,
      smul_apply, smul_apply, PaperLib.ContinuousMultilinearMap.curryConstLeft_apply,
      smul_smul, hfac, harg]
    exact congrArg _ ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin s.1 ↦ E) F
      _).integral_comp_comm (hint_c _ hmj s)).symm
  rw [hlhs_split]; congr 1
  have hrhs_congr : Set.EqOn (fun y ↦ ∑ j ∈ Finset.range (k - m), (j ! : ℝ)⁻¹ •
        iteratedFDeriv ℝ j (iteratedFDeriv ℝ m g) y (fun _ : Fin j ↦ x - y) w)
      (fun y ↦ ∑ j ∈ Finset.range (k - m), ∑ r : Fin (j + 1),
        ((j ! : ℝ)⁻¹ * (Nat.choose j r.1 : ℝ)) • rhsTerm j r y) B := fun y hy ↦
    Finset.sum_congr rfl fun j hj ↦ by
      have hcd_m := (hg.contDiffAt (hU.mem_nhds (hB_sub hy))).iteratedFDeriv_right
        (m := (j : WithTop ℕ∞)) (i := m) (by norm_cast; have := Finset.mem_range.1 hj; omega)
      rw [show (fun _ : Fin j ↦ x - y) = fun _ ↦ x + -y from funext fun _ ↦ sub_eq_add_neg _ _,
        continuousMultilinear_diag_add_of_symm _ (fun σ ↦ ContinuousMultilinearMap.ext fun v ↦
          PaperLib.Manifold.iteratedFDeriv_symmetric hcd_m σ v) x (-y), sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [smul_apply, smul_smul]; congr 1
      dsimp only [rhsTerm]; rw [PaperLib.ContinuousMultilinearMap.curryConstLeft_apply,
        iteratedFDeriv_iteratedFDeriv_apply hU hg
          (by have := Finset.mem_range.1 hj; omega) (hB_sub hy),
        PaperLib.ContinuousMultilinearMap.curryConstLeft_apply,
        iteratedFDeriv_eq_cast (Nat.add_comm j m)]
      exact congrArg (iteratedFDeriv ℝ (m + j) g y)
        (append_curryConstLeft_arg_eq (Nat.le_of_lt_succ r.2) x (-y) w)
  have hint_r j (hj : j ∈ Finset.range (k - m)) (r : Fin (j + 1)) : IntegrableOn (fun y ↦
      ((j ! : ℝ)⁻¹ * (Nat.choose j r.1 : ℝ)) • rhsTerm j r y) B μ :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + r.1) ↦ E) F _).integrable_comp
      (hint_c (m + j) (Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega))
        ⟨m + r.1, by omega⟩)).smul _
  rw [setIntegral_congr_fun measurableSet_closedBall hrhs_congr, integral_finsetSum
    (Finset.range (k - m)) fun j hj ↦ integrable_finsetSum _ fun r _ ↦ hint_r j hj r]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [integral_finsetSum Finset.univ fun r _ ↦ hint_r j hj r]
    exact Finset.sum_congr rfl fun r _ ↦ (integral_smul _ _).symm

end TaylorAlgebra

/-! ### Section 2b: Realization as Multivariate Polynomials -/

private lemma mvPolynomial_of_continuousMultilinear_diag {d s : ℕ}
    (A : (Fin d → ℝ) [×s]→L[ℝ] ℝ) : ∃ p : MvPolynomial (Fin d) ℝ,
      p.totalDegree ≤ s ∧ ∀ x : Fin d → ℝ, MvPolynomial.eval x p = A (fun _ : Fin s ↦ x) := by
  classical
  let p : MvPolynomial (Fin d) ℝ := ∑ α : Fin s → Fin d,
    MvPolynomial.C (A fun q ↦ Pi.single (α q) (1 : ℝ)) * ∏ q : Fin s, MvPolynomial.X (α q)
  refine ⟨p, MvPolynomial.totalDegree_finsetSum_le fun α _ ↦ (MvPolynomial.totalDegree_mul _ _
    ).trans (by rw [MvPolynomial.totalDegree_C, zero_add]; exact
      (MvPolynomial.totalDegree_finsetProd _ _).trans <| (Finset.sum_le_sum fun q _ ↦
        (MvPolynomial.totalDegree_X (R := ℝ) (α q)).le).trans_eq (by simp)), fun x ↦ ?_⟩
  simp only [p, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
  conv_rhs =>
    rw [show (fun _ : Fin s ↦ x) = fun _ : Fin s ↦ ∑ i : Fin d, x i • Pi.single i (1 : ℝ) from
      funext fun _ ↦ funext fun i ↦ by simp [Finset.sum_apply, Pi.single_apply]]
    change A.toMultilinearMap _; rw [A.toMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  change _ = A (fun q ↦ x (α q) • Pi.single (α q) (1 : ℝ))
  rw [A.map_smul_univ (fun q ↦ x (α q)) (fun q ↦ Pi.single (α q) (1 : ℝ)), smul_eq_mul, mul_comm]

private lemma exists_mvPolynomial_sum_curry {d k : ℕ} (hk : 1 ≤ k) (c₀ : ℝ)
    (M : ∀ l : ℕ, (s : Fin (l + 1)) → (Fin d → ℝ) [×s.1]→L[ℝ] ℝ) :
    ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree < k ∧ ∀ x : Fin d → ℝ, MvPolynomial.eval x p =
      c₀ • ∑ l ∈ Finset.range k, ∑ s : Fin (l + 1),
        ((l ! : ℝ)⁻¹ * (Nat.choose l s.1 : ℝ)) • (M l s) (fun _ : Fin s.1 ↦ x) := by
  classical
  choose q hq_deg hq_eval using fun l s ↦ mvPolynomial_of_continuousMultilinear_diag (M l s)
  refine ⟨MvPolynomial.C c₀ * ∑ l ∈ Finset.range k, ∑ s : Fin (l + 1),
    MvPolynomial.C ((l ! : ℝ)⁻¹ * (Nat.choose l s.1 : ℝ)) * q l s,
    (MvPolynomial.totalDegree_mul _ _).trans_lt ?_, fun x ↦ by
      simp only [map_mul, map_sum, MvPolynomial.eval_C, hq_eval, smul_eq_mul]⟩
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetSum_le (d := k - 1) fun l hl ↦
    MvPolynomial.totalDegree_finsetSum_le fun s _ ↦ (MvPolynomial.totalDegree_mul _ _).trans ?_
    ).trans_lt (Nat.sub_lt hk zero_lt_one)
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (hq_deg l s).trans (by have := Finset.mem_range.1 hl; have := s.2; omega)

/-- For `1 ≤ k`, a real-valued `ballAveragedTaylorPoly` on `Fin d → ℝ` is exact evaluation of a
multivariate polynomial `p : MvPolynomial (Fin d) ℝ` of total degree `< k`. -/
theorem exists_mvPolynomial_ballAveragedTaylorPoly_pi {d k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasureOnCompacts μ]
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {z₀ : Fin d → ℝ} {r : ℝ} (hB_sub : closedBall z₀ r ⊆ U)
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiffOn ℝ k g U) :
    ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree < k ∧
      ∀ x : Fin d → ℝ, MvPolynomial.eval x p = ballAveragedTaylorPoly k μ z₀ r g x := by
  obtain ⟨p, hdeg, heval⟩ := exists_mvPolynomial_sum_curry hk (μ.real (closedBall z₀ r))⁻¹
    (ballTaylorMoment μ z₀ r g)
  exact ⟨p, hdeg, fun x ↦ by rw [heval x, ballAveragedTaylorPoly_eq_sum_moment μ hU hB_sub hg]⟩

/-- For `1 ≤ k`, a real-valued `ballAveragedTaylorPoly` on `EuclideanSpace ℝ (Fin d)` is
evaluation at `x.ofLp` of a multivariate polynomial `p : MvPolynomial (Fin d) ℝ` of degree
`< k`. -/
theorem exists_mvPolynomial_ballAveragedTaylorPoly_euclideanSpace {d k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasureOnCompacts μ]
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {z₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hB_sub : closedBall z₀ r ⊆ U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ k g U) :
    ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree < k ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        MvPolynomial.eval x.ofLp p = ballAveragedTaylorPoly k μ z₀ r g x := by
  let eL := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  obtain ⟨p, hdeg, heval⟩ := exists_mvPolynomial_sum_curry hk (μ.real (closedBall z₀ r))⁻¹
    fun l s ↦ (ballTaylorMoment μ z₀ r g l s).compContinuousLinearMap fun _ ↦
      eL.symm.toContinuousLinearMap
  exact ⟨p, hdeg, fun x ↦ by
    rw [heval x.ofLp, ballAveragedTaylorPoly_eq_sum_moment μ hU hB_sub hg]; rfl⟩

/-! ### Section 3: Shared Helpers and L^2 Remainder Estimates on Compact Convex Domains -/

private lemma measurable_indicator_continuousOn_isOpen {E β : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] [Zero β] {U : Set E} (hU : IsOpen U) {H : E → β} (hH : ContinuousOn H U) :
    Measurable (U.indicator H) := by
  classical
  refine measurable_of_isOpen fun V hV ↦ ?_
  have hopen : IsOpen (Subtype.val '' ((fun w : U ↦ H w) ⁻¹' V)) := hU.isOpenMap_subtype_val _
    ((continuousOn_iff_continuous_domRestrict.1 hH).isOpen_preimage V hV)
  by_cases h0 : (0 : β) ∈ V
  · rw [show U.indicator H ⁻¹' V = Subtype.val '' ((fun w : U ↦ H w) ⁻¹' V) ∪ Uᶜ from by
      ext w; by_cases hw : w ∈ U <;> simp [hw, h0]]
    exact hopen.measurableSet.union hU.measurableSet.compl
  · rw [show U.indicator H ⁻¹' V = Subtype.val '' ((fun w : U ↦ H w) ⁻¹' V) from (by
      ext w; by_cases hw : w ∈ U <;> simp [hw, h0])]; exact hopen.measurableSet

section ConvexPrivate

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

private lemma one_le_of_cast_lt_two_mul {d k : ℕ} (hdim : (d : ℝ) < 2 * k) : 1 ≤ k := by
  by_contra hk0; have : k = 0 := (by omega); subst this; norm_num at hdim
  linarith [Nat.cast_nonneg (α := ℝ) d]

private lemma interior_ae_eq_of_convex [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E} (hK : Convex ℝ K) : interior K =ᵐ[μ] K :=
  ae_eq_set.2 ⟨by simp [sdiff_eq_empty.2 interior_subset],
    measure_mono_null (sdiff_subset_sdiff_left subset_closure) (hK.addHaar_frontier μ)⟩

private lemma integrableOn_iteratedFDeriv_sq [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty)
    {f : E → F} {k m : ℕ} (hf : ContDiffOn ℝ k f K) (hm : m ≤ k) :
    IntegrableOn (fun y ↦ ‖iteratedFDeriv ℝ m f y‖ ^ 2) K μ := by
  simpa only [Real.rpow_two] using TauCeti.integrableOn_norm_iteratedFDeriv_rpow_of_isCompact_convex
    (μ := μ) hK_comp hK_conv hK_int hf (p := (2 : ℝ)) hm (by norm_num)

private lemma continuousOn_iteratedFDeriv_interior {U : Set E} (hU : IsOpen U) {f : E → F} {k : ℕ}
    (hf : ContDiffOn ℝ k f U) : ContinuousOn (iteratedFDeriv ℝ k f) U :=
  (hf.continuousOn_iteratedFDerivWithin le_rfl hU.uniqueDiffOn).congr fun _ hy ↦
    (iteratedFDerivWithin_of_isOpen k hU hy).symm

private lemma continuousOn_iteratedFDeriv_iteratedFDeriv {U : Set E} (hU : IsOpen U) {f : E → F}
    {k j m : ℕ} (hf : ContDiffOn ℝ k f U) (hjm : j + m ≤ k) :
    ContinuousOn (iteratedFDeriv ℝ j (iteratedFDeriv ℝ m f)) U := fun z hz ↦
  (((hf.contDiffAt (hU.mem_nhds hz)).iteratedFDeriv_right (m := (j : WithTop ℕ∞)) (i := m)
    (by exact_mod_cast hjm)).iteratedFDeriv_right (m := 0) (i := j)
    (by simp)).continuousAt.continuousWithinAt

private lemma rect_isCompact_convex_interior {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    let R : Set (Fin d → ℝ) := Set.pi Set.univ fun i : Fin d ↦ Set.Icc (a i) (b i)
    IsCompact R ∧ Convex ℝ R ∧ (interior R).Nonempty :=
  ⟨isCompact_univ_pi fun _ ↦ isCompact_Icc, convex_pi fun _ _ ↦ convex_Icc _ _,
    ⟨fun i ↦ (a i + b i) / 2, mem_interior.2 ⟨Set.pi Set.univ fun i ↦ Ioo (a i) (b i),
      Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self, isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo,
      fun i _ ↦ ⟨by linarith [hab i], by linarith [hab i]⟩⟩⟩⟩

private lemma lintegral_sq_le_measure_mul {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g ν) : (∫⁻ a, g a ∂ν) ^ 2 ≤ ν univ * ∫⁻ a, g a ^ 2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (⟨by norm_num, by norm_num, by norm_num⟩ :
    (2 : ℝ).HolderConjugate 2) (f := g) (g := fun _ ↦ (1 : ℝ≥0∞)) hg aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have hsq := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hsq
  norm_num at hsq; exact hsq.trans_eq (mul_comm _ _)

private lemma setLIntegral_homothety_le [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (H : E → ℝ≥0∞) (S : Set E) {c : ℝ} (hc : 1 / 2 ≤ c)
    (x : E) :
    ∫⁻ w in S, H (AffineMap.homothety x c w) ∂μ ≤
      ENNReal.ofReal (2 ^ finrank ℝ E) * ∫⁻ u, H u ∂μ := by
  have hc_pos : 0 < c := by linarith
  have hpow : |(c ^ finrank ℝ E)⁻¹| ≤ (2 : ℝ) ^ finrank ℝ E := by
    rw [abs_of_nonneg (inv_nonneg.2 (pow_nonneg hc_pos.le _))]
    exact (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hc _)).trans_eq
      (by rw [← inv_pow]; norm_num)
  exact (setLIntegral_le_lintegral S _).trans <|
    (Measure.lintegral_comp_homothety μ H x hc_pos.ne').le.trans (by gcongr)

private lemma brambleHilbert_remainder_pointwise [FiniteDimensional ℝ E] [CompleteSpace F]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) {z₀ : E} {r : ℝ} (hr : 0 < r)
    (hB_sub : closedBall z₀ r ⊆ interior K) {k m : ℕ} (hm : m < k) {f : E → F}
    (hf : ContDiffOn ℝ k f K) {y : E} (hy : y ∈ interior K) :
    let B := closedBall z₀ r
    let H : E → ℝ := (interior K).indicator fun w ↦ ‖iteratedFDeriv ℝ k f w‖
    let C_rem : ℝ := ((k - m - 1)! : ℝ)⁻¹ * (Metric.diam K) ^ (k - m)
    (∀ z ∈ B, IntegrableOn (fun t : ℝ ↦ H (z + t • (y - z))) (Ioc 0 1) volume) ∧
      IntegrableOn (fun z ↦ ∫ t in Ioc (0 : ℝ) 1, H (z + t • (y - z))) B μ ∧
      ‖iteratedFDeriv ℝ m (f - ballAveragedTaylorPoly k μ z₀ r f) y‖ ≤
        (μ.real B)⁻¹ * C_rem * ∫ z in B, (∫ t in Ioc (0 : ℝ) 1, H (z + t • (y - z))) ∂μ := by
  intro B H C_rem; let n := k - m - 1; have hn1 : n + 1 = k - m := by omega
  have hB_top : μ B ≠ ⊤ := (isCompact_closedBall z₀ r).measure_lt_top.ne
  have hB_pos : 0 < μ.real B := measureReal_closedBall_pos μ z₀ hr
  have hfk_cont := continuousOn_iteratedFDeriv_interior isOpen_interior (hf.mono interior_subset)
  have hseg z (hz : z ∈ B) t (ht : t ∈ Icc (0 : ℝ) 1) : z + t • (y - z) ∈ interior K := by
    convert hK_conv.interior.segment_subset (hB_sub hz) hy
      ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, by ring, rfl⟩ using 1; module
  have hint_t z (hz : z ∈ B) :
      IntegrableOn (fun t : ℝ ↦ H (z + t • (y - z))) (Ioc 0 1) volume :=
    (((hfk_cont.norm.comp (by fun_prop) fun t ht ↦ hseg z hz t ht).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
      (fun t ht ↦ by simp [H, hseg z hz t (Ioc_subset_Icc_self ht)]) measurableSet_Ioc
  have hH_int : IntegrableOn (fun z ↦ ∫ t in Ioc (0 : ℝ) 1, H (z + t • (y - z))) B μ := by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ r).prod isCompact_Icc).bddAbove_image
      (hfk_cont.norm.comp (continuousOn_fst.add (continuousOn_snd.smul
        (continuousOn_const.sub continuousOn_fst))) fun ⟨z, t⟩ ⟨hz, ht⟩ ↦ hseg z hz t ht)
    refine IntegrableOn.of_bound hB_top.lt_top
      (((measurable_indicator_continuousOn_isOpen isOpen_interior hfk_cont.norm).comp
        (by fun_prop : Continuous fun p : E × ℝ ↦ p.1 + p.2 • (y - p.1)).measurable
        ).aestronglyMeasurable.integral_prod_right' (μ := μ.restrict B)
          (ν := volume.restrict (Ioc 0 1))) (max M 0)
      (ae_restrict_of_forall_mem measurableSet_closedBall fun z hz ↦
        (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on (hint_t z hz).norm
          (integrableOn_const (C := max M 0) (hs := by simp)) measurableSet_Ioc fun t ht ↦ by
            rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _),
              Set.indicator_of_mem (hseg z hz t (Ioc_subset_Icc_self ht))]
            exact (hM ⟨(z, t), ⟨hz, Ioc_subset_Icc_self ht⟩, rfl⟩).trans (le_max_left M 0)
          ).trans_eq (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le
            zero_le_one]; ring))
  refine ⟨hint_t, hH_int, ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ setIntegral_nonneg measurableSet_Ioc
      fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)) fun w ↦ ?_⟩
  have hP_cd := contDiff_ballAveragedTaylorPoly μ isOpen_interior hB_sub (hf.mono interior_subset)
  rw [iteratedFDeriv_sub_apply (((hf.mono interior_subset).contDiffAt (isOpen_interior.mem_nhds
    hy)).of_le (by exact_mod_cast hm.le)) (hP_cd.of_le le_top).contDiffAt, sub_apply,
    iteratedFDeriv_ballAveragedTaylorPoly_of_lt μ isOpen_interior hB_sub
      (hf.mono interior_subset) hm y w]
  let g_tay : E → F := fun z ↦ ∑ j ∈ Finset.range (k - m), (j ! : ℝ)⁻¹ •
    iteratedFDeriv ℝ j (iteratedFDeriv ℝ m f) z (fun _ : Fin j ↦ y - z) w
  have hg_tay_int : IntegrableOn g_tay B μ := (continuousOn_finsetSum (Finset.range (k - m))
    fun j hj ↦ ContinuousOn.smul continuousOn_const ((ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin m ↦ E) F w).continuous.comp_continuousOn (continuous_eval.comp_continuousOn
      ((continuousOn_iteratedFDeriv_iteratedFDeriv isOpen_interior (hf.mono interior_subset)
        (by have := Finset.mem_range.1 hj; omega)).mono hB_sub |>.prodMk
        (continuousOn_pi.2 fun _ ↦ continuousOn_const.sub continuousOn_id))))
    ).integrableOn_compact (isCompact_closedBall z₀ r)
  rw [show iteratedFDeriv ℝ m f y w - (μ.real B)⁻¹ • ∫ z in B, g_tay z ∂μ =
      (μ.real B)⁻¹ • ∫ z in B, (iteratedFDeriv ℝ m f y w - g_tay z) ∂μ from by
    rw [integral_sub (integrableOn_const (hs := hB_top)) hg_tay_int, setIntegral_const,
      smul_sub, smul_smul, inv_mul_cancel₀ hB_pos.ne', one_smul],
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
  have hsub_bd z (hz : z ∈ B) : ‖iteratedFDeriv ℝ m f y w - g_tay z‖ ≤
      (C_rem * ∏ i : Fin m, ‖w i‖) * ∫ t in Ioc (0 : ℝ) 1, H (z + t • (y - z)) := by
    have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := iteratedFDeriv ℝ m f)
      (x := z) (y := y - z) (n := n) fun t ht ↦ ((hf.mono interior_subset).contDiffAt
        (isOpen_interior.mem_nhds (hseg z hz t ht))).iteratedFDeriv_right
        (m := ((n + 1 : ℕ) : WithTop ℕ∞)) (i := m) (by norm_cast; omega)
    rw [add_sub_cancel] at htay
    rw [show iteratedFDeriv ℝ m f y w - g_tay z = ((n ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, (1 - t) ^ n •
        iteratedFDeriv ℝ (n + 1) (iteratedFDeriv ℝ m f) (z + t • (y - z))
          (fun _ : Fin (n + 1) ↦ y - z)) w from by
      simpa [g_tay, hn1, sub_apply, sum_apply, smul_apply] using
        (congrArg (· w) (eq_sub_of_add_eq' htay.symm)).symm]
    refine (ContinuousMultilinearMap.le_opNorm _ w).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
      intervalIntegral.integral_of_le zero_le_one]
    have hdist : ‖y - z‖ ≤ Metric.diam K := dist_eq_norm y z ▸ Metric.dist_le_diam_of_mem
      hK_comp.isBounded (interior_subset hy) (interior_subset (hB_sub hz))
    have hcont_t : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ n • iteratedFDeriv ℝ (n + 1)
        (iteratedFDeriv ℝ m f) (z + t • (y - z)) (fun _ : Fin (n + 1) ↦ y - z)) (Icc 0 1) :=
      ((continuous_const.sub continuous_id).pow n).continuousOn.smul <|
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) ↦ E) (E [×m]→L[ℝ] F)
          (fun _ ↦ y - z)).continuous.comp_continuousOn <|
          (continuousOn_iteratedFDeriv_iteratedFDeriv isOpen_interior (hf.mono interior_subset)
            (by omega : n + 1 + m ≤ k)).comp (by fun_prop) fun t ht ↦ hseg z hz t ht
    have hint_bd : ‖∫ t in Ioc (0 : ℝ) 1, (1 - t) ^ n • iteratedFDeriv ℝ (n + 1)
          (iteratedFDeriv ℝ m f) (z + t • (y - z)) (fun _ : Fin (n + 1) ↦ y - z)‖ ≤
        Metric.diam K ^ (n + 1) * ∫ t in Ioc (0 : ℝ) 1, H (z + t • (y - z)) :=
      (norm_integral_le_integral_norm _).trans <| (setIntegral_mono_on
        ((hcont_t.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).norm
        ((hint_t z hz).const_mul (Metric.diam K ^ (n + 1))) measurableSet_Ioc fun t ht ↦ by
          have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg h1t n)]
          have hnorm_k : ‖iteratedFDeriv ℝ (n + 1) (iteratedFDeriv ℝ m f)
              (z + t • (y - z)) (fun _ : Fin (n + 1) ↦ y - z)‖ ≤
              H (z + t • (y - z)) * Metric.diam K ^ (n + 1) := by
            refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
            rw [TauCeti.norm_iteratedFDeriv_iteratedFDeriv, show n + 1 + m = k by omega]
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            rw [show ‖iteratedFDeriv ℝ k f (z + t • (y - z))‖ = H (z + t • (y - z)) by
              simp [H, hseg z hz t (Ioc_subset_Icc_self ht)]]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist _)
              (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
          exact (mul_le_mul (pow_le_one₀ h1t (by linarith [ht.1])) hnorm_k
            (norm_nonneg _) zero_le_one).trans_eq (by ring)
        ).trans_eq (integral_const_mul _ _)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hint_bd (by positivity))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (by dsimp [C_rem, n]; rw [hn1]; ring)
  exact (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans <|
    setIntegral_mono_on ((integrableOn_const (hs := hB_top)).sub hg_tay_int).norm
      (hH_int.const_mul _) measurableSet_closedBall hsub_bd) (by positivity)).trans_eq
    (by rw [integral_const_mul]; ring)

private lemma brambleHilbert_remainder_l2_bound [FiniteDimensional ℝ E] [CompleteSpace F]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) {z₀ : E} {r : ℝ} (hr : 0 < r)
    (hB_sub : closedBall z₀ r ⊆ interior K) {k m : ℕ} (hm : m < k) :
    ∃ C_m : ℝ, 0 ≤ C_m ∧ ∀ (f : E → F), ContDiffOn ℝ k f K →
      ∫ y in K, ‖iteratedFDeriv ℝ m (f - ballAveragedTaylorPoly k μ z₀ r f) y‖ ^ 2 ∂μ ≤
        C_m * ∫ y in K, ‖iteratedFDeriv ℝ k f y‖ ^ 2 ∂μ := by
  let B := closedBall z₀ r; have hB_top : μ B ≠ ⊤ := (isCompact_closedBall z₀ r).measure_lt_top.ne
  have hK_top : μ K ≠ ⊤ := hK_comp.measure_lt_top.ne
  have : IsFiniteMeasure (μ.restrict B) := ⟨by simp [hB_top.lt_top]⟩
  have : IsFiniteMeasure (μ.restrict (interior K)) :=
    ⟨by simp [(measure_mono interior_subset).trans_lt hK_top.lt_top]⟩
  let C_rem : ℝ := ((k - m - 1)! : ℝ)⁻¹ * (Metric.diam K) ^ (k - m)
  let C_m : ℝ := ((μ.real B)⁻¹ * C_rem) ^ 2 *
    (μ.real B * ((μ.real K + μ.real B) * (2 : ℝ) ^ finrank ℝ E))
  refine ⟨C_m, by positivity, fun f hf ↦ ?_⟩
  let P := ballAveragedTaylorPoly k μ z₀ r f
  have hP_cd := contDiff_ballAveragedTaylorPoly μ isOpen_interior hB_sub (hf.mono interior_subset)
  have hK_int : (interior K).Nonempty := ⟨z₀, hB_sub (mem_closedBall_self hr.le)⟩
  have hae_eq := interior_ae_eq_of_convex μ hK_conv
  have hint_u := integrableOn_iteratedFDeriv_sq μ hK_comp hK_conv hK_int
    (hf.sub (hP_cd.contDiffOn.of_le le_top)) hm.le
  have hint_fk := integrableOn_iteratedFDeriv_sq μ hK_comp hK_conv hK_int hf le_rfl
  let H : E → ℝ := (interior K).indicator fun w ↦ ‖iteratedFDeriv ℝ k f w‖
  let H₀ : E → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (H w) ^ 2
  have hH_meas := measurable_indicator_continuousOn_isOpen isOpen_interior
    (continuousOn_iteratedFDeriv_interior isOpen_interior (hf.mono interior_subset)).norm
  have hH₀_meas : Measurable H₀ := (ENNReal.measurable_ofReal.comp hH_meas).pow_const 2
  have hint_H₀ : ∫⁻ w, H₀ w ∂μ = ENNReal.ofReal (∫ y in K, ‖iteratedFDeriv ℝ k f y‖ ^ 2 ∂μ) := by
    simp_rw [show ∀ w, H₀ w = (interior K).indicator (fun w ↦ ENNReal.ofReal
        (‖iteratedFDeriv ℝ k f w‖ ^ 2)) w from fun w ↦ by
      by_cases hw : w ∈ interior K <;> simp [H₀, H, hw, ENNReal.ofReal_pow (norm_nonneg _)],
      lintegral_indicator isOpen_interior.measurableSet, Measure.restrict_congr_set hae_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_fk (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have hpt_sq y (hy : y ∈ interior K) : ‖iteratedFDeriv ℝ m (f - P) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (((μ.real B)⁻¹ * C_rem) ^ 2 * μ.real B) *
        ∫⁻ z in B, ∫⁻ t in Ioc (0 : ℝ) 1, H₀ (z + t • (y - z)) ∂volume ∂μ := by
    obtain ⟨hint_t, hH_int, hpt_norm⟩ :=
      brambleHilbert_remainder_pointwise μ hK_comp hK_conv hr hB_sub hm hf hy
    have hpt_en : ‖iteratedFDeriv ℝ m (f - P) y‖ₑ ≤ ENNReal.ofReal ((μ.real B)⁻¹ * C_rem) *
        ∫⁻ z in B, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (H (z + t • (y - z))) ∂volume ∂μ := by
      rw [← ofReal_norm]; refine (ENNReal.ofReal_le_ofReal hpt_norm).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hH_int
        (ae_of_all _ fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)]
      exact congrArg _ <| setLIntegral_congr_fun measurableSet_closedBall fun z hz ↦
        ofReal_integral_eq_lintegral_ofReal (hint_t z hz) (ae_of_all _ fun _ ↦
          Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
    have hsq1 := pow_le_pow_left' hpt_en 2
    rw [mul_pow, ← ENNReal.ofReal_pow (by positivity)] at hsq1
    have hcs_z := lintegral_sq_le_measure_mul (μ.restrict B) ((show Measurable (Function.uncurry
      fun z (t : ℝ) ↦ ENNReal.ofReal (H (z + t • (y - z)))) from (ENNReal.measurable_ofReal.comp
        hH_meas).comp (by fun_prop : Continuous fun p : E × ℝ ↦
        p.1 + p.2 • (y - p.1)).measurable).lintegral_prod_right'
      (ν := volume.restrict (Ioc 0 1))).aemeasurable
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, ← ofReal_measureReal hB_top] at hcs_z
    have hcs_t : ∫⁻ z in B, (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (H (z + t • (y - z)))
          ∂volume) ^ 2 ∂μ ≤ ∫⁻ z in B, ∫⁻ t in Ioc (0 : ℝ) 1, H₀ (z + t • (y - z)) ∂volume ∂μ :=
      lintegral_mono fun z ↦ by
        have hcs := lintegral_sq_le_measure_mul (volume.restrict (Ioc 0 1))
          ((ENNReal.measurable_ofReal.comp hH_meas).comp (by fun_prop :
            Continuous fun t : ℝ ↦ z + t • (y - z)).measurable).aemeasurable
        rwa [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero,
          ENNReal.ofReal_one, one_mul] at hcs
    exact (hsq1.trans (mul_le_mul' le_rfl (hcs_z.trans (mul_le_mul' le_rfl hcs_t)))).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)])
  have htrip_swap :
      ∫⁻ y in interior K, ∫⁻ z in B, ∫⁻ t in Ioc (0 : ℝ) 1, H₀ (z + t • (y - z)) ∂volume ∂μ ∂μ =
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in interior K, ∫⁻ z in B, H₀ (z + t • (y - z)) ∂μ ∂μ ∂volume :=
    (setLIntegral_congr_fun isOpen_interior.measurableSet fun y _ ↦ lintegral_lintegral_swap
      (show Measurable (Function.uncurry fun z (t : ℝ) ↦ H₀ (z + t • (y - z))) from
        hH₀_meas.comp (by fun_prop : Continuous fun p : E × ℝ ↦
          p.1 + p.2 • (y - p.1)).measurable).aemeasurable).trans <|
      lintegral_lintegral_swap ((show Measurable (Function.uncurry fun (p : E × ℝ) (z : E) ↦
        H₀ (z + p.2 • (p.1 - z))) from hH₀_meas.comp (by fun_prop :
          Continuous fun q : (E × ℝ) × E ↦ q.2 + q.1.2 • (q.1.1 - q.2)).measurable
        ).lintegral_prod_right' (ν := μ.restrict B)).aemeasurable
  have hinner_bd t (_ : t ∈ Ioc (0 : ℝ) 1) :
      ∫⁻ y in interior K, ∫⁻ z in B, H₀ (z + t • (y - z)) ∂μ ∂μ ≤
        (μ K + μ B) * ENNReal.ofReal (2 ^ finrank ℝ E) * ∫⁻ w, H₀ w ∂μ := by
    rcases le_total t (1 / 2) with ht2 | ht2
    · have hpt_y (y : E) : ∫⁻ z in B, H₀ (z + t • (y - z)) ∂μ ≤
          ENNReal.ofReal (2 ^ finrank ℝ E) * ∫⁻ w, H₀ w ∂μ := by
        rw [show (fun z ↦ H₀ (z + t • (y - z))) = fun z ↦ H₀ (AffineMap.homothety y (1 - t) z)
          from funext fun z ↦ congrArg H₀ (by
            rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; module)]
        exact setLIntegral_homothety_le μ H₀ B (by linarith) y
      refine ((lintegral_mono hpt_y).trans_eq (by rw [setLIntegral_const, mul_comm])).trans ?_
      rw [mul_assoc]; gcongr; exact (measure_mono interior_subset).trans le_self_add
    · rw [lintegral_lintegral_swap (show Measurable (Function.uncurry fun (y z : E) ↦
          H₀ (z + t • (y - z))) from hH₀_meas.comp (by fun_prop :
            Continuous fun p : E × E ↦ p.2 + t • (p.1 - p.2)).measurable).aemeasurable]
      have hpt_z (z : E) : ∫⁻ y in interior K, H₀ (z + t • (y - z)) ∂μ ≤
          ENNReal.ofReal (2 ^ finrank ℝ E) * ∫⁻ w, H₀ w ∂μ := by
        rw [show (fun y ↦ H₀ (z + t • (y - z))) = fun y ↦ H₀ (AffineMap.homothety z t y) from
          funext fun y ↦ congrArg H₀ (by
            rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm])]
        exact setLIntegral_homothety_le μ H₀ (interior K) ht2 z
      refine ((lintegral_mono hpt_z).trans_eq (by rw [setLIntegral_const, mul_comm])).trans ?_
      rw [mul_assoc]; gcongr; exact le_add_self
  have hLHS : ENNReal.ofReal (∫ y in K, ‖iteratedFDeriv ℝ m (f - P) y‖ ^ 2 ∂μ) =
      ∫⁻ y in interior K, ‖iteratedFDeriv ℝ m (f - P) y‖ₑ ^ 2 ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ ‖iteratedFDeriv ℝ m (f - P) y‖ ^ 2)
        hint_u (ae_of_all _ fun _ ↦ sq_nonneg _), Measure.restrict_congr_set hae_eq]
    exact lintegral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only [P]; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])
  have hRHS : ENNReal.ofReal (((μ.real B)⁻¹ * C_rem) ^ 2 * μ.real B) *
        ∫⁻ y in interior K, ∫⁻ z in B, ∫⁻ t in Ioc (0 : ℝ) 1,
          H₀ (z + t • (y - z)) ∂volume ∂μ ∂μ ≤
      ENNReal.ofReal (C_m * ∫ y in K, ‖iteratedFDeriv ℝ k f y‖ ^ 2 ∂μ) := by
    have htrip_le : ∫⁻ y in interior K, ∫⁻ z in B, ∫⁻ t in Ioc (0 : ℝ) 1,
          H₀ (z + t • (y - z)) ∂volume ∂μ ∂μ ≤
        (μ K + μ B) * ENNReal.ofReal (2 ^ finrank ℝ E) * ∫⁻ w, H₀ w ∂μ := by
      rw [htrip_swap]; exact (setLIntegral_mono_ae' measurableSet_Ioc
        (ae_of_all _ hinner_bd)).trans_eq (by rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
          ENNReal.ofReal_one, mul_one])
    refine (mul_le_mul' le_rfl htrip_le).trans_eq ?_
    rw [show μ K + μ B = ENNReal.ofReal (μ.real K + μ.real B) by
        rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, ofReal_measureReal hK_top,
          ofReal_measureReal hB_top], hint_H₀,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [C_m]; ring
  have hlint_ineq := (setLIntegral_mono_ae' (μ := μ) isOpen_interior.measurableSet
    (ae_of_all μ hpt_sq)).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  rw [← hLHS] at hlint_ineq
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (setIntegral_nonneg hK_comp.isClosed.measurableSet fun _ _ ↦ sq_nonneg _))).1
    (hlint_ineq.trans hRHS)

end ConvexPrivate

/-! ### Section 3b: Multivariate Polynomials and Main Convex/Ball Theorems -/

private lemma exists_mvPolynomial_of_iteratedFDeriv_eq_zero_pi {d k : ℕ} (hk : 1 ≤ k)
    {P : (Fin d → ℝ) → ℝ} (hP_cd : ContDiff ℝ ⊤ P) (hP_zero : ∀ x, iteratedFDeriv ℝ k P x = 0) :
    ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree < k ∧
      ∀ x : Fin d → ℝ, MvPolynomial.eval x p = P x := by
  classical
  choose q hq_deg hq_eval using fun l ↦
    mvPolynomial_of_continuousMultilinear_diag (iteratedFDeriv ℝ l P 0)
  refine ⟨∑ l ∈ Finset.range k, MvPolynomial.C ((l ! : ℝ)⁻¹) * q l,
    (MvPolynomial.totalDegree_finsetSum_le (d := k - 1) fun l hl ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (hq_deg l).trans (by have := Finset.mem_range.1 hl; omega))).trans_lt
      (Nat.sub_lt hk zero_lt_one), fun x ↦ ?_⟩
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := P) (x := (0 : Fin d → ℝ)) (y := x)
    (n := k - 1) fun _ _ ↦ (hP_cd.of_le le_top).contDiffAt
  rw [zero_add, Nat.sub_add_cancel hk, show (∫ t in (0 : ℝ)..1, (1 - t) ^ (k - 1) •
    iteratedFDeriv ℝ k P (0 + t • x) (fun _ : Fin k ↦ x)) = 0 from by simp [hP_zero],
    smul_zero, add_zero] at htay
  simp only [map_sum, map_mul, MvPolynomial.eval_C, hq_eval, smul_eq_mul, htay]

/-- **Bramble--Hilbert inequality on a compact convex body.** Under the supercritical Sobolev
condition `finrank ℝ E < 2 * k`, there exists `C > 0` such that every `f ∈ C^k(K)` admits a
smooth polynomial `P` of degree `< k` (`∀ x, iteratedFDeriv ℝ k P x = 0`) with
`‖f x - P x‖ ≤ C * (∫_K ‖D^k f‖^2)^(1/2)` uniformly on `K`. -/
theorem brambleHilbert_of_isCompact_convex {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty)
    {k : ℕ} (hdim : (finrank ℝ E : ℝ) < 2 * k) :
    ∃ C > 0, ∀ (f : E → F), ContDiffOn ℝ k f K →
      ∃ P : E → F, ContDiff ℝ ⊤ P ∧ (∀ x, iteratedFDeriv ℝ k P x = 0) ∧
        ∀ x ∈ K, ‖f x - P x‖ ≤ C * (∫ y in K, ‖iteratedFDeriv ℝ k f y‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have hk_pos : 1 ≤ k := one_le_of_cast_lt_two_mul hdim
  obtain ⟨z₀, hz₀⟩ := hK_int; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z₀ hz₀
  have hB_sub : closedBall z₀ (ε / 2) ⊆ interior K :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    TauCeti.exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_of_isCompact_convex
      (E := E) (F := F) (μ := μ) hK_comp hK_conv ⟨z₀, hz₀⟩ (l := k) (p := 2) (by norm_num)
      (by linarith)
  choose Cm hCm_nn hCm using fun m : Fin k ↦
    brambleHilbert_remainder_l2_bound (E := E) (F := F) μ hK_comp hK_conv (half_pos hε) hB_sub m.2
  let C_sq : ℝ := C₀ * (1 + ∑ m : Fin k, Cm m)
  have hC_sq_pos : 0 < C_sq :=
    mul_pos hC₀_pos (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun m _ ↦ hCm_nn m))
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.2 hC_sq_pos, fun f hf ↦ ?_⟩
  let P := ballAveragedTaylorPoly k μ z₀ (ε / 2) f
  have hP_cd := contDiff_ballAveragedTaylorPoly μ isOpen_interior hB_sub (hf.mono interior_subset)
  have hP_k := iteratedFDeriv_ballAveragedTaylorPoly_eq_zero
    μ isOpen_interior hB_sub (hf.mono interior_subset)
  have hIk : ∫ y in K, ‖iteratedFDeriv ℝ k (f - P) y‖ ^ 2 ∂μ =
      ∫ y in K, ‖iteratedFDeriv ℝ k f y‖ ^ 2 ∂μ := by
    rw [← Measure.restrict_congr_set (interior_ae_eq_of_convex μ hK_conv)]
    exact setIntegral_congr_fun isOpen_interior.measurableSet fun y hy ↦ by
      rw [iteratedFDeriv_sub_apply ((hf.mono interior_subset).contDiffAt
        (isOpen_interior.mem_nhds hy)) (hP_cd.of_le le_top).contDiffAt, hP_k y, sub_zero]
  refine ⟨P, hP_cd, hP_k, fun x hx ↦ ?_⟩
  have hsob := hC₀ (f - P) (hf.sub (hP_cd.contDiffOn.of_le le_top)) x hx
  simp only [Real.rpow_two, Pi.sub_apply] at hsob
  have hsum : ∑ m ∈ Finset.range (k + 1), ∫ y in K, ‖iteratedFDeriv ℝ m (f - P) y‖ ^ 2 ∂μ ≤
      (1 + ∑ m : Fin k, Cm m) * ∫ y in K, ‖iteratedFDeriv ℝ k f y‖ ^ 2 ∂μ := by
    rw [Finset.sum_range_succ, hIk, ← Fin.sum_univ_eq_sum_range]
    linarith [(Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun m _ ↦
      hCm m f hf).trans_eq (Finset.sum_mul (Finset.univ : Finset (Fin k)) _ _).symm]
  exact ((Real.sqrt_sq (norm_nonneg _)).symm.le.trans <| Real.sqrt_le_sqrt <| hsob.trans <|
    (mul_le_mul_of_nonneg_left hsum hC₀_pos.le)).trans_eq (by
      rw [← mul_assoc]; change Real.sqrt (C_sq * _) = _; rw [Real.sqrt_mul hC_sq_pos.le]
      simp_rw [Real.sqrt_eq_rpow])

private lemma brambleHilbert_transfer_of_equiv {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace E₂] [BorelSpace E₂]
    (μ₁ : Measure E₁) [μ₁.IsAddHaarMeasure] (μ₂ : Measure E₂) [μ₂.IsAddHaarMeasure]
    (c : E₂) (L : E₁ ≃L[ℝ] E₂) {K₁ : Set E₁} {K₂ : Set E₂} {k : ℕ}
    (hK₁_comp : IsCompact K₁) (hK₁_conv : Convex ℝ K₁) (hK₁_int : (interior K₁).Nonempty)
    (hK₂_comp : IsCompact K₂) (hK₂_conv : Convex ℝ K₂) (hK₂_int : (interior K₂).Nonempty)
    (hmap : ∀ w : E₁, w ∈ K₁ ↔ c + L w ∈ K₂)
    {C₁ α β : ℝ} (hC₁_nn : 0 ≤ C₁) (hα_nn : 0 ≤ α) (hβ_nn : 0 ≤ β)
    (hμ : μ₁.map L = ENNReal.ofReal α • μ₂) (hL_le : ‖(L : E₁ →L[ℝ] E₂)‖ ≤ β)
    (hC₁ : ∀ (g : E₁ → F), ContDiffOn ℝ k g K₁ →
      ∃ P_g : E₁ → F, ContDiff ℝ ⊤ P_g ∧ (∀ w, iteratedFDeriv ℝ k P_g w = 0) ∧
        ∀ w ∈ K₁, ‖g w - P_g w‖ ≤
          C₁ * (∫ u in K₁, ‖iteratedFDeriv ℝ k g u‖ ^ 2 ∂μ₁) ^ (1 / 2 : ℝ))
    {f : E₂ → F} (hf : ContDiffOn ℝ k f K₂) :
    ∃ P : E₂ → F, ContDiff ℝ ⊤ P ∧ (∀ x, iteratedFDeriv ℝ k P x = 0) ∧
      ∀ x ∈ K₂, ‖f x - P x‖ ≤ (C₁ * β ^ k * α ^ (1 / 2 : ℝ)) *
        (∫ y in K₂, ‖iteratedFDeriv ℝ k f y‖ ^ 2 ∂μ₂) ^ (1 / 2 : ℝ) := by
  let g : E₁ → F := fun w ↦ f (c + L w)
  have hg_cd : ContDiffOn ℝ k g K₁ := hf.comp
    (contDiff_const.add L.toContinuousLinearMap.contDiff).contDiffOn fun w hw ↦ (hmap w).1 hw
  obtain ⟨P_g, hPg_cd, hPg_k, hPg⟩ := hC₁ g hg_cd
  let P : E₂ → F := fun x ↦ P_g (L.symm (x - c))
  refine ⟨P, hPg_cd.comp (L.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub
    contDiff_const)), fun x ↦ by rw [show P = (fun u ↦ P_g (u + (-L.symm c))) ∘ L.symm from
      funext fun y ↦ by simp [P, sub_eq_add_neg], L.symm.iteratedFDeriv_comp_right,
      iteratedFDeriv_comp_add_right, hPg_k]; ext v; simp, fun x hx ↦ ?_⟩
  let w : E₁ := L.symm (x - c); have hcx : c + L w = x := by simp [w]
  have hbound := hPg w ((hmap w).2 (by simpa [hcx] using hx))
  rw [show g w = f x by simp [g, hcx]] at hbound
  have hint_g := integrableOn_iteratedFDeriv_sq μ₁ hK₁_comp hK₁_conv hK₁_int hg_cd le_rfl
  have hint_f := integrableOn_iteratedFDeriv_sq μ₂ hK₂_comp hK₂_conv hK₂_int hf le_rfl
  let G : E₂ → ℝ := K₂.indicator fun y ↦ ‖iteratedFDeriv ℝ k f y‖ ^ 2
  have hInt_map : Integrable (fun v ↦ G (c + v)) (μ₁.map L) := by
    rw [hμ]; exact (((integrable_indicator_iff hK₂_comp.isClosed.measurableSet).2
      hint_f).comp_add_left c).smul_measure ENNReal.ofReal_ne_top
  have hInt_L := (integrable_map_measure hInt_map.aestronglyMeasurable
    L.continuous.measurable.aemeasurable).1 hInt_map
  have hind (u : E₁) :
      K₁.indicator (fun u ↦ ‖iteratedFDeriv ℝ k f (c + L u)‖ ^ 2) u = G (c + L u) := by
    by_cases hu : u ∈ K₁ <;> simp [G, hu, mt (hmap u).2, (hmap u).1]
  have hint_fL : IntegrableOn (fun u ↦ ‖iteratedFDeriv ℝ k f (c + L u)‖ ^ 2) K₁ μ₁ :=
    (integrable_indicator_iff hK₁_comp.isClosed.measurableSet).1
      (hInt_L.congr (ae_of_all _ fun u ↦ (hind u).symm))
  have heq_fL : ∫ u in K₁, ‖iteratedFDeriv ℝ k f (c + L u)‖ ^ 2 ∂μ₁ =
      α * ∫ y in K₂, ‖iteratedFDeriv ℝ k f y‖ ^ 2 ∂μ₂ := by
    rw [← integral_indicator hK₁_comp.isClosed.measurableSet, integral_congr_ae (ae_of_all _ hind),
      (integral_map L.continuous.measurable.aemeasurable hInt_map.aestronglyMeasurable).symm, hμ,
      integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hα_nn,
      integral_add_left_eq_self, integral_indicator hK₂_comp.isClosed.measurableSet]
  have hI_le : ∫ u in K₁, ‖iteratedFDeriv ℝ k g u‖ ^ 2 ∂μ₁ ≤
      (β ^ k) ^ 2 * α * ∫ y in K₂, ‖iteratedFDeriv ℝ k f y‖ ^ 2 ∂μ₂ :=
    (setIntegral_mono_on hint_g (hint_fL.const_mul ((β ^ k) ^ 2)) hK₁_comp.isClosed.measurableSet
      fun u _ ↦ by
        have hle := (L.norm_iteratedFDeriv_comp_right_le (fun y ↦ f (c + y)) u k).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hL_le k) (norm_nonneg _))
        rw [show iteratedFDeriv ℝ k (fun y ↦ f (c + y)) (L u) = iteratedFDeriv ℝ k f (c + L u) by
          simpa only [add_comm c] using iteratedFDeriv_comp_add_right k c (L u)] at hle
        exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (by ring)).trans_eq
      (by rw [integral_const_mul, heq_fL, mul_assoc])
  have hsqrt : (∫ u in K₁, ‖iteratedFDeriv ℝ k g u‖ ^ 2 ∂μ₁) ^ (1 / 2 : ℝ) ≤
      (β ^ k * α ^ (1 / 2 : ℝ)) * (∫ y in K₂, ‖iteratedFDeriv ℝ k f y‖ ^ 2 ∂μ₂) ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow (setIntegral_nonneg hK₁_comp.isClosed.measurableSet fun _ _ ↦ sq_nonneg _)
      hI_le (by norm_num)).trans_eq (by
      rw [Real.mul_rpow (mul_nonneg (sq_nonneg _) hα_nn) (setIntegral_nonneg
          hK₂_comp.isClosed.measurableSet fun _ _ ↦ sq_nonneg _), Real.mul_rpow (sq_nonneg _) hα_nn,
        ← Real.rpow_natCast (β ^ k) 2, ← Real.rpow_mul (pow_nonneg hβ_nn k)]; norm_num)
  exact hbound.trans ((mul_le_mul_of_nonneg_left hsqrt hC₁_nn).trans_eq (by ring))

private noncomputable def scaleCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : h ≠ 0) : E ≃L[ℝ] E where
  toFun := (h • ·); invFun := (h⁻¹ • ·); left_inv w := (by simp [smul_smul, hh])
  right_inv y := (by simp [smul_smul, hh]); map_add' := smul_add h
  map_smul' t x := smul_comm h t x; continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

/-- **Scale-invariant Bramble--Hilbert inequality on closed balls.** Under `finrank ℝ E < 2 * k`,
there exists a constant `C > 0` independent of center `x₀`, radius `h > 0`, and function `f` such
that every `f ∈ C^k(closedBall x₀ h)` admits a polynomial `P` of degree `< k` with
`‖f x - P x‖ ≤ C * h ^ (k - d / 2) * (∫_{closedBall x₀ h} ‖D^k f‖^2)^(1/2)` for all `x`. -/
theorem brambleHilbert_closedBall {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {k : ℕ} (hdim : (finrank ℝ E : ℝ) < 2 * k) :
    ∃ C > 0, ∀ (x₀ : E) {h : ℝ}, 0 < h → ∀ (f : E → F), ContDiffOn ℝ k f (closedBall x₀ h) →
      ∃ P : E → F, ContDiff ℝ ⊤ P ∧ (∀ x, iteratedFDeriv ℝ k P x = 0) ∧
        ∀ x ∈ closedBall x₀ h,
          ‖f x - P x‖ ≤ C * h ^ ((k : ℝ) - (finrank ℝ E : ℝ) / 2) *
            (∫ y in closedBall x₀ h, ‖iteratedFDeriv ℝ k f y‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have hB₁_int : (interior (closedBall (0 : E) 1)).Nonempty :=
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
  obtain ⟨C, hC_pos, hC⟩ := brambleHilbert_of_isCompact_convex (E := E) (F := F) μ
    (isCompact_closedBall 0 1) (convex_closedBall 0 1) hB₁_int hdim
  refine ⟨C, hC_pos, fun x₀ {h} hh f hf ↦ ?_⟩
  let L := scaleCLE E hh.ne'
  have hμ : μ.map L = ENNReal.ofReal (h ^ (-(finrank ℝ E : ℝ))) • μ := by
    change μ.map (fun w ↦ h • w) = _
    rw [Measure.map_addHaar_smul μ hh.ne', abs_of_nonneg (inv_nonneg.2 (pow_nonneg hh.le _)),
      ← Real.rpow_natCast h (finrank ℝ E), ← Real.rpow_neg hh.le]
  obtain ⟨P, hP_cd, hP_k, hP⟩ := brambleHilbert_transfer_of_equiv μ μ x₀ L
    (isCompact_closedBall 0 1) (convex_closedBall 0 1) hB₁_int (isCompact_closedBall x₀ h)
    (convex_closedBall x₀ h) ⟨x₀, ball_subset_interior_closedBall (mem_ball_self hh)⟩
    (fun w ↦ by simp [L, scaleCLE, dist_eq_norm, norm_smul, Real.norm_of_nonneg hh.le,
      mul_le_iff_le_one_right hh]) hC_pos.le (Real.rpow_nonneg hh.le _) hh.le hμ
    (ContinuousLinearMap.opNorm_le_bound _ hh.le fun w ↦ by
      simp [L, scaleCLE, norm_smul, Real.norm_of_nonneg hh.le]) hC hf
  refine ⟨P, hP_cd, hP_k, fun x hx ↦ (hP x hx).trans_eq ?_⟩
  rw [← Real.rpow_mul hh.le, ← Real.rpow_natCast h k, mul_assoc C, ← Real.rpow_add hh]
  congr 3; ring

/-- **Multivariate polynomial Bramble--Hilbert inequality on Euclidean closed balls.** -/
theorem brambleHilbert_closedBall_mvPolynomial {d k : ℕ} (hdim : (d : ℝ) < 2 * k) :
    ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {h : ℝ}, 0 < h →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), ContDiffOn ℝ k f (closedBall x₀ h) →
      ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree < k ∧
        ∀ x ∈ closedBall x₀ h,
          |f x - MvPolynomial.eval x.ofLp p| ≤ C * h ^ ((k : ℝ) - (d : ℝ) / 2) *
            (∫ y in closedBall x₀ h, ‖iteratedFDeriv ℝ k f y‖ ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := brambleHilbert_closedBall (E := EuclideanSpace ℝ (Fin d)) (F := ℝ)
    volume (by simpa [finrank_euclideanSpace_fin] using hdim)
  refine ⟨C, hC_pos, fun x₀ {h} hh f hf ↦ ?_⟩
  obtain ⟨P, hP_cd, hP_k, hP⟩ := hC x₀ hh f hf
  let eL := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  obtain ⟨p, hp_deg, hp_eval⟩ := exists_mvPolynomial_of_iteratedFDeriv_eq_zero_pi
    (one_le_of_cast_lt_two_mul hdim) (hP_cd.comp eL.symm.toContinuousLinearMap.contDiff)
    fun u ↦ by
      change iteratedFDeriv ℝ k (P ∘ eL.symm) u = 0
      rw [eL.symm.iteratedFDeriv_comp_right, hP_k]; ext v; simp
  exact ⟨p, hp_deg, fun x hx ↦ by
    simpa only [show MvPolynomial.eval x.ofLp p = P x by simpa [eL] using hp_eval x.ofLp,
      Real.norm_eq_abs, finrank_euclideanSpace_fin] using hP x hx⟩

/-! ### Section 4: Uniform Bounds on Rectangles, Cubes, and Partial Derivatives -/

private noncomputable def diagScaleCLE {d : ℕ} (r : Fin d → ℝ) (hr : ∀ i, 0 < r i) :
    (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) where
  toFun z i := r i * z i; invFun z i := (r i)⁻¹ * z i
  left_inv z := (by ext i; simp [(hr i).ne']); right_inv z := (by ext i; simp [(hr i).ne'])
  map_add' x y := (by ext i; simp [mul_add]); map_smul' t x := (by ext i; simp; ring)
  continuous_toFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)

private lemma volume_map_diagScaleCLE {d : ℕ} {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    (volume : Measure (Fin d → ℝ)).map (diagScaleCLE r hr) =
      ENNReal.ofReal (∏ i : Fin d, (r i)⁻¹) • (volume : Measure (Fin d → ℝ)) := by
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).map (fun z i ↦ r i * z i) = _
  have h1 i : (volume : Measure ℝ).map (fun x ↦ r i * x) =
      ENNReal.ofReal (r i)⁻¹ • (volume : Measure ℝ) := by
    rw [Real.map_volume_mul_left (hr i).ne', abs_of_nonneg (inv_nonneg.2 (hr i).le)]
  have hsf₁ i : SigmaFinite (ENNReal.ofReal (r i)⁻¹ • (volume : Measure ℝ)) := ⟨⟨⟨fun n : ℕ ↦
    closedBall (0 : ℝ) n, fun _ ↦ trivial, fun n ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (isCompact_closedBall 0 n).measure_lt_top, Metric.iUnion_closedBall_nat 0⟩⟩⟩
  have hsf₂ i : SigmaFinite ((volume : Measure ℝ).map fun x ↦ r i * x) := h1 i ▸ hsf₁ i
  rw [Measure.pi_map_pi (f := fun i x ↦ r i * x) fun i ↦
    (continuous_const.mul continuous_id).aemeasurable]
  simp_rw [h1]; refine Measure.pi_eq fun s _ ↦ ?_
  rw [smul_apply, smul_eq_mul, volume_pi, Measure.pi_pi,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ inv_nonneg.2 (hr i).le, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [smul_apply, smul_eq_mul]

/-- **Aspect-ratio-uniform Bramble--Hilbert inequality on coordinate rectangles.** For
`d < 2 * k` and any aspect-ratio bound `M ≥ 1`, there exists `C > 0` depending only on
`d, F, k, M` such that for any coordinate rectangle `R = ∏_i [a_i, b_i]` with
`h ≤ b_i - a_i ≤ M * h` and any `f ∈ C^k(R)`, some polynomial `P` of degree `< k` satisfies
`‖f x - P x‖ ≤ C * h^(k - d/2) * (∫_R ‖D^k f‖^2)^(1/2)` at every `x ∈ R`. -/
theorem brambleHilbert_rectangle_pi {d k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (hdim : (d : ℝ) < 2 * k) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C > 0, ∀ (a b : Fin d → ℝ) {h : ℝ}, 0 < h →
      (∀ i, h ≤ b i - a i ∧ b i - a i ≤ M * h) →
      ∀ (f : (Fin d → ℝ) → F),
        ContDiffOn ℝ k f (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) →
        ∃ P : (Fin d → ℝ) → F, ContDiff ℝ ⊤ P ∧ (∀ x, iteratedFDeriv ℝ k P x = 0) ∧
          ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)),
            ‖f x - P x‖ ≤ C * h ^ ((k : ℝ) - (d : ℝ) / 2) *
              (∫ y in Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)),
                ‖iteratedFDeriv ℝ k f y‖ ^ 2) ^ (1 / 2 : ℝ) := by
  let Q₁ : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1
  obtain ⟨hQ₁_c, hQ₁_v, hQ₁_i⟩ :=
    rect_isCompact_convex_interior (fun _ : Fin d ↦ (by norm_num : (-1 : ℝ) < 1))
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := brambleHilbert_of_isCompact_convex (E := Fin d → ℝ) (F := F)
    volume hQ₁_c hQ₁_v hQ₁_i (by simpa [Module.finrank_pi, Fintype.card_fin] using hdim)
  let C : ℝ := C₁ * (M / 2) ^ k * (2 : ℝ) ^ ((d : ℝ) / 2)
  refine ⟨C, by positivity, fun a b {h} hh hab f hf ↦ ?_⟩
  let R : Set (Fin d → ℝ) := Set.pi Set.univ fun i : Fin d ↦ Set.Icc (a i) (b i)
  let c : Fin d → ℝ := fun i ↦ (a i + b i) / 2; let r : Fin d → ℝ := fun i ↦ (b i - a i) / 2
  have hr_pos i : 0 < r i := half_pos (by linarith [(hab i).1])
  obtain ⟨hR_c, hR_v, hR_i⟩ :=
    rect_isCompact_convex_interior (a := a) (b := b) fun i ↦ by linarith [(hab i).1]
  let L := diagScaleCLE r hr_pos
  have hmap (w : Fin d → ℝ) : w ∈ Q₁ ↔ c + L w ∈ R := forall₂_congr fun i _ ↦ by
    have h1 : c i - r i = a i := by dsimp [c, r]; ring
    have h2 : c i + r i = b i := by dsimp [c, r]; ring
    have hcw : (c + L w) i = c i + r i * w i := rfl
    exact ⟨fun ha ↦ ⟨by nlinarith [hr_pos i, ha.1, h1, hcw],
        by nlinarith [hr_pos i, ha.2, h2, hcw]⟩,
      fun hb ↦ ⟨by nlinarith [hr_pos i, hb.1, h1, hcw],
        by nlinarith [hr_pos i, hb.2, h2, hcw]⟩⟩
  have hL_le : ‖(L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))‖ ≤ M * h / 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
        change |r i * z i| ≤ M * h / 2 * ‖z‖; rw [abs_mul, abs_of_pos (hr_pos i)]
        exact mul_le_mul (by dsimp [r]; linarith [(hab i).2])
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i) (abs_nonneg _) (by positivity)
  let α : ℝ := ∏ i : Fin d, (r i)⁻¹
  have hα_nn : 0 ≤ α := Finset.prod_nonneg fun i _ ↦ inv_nonneg.2 (hr_pos i).le
  obtain ⟨P, hP_cd, hP_k, hP⟩ := brambleHilbert_transfer_of_equiv volume volume c L hQ₁_c hQ₁_v
    hQ₁_i hR_c hR_v hR_i hmap hC₁_pos.le hα_nn (by positivity) (volume_map_diagScaleCLE hr_pos)
    hL_le hC₁ hf
  have hprod_le : α ≤ 2 ^ d * h ^ (-(d : ℝ)) := ((Finset.prod_le_prod₀ (g := fun _ ↦ 2 / h)
    (fun i _ ↦ inv_nonneg.2 (hr_pos i).le) fun i _ ↦ by
      rw [inv_eq_one_div, div_le_div_iff₀ (hr_pos i) hh]; dsimp [r]; linarith [(hab i).1]
    ).trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])).trans_eq
      (by rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast h d, ← Real.rpow_neg hh.le])
  have hα_rpow : α ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * h ^ (-(d : ℝ) / 2) :=
    (Real.rpow_le_rpow hα_nn hprod_le (by norm_num)).trans_eq (by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hh.le _), ← Real.rpow_natCast (2 : ℝ) d,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hh.le]; congr 2 <;> ring)
  have hconst_le : C₁ * (M * h / 2) ^ k * α ^ (1 / 2 : ℝ) ≤ C * h ^ ((k : ℝ) - (d : ℝ) / 2) :=
    (show C₁ * (M * h / 2) ^ k * α ^ (1 / 2 : ℝ) ≤ C₁ * ((M / 2) ^ k * h ^ (k : ℝ)) *
        ((2 : ℝ) ^ ((d : ℝ) / 2) * h ^ (-(d : ℝ) / 2)) from by
      gcongr; rw [show M * h / 2 = (M / 2) * h by ring, mul_pow, Real.rpow_natCast]).trans_eq (by
      rw [show (k : ℝ) - (d : ℝ) / 2 = (k : ℝ) + (-(d : ℝ) / 2) by ring, Real.rpow_add hh]
      dsimp [C]; ring)
  exact ⟨P, hP_cd, hP_k, fun x hx ↦ (hP x hx).trans (mul_le_mul_of_nonneg_right hconst_le
    (Real.rpow_nonneg (setIntegral_nonneg hR_c.isClosed.measurableSet fun _ _ ↦ sq_nonneg _) _))⟩

/-- **Multivariate polynomial Bramble--Hilbert inequality on coordinate rectangles.** -/
theorem brambleHilbert_rectangle_pi_mvPolynomial {d k : ℕ} (hdim : (d : ℝ) < 2 * k) {M : ℝ}
    (hM : 1 ≤ M) :
    ∃ C > 0, ∀ (a b : Fin d → ℝ) {h : ℝ}, 0 < h →
      (∀ i, h ≤ b i - a i ∧ b i - a i ≤ M * h) →
      ∀ (f : (Fin d → ℝ) → ℝ),
        ContDiffOn ℝ k f (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) →
        ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree < k ∧
          ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)),
            |f x - MvPolynomial.eval x p| ≤ C * h ^ ((k : ℝ) - (d : ℝ) / 2) *
              (∫ y in Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)),
                ‖iteratedFDeriv ℝ k f y‖ ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := brambleHilbert_rectangle_pi (F := ℝ) hdim hM
  refine ⟨C, hC_pos, fun a b {h} hh hab f hf ↦ ?_⟩
  obtain ⟨P, hP_cd, hP_k, hP⟩ := hC a b hh hab f hf
  obtain ⟨p, hp_deg, hp_eval⟩ :=
    exists_mvPolynomial_of_iteratedFDeriv_eq_zero_pi (one_le_of_cast_lt_two_mul hdim) hP_cd hP_k
  exact ⟨p, hp_deg, fun x hx ↦ by simpa only [hp_eval x, Real.norm_eq_abs] using hP x hx⟩

/-- **Aspect-ratio-uniform Bramble--Hilbert inequality on Euclidean coordinate rectangles.** -/
theorem brambleHilbert_rectangle_euclideanSpace {d k : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (hdim : (d : ℝ) < 2 * k) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C > 0, ∀ (a b : Fin d → ℝ) {h : ℝ}, 0 < h →
      (∀ i, h ≤ b i - a i ∧ b i - a i ≤ M * h) →
      ∀ (f : EuclideanSpace ℝ (Fin d) → F),
        ContDiffOn ℝ k f {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a i) (b i)} →
        ∃ P : EuclideanSpace ℝ (Fin d) → F, ContDiff ℝ ⊤ P ∧ (∀ x, iteratedFDeriv ℝ k P x = 0) ∧
          ∀ x ∈ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a i) (b i)},
            ‖f x - P x‖ ≤ C * h ^ ((k : ℝ) - (d : ℝ) / 2) *
              (∫ y in {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a i) (b i)},
                ‖iteratedFDeriv ℝ k f y‖ ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := brambleHilbert_rectangle_pi (d := d) (k := k) (F := F) hdim hM
  let eL := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ); let κ : ℝ := max (Real.sqrt d) 1
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have heL_symm_norm : ‖(eL.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤ κ :=
    ContinuousLinearMap.opNorm_le_bound _ hκ_pos.le fun y ↦ by
      change ‖WithLp.toLp 2 y‖ ≤ κ * ‖y‖; rw [EuclideanSpace.norm_eq]
      exact (Real.sqrt_le_sqrt <| Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm y i) 2).trans <| (by simp [Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (norm_nonneg _)] : √(∑ _i : Fin d, ‖y‖ ^ 2) = Real.sqrt d * ‖y‖) ▸
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  refine ⟨C₀ * κ ^ k, mul_pos hC₀_pos (pow_pos hκ_pos _), fun a b {h} hh hab f hf ↦ ?_⟩
  let R : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)
  let R_E : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}
  obtain ⟨hR_c, hR_v, hR_i⟩ :=
    rect_isCompact_convex_interior (a := a) (b := b) fun i ↦ by linarith [(hab i).1]
  have hRE_c : IsCompact R_E := (show R_E = eL.symm '' R from by
    ext y; exact ⟨fun hy ↦ ⟨eL y, fun i _ ↦ hy i, by simp⟩,
      fun ⟨w, hw, hwy⟩ i ↦ by simpa [← hwy, eL] using hw i trivial⟩) ▸
    hR_c.image eL.symm.continuous
  have hRE_v : Convex ℝ R_E := fun _ hx₁ _ hx₂ _ _ hu hv huv i ↦
    (convex_Icc (a i) (b i)) (hx₁ i) (hx₂ i) hu hv huv
  have hRE_i : (interior R_E).Nonempty := by
    obtain ⟨c, hc⟩ := hR_i; obtain ⟨U, hUR, hUo, hcU⟩ := mem_interior.1 hc; exact ⟨eL.symm c,
      mem_interior.2 ⟨eL ⁻¹' U, fun y hy i ↦ hUR hy i trivial, hUo.preimage eL.continuous,
        by simpa using hcU⟩⟩
  have hμ : (volume : Measure (Fin d → ℝ)).map eL.symm =
      ENNReal.ofReal 1 • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [ENNReal.ofReal_one, one_smul]; exact (PiLp.volume_preserving_toLp (Fin d)).map_eq
  obtain ⟨P, hP_cd, hP_k, hP⟩ := brambleHilbert_transfer_of_equiv volume volume 0 eL.symm hR_c
    hR_v hR_i hRE_c hRE_v hRE_i
    (fun w ↦ ⟨fun hw i ↦ by simpa [eL] using hw i trivial, fun hw i _ ↦ by simpa [eL] using hw i⟩)
    (mul_nonneg hC₀_pos.le (Real.rpow_nonneg hh.le _)) zero_le_one hκ_pos.le hμ heL_symm_norm
    (fun g hg ↦ by simpa [mul_assoc] using hC₀ a b hh hab g hg) hf
  exact ⟨P, hP_cd, hP_k, fun x hx ↦ (hP x hx).trans_eq (by rw [Real.one_rpow, mul_one]; ring)⟩

/-- **Scale-invariant Bramble--Hilbert inequality on Euclidean closed cubes.** -/
theorem brambleHilbert_cube_euclideanSpace {d k : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (hdim : (d : ℝ) < 2 * k) :
    ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {δ : ℝ}, 0 < δ →
      ∀ (f : EuclideanSpace ℝ (Fin d) → F),
        ContDiffOn ℝ k f
          {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (x₀ i - δ) (x₀ i + δ)} →
        ∃ P : EuclideanSpace ℝ (Fin d) → F, ContDiff ℝ ⊤ P ∧ (∀ x, iteratedFDeriv ℝ k P x = 0) ∧
          ∀ x ∈ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (x₀ i - δ) (x₀ i + δ)},
            ‖f x - P x‖ ≤ C * δ ^ ((k : ℝ) - (d : ℝ) / 2) *
              (∫ y in {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (x₀ i - δ) (x₀ i + δ)},
                ‖iteratedFDeriv ℝ k f y‖ ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    brambleHilbert_rectangle_euclideanSpace (d := d) (k := k) (F := F) hdim (M := 1) le_rfl
  refine ⟨C₀ * (2 : ℝ) ^ ((k : ℝ) - (d : ℝ) / 2), mul_pos hC₀_pos (by positivity),
    fun x₀ {δ} hδ f hf ↦ ?_⟩
  obtain ⟨P, hP_cd, hP_k, hP⟩ := hC₀ (fun i ↦ x₀ i - δ) (fun i ↦ x₀ i + δ) (h := 2 * δ)
    (by positivity) (fun i ↦ ⟨by linarith, by linarith⟩) f hf
  exact ⟨P, hP_cd, hP_k, fun x hx ↦
    (hP x hx).trans_eq (by rw [Real.mul_rpow zero_le_two hδ.le]; ring)⟩

/-- **Coordinate partial-derivative Bramble--Hilbert inequality on coordinate rectangles.** -/
theorem brambleHilbert_coordPartial_rectangle_pi {d k : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (hdim : (d : ℝ) < 2 * k) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C > 0, ∀ (a b : Fin d → ℝ) {h : ℝ}, 0 < h →
      (∀ i, h ≤ b i - a i ∧ b i - a i ≤ M * h) →
      ∀ (f : (Fin d → ℝ) → F),
        ContDiffOn ℝ k f (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) →
        ∃ P : (Fin d → ℝ) → F, ContDiff ℝ ⊤ P ∧ (∀ x, iteratedFDeriv ℝ k P x = 0) ∧
          ∀ x ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)),
            ‖f x - P x‖ ≤ C * h ^ ((k : ℝ) - (d : ℝ) / 2) *
              (∑ i : Fin k → Fin d, ∫ y in Set.pi Set.univ (fun j ↦ Set.Icc (a j) (b j)),
                ‖iteratedFDeriv ℝ k f y (fun j ↦ Pi.single (i j) (1 : ℝ))‖ ^ 2) ^
                (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := brambleHilbert_rectangle_pi (d := d) (k := k) (F := F) hdim hM
  let D : ℝ := (max (d : ℝ) 1) ^ k
  have hD_pos : 0 < D := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  refine ⟨C₀ * Real.sqrt D, mul_pos hC₀_pos (Real.sqrt_pos.2 hD_pos),
    fun a b {h} hh hab f hf ↦ ?_⟩
  obtain ⟨P, hP_cd, hP_k, hP⟩ := hC₀ a b hh hab f hf; refine ⟨P, hP_cd, hP_k, fun x hx ↦ ?_⟩
  let R : Set (Fin d → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)
  obtain ⟨hR_c, hR_v, hR_i⟩ :=
    rect_isCompact_convex_interior (a := a) (b := b) fun j ↦ by linarith [(hab j).1]
  have hint_f := integrableOn_iteratedFDeriv_sq volume hR_c hR_v hR_i hf le_rfl
  have hint_coord (i : Fin k → Fin d) : IntegrableOn
      (fun y ↦ ‖iteratedFDeriv ℝ k f y (fun j ↦ Pi.single (i j) (1 : ℝ))‖ ^ 2) R volume :=
    hint_f.mono' (by
      rw [← Measure.restrict_congr_set (interior_ae_eq_of_convex volume hR_v)]
      exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ Fin d → ℝ) F
        (fun j ↦ Pi.single (i j) (1 : ℝ))).continuous.comp_continuousOn
          (continuousOn_iteratedFDeriv_interior isOpen_interior
            (hf.mono interior_subset))).norm.pow 2).aestronglyMeasurable
        isOpen_interior.measurableSet) (ae_of_all _ fun y ↦ by
      have hle := (iteratedFDeriv ℝ k f y).le_opNorm (fun j ↦ Pi.single (i j) (1 : ℝ))
      simp only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] at hle
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2)
  have hI_le : ∫ y in R, ‖iteratedFDeriv ℝ k f y‖ ^ 2 ≤ D * ∑ i : Fin k → Fin d,
      ∫ y in R, ‖iteratedFDeriv ℝ k f y (fun j ↦ Pi.single (i j) (1 : ℝ))‖ ^ 2 := by
    refine (setIntegral_mono_on hint_f
      ((integrable_finsetSum _ fun i _ ↦ hint_coord i).const_mul D)
      hR_c.isClosed.measurableSet fun y _ ↦ ?_).trans_eq
      (by rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_coord i])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Fin d))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖iteratedFDeriv ℝ k f y (fun j ↦ Pi.single (i j) (1 : ℝ))‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) (TauCeti.opNorm_le_sum_piSingle _) 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (le_max_left _ _) k) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have hsqrt : (∫ y in R, ‖iteratedFDeriv ℝ k f y‖ ^ 2) ^ (1 / 2 : ℝ) ≤ Real.sqrt D *
      (∑ i : Fin k → Fin d,
        ∫ y in R, ‖iteratedFDeriv ℝ k f y (fun j ↦ Pi.single (i j) (1 : ℝ))‖ ^ 2) ^
        (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow (setIntegral_nonneg hR_c.isClosed.measurableSet fun _ _ ↦ sq_nonneg _)
      hI_le (by norm_num)).trans_eq (by
      rw [Real.mul_rpow hD_pos.le (Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg
        hR_c.isClosed.measurableSet fun _ _ ↦ sq_nonneg _), Real.sqrt_eq_rpow])
  exact (hP x hx).trans ((mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans_eq (by ring))

/-! ### Section 5: Exact Polynomial Reproduction, Positive Witness, and Sharpness -/

private lemma monomial_as_continuousMultilinear_diag {d : ℕ} (m : Fin d →₀ ℕ) (a : ℝ) :
    ∃ A : (Fin d → ℝ) [×(Finsupp.toMultiset m).card]→L[ℝ] ℝ,
      ∀ x : Fin d → ℝ, MvPolynomial.eval x (MvPolynomial.monomial m a) = A (fun _ ↦ x) := by
  classical
  let ι := Σ i : Fin d, Fin (m i)
  have hcard : Fintype.card ι = (Finsupp.toMultiset m).card := by
    rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [ι]
  refine ⟨((ContinuousMultilinearMap.mkPiRing ℝ ι a).compContinuousLinearMap fun q : ι ↦
    (ContinuousLinearMap.proj q.1 : (Fin d → ℝ) →L[ℝ] ℝ)).domDomCongr
    (Fintype.equivFinOfCardEq hcard), fun x ↦ ?_⟩
  rw [MvPolynomial.eval_monomial, Finsupp.prod, Finset.prod_subset (Finset.subset_univ m.support)
    fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.1 hi]]
  change a * ∏ i : Fin d, x i ^ m i = (∏ q : ι, x q.1) • a
  rw [Fintype.prod_sigma (f := fun q : ι ↦ x q.1), smul_eq_mul, mul_comm]; simp

/-- Every multivariate polynomial `p` of total degree `< k` has identically vanishing `k`-th
iterated Fréchet derivative, is reproduced identically by `ballAveragedTaylorPoly`, and attains
zero Bramble--Hilbert approximation error. -/
theorem brambleHilbert_mvPolynomial_exact {d k : ℕ} (hk : 1 ≤ k) (p : MvPolynomial (Fin d) ℝ)
    (hp : p.totalDegree < k) (z₀ : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    (∀ y, iteratedFDeriv ℝ k (fun x ↦ MvPolynomial.eval x p) y = 0) ∧
      ballAveragedTaylorPoly k volume z₀ r (fun x ↦ MvPolynomial.eval x p) =
        fun x ↦ MvPolynomial.eval x p := by
  let f : (Fin d → ℝ) → ℝ := fun x ↦ MvPolynomial.eval x p
  choose A hA_eval using fun m : Fin d →₀ ℕ ↦ monomial_as_continuousMultilinear_diag m (p.coeff m)
  have hf_sum : f = fun x ↦ ∑ m ∈ p.support, (A m) (fun _ ↦ x) := by
    ext x; conv_lhs => dsimp only [f]; rw [MvPolynomial.as_sum p, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ hA_eval m x
  have hf_cd : ContDiff ℝ ⊤ f :=
    hf_sum ▸ ContDiff.sum fun m _ ↦ continuousMultilinear_diag_contDiff (A m) ⊤
  have hf_k (y) : iteratedFDeriv ℝ k f y = 0 := by
    rw [hf_sum, iteratedFDeriv_fun_sum_apply fun m _ ↦
      (continuousMultilinear_diag_contDiff (A m) k).contDiffAt]
    exact Finset.sum_eq_zero fun m hm ↦
      PaperLib.ContinuousMultilinearMap.iteratedFDeriv_diag_eq_zero_of_lt
        (lt_of_le_of_lt (by rw [Finsupp.card_toMultiset]; exact MvPolynomial.le_totalDegree hm) hp)
        (A m) y
  refine ⟨hf_k, funext fun x ↦ ?_⟩
  have hB_pos := measureReal_closedBall_pos (volume : Measure (Fin d → ℝ)) z₀ hr
  have hconst (y : Fin d → ℝ) : (∑ j ∈ Finset.range k, (j ! : ℝ)⁻¹ •
      iteratedFDeriv ℝ j f y (fun _ : Fin j ↦ x - y)) = f x := by
    have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := y) (y := x - y)
      (n := k - 1) fun _ _ ↦ (hf_cd.of_le le_top).contDiffAt
    rw [add_sub_cancel, Nat.sub_add_cancel hk, show (∫ t in (0 : ℝ)..1, (1 - t) ^ (k - 1) •
      iteratedFDeriv ℝ k f (y + t • (x - y)) (fun _ : Fin k ↦ x - y)) = 0 from by simp [hf_k],
      smul_zero, add_zero] at htay; exact htay.symm
  rw [ballAveragedTaylorPoly_apply, setIntegral_congr_fun measurableSet_closedBall fun y _ ↦
    hconst y, setIntegral_const, smul_smul, inv_mul_cancel₀ hB_pos.ne', one_smul]

/-- Concrete `d = 1, k = 1` positive witness on `[-1, 1]`: for `f x = x 0`, the ball-averaged
Taylor polynomial of degree `< 1` over `closedBall 0 (1 / 2)` is `0`, attaining positive
approximation error `1` at `x = fun _ ↦ 1` with positive `H^1` derivative energy `2`. -/
theorem brambleHilbert_unitInterval_linear_witness :
    let f : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
    let P := ballAveragedTaylorPoly 1 volume (0 : Fin 1 → ℝ) (1 / 2) f
    P = 0 ∧ |f (fun _ ↦ 1) - P (fun _ ↦ 1)| = 1 ∧
      ∫ y in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1),
        ‖iteratedFDeriv ℝ 1 f y‖ ^ 2 = 2 := by
  intro f P; let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  let B₁₂ : Set (Fin 1 → ℝ) := closedBall (0 : Fin 1 → ℝ) (1 / 2)
  have hI_zero : ∫ y in B₁₂, y 0 = 0 := by
    rw [← integral_indicator measurableSet_closedBall]
    let g : (Fin 1 → ℝ) → ℝ := B₁₂.indicator fun y ↦ y 0
    have hinv := integral_neg_eq_self g volume; simp_rw [show ∀ y, g (-y) = -g y from fun y ↦ by
      by_cases hy : y ∈ B₁₂ <;> simp [g, hy, show -y ∈ B₁₂ ↔ y ∈ B₁₂ by simp [B₁₂]],
      integral_neg] at hinv; linarith
  have hP0 : P = 0 := funext fun x ↦ by
    simp only [P, ballAveragedTaylorPoly_apply, Finset.range_one, Finset.sum_singleton,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply]
    change (volume.real B₁₂)⁻¹ * ∫ y in B₁₂, y 0 = 0; rw [hI_zero, mul_zero]
  have hL_norm : ‖L‖ = 1 := le_antisymm
    (L.opNorm_le_bound zero_le_one fun x ↦ by simpa [L] using norm_le_pi_norm x 0)
    (by simpa [L, show ‖(fun _ : Fin 1 ↦ (1 : ℝ))‖ = 1 by simp [Pi.norm_def]] using
      L.le_opNorm (fun _ : Fin 1 ↦ (1 : ℝ)))
  refine ⟨hP0, by simp [hP0, f], ?_⟩
  simp_rw [show ∀ y, ‖iteratedFDeriv ℝ 1 f y‖ = 1 from fun y ↦ by rw [norm_iteratedFDeriv_one,
    show f = L from rfl, L.fderiv, hL_norm], one_pow, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, volume_pi, Measure.pi_pi]; simp [Real.volume_Icc]; norm_num

/-- **Sharpness at order `k = 0`.** For every dimension `d ≥ 1`, no constant `C` bounds the
`L^∞` approximation error by degree-`< 0` polynomials (which must vanish identically) in terms of
the `L^2` norm on `[-1, 1]^d`. -/
theorem not_exists_brambleHilbert_zero {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ C : ℝ, ∀ u : (Fin d → ℝ) → ℝ, ContDiff ℝ 0 u →
      ∃ P : (Fin d → ℝ) → ℝ, (∀ x, iteratedFDeriv ℝ 0 P x = 0) ∧
        ∀ x ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1),
          ‖u x - P x‖ ≤ C * (∫ y in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1),
            ‖u y‖ ^ 2) ^ (1 / 2 : ℝ) := by
  rintro ⟨C, hC⟩
  let Q : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1)
  refine TauCeti.not_exists_cube_morrey_zero hd (p := 2) (δ := 1) (by norm_num) zero_lt_one
    ⟨C ^ 2, fun u hu x hx ↦ ?_⟩
  obtain ⟨P, hP0, hP⟩ := hC u hu
  have hPx : P x = 0 := by
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := P) (x := x), hP0 x, norm_zero]
  have hx_le := hP x hx; rw [hPx, sub_zero] at hx_le
  have hI_nn : 0 ≤ ∫ y in Q, ‖u y‖ ^ 2 := setIntegral_nonneg
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).isClosed.measurableSet fun _ _ ↦ sq_nonneg _
  have hsq : ((∫ y in Q, ‖u y‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 = ∫ y in Q, ‖u y‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hI_nn]; norm_num
  have hle2 := pow_le_pow_left₀ (norm_nonneg _) hx_le 2; rw [mul_pow, hsq] at hle2
  exact (by simp : ‖u x‖ ^ (2 : ℝ) = ‖u x‖ ^ 2).trans_le hle2
end Sobolev
end
