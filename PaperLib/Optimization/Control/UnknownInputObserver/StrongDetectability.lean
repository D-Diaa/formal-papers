module

public import PaperLib.Optimization.Control.UnknownInputObserver.Basic

import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.MulVec
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Strong Detectability, Hautus–Darouach Equivalence, and Stabilizing Unknown-Input Filters

The five-way Hautus–Darouach equivalence between strong observer existence, Darouach full-order
decoupled observers, filter strong detectability, trajectory strong detectability with
instantaneous rank matching, and the two-step rank-matching / Rosenbrock pencil criteria; plus
the Gillijns–De Moor stabilizing unbiased filter existence theorem under standard Lean axioms.

## Main results

- `PaperLib.Matrix.hasStrongObserver_iff_exists_isDarouachObserver`,
  `PaperLib.Matrix.hasStrongObserver_iff_isFilterStronglyDetectable`,
  `PaperLib.Matrix.isFilterStronglyDetectable_iff_ker_and_isTrajectoryStronglyDetectable`,
  `PaperLib.Matrix.isFilterStronglyDetectable_iff_rank_and_rosenbrockPencil`,
  `PaperLib.Matrix.hautus_darouach_strong_detectable_tfae`.
- `PaperLib.Matrix.exists_gdm_unbiased_isSchurStable_iff_rosenbrockPencil_of_rank_eq_card`,
  `PaperLib.Matrix.exists_gdm_unbiased_isSchurStable_iff_of_rank_eq_card`.

## References

- M. L. J. Hautus, *Strong detectability and observers*, Linear Algebra and its Applications
  50:353–368 (1983), DOI `10.1016/0024-3795(83)90061-7`.
- M. L. J. Hautus and L. M. Silverman, *System structure and singular control*, Linear Algebra and
  its Applications 50:369–402 (1983), DOI `10.1016/0024-3795(83)90062-9`.
- A. S. Morse, *Structural invariants of linear multivariable systems*, SIAM Journal on Control
  11:446–465 (1973), DOI `10.1137/0311037`.
-/

public section

open Filter Matrix
open scoped Matrix Topology

namespace PaperLib.Matrix

/-! ### 1. Hautus–Darouach five-way equivalence -/

section HautusDarouachAndGDM
section HautusDarouachHelpers

private lemma map_ofReal_mul {m n p : Type*} [Fintype n] (X : Matrix m n ℝ) (Y : Matrix n p ℝ) :
    (X * Y).map Complex.ofRealHom = X.map Complex.ofRealHom * Y.map Complex.ofRealHom := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_sub {m n : Type*} (X Y : Matrix m n ℝ) :
    (X - Y).map Complex.ofRealHom = X.map Complex.ofRealHom - Y.map Complex.ofRealHom := by
  ext i j; simp

private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofRealHom = 1 := by ext i j; simp [Matrix.one_apply]

private lemma re_map_ofReal_mulVec {m n : Type*} [Fintype n] (X : Matrix m n ℝ) (v : n → ℂ) :
    (fun i ↦ ((X.map Complex.ofRealHom *ᵥ v) i).re) = X *ᵥ fun j ↦ (v j).re := by
  ext i; simp [Matrix.mulVec, dotProduct, Complex.re_sum]

private lemma ker_le_ker_iff_exists_mul {K α β γ : Type*} [Field K]
    [Fintype α] [Fintype β] (M : Matrix β α K) (N : Matrix γ α K) :
    LinearMap.ker M.mulVecLin ≤ LinearMap.ker N.mulVecLin ↔ ∃ X : Matrix γ β K, X * M = N := by
  classical
  refine ⟨fun hker ↦ ?_, fun ⟨X, hX⟩ v hv ↦ ?_⟩
  · let qMap := Submodule.liftQ (LinearMap.ker M.mulVecLin) N.mulVecLin hker
    let gRange := qMap.comp M.mulVecLin.quotKerEquivRange.symm.toLinearMap
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
      (LinearMap.range M.mulVecLin).subtype (Submodule.ker_subtype _)
    let g : (β → K) →ₗ[K] (γ → K) := gRange.comp L; refine ⟨LinearMap.toMatrix' g, ?_⟩
    have hcomp : ∀ v : α → K, g (M.mulVecLin v) = N.mulVecLin v := fun v ↦ by
      have hLv : L (M.mulVecLin.rangeRestrict v) = M.mulVecLin.rangeRestrict v := by
        simpa [LinearMap.comp_apply] using DFunLike.congr_fun hL (M.mulVecLin.rangeRestrict v)
      have hsymm : M.mulVecLin.quotKerEquivRange.symm (M.mulVecLin.rangeRestrict v) =
          (LinearMap.ker M.mulVecLin).mkQ v :=
        M.mulVecLin.quotKerEquivRange_symm_apply_image v ⟨v, rfl⟩
      change qMap (M.mulVecLin.quotKerEquivRange.symm (L (M.mulVecLin.rangeRestrict v))) = _
      rw [hLv, hsymm]; simp [qMap]
    ext i j; have hij := congr_fun (hcomp (Pi.single j 1)) i
    have hlhs : (LinearMap.toMatrix' g * M) i j = g (M.mulVecLin (Pi.single j 1)) i := by
      have hmv := congr_fun (LinearMap.toMatrix'_mulVec g (M *ᵥ Pi.single j 1)) i
      rw [mulVec_mulVec] at hmv; simpa [mulVec_single] using hmv
    have hrhs : N.mulVecLin (Pi.single j 1) i = N i j := by simp [mulVec_single]
    rw [hlhs, hij, hrhs]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢; rw [← hX, ← mulVec_mulVec, hv, mulVec_zero]

private def strongObsErr {n p q r : Type*} [Fintype n] [Fintype p] [Fintype q] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ)
    (N : Matrix r r ℝ) (J : Matrix r p ℝ) (M : Matrix n r ℝ) (E : Matrix n p ℝ)
    (x₀ : n → ℝ) (z₀ : r → ℝ) (d : ℕ → q → ℝ) (k : ℕ) : n → ℝ :=
  unknownInputState A B x₀ d k - uioEst N J M E z₀ (unknownInputOutput A B C D x₀ d) k

private lemma strongObsErr_zero_zero {n p q r : Type*} [Fintype n] [Fintype p] [Fintype q]
    [Fintype r] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ)
    (N : Matrix r r ℝ) (J : Matrix r p ℝ) (M : Matrix n r ℝ) (E : Matrix n p ℝ) (k : ℕ) :
    strongObsErr A B C D N J M E 0 0 0 k = 0 := by
  have hx0 : ∀ m, unknownInputState A B 0 0 m = 0 := fun m ↦ by
    induction m with | zero => simp | succ m ih => simp [ih]
  have hy0 : unknownInputOutput A B C D 0 0 = 0 := by ext m i; simp [hx0 m]
  have hz0 : ∀ m, uioState N J 0 0 m = 0 := fun m ↦ by
    induction m with | zero => simp | succ m ih => simp [ih]
  simp [strongObsErr, hx0 k, hy0, hz0 k]

private lemma strongObsErr_linear {n p q r : Type*} [Fintype n] [Fintype p] [Fintype q] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ)
    (N : Matrix r r ℝ) (J : Matrix r p ℝ) (M : Matrix n r ℝ) (E : Matrix n p ℝ)
    (a b : ℝ) (x₁ x₂ : n → ℝ) (d₁ d₂ : ℕ → q → ℝ) (k : ℕ) :
    strongObsErr A B C D N J M E (a • x₁ + b • x₂) 0 (fun t ↦ a • d₁ t + b • d₂ t) k =
      a • strongObsErr A B C D N J M E x₁ 0 d₁ k +
        b • strongObsErr A B C D N J M E x₂ 0 d₂ k := by
  have hst : ∀ t, unknownInputState A B (a • x₁ + b • x₂) (fun s ↦ a • d₁ s + b • d₂ s) t =
      a • unknownInputState A B x₁ d₁ t + b • unknownInputState A B x₂ d₂ t := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => simp only [unknownInputState_succ, ih, mulVec_add, mulVec_smul, smul_add]; abel
  have hout : ∀ t, unknownInputOutput A B C D (a • x₁ + b • x₂) (fun s ↦ a • d₁ s + b • d₂ s) t =
      a • unknownInputOutput A B C D x₁ d₁ t + b • unknownInputOutput A B C D x₂ d₂ t := fun t ↦ by
    simp only [unknownInputOutput_apply, hst t, mulVec_add, mulVec_smul, smul_add]; abel
  have huio : ∀ t, uioState N J 0
        (unknownInputOutput A B C D (a • x₁ + b • x₂) (fun s ↦ a • d₁ s + b • d₂ s)) t =
      a • uioState N J 0 (unknownInputOutput A B C D x₁ d₁) t +
        b • uioState N J 0 (unknownInputOutput A B C D x₂ d₂) t := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => simp only [uioState_succ, ih, hout t, mulVec_add, mulVec_smul, smul_add]; abel
  rw [strongObsErr, strongObsErr, strongObsErr, uioEst_apply, uioEst_apply, uioEst_apply,
    hst k, huio k, hout k]; simp only [mulVec_add, mulVec_smul, smul_add, smul_sub]; abel

private lemma strongObsErr_congr_le {n p q r : Type*} [Fintype n] [Fintype p] [Fintype q]
    [Fintype r] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ)
    (N : Matrix r r ℝ) (J : Matrix r p ℝ) (M : Matrix n r ℝ) (E : Matrix n p ℝ)
    (x₀ : n → ℝ) (z₀ : r → ℝ) {d₁ d₂ : ℕ → q → ℝ} {k : ℕ} (hd : ∀ t ≤ k, d₁ t = d₂ t) :
    strongObsErr A B C D N J M E x₀ z₀ d₁ k = strongObsErr A B C D N J M E x₀ z₀ d₂ k := by
  have hst : ∀ t ≤ k, unknownInputState A B x₀ d₁ t = unknownInputState A B x₀ d₂ t := by
    intro t ht; induction t with
    | zero => simp
    | succ t ih =>
      rw [unknownInputState_succ, unknownInputState_succ, ih (by omega), hd t (by omega)]
  have hout : ∀ t ≤ k, unknownInputOutput A B C D x₀ d₁ t = unknownInputOutput A B C D x₀ d₂ t :=
    fun t ht ↦ by rw [unknownInputOutput_apply, unknownInputOutput_apply, hst t ht, hd t ht]
  have huio : ∀ t ≤ k, uioState N J z₀ (unknownInputOutput A B C D x₀ d₁) t =
      uioState N J z₀ (unknownInputOutput A B C D x₀ d₂) t := by
    intro t ht; induction t with
    | zero => simp
    | succ t ih => rw [uioState_succ, uioState_succ, ih (by omega), hout t (by omega)]
  rw [strongObsErr, strongObsErr, uioEst_apply, uioEst_apply, hst k le_rfl, huio k le_rfl,
    hout k le_rfl]

private lemma strongObsErr_shift_impulse {n p q r : Type*} [Fintype n] [Fintype p] [Fintype q]
    [Fintype r] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ)
    (N : Matrix r r ℝ) (J : Matrix r p ℝ) (M : Matrix n r ℝ) (E : Matrix n p ℝ)
    (m s : ℕ) (u : q → ℝ) :
    strongObsErr A B C D N J M E 0 0 (fun t ↦ if t = m then u else 0) (m + s) =
      strongObsErr A B C D N J M E 0 0 (fun t ↦ if t = 0 then u else 0) s := by
  let dm : ℕ → q → ℝ := fun t ↦ if t = m then u else 0
  let d0 : ℕ → q → ℝ := fun t ↦ if t = 0 then u else 0
  have hx_lt : ∀ t ≤ m, unknownInputState A B 0 dm t = 0 := by
    intro t ht; induction t with
    | zero => simp
    | succ t ih => have hne : t ≠ m := by omega
                   simp [unknownInputState_succ, ih (by omega), dm, hne]
  have hy_lt : ∀ t < m, unknownInputOutput A B C D 0 dm t = 0 := fun t ht ↦ by
    have hne : t ≠ m := by omega
    simp [unknownInputOutput_apply, hx_lt t ht.le, dm, hne]
  have hz_lt : ∀ t ≤ m, uioState N J 0 (unknownInputOutput A B C D 0 dm) t = 0 := by
    intro t ht; induction t with
    | zero => simp
    | succ t ih =>
      rw [uioState_succ, ih (by omega), hy_lt t (by omega), mulVec_zero, mulVec_zero, add_zero]
  have hst : ∀ j, unknownInputState A B 0 dm (m + j) = unknownInputState A B 0 d0 j := fun j ↦ by
    induction j with
    | zero => simpa using hx_lt m le_rfl
    | succ j ih =>
      rw [← add_assoc, unknownInputState_succ, unknownInputState_succ, ih]
      have hdm : dm (m + j) = d0 j := by by_cases hj : j = 0 <;> simp [dm, d0, hj]
      rw [hdm]
  have hout : ∀ j, unknownInputOutput A B C D 0 dm (m + j) =
      unknownInputOutput A B C D 0 d0 j := fun j ↦ by
    rw [unknownInputOutput_apply, unknownInputOutput_apply, hst j]
    have hdm : dm (m + j) = d0 j := by by_cases hj : j = 0 <;> simp [dm, d0, hj]
    rw [hdm]
  have huio : ∀ j, uioState N J 0 (unknownInputOutput A B C D 0 dm) (m + j) =
      uioState N J 0 (unknownInputOutput A B C D 0 d0) j := fun j ↦ by
    induction j with
    | zero => simpa using hz_lt m le_rfl
    | succ j ih => rw [← add_assoc, uioState_succ, uioState_succ, ih, hout j]
  change unknownInputState A B 0 dm (m + s) - uioEst N J M E 0 _ (m + s) =
    unknownInputState A B 0 d0 s - uioEst N J M E 0 _ s
  rw [uioEst_apply, uioEst_apply, hst s, huio s, hout s]

private lemma strongObsErr_impulse_eq_zero {n p q r : Type*} [Fintype n] [Fintype p] [Fintype q]
    [Fintype r] {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    {N : Matrix r r ℝ} {J : Matrix r p ℝ} {M : Matrix n r ℝ} {E : Matrix n p ℝ}
    (hS : IsStrongObserver A B C D N J M E) (s : ℕ) (u : q → ℝ) :
    strongObsErr A B C D N J M E 0 0 (fun t ↦ if t = 0 then u else 0) s = 0 := by
  classical
  rw [isStrongObserver_iff] at hS
  let v := strongObsErr A B C D N J M E 0 0 (fun t ↦ if t = 0 then u else 0) s
  by_contra hv; have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let nextPair : (ℕ → q → ℝ) × ℕ → (ℕ → q → ℝ) × ℕ := fun st ↦
    let N_find := Nat.find (Metric.tendsto_atTop.mp (hS 0 0 st.1) (‖v‖ / 2) (half_pos hv_pos))
    let mNext := max (st.2 + s + 1) N_find; ((fun t ↦ st.1 t + if t = mNext then u else 0), mNext)
  let seq : ℕ → (ℕ → q → ℝ) × ℕ := Nat.rec ((fun _ ↦ 0), 0) fun _ st ↦ nextPair st
  have hm_lt : ∀ K, (seq K).2 + s < (seq (K + 1)).2 := fun K ↦ by
    change (seq K).2 + s < max ((seq K).2 + s + 1) _; omega
  have hm_mono : StrictMono fun K ↦ (seq K).2 :=
    strictMono_nat_of_lt_succ fun K ↦ Nat.lt_of_le_of_lt (Nat.le_add_right _ s) (hm_lt K)
  have hseq_unchanged : ∀ K j, ∀ t ≤ (seq K).2 + s, (seq (K + j)).1 t = (seq K).1 t := by
    intro K j; induction j with
    | zero => intro _ _; rfl
    | succ j ih =>
      intro t ht; have h1 : K + 1 ≤ K + j + 1 := by omega
      have hle : (seq K).2 + s < (seq (K + j + 1)).2 := (hm_lt K).trans_le (hm_mono.monotone h1)
      have hne : t ≠ (seq (K + j + 1)).2 := by omega
      change (seq (K + j)).1 t + (if t = (seq (K + j + 1)).2 then u else 0) = _
      rw [show (if t = (seq (K + j + 1)).2 then u else 0) = 0 from by simp [hne], add_zero, ih t ht]
  let dInf : ℕ → q → ℝ := fun t ↦ (seq (t + 1)).1 t
  have hdInf_eq : ∀ K, ∀ t ≤ (seq (K + 1)).2 + s, dInf t = (seq (K + 1)).1 t := by
    intro K t ht; by_cases htk : t + 1 ≤ K + 1
    · obtain ⟨j, hj⟩ : ∃ j, K + 1 = (t + 1) + j := ⟨K - t, by omega⟩
      have ht_le : t ≤ (seq (t + 1)).2 + s := by
        have h1 : t + 1 ≤ (seq (t + 1)).2 := hm_mono.id_le (t + 1); omega
      dsimp [dInf]; rw [hj, hseq_unchanged (t + 1) j t ht_le]
    · obtain ⟨j, hj⟩ : ∃ j, t + 1 = (K + 1) + j := ⟨t - K, by omega⟩
      dsimp [dInf]; rw [hj, hseq_unchanged (K + 1) j t ht]
  have herr_ge : ∀ K, ‖v‖ / 2 ≤ ‖strongObsErr A B C D N J M E 0 0 dInf ((seq (K + 1)).2 + s)‖ := by
    intro K; let mNext := (seq (K + 1)).2
    have hcongr := strongObsErr_congr_le A B C D N J M E 0 0 (hdInf_eq K)
    have hsplit : strongObsErr A B C D N J M E 0 0 (seq (K + 1)).1 (mNext + s) =
        strongObsErr A B C D N J M E 0 0 (seq K).1 (mNext + s) + v := by
      have hlin := strongObsErr_linear A B C D N J M E 1 1 0 0 (seq K).1
        (fun t ↦ if t = mNext then u else 0) (mNext + s)
      simp only [one_smul, add_zero] at hlin
      change strongObsErr A B C D N J M E 0 0
        (fun t ↦ (seq K).1 t + if t = mNext then u else 0) (mNext + s) = _
      rw [hlin, strongObsErr_shift_impulse]
    have hsmall : ‖strongObsErr A B C D N J M E 0 0 (seq K).1 (mNext + s)‖ < ‖v‖ / 2 := by
      have hspec := Nat.find_spec
        (Metric.tendsto_atTop.mp (hS 0 0 (seq K).1) (‖v‖ / 2) (half_pos hv_pos))
      have hge : Nat.find (Metric.tendsto_atTop.mp (hS 0 0 (seq K).1) (‖v‖ / 2) (half_pos hv_pos))
          ≤ mNext + s := (le_max_right ((seq K).2 + s + 1) _).trans (Nat.le_add_right mNext s)
      simpa [strongObsErr, dist_zero_right] using hspec (mNext + s) hge
    rw [hcongr, hsplit]
    have htri := norm_sub_le (strongObsErr A B C D N J M E 0 0 (seq K).1 (mNext + s) + v)
      (strongObsErr A B C D N J M E 0 0 (seq K).1 (mNext + s))
    rw [add_sub_cancel_left] at htri; linarith
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hS 0 0 dInf) (‖v‖ / 2) (half_pos hv_pos)
  have hge_N₀ : N₀ ≤ (seq (N₀ + 1)).2 + s :=
    (Nat.le_succ N₀).trans ((hm_mono.id_le (N₀ + 1)).trans (Nat.le_add_right _ s))
  have hlt : ‖strongObsErr A B C D N J M E 0 0 dInf ((seq (N₀ + 1)).2 + s)‖ < ‖v‖ / 2 := by
    simpa [strongObsErr, dist_zero_right] using hN₀ ((seq (N₀ + 1)).2 + s) hge_N₀
  linarith [herr_ge N₀]

private lemma strongObsErr_zero_input_of_hasStrongObserver {n p q r : Type*}
    [Fintype n] [Fintype p] [Fintype q] [Fintype r]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    {N : Matrix r r ℝ} {J : Matrix r p ℝ} {M : Matrix n r ℝ} {E : Matrix n p ℝ}
    (hS : IsStrongObserver A B C D N J M E) (x₀ : n → ℝ) (d : ℕ → q → ℝ) (k : ℕ) :
    strongObsErr A B C D N J M E x₀ 0 d k = strongObsErr A B C D N J M E x₀ 0 0 k := by
  have hd_zero : ∀ c : ℕ,
      strongObsErr A B C D N J M E 0 0 (fun t ↦ if t < c then d t else 0) k = 0 := by
    intro c; induction c with
    | zero =>
      have h0 : (fun t ↦ if t < 0 then d t else 0) = (0 : ℕ → q → ℝ) := by ext t j; simp
      rw [h0]; exact strongObsErr_zero_zero A B C D N J M E k
    | succ c ih =>
      have hfun : (fun t ↦ if t < c + 1 then d t else 0) =
          fun t ↦ (1 : ℝ) • (if t < c then d t else 0) + (1 : ℝ) • (if t = c then d c else 0) := by
        ext t j; simp only [one_smul]
        by_cases hlt : t < c
        · have hne : t ≠ c := by omega
          have hlt1 : t < c + 1 := by omega
          simp [hlt, hlt1, hne]
        · by_cases heq : t = c
          · subst heq; simp
          · have hnot : ¬ t < c + 1 := by omega
            simp [hlt, heq, hnot]
      have hlin := strongObsErr_linear A B C D N J M E 1 1 0 0
        (fun t ↦ if t < c then d t else 0) (fun t ↦ if t = c then d c else 0) k
      simp only [smul_zero, add_zero] at hlin; rw [hfun, hlin, one_smul, one_smul, ih, zero_add]
      by_cases hkc : k < c
      · refine (strongObsErr_congr_le A B C D N J M E 0 0 (d₂ := 0) fun t ht ↦ ?_).trans
          (strongObsErr_zero_zero A B C D N J M E k)
        have hne : t ≠ c := by omega
        simp [hne]
      · obtain ⟨s, rfl⟩ : ∃ s, k = c + s := ⟨k - c, by omega⟩
        rw [strongObsErr_shift_impulse]; exact strongObsErr_impulse_eq_zero hS s (d c)
  have hcongr : strongObsErr A B C D N J M E x₀ 0 d k =
      strongObsErr A B C D N J M E x₀ 0 (fun t ↦ if t < k + 1 then d t else 0) k :=
    strongObsErr_congr_le A B C D N J M E x₀ 0 fun t ht ↦ by
      have hlt : t < k + 1 := by omega
      simp [hlt]
  have hlin := strongObsErr_linear A B C D N J M E 1 1 x₀ 0 0
    (fun t ↦ if t < k + 1 then d t else 0) k
  simp only [one_smul, smul_zero, add_zero] at hlin
  have h0sum : (fun t ↦ (0 : ℕ → q → ℝ) t + (if t < k + 1 then d t else 0)) =
      fun t ↦ if t < k + 1 then d t else 0 := by ext t j; simp
  rw [h0sum] at hlin; rw [hcongr, hlin, hd_zero (k + 1), add_zero]

private lemma isFilterStronglyDetectable_of_hasStrongObserver {n p q : Type*}
    [Fintype n] [Fintype p] [Fintype q]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (hobs : HasStrongObserver A B C D) : IsFilterStronglyDetectable A B C D := by
  classical
  rw [isFilterStronglyDetectable_iff]
  obtain ⟨r, N, J, M, E, hS⟩ := hasStrongObserver_iff.mp hobs
  intro x₀ d hbdd hy0
  have hzero_est : ∀ m, uioEst N J M E 0 (unknownInputOutput A B C D (x₀ m) (d m)) m = 0 := by
    intro m; have hz : ∀ t ≤ m, uioState N J 0 (unknownInputOutput A B C D (x₀ m) (d m)) t = 0 :=
      fun t ht ↦ by induction t with
      | zero => simp
      | succ t ih =>
        rw [uioState_succ, ih (by omega), hy0 m t (by omega), mulVec_zero, mulVec_zero, add_zero]
    rw [uioEst_apply, hz m le_rfl, hy0 m m le_rfl, mulVec_zero, mulVec_zero, add_zero]
  have herr_eq : ∀ m, unknownInputState A B (x₀ m) (d m) m =
      strongObsErr A B C D N J M E (x₀ m) 0 0 m := fun m ↦ by
    have h1 := strongObsErr_zero_input_of_hasStrongObserver hS (x₀ m) (d m) m
    rwa [strongObsErr, hzero_est m, sub_zero] at h1
  let T : ℕ → (n → ℝ) →ₗ[ℝ] (n → ℝ) := fun m ↦
    { toFun := fun v ↦ strongObsErr A B C D N J M E v 0 0 m
      map_add' := fun u v ↦ by
        have h1 := strongObsErr_linear A B C D N J M E 1 1 u v 0 0 m
        rw [one_smul, one_smul, one_smul, one_smul] at h1
        have hcongr := strongObsErr_congr_le A B C D N J M E (u + v) 0
          (d₁ := 0) (d₂ := fun t ↦ (1 : ℝ) • (0 : ℕ → q → ℝ) t + (1 : ℝ) • (0 : ℕ → q → ℝ) t)
          (k := m) (fun _ _ ↦ by ext j; simp)
        exact hcongr.trans h1
      map_smul' := fun c u ↦ by
        have h1 := strongObsErr_linear A B C D N J M E c 0 u 0 0 0 m
        rw [zero_smul, add_zero, strongObsErr_zero_zero, smul_zero, add_zero] at h1
        have hcongr := strongObsErr_congr_le A B C D N J M E (c • u) 0
          (d₁ := 0) (d₂ := fun t ↦ c • (0 : ℕ → q → ℝ) t + (0 : ℝ) • (0 : ℕ → q → ℝ) t)
          (k := m) (fun _ _ ↦ by ext j; simp)
        exact hcongr.trans h1 }
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hsum_eq : ∀ m, unknownInputState A B (x₀ m) (d m) m =
      ∑ i : n, x₀ m i • T m (Pi.single i 1) := fun m ↦ by
    rw [herr_eq m]; change T m (x₀ m) = _
    conv_lhs => rw [← Finset.univ_sum_single (x₀ m)]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : Pi.single i (x₀ m i) = x₀ m i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [hs, map_smul]
  have hcoord_lim : ∀ i : n, Tendsto (fun m ↦ x₀ m i • T m (Pi.single i 1)) atTop (𝓝 0) := by
    intro i
    have hTi : Tendsto (fun m ↦ T m (Pi.single i 1)) atTop (𝓝 0) :=
      isStrongObserver_iff.mp hS (Pi.single i 1) 0 0
    have hnorm_rhs : Tendsto (fun m ↦ max C₀ 0 * ‖T m (Pi.single i 1)‖) atTop (𝓝 0) := by
      simpa using hTi.norm.const_mul (max C₀ 0)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hnorm_rhs)
    rw [norm_smul, Real.norm_eq_abs]
    have hxi : |x₀ m i| ≤ max C₀ 0 :=
      (norm_le_pi_norm (x₀ m) i).trans ((hC₀ (x₀ m) ⟨m, rfl⟩).trans (le_max_left C₀ 0))
    exact mul_le_mul_of_nonneg_right hxi (norm_nonneg _)
  have hfin_sum : ∀ (s : Finset n),
      Tendsto (fun m ↦ ∑ i ∈ s, x₀ m i • T m (Pi.single i 1)) atTop (𝓝 0) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; simpa using (hcoord_lim a).add ih
  exact (hfin_sum Finset.univ).congr fun m ↦ (hsum_eq m).symm

private lemma ker_and_trajectory_of_isFilterStronglyDetectable {n p q : Type*}
    [Fintype n] [Fintype q]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (hf : IsFilterStronglyDetectable A B C D) :
    (∀ d₀ d₁ : q → ℝ, D *ᵥ d₀ = 0 → (C * B) *ᵥ d₀ + D *ᵥ d₁ = 0 → B *ᵥ d₀ = 0) ∧
      IsTrajectoryStronglyDetectable A B C D := by
  rw [isFilterStronglyDetectable_iff] at hf
  rw [isTrajectoryStronglyDetectable_iff]
  refine ⟨fun d₀ d₁ hDd₀ hCB ↦ ?_, fun x₀ d hy0 ↦ ?_⟩
  · let xSeq : ℕ → n → ℝ := fun _ ↦ 0
    let dSeq : ℕ → ℕ → q → ℝ := fun m t ↦
      if m = 0 then 0 else if t = m - 1 then d₀ else if t = m then d₁ else 0
    have hbdd : Bornology.IsBounded (Set.range xSeq) := by
      rw [isBounded_iff_forall_norm_le]; exact ⟨0, by rintro _ ⟨_, rfl⟩; simp [xSeq]⟩
    have hx_lt : ∀ m ≥ 1, ∀ t ≤ m - 1, unknownInputState A B 0 (dSeq m) t = 0 := by
      intro m hm t ht; induction t with
      | zero => simp
      | succ t ih =>
        have h1 : t ≠ m - 1 := by omega
        have h2 : t ≠ m := by omega
        have hm0 : m ≠ 0 := by omega
        rw [unknownInputState_succ, ih (by omega)]; simp [dSeq, hm0, h1, h2]
    have hx_end : ∀ m ≥ 1, unknownInputState A B 0 (dSeq m) m = B *ᵥ d₀ := by
      intro m hm; obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [unknownInputState_succ, hx_lt (k + 1) (by omega) k (by omega)]; simp [dSeq]
    have hy0 : ∀ m, ∀ t ≤ m, unknownInputOutput A B C D (xSeq m) (dSeq m) t = 0 := by
      intro m t ht; by_cases hm : m = 0
      · subst hm; have ht0 : t = 0 := by omega
        subst ht0; simp [xSeq, dSeq]
      · have hm1 : 1 ≤ m := by omega
        by_cases htm : t = m
        · subst htm; rw [unknownInputOutput_apply, hx_end t hm1]
          have hne : t ≠ t - 1 := by omega
          simpa [dSeq, hm, hne, ← mulVec_mulVec] using hCB
        · by_cases htm1 : t = m - 1
          · subst htm1; rw [unknownInputOutput_apply, hx_lt m hm1 (m - 1) le_rfl]
            simpa [dSeq, hm] using hDd₀
          · rw [unknownInputOutput_apply, hx_lt m hm1 t (by omega)]; simp [dSeq, hm, htm, htm1]
    have hlim : Tendsto (fun _ : ℕ ↦ B *ᵥ d₀) atTop (𝓝 0) :=
      ((hf xSeq dSeq hbdd hy0).comp (tendsto_add_atTop_nat 1)).congr fun k ↦
        hx_end (k + 1) (by omega)
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  · have hbdd : Bornology.IsBounded (Set.range fun _ : ℕ ↦ x₀) := by
      rw [isBounded_iff_forall_norm_le]; exact ⟨‖x₀‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    exact hf (fun _ ↦ x₀) (fun _ ↦ d) hbdd fun _ t _ ↦ hy0 t

private lemma rosenbrock_of_trajectory {n p q : Type*} [Fintype n] [DecidableEq n]
    [Finite p] [Fintype q]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (htraj : IsTrajectoryStronglyDetectable A B C D) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    (rosenbrockPencil A B C D z).rank = Fintype.card n + (Matrix.fromRows B D).rank := by
  rw [isTrajectoryStronglyDetectable_iff] at htraj
  rw [rank_rosenbrockPencil_eq_iff]; intro v w hv_eq hw_eq; by_contra hv_ne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  have hx_re : ∀ (u_v : n → ℂ) (u_w : q → ℂ),
      (A.map Complex.ofRealHom) *ᵥ u_v + (B.map Complex.ofRealHom) *ᵥ u_w = z • u_v →
      (C.map Complex.ofRealHom) *ᵥ u_v + (D.map Complex.ofRealHom) *ᵥ u_w = 0 →
      Tendsto (fun k : ℕ ↦ ((z ^ k) * u_v i₀).re) atTop (𝓝 0) := by
    intro u_v u_w hAu hCu; let ux₀ : n → ℝ := fun i ↦ (u_v i).re
    let ud : ℕ → q → ℝ := fun k j ↦ ((z ^ k) * u_w j).re
    have hux : ∀ k : ℕ, unknownInputState A B ux₀ ud k = fun i ↦ ((z ^ k) * u_v i).re := fun k ↦ by
      induction k with
      | zero => ext i; simp [ux₀]
      | succ k ih =>
        rw [unknownInputState_succ, ih]
        have hzkA : A *ᵥ (fun i ↦ ((z ^ k) * u_v i).re) =
            fun i ↦ ((A.map Complex.ofRealHom *ᵥ ((z ^ k) • u_v)) i).re := by
          simpa [Pi.smul_apply] using (re_map_ofReal_mulVec A ((z ^ k) • u_v)).symm
        have hzkB : B *ᵥ ud k = fun i ↦ ((B.map Complex.ofRealHom *ᵥ ((z ^ k) • u_w)) i).re := by
          simpa [ud, Pi.smul_apply] using (re_map_ofReal_mulVec B ((z ^ k) • u_w)).symm
        rw [hzkA, hzkB]; ext i
        have hlin : A.map Complex.ofRealHom *ᵥ ((z ^ k) • u_v) +
            B.map Complex.ofRealHom *ᵥ ((z ^ k) • u_w) = (z ^ (k + 1)) • u_v := by
          rw [mulVec_smul, mulVec_smul, ← smul_add, hAu, smul_smul, pow_succ]
        simpa [Pi.add_apply, Pi.smul_apply] using congr_arg Complex.re (congr_fun hlin i)
    have huy : ∀ k : ℕ, unknownInputOutput A B C D ux₀ ud k = 0 := fun k ↦ by
      rw [unknownInputOutput_apply, hux k]
      have hzkC : C *ᵥ (fun i ↦ ((z ^ k) * u_v i).re) =
          fun l ↦ ((C.map Complex.ofRealHom *ᵥ ((z ^ k) • u_v)) l).re := by
        simpa [Pi.smul_apply] using (re_map_ofReal_mulVec C ((z ^ k) • u_v)).symm
      have hzkD : D *ᵥ ud k = fun l ↦ ((D.map Complex.ofRealHom *ᵥ ((z ^ k) • u_w)) l).re := by
        simpa [ud, Pi.smul_apply] using (re_map_ofReal_mulVec D ((z ^ k) • u_w)).symm
      rw [hzkC, hzkD]; ext l
      have hsum : C.map Complex.ofRealHom *ᵥ ((z ^ k) • u_v) +
          D.map Complex.ofRealHom *ᵥ ((z ^ k) • u_w) = 0 := by
        rw [mulVec_smul, mulVec_smul, ← smul_add, hCu, smul_zero]
      simpa using congr_arg Complex.re (congr_fun hsum l)
    exact ((tendsto_pi_nhds.mp (htraj ux₀ ud huy)) i₀).congr fun k ↦ congr_fun (hux k) i₀
  have hAv : (A.map Complex.ofRealHom) *ᵥ v + (B.map Complex.ofRealHom) *ᵥ w = z • v := by
    have h1 : z • v - (A.map Complex.ofRealHom) *ᵥ v = (B.map Complex.ofRealHom) *ᵥ w := by
      rwa [sub_mulVec, smul_mulVec, one_mulVec] at hv_eq
    rw [← h1]; abel
  have hre_v := hx_re v w hAv hw_eq
  have him_v : Tendsto (fun k : ℕ ↦ ((z ^ k) * v i₀).im) atTop (𝓝 0) := by
    have hre_vi := hx_re (Complex.I • v) (Complex.I • w)
      (by rw [mulVec_smul, mulVec_smul, ← smul_add, hAv, smul_comm])
      (by rw [mulVec_smul, mulVec_smul, ← smul_add, hw_eq, smul_zero])
    have him_eq : ∀ k : ℕ, ((z ^ k) * v i₀).im = -((z ^ k) * (Complex.I • v) i₀).re := fun k ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_comm (z ^ k) Complex.I, mul_assoc, Complex.I_mul_re, neg_neg]
    simpa [him_eq] using hre_vi.neg
  have hzv_zero : Tendsto (fun k : ℕ ↦ (z ^ k) * v i₀) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k : ℕ ↦
        (((z ^ k) * v i₀).re : ℂ) + (((z ^ k) * v i₀).im : ℂ) * Complex.I) atTop (𝓝 0) := by
      have h1 := (Complex.continuous_ofReal.tendsto 0).comp hre_v
      have h2 : Tendsto (fun k : ℕ ↦ (((z ^ k) * v i₀).im : ℂ) * Complex.I) atTop (𝓝 0) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp him_v).mul_const Complex.I
      simpa using h1.add h2
    exact hsum.congr fun k ↦ Complex.re_add_im ((z ^ k) * v i₀)
  have hge_const : ∀ k : ℕ, ‖v i₀‖ ≤ ‖(z ^ k) * v i₀‖ := fun k ↦ by
    rw [norm_mul, norm_pow]; exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hz)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hzv_zero.norm ‖v i₀‖ (norm_pos_iff.mpr hi₀)
  have hlt : ‖(z ^ N₀) * v i₀‖ < ‖v i₀‖ := by simpa [dist_zero_right] using hN₀ N₀ le_rfl
  linarith [hge_const N₀]

private lemma exists_generalized_inverse {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : ∃ F₀ : Matrix β α ℝ, M * F₀ * M = M := by
  classical
  obtain ⟨Y, hY⟩ := (ker_le_ker_iff_exists_mul (Mᵀ * M) M).mp fun v hv ↦ by
    have hv0 : (Mᵀ * M) *ᵥ v = 0 := hv
    have hdot : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = 0 := by
      have h1 : v ⬝ᵥ ((Mᵀ * M) *ᵥ v) = 0 := by rw [hv0, dotProduct_zero]
      rwa [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h1
    rw [LinearMap.mem_ker, mulVecLin_apply]; ext i
    have hi : ((M *ᵥ v) i) ^ 2 ≤ (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
      simp only [dotProduct, sq]
      exact Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    rw [hdot] at hi; exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
  refine ⟨Yᵀ, ?_⟩; let W : Matrix α β ℝ := M - M * Yᵀ * M
  have hMtrW : Mᵀ * W = 0 := by
    have hY_tr : (Mᵀ * M) * Yᵀ = Mᵀ := by
      have htr := congr_arg Matrix.transpose hY; simpa [transpose_mul] using htr
    dsimp [W]; rw [Matrix.mul_sub, ← Matrix.mul_assoc Mᵀ (M * Yᵀ) M, ← Matrix.mul_assoc Mᵀ M Yᵀ,
      hY_tr, sub_self]
  have hWtrW : Wᵀ * W = 0 := by
    have hWtr : Wᵀ = (1 - Mᵀ * Y) * Mᵀ := by
      dsimp [W]; rw [Matrix.sub_mul, Matrix.one_mul, transpose_sub, transpose_mul, transpose_mul,
        transpose_transpose, Matrix.mul_assoc]
    rw [hWtr, Matrix.mul_assoc, hMtrW, Matrix.mul_zero]
  have hW0 : W = 0 := by
    ext i j; have hjj : (Wᵀ * W) j j = 0 := by rw [hWtrW]; rfl
    have hsq : ∑ k : α, (W k j) ^ 2 = 0 := by simpa [Matrix.mul_apply, sq] using hjj
    have hi := Finset.single_le_sum (f := fun k : α ↦ (W k j) ^ 2)
      (fun k _ ↦ sq_nonneg (W k j)) (Finset.mem_univ i)
    rw [hsq] at hi; exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
  exact (sub_eq_zero.mp hW0).symm

private lemma exists_isDarouachObserver_of_rank_and_rosenbrock {n p q : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (hrank : (rankMatchingMatrix B C D).rank = D.rank + (Matrix.fromRows B D).rank)
    (hros : ∀ z : ℂ, 1 ≤ ‖z‖ →
      (rosenbrockPencil A B C D z).rank = Fintype.card n + (Matrix.fromRows B D).rank) :
    ∃ (N : Matrix n n ℝ) (J E : Matrix n p ℝ), IsDarouachObserver A B C D N J E := by
  classical
  obtain ⟨E₀, K₁, hE₀D, hB₀⟩ := (rank_rankMatchingMatrix_eq_iff_exists_decoupling B C D).mp hrank
  let M_rm := rankMatchingMatrix B C D
  have hE₀K₁_rm : Matrix.fromCols E₀ K₁ * M_rm = Matrix.fromCols B 0 := by
    dsimp [M_rm]; rw [rankMatchingMatrix_def, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero,
      hE₀D]
    have h1 : E₀ * (C * B) + K₁ * D = B := by
      have hsub : B - E₀ * (C * B) = K₁ * D := by
        simpa [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] using hB₀
      rw [← hsub]; abel
    rw [h1]
  obtain ⟨F_rm, hM_rm⟩ := exists_generalized_inverse M_rm
  let P_rm : Matrix (p ⊕ p) (p ⊕ p) ℝ := 1 - M_rm * F_rm
  have hP_rm_M : P_rm * M_rm = 0 := by
    dsimp [P_rm]; rw [Matrix.sub_mul, Matrix.one_mul, hM_rm, sub_self]
  let C_stack : Matrix (p ⊕ p) n ℝ := Matrix.fromRows (C * A) C
  let A₁ : Matrix n n ℝ := A - Matrix.fromCols E₀ K₁ * C_stack
  have hdet : IsDetectable A₁ (P_rm * C_stack) := by
    rw [isDetectable_real_iff_pbh]; intro z v hz hv hA₁v hPCv
    let uPair : q ⊕ q → ℂ := (F_rm * C_stack).map Complex.ofRealHom *ᵥ v
    let u₀ : q → ℂ := uPair ∘ Sum.inl
    have hstack_eq : C_stack.map Complex.ofRealHom *ᵥ v =
        M_rm.map Complex.ofRealHom *ᵥ uPair := by
      have h1 : (P_rm * C_stack).map Complex.ofRealHom *ᵥ v =
          C_stack.map Complex.ofRealHom *ᵥ v - M_rm.map Complex.ofRealHom *ᵥ uPair := by
        dsimp [P_rm, uPair]
        rw [Matrix.sub_mul, Matrix.one_mul, map_ofReal_sub, Matrix.mul_assoc, map_ofReal_mul,
          sub_mulVec, ← mulVec_mulVec]
      rw [hPCv] at h1; exact sub_eq_zero.mp h1.symm
    have hCv_Du₀ : (C.map Complex.ofRealHom) *ᵥ v = (D.map Complex.ofRealHom) *ᵥ u₀ := by
      have hmap_s : C_stack.map Complex.ofRealHom =
          Matrix.fromRows ((C * A).map Complex.ofRealHom) (C.map Complex.ofRealHom) := by
        ext (i | i) j <;> rfl
      have hmap_m : M_rm.map Complex.ofRealHom =
          Matrix.fromBlocks (C.map Complex.ofRealHom * B.map Complex.ofRealHom)
            (D.map Complex.ofRealHom) (D.map Complex.ofRealHom) 0 := by
        dsimp [M_rm]; rw [rankMatchingMatrix_def]
        ext (i | i) (j | j)
        · simp [Matrix.mul_apply]
        · rfl
        · rfl
        · simp
      have hinr := congr_arg (· ∘ Sum.inr) hstack_eq
      rw [hmap_s, fromRows_mulVec, hmap_m, fromBlocks_mulVec] at hinr; simpa [u₀] using hinr
    have hBu₀ : (Matrix.fromCols E₀ K₁ * C_stack).map Complex.ofRealHom *ᵥ v =
        (B.map Complex.ofRealHom) *ᵥ u₀ := by
      rw [map_ofReal_mul, ← mulVec_mulVec, hstack_eq, mulVec_mulVec, ← map_ofReal_mul, hE₀K₁_rm]
      have hfc : (Matrix.fromCols B (0 : Matrix n q ℝ)).map Complex.ofRealHom =
          Matrix.fromCols (B.map Complex.ofRealHom) 0 := by ext i (_ | _) <;> simp
      rw [hfc, fromCols_mulVec, zero_mulVec, add_zero]
    have hzv : (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) *ᵥ v =
        (B.map Complex.ofRealHom) *ᵥ (-u₀) := by
      dsimp [A₁] at hA₁v; rw [map_ofReal_sub, sub_mulVec, hBu₀] at hA₁v
      rw [sub_mulVec, smul_mulVec, one_mulVec, ← hA₁v, mulVec_neg]; abel
    have hCD : (C.map Complex.ofRealHom) *ᵥ v + (D.map Complex.ofRealHom) *ᵥ (-u₀) = 0 := by
      rw [hCv_Du₀, mulVec_neg, add_neg_cancel]
    exact hv ((rank_rosenbrockPencil_eq_iff A B C D z).mp (hros z hz) v (-u₀) hzv hCD)
  obtain ⟨L_free, hN_schur⟩ := isDetectable_iff.mp hdet
  let EK : Matrix n (p ⊕ p) ℝ := Matrix.fromCols E₀ K₁ + L_free * P_rm
  let E : Matrix n p ℝ := EK.toCols₁; let K : Matrix n p ℝ := EK.toCols₂
  let N : Matrix n n ℝ := A₁ - L_free * (P_rm * C_stack); let J : Matrix n p ℝ := K + N * E
  have hEK_cols : Matrix.fromCols E K = EK := fromCols_toCols EK
  have hEK_rm : Matrix.fromCols E K * M_rm = Matrix.fromCols B 0 := by
    rw [hEK_cols]; dsimp [EK]
    rw [Matrix.add_mul, Matrix.mul_assoc, hP_rm_M, Matrix.mul_zero, add_zero, hE₀K₁_rm]
  have hEK_blocks : Matrix.fromCols (E * (C * B) + K * D) (E * D) = Matrix.fromCols B 0 := by
    simpa [M_rm, rankMatchingMatrix_def, fromCols_mul_fromBlocks] using hEK_rm
  have hED : E * D = 0 := by
    ext i j; simpa using congr_fun (congr_fun hEK_blocks i) (Sum.inr j)
  have hB_eq : (1 - E * C) * B = K * D := by
    have h1 : E * (C * B) + K * D = B := by
      ext i j; simpa using congr_fun (congr_fun hEK_blocks i) (Sum.inl j)
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; exact sub_eq_of_eq_add' h1.symm
  have hN_eq : (1 - E * C) * A - K * C = N := by
    have h1 : Matrix.fromCols E K * C_stack = E * C * A + K * C := by
      dsimp [C_stack]; rw [fromCols_mul_fromRows, Matrix.mul_assoc]
    have h2 : Matrix.fromCols E K * C_stack =
        Matrix.fromCols E₀ K₁ * C_stack + L_free * (P_rm * C_stack) := by
      rw [hEK_cols]; dsimp [EK]; rw [Matrix.add_mul, Matrix.mul_assoc]
    dsimp [N, A₁]; rw [Matrix.sub_mul, Matrix.one_mul, sub_sub, ← h1, h2, ← sub_sub]
  refine ⟨N, J, E, isDarouachObserver_iff.mpr ⟨hED, ?_, ?_, hN_schur⟩⟩ <;>
    (dsimp [J]; rwa [add_sub_cancel_right])

private lemma hasStrongObserver_of_exists_isDarouachObserver {n p q : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (h : ∃ (N : Matrix n n ℝ) (J E : Matrix n p ℝ), IsDarouachObserver A B C D N J E) :
    HasStrongObserver A B C D := by
  obtain ⟨N, J, E, hD⟩ := h; have hS := hD.isStrongObserver
  let en : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let N' := N.submatrix en.symm en.symm; let J' := J.submatrix en.symm id
  let M' := (1 : Matrix n n ℝ).submatrix id en.symm
  rw [hasStrongObserver_iff]
  refine ⟨Fintype.card n, N', J', M', E, isStrongObserver_iff.mpr fun x₀ z₀ d ↦ ?_⟩
  let z₀_n : n → ℝ := z₀ ∘ en
  have hst : ∀ (y : ℕ → p → ℝ) (k : ℕ), uioState N' J' z₀ y k = uioState N J z₀_n y k ∘ en.symm :=
    fun y k ↦ by
      induction k with
      | zero => ext i; simp [z₀_n]
      | succ k ih =>
        ext i; simp only [uioState_succ, Pi.add_apply, Function.comp_apply, ih]; congr 1
        simp only [N', Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        simpa using (en.symm.sum_comp fun j ↦ N (en.symm i) j * uioState N J z₀_n y k j)
  have hest : ∀ (y : ℕ → p → ℝ) (k : ℕ), uioEst N' J' M' E z₀ y k = uioEst N J 1 E z₀_n y k :=
    fun y k ↦ by
      ext i; simp only [uioEst_apply, Pi.add_apply, hst y k, one_mulVec]; congr 1
      simp only [M', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
      have hsum := en.symm.sum_comp fun j ↦ (1 : Matrix n n ℝ) i j * uioState N J z₀_n y k j
      simpa [Matrix.one_apply] using hsum
  exact (isStrongObserver_iff.mp hS x₀ z₀_n d).congr fun k ↦ by rw [hest]

end HautusDarouachHelpers

section HautusDarouachMain
variable {n p q : Type*} [Fintype n] [Fintype q]

/-- `(A, B, C, D)` admits a strong observer iff it admits a full-order Darouach observer. -/
theorem hasStrongObserver_iff_exists_isDarouachObserver [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} :
    HasStrongObserver A B C D ↔
      ∃ (N : Matrix n n ℝ) (J E : Matrix n p ℝ), IsDarouachObserver A B C D N J E := by
  refine ⟨fun hobs ↦ ?_, hasStrongObserver_of_exists_isDarouachObserver⟩
  obtain ⟨hker, htraj⟩ := ker_and_trajectory_of_isFilterStronglyDetectable
    (isFilterStronglyDetectable_of_hasStrongObserver hobs)
  exact exists_isDarouachObserver_of_rank_and_rosenbrock
    ((rank_rankMatchingMatrix_eq_iff_ker B C D).mpr hker) (rosenbrock_of_trajectory htraj)

/-- **Hautus theorem**: `(A, B, C, D)` admits a strong observer iff it is filter strongly
detectable. -/
theorem hasStrongObserver_iff_isFilterStronglyDetectable [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} :
    HasStrongObserver A B C D ↔ IsFilterStronglyDetectable A B C D := by
  classical
  refine ⟨isFilterStronglyDetectable_of_hasStrongObserver, fun hf ↦ ?_⟩
  obtain ⟨hker, htraj⟩ := ker_and_trajectory_of_isFilterStronglyDetectable hf
  exact hasStrongObserver_of_exists_isDarouachObserver
    (exists_isDarouachObserver_of_rank_and_rosenbrock
      ((rank_rankMatchingMatrix_eq_iff_ker B C D).mpr hker) (rosenbrock_of_trajectory htraj))

/-- **Filter vs. trajectory strong detectability**. -/
theorem isFilterStronglyDetectable_iff_ker_and_isTrajectoryStronglyDetectable [Finite p]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} :
    IsFilterStronglyDetectable A B C D ↔
      (∀ d₀ d₁ : q → ℝ, D *ᵥ d₀ = 0 → (C * B) *ᵥ d₀ + D *ᵥ d₁ = 0 → B *ᵥ d₀ = 0) ∧
        IsTrajectoryStronglyDetectable A B C D := by
  classical
  have := Fintype.ofFinite p
  refine ⟨ker_and_trajectory_of_isFilterStronglyDetectable, fun ⟨hker, htraj⟩ ↦ ?_⟩
  exact isFilterStronglyDetectable_of_hasStrongObserver
    (hasStrongObserver_of_exists_isDarouachObserver
      (exists_isDarouachObserver_of_rank_and_rosenbrock
        ((rank_rankMatchingMatrix_eq_iff_ker B C D).mpr hker) (rosenbrock_of_trajectory htraj)))

/-- **Hautus algebraic characterization of filter strong detectability**. -/
theorem isFilterStronglyDetectable_iff_rank_and_rosenbrockPencil [DecidableEq n] [Finite p]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} :
    IsFilterStronglyDetectable A B C D ↔
      (rankMatchingMatrix B C D).rank = D.rank + (Matrix.fromRows B D).rank ∧
        ∀ z : ℂ, 1 ≤ ‖z‖ →
          (rosenbrockPencil A B C D z).rank = Fintype.card n + (Matrix.fromRows B D).rank := by
  have := Fintype.ofFinite p
  refine ⟨fun hf ↦ ?_, fun ⟨hrank, hros⟩ ↦ ?_⟩
  · obtain ⟨hker, htraj⟩ := ker_and_trajectory_of_isFilterStronglyDetectable hf
    exact ⟨(rank_rankMatchingMatrix_eq_iff_ker B C D).mpr hker, rosenbrock_of_trajectory htraj⟩
  · exact isFilterStronglyDetectable_of_hasStrongObserver
      (hasStrongObserver_of_exists_isDarouachObserver
        (exists_isDarouachObserver_of_rank_and_rosenbrock hrank hros))

/-- **Hautus–Darouach five-way strong detectability equivalence (`List.TFAE`)**. -/
theorem hautus_darouach_strong_detectable_tfae [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    List.TFAE [
      HasStrongObserver A B C D,
      ∃ (N : Matrix n n ℝ) (J E : Matrix n p ℝ), IsDarouachObserver A B C D N J E,
      IsFilterStronglyDetectable A B C D,
      (∀ d₀ d₁ : q → ℝ, D *ᵥ d₀ = 0 → (C * B) *ᵥ d₀ + D *ᵥ d₁ = 0 → B *ᵥ d₀ = 0) ∧
        IsTrajectoryStronglyDetectable A B C D,
      (rankMatchingMatrix B C D).rank = D.rank + (Matrix.fromRows B D).rank ∧
        ∀ z : ℂ, 1 ≤ ‖z‖ →
          (rosenbrockPencil A B C D z).rank = Fintype.card n + (Matrix.fromRows B D).rank] := by
  tfae_have 1 ↔ 2 := hasStrongObserver_iff_exists_isDarouachObserver
  tfae_have 1 ↔ 3 := hasStrongObserver_iff_isFilterStronglyDetectable
  tfae_have 3 ↔ 4 := isFilterStronglyDetectable_iff_ker_and_isTrajectoryStronglyDetectable
  tfae_have 3 ↔ 5 := isFilterStronglyDetectable_iff_rank_and_rosenbrockPencil
  tfae_finish

end HautusDarouachMain

/-! ### 2. Gillijns–De Moor stabilizing filter existence -/

section GDMStabilizingExistence
variable {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype q] [DecidableEq q]

private lemma exists_left_inverse_of_rank_eq_card {D : Matrix p q ℝ}
    (hD : D.rank = Fintype.card q) : ∃ F₀ : Matrix q p ℝ, F₀ * D = 1 := by
  have hinj : Function.Injective D.mulVec := (Matrix.rank_eq_card_iff_mulVec_injective D).mp hD
  exact (ker_le_ker_iff_exists_mul D 1).mp fun v hv ↦ by
    rw [LinearMap.mem_ker, mulVecLin_apply, one_mulVec]
    exact hinj ((show D *ᵥ v = 0 from hv).trans (mulVec_zero D).symm)

/-- **Gillijns–De Moor stabilizing unbiased filter existence (Rosenbrock form)**. -/
theorem exists_gdm_unbiased_isSchurStable_iff_rosenbrockPencil_of_rank_eq_card
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (hD : D.rank = Fintype.card q) :
    (∃ (F : Matrix q p ℝ) (L : Matrix n p ℝ),
      Matrix.fromRows F L * D = Matrix.fromRows 1 0 ∧
        (gdmErrorMatrix A B C F L).IsSchurStable) ↔
      ∀ z : ℂ, 1 ≤ ‖z‖ →
        (rosenbrockPencil A B C D z).rank = Fintype.card n + Fintype.card q := by
  classical
  have hBD_rank : (Matrix.fromRows B D).rank = Fintype.card q :=
    rank_fromRows_eq_card_of_rank_eq_card hD
  refine ⟨fun ⟨F, L, hunb, hschur⟩ z hz ↦ ?_, fun hros ↦ ?_⟩
  · obtain ⟨hFD, hLD⟩ := (fromRows_mul_eq_fromRows_one_zero_iff F L D).mp hunb
    rw [← hBD_rank, rank_rosenbrockPencil_eq_iff]; intro v w hv_eq hw_eq; by_contra hv_ne
    have hFCv : w = -((F * C).map Complex.ofRealHom *ᵥ v) := by
      have h1 := congr_arg (F.map Complex.ofRealHom *ᵥ ·) hw_eq
      rw [mulVec_add, mulVec_mulVec, ← map_ofReal_mul, mulVec_mulVec, ← map_ofReal_mul, hFD,
        map_ofReal_one, one_mulVec, mulVec_zero] at h1
      exact eq_neg_of_add_eq_zero_right h1
    have hLCv : (L * C).map Complex.ofRealHom *ᵥ v = 0 := by
      have h1 := congr_arg (L.map Complex.ofRealHom *ᵥ ·) hw_eq
      rw [mulVec_add, mulVec_mulVec, ← map_ofReal_mul, mulVec_mulVec, ← map_ofReal_mul, hLD,
        Matrix.map_zero _ (map_zero _), zero_mulVec, add_zero, mulVec_zero] at h1; exact h1
    have heig : ((gdmErrorMatrix A B C F L).map Complex.ofRealHom) *ᵥ v = z • v := by
      have hKCv : ((gdmCoupledGain A B F L * C).map Complex.ofRealHom) *ᵥ v =
          -(B.map Complex.ofRealHom *ᵥ w) := by
        have hadd : (gdmCoupledGain A B F L * C).map Complex.ofRealHom =
            A.map Complex.ofRealHom * (L * C).map Complex.ofRealHom +
              B.map Complex.ofRealHom * (F * C).map Complex.ofRealHom := by
          rw [gdmCoupledGain_def, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
          have h1 : (A * (L * C) + B * (F * C)).map Complex.ofRealHom =
              (A * (L * C)).map Complex.ofRealHom + (B * (F * C)).map Complex.ofRealHom := by
            ext i j; simp only [Matrix.map_apply, Matrix.add_apply, map_add]
          rw [h1, map_ofReal_mul A (L * C), map_ofReal_mul B (F * C)]
        rw [hadd, add_mulVec, ← mulVec_mulVec, hLCv, mulVec_zero, zero_add, ← mulVec_mulVec,
          hFCv, mulVec_neg, neg_neg]
      rw [gdmErrorMatrix_def, map_ofReal_sub, sub_mulVec, hKCv, sub_neg_eq_add]
      have hzv : z • v - (A.map Complex.ofRealHom) *ᵥ v = (B.map Complex.ofRealHom) *ᵥ w := by
        rwa [sub_mulVec, smul_mulVec, one_mulVec] at hv_eq
      rw [← hzv]; abel
    exact not_lt_of_ge hz (isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hschur z
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, heig⟩))
  · obtain ⟨F₀, hF₀D⟩ := exists_left_inverse_of_rank_eq_card hD
    let P_D : Matrix p p ℝ := 1 - D * F₀
    have hP_D_D : P_D * D = 0 := by
      dsimp [P_D]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hF₀D, Matrix.mul_one,
        sub_self]
    let A₀ : Matrix n n ℝ := A - B * F₀ * C; let C_D : Matrix p n ℝ := P_D * C
    have hdet : IsDetectable A₀ (C_D * A₀) := by
      rw [isDetectable_real_iff_pbh]; intro z v hz hv hA₀v hCDA₀v
      have hCD_zv : C_D.map Complex.ofRealHom *ᵥ (z • v) = 0 := by
        rwa [← hA₀v, mulVec_mulVec, ← map_ofReal_mul]
      have hz_ne : z ≠ 0 := fun hz0 ↦ by rw [hz0, norm_zero] at hz; linarith
      have hCDv : C_D.map Complex.ofRealHom *ᵥ v = 0 := by
        rw [mulVec_smul] at hCD_zv; exact (smul_eq_zero.mp hCD_zv).resolve_left hz_ne
      let w : q → ℂ := -((F₀ * C).map Complex.ofRealHom *ᵥ v)
      have hCw : (C.map Complex.ofRealHom) *ᵥ v + (D.map Complex.ofRealHom) *ᵥ w = 0 := by
        have h1 : C_D.map Complex.ofRealHom =
            C.map Complex.ofRealHom - D.map Complex.ofRealHom * (F₀ * C).map Complex.ofRealHom := by
          dsimp [C_D, P_D]
          rw [Matrix.sub_mul, Matrix.one_mul, map_ofReal_sub, Matrix.mul_assoc, map_ofReal_mul]
        rw [h1, sub_mulVec, ← mulVec_mulVec] at hCDv
        dsimp [w]; rw [mulVec_neg, ← sub_eq_add_neg]; exact hCDv
      have hAw : (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) *ᵥ v =
          (B.map Complex.ofRealHom) *ᵥ w := by
        have hA₀_exp : A₀.map Complex.ofRealHom *ᵥ v =
            (A.map Complex.ofRealHom) *ᵥ v + (B.map Complex.ofRealHom) *ᵥ w := by
          dsimp [A₀, w]; rw [Matrix.mul_assoc, map_ofReal_sub, map_ofReal_mul, sub_mulVec,
            ← mulVec_mulVec, mulVec_neg, sub_eq_add_neg]
        rw [sub_mulVec, smul_mulVec, one_mulVec, ← hA₀v, hA₀_exp]; abel
      have hros_z := hros z hz; rw [← hBD_rank, rank_rosenbrockPencil_eq_iff] at hros_z
      exact hv (hros_z v w hAw hCw)
    obtain ⟨L₀, hL₀⟩ := isDetectable_iff.mp hdet
    let L : Matrix n p ℝ := L₀ * P_D; let F : Matrix q p ℝ := F₀ * (1 - C * L)
    have hLD : L * D = 0 := by dsimp [L]; rw [Matrix.mul_assoc, hP_D_D, Matrix.mul_zero]
    have hFD : F * D = 1 := by
      dsimp [F]; rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hLD,
        Matrix.mul_zero, sub_zero, hF₀D]
    have hAc_eq : gdmErrorMatrix A B C F L = A₀ * (1 - L₀ * C_D) := by
      have hBF : B * F = B * F₀ - B * F₀ * C * L := by
        dsimp [F]; simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      have hAL_BF : A * L + B * F = A₀ * L + B * F₀ := by dsimp [A₀]; rw [hBF, Matrix.sub_mul]; abel
      have hLC : L * C = L₀ * C_D := by dsimp [L, C_D]; rw [Matrix.mul_assoc]
      rw [gdmErrorMatrix_def, gdmCoupledGain_def, hAL_BF, Matrix.add_mul, Matrix.mul_assoc, hLC]
      dsimp [A₀]; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel
    have h1L₀_A₀ : (1 - L₀ * C_D) * A₀ = A₀ - L₀ * (C_D * A₀) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    refine ⟨F, L, (fromRows_mul_eq_fromRows_one_zero_iff F L D).mpr ⟨hFD, hLD⟩, ?_⟩
    rw [hAc_eq, isSchurStable_mul_comm_iff, h1L₀_A₀]; exact hL₀

/-- **Gillijns–De Moor stabilizing unbiased filter existence**: when `D.rank = Fintype.card q`,
unbiased gains `(F, L)` with Schur-stable `gdmErrorMatrix A B C F L` exist if and only if
`(A, B, C, D)` is filter strongly detectable. -/
theorem exists_gdm_unbiased_isSchurStable_iff_of_rank_eq_card
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (hD : D.rank = Fintype.card q) :
    (∃ (F : Matrix q p ℝ) (L : Matrix n p ℝ),
      Matrix.fromRows F L * D = Matrix.fromRows 1 0 ∧
        (gdmErrorMatrix A B C F L).IsSchurStable) ↔
      IsFilterStronglyDetectable A B C D := by
  rw [exists_gdm_unbiased_isSchurStable_iff_rosenbrockPencil_of_rank_eq_card hD,
    isFilterStronglyDetectable_iff_rank_and_rosenbrockPencil,
    rank_fromRows_eq_card_of_rank_eq_card hD]
  exact ⟨fun hros ↦ ⟨by rw [← rank_fromRows_eq_card_of_rank_eq_card hD]; exact
    rank_rankMatchingMatrix_of_rank_eq_card B C hD, hros⟩, fun h ↦ h.2⟩

end GDMStabilizingExistence
end HautusDarouachAndGDM

/-! ### 3. Two-dimensional witnesses -/

section FinTwoWitnesses

-- **Positive `Fin 2` strong-detectability witness**.
private theorem uio_fin_two_positive_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 1) ℝ),
      D.rank = 1 ∧ IsFilterStronglyDetectable A B C D ∧ HasStrongObserver A B C D ∧
      ∃ (F : Matrix (Fin 1) (Fin 2) ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ),
        Matrix.fromRows F L * D = Matrix.fromRows 1 0 ∧
          (gdmErrorMatrix A B C F L).IsSchurStable := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun | 0, 0 => 0 | 1, 0 => 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => 1
  let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun | 0, 0 => 1 | 1, 0 => 0
  let F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 0, 1 => -1
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 0 | 1, 1 => 1
  have hFD : F * D = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [F, D, Matrix.mul_apply]
  have hLD : L * D = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, D, Matrix.mul_apply]
  have hAc : gdmErrorMatrix A B C F L =
      Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gdmErrorMatrix_apply, gdmCoupledGain_def, A, B, C, F, L, Matrix.mul_apply]
    norm_num
  have hSchur : (gdmErrorMatrix A B C F L).IsSchurStable := by
    have hNil : IsNilpotent (gdmErrorMatrix A B C F L) := by
      refine ⟨2, ?_⟩; rw [hAc, sq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact hNil.isSchurStable
  have hD_rank : D.rank = Fintype.card (Fin 1) := by
    rw [Matrix.rank_eq_card_iff_mulVec_injective]; intro u v huv
    have h1 := congr_arg (F *ᵥ ·) huv
    rwa [mulVec_mulVec, mulVec_mulVec, hFD, one_mulVec, one_mulVec] at h1
  have hunb : Matrix.fromRows F L * D = Matrix.fromRows 1 0 :=
    (fromRows_mul_eq_fromRows_one_zero_iff F L D).mpr ⟨hFD, hLD⟩
  have hf : IsFilterStronglyDetectable A B C D :=
    (exists_gdm_unbiased_isSchurStable_iff_of_rank_eq_card hD_rank).mp ⟨F, L, hunb, hSchur⟩
  exact ⟨A, B, C, D, by simpa using hD_rank, hf,
    hasStrongObserver_iff_isFilterStronglyDetectable.mpr hf, F, L, hunb, hSchur⟩

-- **Delay separation witness on `Fin 2`**: pure-delay plant satisfying trajectory strong
-- detectability and full Rosenbrock pencil rank on `{z : ℂ | 1 ≤ ‖z‖}`, yet failing rank matching,
-- filter strong detectability, and strong observer existence.
private theorem uio_fin_two_delay_separation_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun | 0, _ => 0 | 1, 0 => 1 | 1, 1 => 0
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun | 0, 0 => 1 | 1, 0 => 0
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 0 | 0, 1 => 1
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    IsTrajectoryStronglyDetectable A B C D ∧
      (∀ z : ℂ, 1 ≤ ‖z‖ →
        (rosenbrockPencil A B C D z).rank = 2 + (Matrix.fromRows B D).rank) ∧
      (rankMatchingMatrix B C D).rank ≠ D.rank + (Matrix.fromRows B D).rank ∧
      ¬ IsFilterStronglyDetectable A B C D ∧ ¬ HasStrongObserver A B C D := by
  intro A B C D
  have hCB : C * B = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [C, B, Matrix.mul_apply, Fin.sum_univ_two]
  have htraj : IsTrajectoryStronglyDetectable A B C D := by
    rw [isTrajectoryStronglyDetectable_iff]
    intro x₀ d hy0
    have hx1 : ∀ k : ℕ, unknownInputState A B x₀ d k 1 = 0 := fun k ↦ by
      simpa [unknownInputOutput_apply, C, D, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congr_fun (hy0 k) 0
    have hx0 : ∀ k : ℕ, unknownInputState A B x₀ d k 0 = 0 := fun k ↦ by
      simpa [unknownInputState_succ, A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        hx1 (k + 1)
    have hall : ∀ k : ℕ, unknownInputState A B x₀ d k = 0 := fun k ↦ by
      ext i; fin_cases i; · exact hx0 k
      · exact hx1 k
    exact tendsto_const_nhds.congr fun k ↦ (hall k).symm
  have hros : ∀ z : ℂ, 1 ≤ ‖z‖ →
      (rosenbrockPencil A B C D z).rank = 2 + (Matrix.fromRows B D).rank := fun z hz ↦ by
    simpa using rosenbrock_of_trajectory htraj z hz
  have hrank_ne : (rankMatchingMatrix B C D).rank ≠ D.rank + (Matrix.fromRows B D).rank := by
    intro hrank
    have hBd₀ : B *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 :=
      (rank_rankMatchingMatrix_eq_iff_ker B C D).mp hrank _ 0 (by simp [D]) (by simp [hCB, D])
    have h0 := congr_fun hBd₀ 0; simp [B, Matrix.mulVec, dotProduct] at h0
  have hnf : ¬ IsFilterStronglyDetectable A B C D := fun hf ↦
    hrank_ne (isFilterStronglyDetectable_iff_rank_and_rosenbrockPencil.mp hf).1
  exact ⟨htraj, hros, hrank_ne, hnf, fun hobs ↦
    hnf (hasStrongObserver_iff_isFilterStronglyDetectable.mp hobs)⟩

end FinTwoWitnesses
end PaperLib.Matrix
