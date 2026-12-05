module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.List.SignVariations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone
import TauCeti.Data.List.SignVariations

/-!
# Bell-Shaped Functions, Sign Changes, and Variation Diminution

Foundational real-analytic infrastructure for counting sign changes of functions on `ℝ`,
bell-shaped functions (Schoenberg–Kwaśnicki), variation diminution under exponential convolution,
Gaussian mollification of compactly supported completely monotone densities, and exclusion of
tangential critical points for real-analytic bell-shaped functions.

## Main definitions

* `PaperLib.Real.signChanges`: sign-change counting in `ℕ∞`.
* `PaperLib.Real.IsBellShaped`: smooth, nonnegative, vanishing functions whose `n`-th derivative
  has exactly `n` sign changes.
* `PaperLib.Real.expConv`, `PaperLib.Real.gaussKernel`, `PaperLib.Real.gaussHalfConv`:
  exponential convolution, Gaussian heat kernel, and half-line Gaussian convolution.

## Main results

* `PaperLib.Real.natCast_le_signChanges_iff_exists_strictMono`,
  `PaperLib.Real.signChanges_le_of_tendsto`, `PaperLib.Real.signChanges_le_deriv_add_one`,
  `PaperLib.Real.signChanges_add_one_le_deriv`, `PaperLib.Real.signChanges_iteratedDeriv_eq_of_le`:
  lower semicontinuity and Rolle/mean-value bounds for sign changes.
* `PaperLib.Real.isBellShaped_of_signChanges_le`, `PaperLib.Real.signChanges_expConv_le`,
  `PaperLib.Real.signChanges_iteratedDeriv_expConv_le`,
  `PaperLib.Real.signChanges_iteratedDeriv_gaussHalfConv_le`,
  `PaperLib.Real.IsBellShaped.existsUnique_deriv_eq_zero_of_analyticOnNhd`,
  `PaperLib.Real.IsBellShaped.strictMonoOn_Ioc_and_strictAntiOn_Ici_of_analyticOnNhd`:
  variation diminution and exclusion of tangential critical points for real-analytic bell-shaped
  functions.

## References

* I. J. Schoenberg, *On Pólya frequency functions*, J. Analyse Math. **1** (1951), 331–374,
  DOI `10.1007/bf02790092`.
* L. Bondesson, *Generalized Gamma Convolutions and Related Classes of Distributions and
  Densities*, Lecture Notes in Statistics **75**, Springer (1992), DOI `10.1007/978-1-4612-2948-3`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace PaperLib.Real

/-! ### Sign changes of real functions -/

/-- The number of sign changes of a real-valued function `f : ℝ → ℝ`, defined as the supremum
in `ℕ∞` of `List.signVariations (l.map f)` over all strictly increasing finite lists `l`. -/
@[expose] noncomputable def signChanges (f : ℝ → ℝ) : ℕ∞ :=
  ⨆ (l : List ℝ) (_ : l.Pairwise (· < ·)), (List.signVariations (l.map f) : ℕ∞)

theorem signChanges_def (f : ℝ → ℝ) :
    signChanges f = ⨆ (l : List ℝ) (_ : l.Pairwise (· < ·)),
      (List.signVariations (l.map f) : ℕ∞) := rfl

/-- Upper bound criterion for `signChanges` over all strictly increasing finite lists. -/
theorem signChanges_le_iff {f : ℝ → ℝ} {n : ℕ∞} : signChanges f ≤ n ↔
    ∀ l : List ℝ, l.Pairwise (· < ·) → (List.signVariations (l.map f) : ℕ∞) ≤ n := by
  simp only [signChanges_def, iSup_le_iff]

/-- Any strictly increasing finite list with `≥ n` sign variations bounds `signChanges f` below. -/
theorem natCast_le_signChanges_of_pairwise {f : ℝ → ℝ} {l : List ℝ} (hl : l.Pairwise (· < ·))
    {n : ℕ} (hn : n ≤ List.signVariations (l.map f)) : (n : ℕ∞) ≤ signChanges f :=
  signChanges_def f ▸ le_iSup₂_of_le l hl (Nat.cast_le.mpr hn)

/-- `n ≤ signChanges f` iff some strictly increasing list `l` has `≥ n` sign variations. -/
theorem natCast_le_signChanges_iff {f : ℝ → ℝ} {n : ℕ} : (n : ℕ∞) ≤ signChanges f ↔
    ∃ l : List ℝ, l.Pairwise (· < ·) ∧ n ≤ List.signVariations (l.map f) := by
  refine ⟨fun h ↦ ?_, fun ⟨l, hl, hn⟩ ↦ natCast_le_signChanges_of_pairwise hl hn⟩
  by_contra! h'; cases n with
  | zero => exact (h' [] .nil).not_ge (Nat.zero_le _)
  | succ m => exact (Nat.cast_lt.mpr (Nat.lt_succ_self m)).not_ge <| h.trans <|
      signChanges_le_iff.mpr fun l hl ↦ Nat.cast_le.mpr (Nat.lt_succ_iff.mp (h' l hl))

private theorem exists_alternating_sublist {f : ℝ → ℝ} :
    ∀ {l : List ℝ}, l.Pairwise (· < ·) →
      ∃ s : List ℝ, s.Sublist l ∧ s.Pairwise (· < ·) ∧
        s.length = (if List.firstSign (l.map f) = 0 then 0 else List.signVariations (l.map f) + 1) ∧
        List.firstSign (s.map f) = List.firstSign (l.map f) ∧
        (∀ x ∈ s, f x ≠ 0) ∧ s.IsChain (fun a b ↦ f a * f b < 0)
  | [], _ => ⟨[], .slnil, .nil, by simp, rfl, by simp, .nil⟩
  | a :: l, hl => by
    obtain ⟨ha_lt, hl'⟩ := List.pairwise_cons.mp hl
    obtain ⟨s, hs_sub, hs_pw, hs_len, hs_fs, hs_nz, hs_ch⟩ := exists_alternating_sublist hl'
    by_cases hfa : f a = 0
    · exact ⟨s, hs_sub.cons a, hs_pw, by simp [hfa, hs_len], by simp [hfa, hs_fs], hs_nz, hs_ch⟩
    · have ha' : SignType.sign (f a) ≠ 0 := by simpa using hfa
      by_cases hfs : List.firstSign (l.map f) = 0
      · have hv := List.signVariations_eq_zero_of_forall_eq_zero (List.firstSign_eq_zero_iff.mp hfs)
        exact ⟨[a], List.Sublist.cons_cons a (List.nil_sublist l), List.pairwise_singleton _ _,
          by simp [List.signVariations_cons, hfs, hv, hfa, ha'], by simp [hfa],
          by simp [hfa], List.IsChain.singleton a⟩
      · by_cases hneg : SignType.sign (f a) * List.firstSign (l.map f) = -1
        · cases s with
          | nil => simp at hs_fs; exact absurd hs_fs.symm hfs
          | cons b s' =>
            have hfb : f b ≠ 0 := hs_nz b List.mem_cons_self
            have hfs_b : List.firstSign (l.map f) = SignType.sign (f b) := by
              rw [← hs_fs, List.map_cons, List.firstSign_cons_of_ne_zero _ hfb]
            refine ⟨a :: b :: s', hs_sub.cons_cons a,
              List.pairwise_cons.mpr ⟨fun x hx ↦ ha_lt x (hs_sub.subset hx), hs_pw⟩, ?_,
              by simp [hfa], fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hfa) (hs_nz x),
              List.IsChain.cons_cons (sign_eq_neg_one_iff.mp (by rw [sign_mul, ← hfs_b, hneg]))
                hs_ch⟩
            rw [List.map_cons, List.signVariations_cons, List.firstSign_cons_of_ne_zero _ hfa,
              ite_eq_right ha', ite_eq_left hneg, List.length_cons]
            rw [ite_eq_right hfs] at hs_len; omega
        · refine ⟨s, hs_sub.cons a, hs_pw, ?_, ?_, hs_nz, hs_ch⟩
          · rw [List.map_cons, List.signVariations_cons, List.firstSign_cons_of_ne_zero _ hfa,
              ite_eq_right ha', ite_eq_right hneg, zero_add]
            simpa only [ite_eq_right hfs] using hs_len
          · rw [List.map_cons, List.firstSign_cons_of_ne_zero _ hfa, hs_fs]
            revert ha' hfs hneg; cases SignType.sign (f a) <;> cases List.firstSign (l.map f) <;>
              decide

private theorem signVariations_of_isChain_mul_neg {f : ℝ → ℝ} :
    ∀ {s : List ℝ}, (∀ x ∈ s, f x ≠ 0) → s.IsChain (fun a b ↦ f a * f b < 0) →
      List.signVariations (s.map f) = s.length - 1
  | [], _, _ | [_], _, _ => by simp
  | a :: b :: s, hnz, hch => by
    have hfa : f a ≠ 0 := hnz a List.mem_cons_self
    have hfb : f b ≠ 0 := hnz b (List.mem_cons_of_mem a List.mem_cons_self)
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hch
    have hne : SignType.sign (f a) ≠ SignType.sign (f b) := fun heq ↦ by
      have hmul := sign_mul (f a) (f b) ▸ sign_neg hab
      rw [heq] at hmul; revert hmul; cases SignType.sign (f b) <;> decide
    rw [List.map_cons, List.map_cons, List.signVariations_cons_cons_of_ne_zero _ hfa hfb,
      ite_eq_right hne, ← List.map_cons,
      signVariations_of_isChain_mul_neg (fun x hx ↦ hnz x (List.mem_cons_of_mem a hx)) htail]; simp

/-- For `n ≥ 1`, `signChanges f ≥ n` iff there exist `n + 1` strictly increasing points in `ℝ`
at which `f` has strictly alternating nonzero signs (`f (x i) * f (x (i + 1)) < 0`). -/
theorem natCast_le_signChanges_iff_exists_strictMono {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (n : ℕ∞) ≤ signChanges f ↔ ∃ x : Fin (n + 1) → ℝ, StrictMono x ∧
      ∀ i : Fin n, f (x i.castSucc) * f (x i.succ) < 0 := by
  rw [natCast_le_signChanges_iff]; constructor
  · rintro ⟨l, hl, hle⟩
    obtain ⟨s, _, hs_pw, hs_len, _, _, hs_ch⟩ := exists_alternating_sublist (f := f) hl
    have hfs : List.firstSign (l.map f) ≠ 0 := fun h0 ↦ by
      have := List.signVariations_eq_zero_of_forall_eq_zero (List.firstSign_eq_zero_iff.mp h0)
      omega
    rw [ite_eq_right hfs] at hs_len; have hlen : n + 1 ≤ s.length := by omega
    exact ⟨fun i ↦ s[i.1]'(Nat.lt_of_lt_of_le i.2 hlen), fun i j hij ↦
      List.pairwise_iff_getElem.mp hs_pw i.1 j.1 (Nat.lt_of_lt_of_le i.2 hlen)
        (Nat.lt_of_lt_of_le j.2 hlen) hij,
      fun i ↦ List.isChain_iff_getElem.mp hs_ch i.1 (by omega)⟩
  · rintro ⟨x, hx, halt⟩
    let s : List ℝ := List.ofFn x
    have hs_pw : s.Pairwise (· < ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      simp only [s, List.length_ofFn, List.getElem_ofFn] at hi hj ⊢; exact hx (Fin.mk_lt_mk.mpr hij)
    have hs_ch : s.IsChain (fun a b ↦ f a * f b < 0) := List.isChain_iff_getElem.mpr fun i hi ↦ by
      simp only [s, List.length_ofFn, List.getElem_ofFn] at hi ⊢; exact halt ⟨i, by omega⟩
    have hs_nz : ∀ y ∈ s, f y ≠ 0 := fun y hy h0 ↦ by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
      if hj : j.1 < n then exact lt_irrefl 0 (by simpa [h0] using halt ⟨j.1, hj⟩)
      else
        have h := halt ⟨n - 1, by omega⟩
        rw [show (⟨n - 1, by omega⟩ : Fin n).succ = j from Fin.ext (by simp; omega), h0,
          mul_zero] at h; exact lt_irrefl 0 h
    exact ⟨s, hs_pw, by rw [signVariations_of_isChain_mul_neg hs_nz hs_ch]; simp [s]⟩

/-- For any `n : ℕ` (including `n = 0`), if `x : Fin (n + 1) → ℝ` is strictly increasing with
adjacent values of `f` having opposite signs, then `n ≤ signChanges f`. -/
theorem natCast_le_signChanges_of_strictMono {f : ℝ → ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (halt : ∀ i : Fin n, f (x i.castSucc) * f (x i.succ) < 0) :
    (n : ℕ∞) ≤ signChanges f :=
  match n with
  | 0 => bot_le
  | m + 1 => (natCast_le_signChanges_iff_exists_strictMono (Nat.succ_pos m)).mpr ⟨x, hx, halt⟩

/-- A nonnegative function on `ℝ` has zero sign changes. -/
theorem signChanges_eq_zero_of_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) : signChanges f = 0 := by
  by_contra h; obtain ⟨_, _, halt⟩ := (natCast_le_signChanges_iff_exists_strictMono le_rfl).mp
    (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h))
  exact (halt 0).not_ge (mul_nonneg (hf _) (hf _))

/-- Negating a function preserves its number of sign changes. -/
theorem signChanges_neg (f : ℝ → ℝ) : signChanges (fun x ↦ -f x) = signChanges f :=
  iSup_congr fun l ↦ iSup_congr fun _ ↦ by
    rw [show l.map (fun x ↦ -f x) = (l.map f).map (-·) from by rw [List.map_map]; rfl,
      List.signVariations_map_of_sign_eq_neg Left.sign_neg]

/-- A nonpositive function on `ℝ` has zero sign changes. -/
theorem signChanges_eq_zero_of_nonpos {f : ℝ → ℝ} (hf : ∀ x, f x ≤ 0) : signChanges f = 0 := by
  rw [← signChanges_neg]; exact signChanges_eq_zero_of_nonneg fun x ↦ neg_nonneg.mpr (hf x)

/-- Pointwise equal functions have the same number of sign changes. -/
theorem signChanges_congr {f g : ℝ → ℝ} (h : ∀ x, f x = g x) : signChanges f = signChanges g :=
  congrArg signChanges (funext h)

/-- Multiplying by a strictly positive weight preserves the number of sign changes. -/
theorem signChanges_mul_pos {w f : ℝ → ℝ} (hw : ∀ x, 0 < w x) :
    signChanges (fun x ↦ w x * f x) = signChanges f :=
  iSup_congr fun l ↦ iSup_congr fun _ ↦ congrArg _ (List.signVariations_congr <| by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun x _ ↦ by simp [sign_mul, sign_pos (hw x)])

/-- Scaling by a strictly positive constant preserves the number of sign changes. -/
theorem signChanges_const_mul_of_pos {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    signChanges (fun x ↦ c * f x) = signChanges f := signChanges_mul_pos fun _ ↦ hc

/-- Precomposing with a strictly increasing map does not increase the number of sign changes. -/
theorem signChanges_comp_strictMono {f φ : ℝ → ℝ} (hφ : StrictMono φ) :
    signChanges (f ∘ φ) ≤ signChanges f := signChanges_le_iff.mpr fun l hl ↦ by
  rw [← List.map_map]; exact natCast_le_signChanges_of_pairwise (hl.map φ fun _ _ h ↦ hφ h) le_rfl

/-- Precomposing with a strictly increasing bijection preserves the number of sign changes. -/
theorem signChanges_comp_strictMono_surjective {f φ : ℝ → ℝ} (hφ : StrictMono φ)
    (hsurj : Function.Surjective φ) : signChanges (f ∘ φ) = signChanges f := by
  refine le_antisymm (signChanges_comp_strictMono hφ) (signChanges_le_iff.mpr fun l hl ↦ ?_)
  choose g hg using hsurj
  have hg_mono : ∀ {a b : ℝ}, a < b → g a < g b := fun {a b} hab ↦ by
    by_contra hle; exact hab.not_ge (by simpa [hg a, hg b] using hφ.monotone (not_lt.mp hle))
  rw [← show (l.map g).map (f ∘ φ) = l.map f from by
    rw [List.map_map]; exact List.map_congr_left fun x _ ↦ by simp [hg x]]
  exact natCast_le_signChanges_of_pairwise (hl.map g fun _ _ h ↦ hg_mono h) le_rfl

/-- **Lower semicontinuity of `signChanges` under pointwise limits**: if `g i → f` pointwise along
a nontrivial filter `F` and eventually `signChanges (g i) ≤ n`, then `signChanges f ≤ n`. -/
theorem signChanges_le_of_tendsto {ι : Type*} {F : Filter ι} [F.NeBot]
    {g : ι → ℝ → ℝ} {f : ℝ → ℝ} {n : ℕ∞}
    (hlim : ∀ x, Tendsto (fun i ↦ g i x) F (𝓝 (f x)))
    (hle : ∀ᶠ i in F, signChanges (g i) ≤ n) : signChanges f ≤ n := by
  cases n with
  | top => exact le_top
  | coe m =>
    by_contra hgt; push Not at hgt
    obtain ⟨x, hx, halt⟩ := (natCast_le_signChanges_iff_exists_strictMono (Nat.succ_pos m)).mp
      (Order.add_one_le_of_lt hgt)
    have hall : ∀ᶠ i in F, ∀ k : Fin (m + 1), g i (x k.castSucc) * g i (x k.succ) < 0 :=
      eventually_all.mpr fun k ↦
        ((hlim (x k.castSucc)).mul (hlim (x k.succ))).eventually (Iio_mem_nhds (halt k))
    obtain ⟨i, hi_le, hi_alt⟩ := (hle.and hall).exists
    exact (Nat.cast_lt.mpr (Nat.lt_succ_self m)).not_ge
      ((natCast_le_signChanges_of_strictMono hx hi_alt).trans hi_le)

/-! ### Rolle and Mean Value Theorem bounds for sign changes -/

private theorem exists_deriv_mul_pos_of_tendsto_atBot {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hbot : Tendsto f atBot (𝓝 0)) {a : ℝ} (hfa : f a ≠ 0) : ∃ c < a, 0 < deriv f c * f a := by
  obtain ⟨b, hb_abs, hb_lt⟩ := ((hbot.abs.eventually
    (Iio_mem_nhds (by simpa using abs_pos.mpr hfa : |(0 : ℝ)| < |f a|))).and
    (eventually_lt_atBot a)).exists
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f hb_lt
    hf.continuous.continuousOn hf.differentiableOn
  refine ⟨c, hc_mem.2, ?_⟩
  rw [hc_eq, div_mul_eq_mul_div, div_pos_iff_of_pos_right (sub_pos.mpr hb_lt)]
  rcases lt_or_gt_of_ne hfa with h | h <;>
    [have := abs_lt.mp (hb_abs.trans_eq (abs_of_neg h));
     have := abs_lt.mp (hb_abs.trans_eq (abs_of_pos h))] <;> nlinarith

private theorem exists_deriv_mul_neg_of_tendsto_atTop {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (htop : Tendsto f atTop (𝓝 0)) {a : ℝ} (hfa : f a ≠ 0) : ∃ c > a, deriv f c * f a < 0 := by
  obtain ⟨c, hc_lt, hc_pos⟩ := exists_deriv_mul_pos_of_tendsto_atBot (f := fun t ↦ f (-t))
    (hf.comp differentiable_neg) (htop.comp tendsto_neg_atBot_atTop) (a := -a) (by simpa using hfa)
  rw [(show HasDerivAt (fun t ↦ f (-t)) (-deriv f (-c)) c by
    simpa [Function.comp_def] using (hf (-c)).hasDerivAt.comp c (hasDerivAt_neg c)).deriv,
    neg_neg] at hc_pos; exact ⟨-c, by linarith, by linarith⟩

private theorem exists_deriv_between_alternating {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (halt : ∀ i : Fin n, f (x i.castSucc) * f (x i.succ) < 0) :
    ∃ c : Fin n → ℝ, (∀ i, c i ∈ Ioo (x i.castSucc) (x i.succ)) ∧
      (∀ i, 0 < deriv f (c i) * f (x i.succ)) := by
  choose c hc_mem hc_sign using fun i : Fin n ↦ show
      ∃ c ∈ Ioo (x i.castSucc) (x i.succ), 0 < deriv f c * f (x i.succ) from by
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f (hx i.castSucc_lt_succ)
      hf.continuous.continuousOn hf.differentiableOn
    refine ⟨c, hc_mem, ?_⟩
    rw [hc_eq, div_mul_eq_mul_div, div_pos_iff_of_pos_right (sub_pos.mpr (hx i.castSucc_lt_succ))]
    have hprod := halt i; have hsq := mul_self_pos.mpr
      (fun (h0 : f (x i.succ) = 0) ↦ by rw [h0, mul_zero] at hprod; exact lt_irrefl 0 hprod)
    linarith
  exact ⟨c, hc_mem, hc_sign⟩

private theorem strictMono_of_mem_Ioo_strictMono {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {c : Fin n → ℝ} (hc : ∀ i, c i ∈ Ioo (x i.castSucc) (x i.succ)) : StrictMono c :=
  fun i j hij ↦ (hc i).2.trans
    ((hx.monotone (by rw [Fin.le_iff_val_le_val]; simp; omega)).trans_lt (hc j).1)

private theorem deriv_mul_neg_of_alternating {f : ℝ → ℝ} {m : ℕ} {x : Fin (m + 2) → ℝ}
    {c : Fin (m + 1) → ℝ} (halt : ∀ i : Fin (m + 1), f (x i.castSucc) * f (x i.succ) < 0)
    (hc : ∀ i : Fin (m + 1), 0 < deriv f (c i) * f (x i.succ)) (i : Fin m) :
    deriv f (c i.castSucc) * deriv f (c i.succ) < 0 := by
  have h1 := hc i.castSucc; have h2 := hc i.succ; have h3 := halt i.succ
  rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl] at h1
  have hmul := mul_pos h1 h2; nlinarith

/-- If `f` is differentiable on `ℝ`, then `signChanges f ≤ signChanges (deriv f) + 1`. -/
theorem signChanges_le_deriv_add_one {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    signChanges f ≤ signChanges (deriv f) + 1 := by
  cases h : signChanges (deriv f) with
  | top => simp
  | coe m =>
    by_contra hgt; push Not at hgt
    obtain ⟨x, hx, halt⟩ := (natCast_le_signChanges_iff_exists_strictMono (by omega : 1 ≤ m + 2)).mp
      (Order.add_one_le_of_lt (by simpa using hgt : ((m + 1 : ℕ) : ℕ∞) < signChanges f))
    obtain ⟨c, hc_mem, hc_sign⟩ := exists_deriv_between_alternating hf hx halt
    have hge' := natCast_le_signChanges_of_strictMono
      (strictMono_of_mem_Ioo_strictMono hx hc_mem) (deriv_mul_neg_of_alternating halt hc_sign)
    rw [h] at hge'; exact (Nat.cast_lt.mpr (Nat.lt_succ_self m)).not_ge hge'

/-- If `f` is `C^n` on `ℝ` and `iteratedDeriv n f` has constant sign (either everywhere `≥ 0` or
everywhere `≤ 0`), then `signChanges f ≤ n`. -/
theorem signChanges_le_of_iteratedDeriv_const_sign {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f)
    (hsign : (∀ x, 0 ≤ iteratedDeriv n f x) ∨ (∀ x, iteratedDeriv n f x ≤ 0)) :
    signChanges f ≤ n := by
  induction n generalizing f with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.cast_zero, nonpos_iff_eq_zero] at hsign ⊢
    exact hsign.elim signChanges_eq_zero_of_nonneg signChanges_eq_zero_of_nonpos
  | succ k ih =>
    have hle := ih (contDiff_succ_iff_deriv.mp hf).2.2 (by simpa [iteratedDeriv_succ'] using hsign)
    exact ((signChanges_le_deriv_add_one (hf.differentiable (by simp))).trans
      (add_le_add_left hle 1)).trans_eq (by norm_cast)

private theorem strictMono_fin_cons {n : ℕ} {c : ℝ} {x : Fin n → ℝ}
    (hx : StrictMono x) (hc : ∀ i, c < x i) : StrictMono (Fin.cons (α := fun _ ↦ ℝ) c x) :=
  fun i j ↦ Fin.cases
    (Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun j' _ ↦ by simpa using hc j'))
    (fun i' ↦ Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _))
      (fun j' h ↦ by simpa using hx (Fin.succ_lt_succ_iff.mp h))) i j

private theorem strictMono_fin_snoc {n : ℕ} {x : Fin n → ℝ} {c : ℝ}
    (hx : StrictMono x) (hc : ∀ i, x i < c) : StrictMono (Fin.snoc (α := fun _ ↦ ℝ) x c) :=
  fun i j ↦ Fin.lastCases
    (Fin.lastCases (fun h ↦ absurd h (lt_irrefl _))
      (fun _ h ↦ absurd h (not_lt.mpr (Fin.le_last _))))
    (fun i' ↦ Fin.lastCases (fun _ ↦ by simpa using hc i')
      (fun j' h ↦ by simpa [Fin.snoc_castSucc] using hx (Fin.castSucc_lt_castSucc_iff.mp h))) i j

private theorem deriv_cons_alternating {f : ℝ → ℝ} {m : ℕ} {x : Fin (m + 2) → ℝ}
    {c₀ : ℝ} {cM : Fin (m + 1) → ℝ}
    (halt : ∀ i : Fin (m + 1), f (x i.castSucc) * f (x i.succ) < 0)
    (hc₀ : 0 < deriv f c₀ * f (x 0))
    (hcM : ∀ i : Fin (m + 1), 0 < deriv f (cM i) * f (x i.succ)) :
    ∀ i : Fin (m + 1), deriv f (Fin.cons (α := fun _ ↦ ℝ) c₀ cM i.castSucc) *
      deriv f (Fin.cons (α := fun _ ↦ ℝ) c₀ cM i.succ) < 0 :=
  Fin.cases (by
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
      have hmul := mul_pos hc₀ (hcM 0)
      have h3 : f (x 0) * f (x (0 : Fin (m + 1)).succ) < 0 := by simpa using halt 0
      nlinarith)
    fun i ↦ by
      rw [show i.succ.castSucc = i.castSucc.succ from Fin.ext rfl]
      simp only [Fin.cons_succ]; exact deriv_mul_neg_of_alternating halt hcM i

private theorem signChanges_le_deriv_of_tendsto_atBot {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hbot : Tendsto f atBot (𝓝 0)) : signChanges f ≤ signChanges (deriv f) := by
  cases hsd : signChanges (deriv f) with
  | top => exact le_top
  | coe m =>
    by_contra hgt; push Not at hgt
    obtain ⟨x, hx, halt⟩ := (natCast_le_signChanges_iff_exists_strictMono (Nat.succ_pos m)).mp
      (Order.add_one_le_of_lt hgt)
    obtain ⟨c₀, hc₀_lt, hc₀_sign⟩ := exists_deriv_mul_pos_of_tendsto_atBot hf hbot fun h ↦ by
      have h0 := halt 0; rw [Fin.castSucc_zero, h, zero_mul] at h0; exact lt_irrefl 0 h0
    obtain ⟨cM, hcM_mem, hcM_sign⟩ := exists_deriv_between_alternating hf hx halt
    have hge' := natCast_le_signChanges_of_strictMono
      (strictMono_fin_cons (strictMono_of_mem_Ioo_strictMono hx hcM_mem) fun i ↦
        hc₀_lt.trans ((hx.monotone (Fin.zero_le _)).trans_lt (hcM_mem i).1))
      (deriv_cons_alternating halt hc₀_sign hcM_sign)
    rw [hsd] at hge'; exact (Nat.cast_lt.mpr (Nat.lt_succ_self m)).not_ge hge'

/-- If `f` is differentiable on `ℝ`, not identically zero, and vanishes at `±∞`, then
`signChanges f + 1 ≤ signChanges (deriv f)`. -/
theorem signChanges_add_one_le_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hne : ∃ x, f x ≠ 0) (htend : Tendsto f (cocompact ℝ) (𝓝 0)) :
    signChanges f + 1 ≤ signChanges (deriv f) := by
  obtain ⟨hbot, htop⟩ := tendsto_sup.mp (cocompact_eq_atBot_atTop (α := ℝ) ▸ htend)
  suffices hstep : ∀ n : ℕ, (n : ℕ∞) ≤ signChanges f →
      ((n + 1 : ℕ) : ℕ∞) ≤ signChanges (deriv f) by
    cases hsf : signChanges f with
    | top =>
      rw [top_add]; refine le_of_forall_lt fun a ha ↦ ?_
      lift a to ℕ using ha.ne_top
      exact (Nat.cast_lt.mpr (Nat.lt_succ_self a)).trans_le (hstep a (hsf ▸ le_top))
    | coe m => exact hstep m (by rw [hsf])
  intro n hn; cases n with
  | zero =>
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨c₁, hc₁_lt, hc₁_sign⟩ := exists_deriv_mul_pos_of_tendsto_atBot hf hbot hx₀
    obtain ⟨c₂, hc₂_gt, hc₂_sign⟩ := exists_deriv_mul_neg_of_tendsto_atTop hf htop hx₀
    have hprod : deriv f c₁ * deriv f c₂ < 0 := by
      nlinarith [mul_self_pos.mpr hx₀, mul_neg_of_pos_of_neg hc₁_sign hc₂_sign]
    exact natCast_le_signChanges_of_strictMono (x := ![c₁, c₂])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [hc₁_lt.trans hc₂_gt])
      (fun i ↦ by fin_cases i; simpa using hprod)
  | succ k =>
    obtain ⟨x, hx, halt⟩ := (natCast_le_signChanges_iff_exists_strictMono (Nat.succ_pos k)).mp hn
    have hnzL : f (x (Fin.last (k + 1))) ≠ 0 := fun h0 ↦ by
      have h := halt (Fin.last k); rw [Fin.succ_last, h0, mul_zero] at h; exact lt_irrefl 0 h
    obtain ⟨cL, hcL_lt, hcL_sign⟩ := exists_deriv_mul_pos_of_tendsto_atBot hf hbot fun h0 ↦ by
      have h := halt 0; rw [Fin.castSucc_zero, h0, zero_mul] at h; exact lt_irrefl 0 h
    obtain ⟨cR, hcR_gt, hcR_sign⟩ := exists_deriv_mul_neg_of_tendsto_atTop hf htop hnzL
    obtain ⟨cM, hcM_mem, hcM_sign⟩ := exists_deriv_between_alternating hf hx halt
    let y₁ : Fin (k + 2) → ℝ := Fin.cons (α := fun _ ↦ ℝ) cL cM
    let y : Fin (k + 3) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) y₁ cR
    have hy_mono : StrictMono y := strictMono_fin_snoc
      (strictMono_fin_cons (strictMono_of_mem_Ioo_strictMono hx hcM_mem) fun i ↦
        hcL_lt.trans ((hx.monotone (Fin.zero_le _)).trans_lt (hcM_mem i).1))
      (Fin.cases (hcL_lt.trans ((hx.monotone (Fin.zero_le _)).trans_lt hcR_gt))
        fun i ↦ (hcM_mem i).2.trans ((hx.monotone (Fin.le_last _)).trans_lt hcR_gt))
    refine natCast_le_signChanges_of_strictMono hy_mono (Fin.lastCases (by
        rw [show y (Fin.last (k + 1)).succ = cR by simp [y, Fin.succ_last],
          show y (Fin.last (k + 1)).castSucc = y₁ (Fin.last (k + 1)) from Fin.snoc_castSucc ..,
          ← Fin.succ_last, show y₁ (Fin.last k).succ = cM (Fin.last k) from Fin.cons_succ ..]
        have h1 : 0 < deriv f (cM (Fin.last k)) * f (x (Fin.last (k + 1))) := by
          simpa [Fin.succ_last] using hcM_sign (Fin.last k)
        nlinarith [mul_self_pos.mpr hnzL, mul_neg_of_pos_of_neg h1 hcR_sign])
      fun j ↦ by
        rw [show y j.castSucc.castSucc = y₁ j.castSucc from Fin.snoc_castSucc ..,
          show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl,
          show y j.succ.castSucc = y₁ j.succ from Fin.snoc_castSucc ..]
        exact deriv_cons_alternating halt hcL_sign hcM_sign j)

private theorem eventually_nonneg_or_nonpos_atTop_of_signChanges_lt_top {g : ℝ → ℝ}
    (hg : signChanges g < ⊤) : (∀ᶠ x in atTop, 0 ≤ g x) ∨ (∀ᶠ x in atTop, g x ≤ 0) := by
  by_contra h; push Not at h; obtain ⟨h1, h2⟩ := h
  have hneg : ∀ M : ℝ, ∃ x > M, g x < 0 := fun M ↦
    let ⟨x, h1, h2⟩ := (h1.and_eventually (eventually_gt_atTop M)).exists; ⟨x, h2, h1⟩
  have hpos : ∀ M : ℝ, ∃ x > M, 0 < g x := fun M ↦
    let ⟨x, h1, h2⟩ := (h2.and_eventually (eventually_gt_atTop M)).exists; ⟨x, h2, h1⟩
  lift signChanges g to ℕ using hg.ne_top with m hm
  have hex : ∀ k : ℕ, ∃ x : Fin (k + 1) → ℝ, StrictMono x ∧
      (∀ i : Fin k, g (x i.castSucc) * g (x i.succ) < 0) ∧ g (x (Fin.last k)) ≠ 0 := fun k ↦ by
    induction k with
    | zero =>
      obtain ⟨x₀, _, hx₀⟩ := hpos 0
      exact ⟨fun _ ↦ x₀, fun _ _ hij ↦ absurd hij (by omega), Fin.elim0, hx₀.ne'⟩
    | succ r ih =>
      obtain ⟨x, hx_mono, hx_alt, hx_nz⟩ := ih
      obtain ⟨y, hy_gt, hy_mul, hy_nz⟩ :
          ∃ y > x (Fin.last r), g (x (Fin.last r)) * g y < 0 ∧ g y ≠ 0 := by
        rcases lt_or_gt_of_ne hx_nz with hlt | hgt
        · obtain ⟨y, h1, h2⟩ := hpos (x (Fin.last r))
          exact ⟨y, h1, mul_neg_of_neg_of_pos hlt h2, h2.ne'⟩
        · obtain ⟨y, h1, h2⟩ := hneg (x (Fin.last r))
          exact ⟨y, h1, mul_neg_of_pos_of_neg hgt h2, h2.ne⟩
      let s : Fin (r + 2) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) x y
      refine ⟨s, strictMono_fin_snoc hx_mono fun i ↦ (hx_mono.monotone (Fin.le_last i)).trans_lt
        hy_gt, Fin.lastCases (by simpa [s, Fin.snoc_castSucc, Fin.succ_last] using hy_mul)
        (fun j ↦ by
          rw [show s j.castSucc.castSucc = x j.castSucc from Fin.snoc_castSucc ..,
            show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl,
            show s j.succ.castSucc = x j.succ from Fin.snoc_castSucc ..]; exact hx_alt j),
        by simpa [s] using hy_nz⟩
  obtain ⟨x, hx_mono, hx_alt, _⟩ := hex (m + 1)
  have hge := natCast_le_signChanges_of_strictMono hx_mono hx_alt
  rw [← hm] at hge; exact (Nat.cast_lt.mpr (Nat.lt_succ_self m)).not_ge hge

private theorem tendsto_deriv_zero_atTop_of_tendsto_zero {f : ℝ → ℝ}
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f))
    (htend : Tendsto f atTop (𝓝 0)) (hfin : signChanges (deriv (deriv f)) < ⊤) :
    Tendsto (deriv f) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, MonotoneOn (deriv f) (Ici M) ∨ AntitoneOn (deriv f) (Ici M) := by
    rcases eventually_nonneg_or_nonpos_atTop_of_signChanges_lt_top hfin with h | h <;>
      obtain ⟨M, hM⟩ := eventually_atTop.mp h
    · exact ⟨M, Or.inl (monotoneOn_of_deriv_nonneg (convex_Ici M) hf2.continuous.continuousOn
        hf2.differentiableOn fun x hx ↦ hM x (interior_subset hx))⟩
    · exact ⟨M, Or.inr (antitoneOn_of_deriv_nonpos (convex_Ici M) hf2.continuous.continuousOn
        hf2.differentiableOn fun x hx ↦ hM x (interior_subset hx))⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / 4) (by linarith)
  refine ⟨max M N + 1, fun x hx ↦ ?_⟩
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_deriv_eq_slope f (show x - 1 < x by linarith)
    hf1.continuous.continuousOn hf1.differentiableOn
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_deriv_eq_slope f (show x < x + 1 by linarith)
    hf1.continuous.continuousOn hf1.differentiableOn
  have hbd : ∀ a b c : ℝ, max M N ≤ a → b = a + 1 → deriv f c = (f b - f a) / (b - a) →
      |deriv f c| < ε / 2 := fun a b c ha hba hceq ↦ by
    have h1 := hN b ((le_max_right M N).trans (by linarith))
    have h2 := hN a ((le_max_right M N).trans ha)
    rw [Real.dist_eq, sub_zero] at h1 h2; rw [hceq, show b - a = 1 by linarith, div_one]
    exact (abs_sub _ _).trans_lt (by linarith)
  have hc₁_b := abs_lt.mp (hbd (x - 1) x c₁ (by linarith) (by ring) hc₁_eq)
  have hc₂_b := abs_lt.mp (hbd x (x + 1) c₂ (by linarith) (by ring) hc₂_eq)
  have hMle : M ≤ c₁ ∧ M ≤ x ∧ M ≤ c₂ :=
    ⟨(le_max_left M N).trans (by linarith [hc₁_mem.1]), (le_max_left M N).trans (by linarith),
      (le_max_left M N).trans (by linarith [hc₂_mem.1])⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  rcases hM with h | h <;>
    have := h hMle.1 hMle.2.1 hc₁_mem.2.le <;> have := h hMle.2.1 hMle.2.2 hc₂_mem.1.le <;>
    constructor <;> linarith

/-- If `f` is smooth, vanishes at `±∞`, and every `n`-th derivative has at most `n` sign changes,
then every iterated derivative of `f` also vanishes at `±∞`. -/
theorem tendsto_iteratedDeriv_zero_of_signChanges_le {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (htend : Tendsto f (cocompact ℝ) (𝓝 0))
    (hsc : ∀ n : ℕ, signChanges (iteratedDeriv n f) ≤ n) :
    ∀ n : ℕ, Tendsto (iteratedDeriv n f) (cocompact ℝ) (𝓝 0) := fun n ↦ by
  induction n with
  | zero => simpa using htend
  | succ k ih =>
    rw [cocompact_eq_atBot_atTop, tendsto_sup] at ih ⊢
    have h1 := hf.differentiable_iteratedDeriv k (by norm_cast; exact ENat.natCast_lt_top k)
    have h2 : Differentiable ℝ (deriv (iteratedDeriv k f)) := by
      simpa [iteratedDeriv_succ] using
        hf.differentiable_iteratedDeriv (k + 1) (by norm_cast; exact ENat.natCast_lt_top (k + 1))
    have hfin : signChanges (deriv (deriv (iteratedDeriv k f))) < ⊤ :=
      (show deriv (deriv (iteratedDeriv k f)) = iteratedDeriv (k + 2) f from
        funext fun _ ↦ by simp [iteratedDeriv_succ]) ▸ (hsc (k + 2)).trans_lt (WithTop.coe_lt_top _)
    refine ⟨?_, by simpa [iteratedDeriv_succ] using
      tendsto_deriv_zero_atTop_of_tendsto_zero h1 h2 ih.2 hfin⟩
    let g : ℝ → ℝ := fun t ↦ iteratedDeriv k f (-t)
    have hdg_eq : deriv g = fun t ↦ -deriv (iteratedDeriv k f) (-t) := funext fun t ↦
      (by simpa [g, Function.comp_def] using (h1 (-t)).hasDerivAt.comp t (hasDerivAt_neg t) :
        HasDerivAt g (-deriv (iteratedDeriv k f) (-t)) t).deriv
    have hd2g_eq : deriv (deriv g) = fun t ↦ deriv (deriv (iteratedDeriv k f)) (-t) :=
      funext fun t ↦ by
        rw [hdg_eq]; simpa using (show HasDerivAt (fun s ↦ deriv (iteratedDeriv k f) (-s))
          (-deriv (deriv (iteratedDeriv k f)) (-t)) t by
          simpa [Function.comp_def] using (h2 (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).fun_neg
          |>.deriv
    have hfin_g : signChanges (deriv (deriv g)) < ⊤ :=
      hd2g_eq ▸ (signChanges_le_iff.mpr fun l hl ↦ by
        have hrev : (l.reverse.map (-·)).Pairwise (· < ·) := by
          rw [List.pairwise_map, List.pairwise_reverse]; exact hl.imp fun {_ _} h ↦ neg_lt_neg h
        have hmap : l.map (fun t ↦ deriv (deriv (iteratedDeriv k f)) (-t)) =
            ((l.reverse.map (-·)).map (deriv (deriv (iteratedDeriv k f)))).reverse := by
          rw [List.map_map, ← List.map_reverse, List.reverse_reverse]; rfl
        rw [hmap, List.signVariations_reverse]
        exact natCast_le_signChanges_of_pairwise hrev le_rfl).trans_lt hfin
    have hdg := tendsto_deriv_zero_atTop_of_tendsto_zero (f := g)
      (h1.comp differentiable_neg) (hdg_eq ▸ (h2.comp differentiable_neg).neg)
      (ih.1.comp tendsto_neg_atTop_atBot) hfin_g
    rw [hdg_eq] at hdg
    simpa [iteratedDeriv_succ, Function.comp_def] using hdg.neg.comp tendsto_neg_atBot_atTop

/-- If `f` is smooth, not identically zero, vanishes at `±∞`, and satisfies
`signChanges (iteratedDeriv n f) ≤ n` for all `n`, then equality holds for all `n`. -/
theorem signChanges_iteratedDeriv_eq_of_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hne : ∃ t, f t ≠ 0)
    (htend : Tendsto f (cocompact ℝ) (𝓝 0)) (hsc : ∀ n : ℕ, signChanges (iteratedDeriv n f) ≤ n) :
    ∀ n : ℕ, signChanges (iteratedDeriv n f) = n := by
  have hall_tend := tendsto_iteratedDeriv_zero_of_signChanges_le hf htend hsc
  have hge : ∀ n : ℕ, (n : ℕ∞) ≤ signChanges (iteratedDeriv n f) ∧
      ∃ t, iteratedDeriv n f t ≠ 0 := fun n ↦ by
    induction n with
    | zero => exact ⟨bot_le, by simpa using hne⟩
    | succ k ih =>
      have hdiff := hf.differentiable_iteratedDeriv k (by norm_cast; exact ENat.natCast_lt_top k)
      have hge_succ : ((k + 1 : ℕ) : ℕ∞) ≤ signChanges (iteratedDeriv (k + 1) f) := by
        rw [iteratedDeriv_succ, show ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 by norm_cast]
        exact (add_le_add_left ih.1 1).trans (signChanges_add_one_le_deriv hdiff ih.2 (hall_tend k))
      refine ⟨hge_succ, ?_⟩; by_contra! hzero
      rw [signChanges_eq_zero_of_nonneg fun t ↦ by rw [hzero t]] at hge_succ
      exact (Nat.cast_pos.mpr (Nat.succ_pos k)).not_ge hge_succ
  exact fun n ↦ le_antisymm (hsc n) (hge n).1

/-! ### Bell-shaped functions -/

/-- A function `f : ℝ → ℝ` is bell-shaped if it is smooth, nonnegative, vanishes at `±∞`, and
its `n`-th iterated derivative has exactly `n` sign changes for every `n : ℕ`. -/
@[expose] def IsBellShaped (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ t : ℝ, 0 ≤ f t) ∧ Tendsto f (cocompact ℝ) (𝓝 0) ∧
    ∀ n : ℕ, signChanges (iteratedDeriv n f) = n

theorem isBellShaped_def (f : ℝ → ℝ) : IsBellShaped f = (ContDiff ℝ ∞ f ∧ (∀ t : ℝ, 0 ≤ f t) ∧
    Tendsto f (cocompact ℝ) (𝓝 0) ∧ ∀ n : ℕ, signChanges (iteratedDeriv n f) = n) := rfl

theorem isBellShaped_iff {f : ℝ → ℝ} : IsBellShaped f ↔ ContDiff ℝ ∞ f ∧
    (∀ t : ℝ, 0 ≤ f t) ∧ Tendsto f (cocompact ℝ) (𝓝 0) ∧
    ∀ n : ℕ, signChanges (iteratedDeriv n f) = n := Iff.rfl

namespace IsBellShaped

/-- Every bell-shaped function is `C^∞` on `ℝ`. -/
theorem contDiff {f : ℝ → ℝ} (hf : IsBellShaped f) : ContDiff ℝ ∞ f := hf.1

/-- Every bell-shaped function is everywhere nonnegative. -/
theorem nonneg {f : ℝ → ℝ} (hf : IsBellShaped f) (t : ℝ) : 0 ≤ f t := hf.2.1 t

/-- Every bell-shaped function vanishes along the cocompact filter (`±∞`). -/
theorem tendsto_cocompact {f : ℝ → ℝ} (hf : IsBellShaped f) : Tendsto f (cocompact ℝ) (𝓝 0) :=
  hf.2.2.1

/-- The `n`-th iterated derivative of a bell-shaped function has `n` sign changes. -/
theorem signChanges_iteratedDeriv {f : ℝ → ℝ} (hf : IsBellShaped f) (n : ℕ) :
    signChanges (iteratedDeriv n f) = n := hf.2.2.2 n

/-- Scaling a bell-shaped function by a strictly positive constant yields a bell-shaped function. -/
theorem const_mul {f : ℝ → ℝ} (hf : IsBellShaped f) {c : ℝ} (hc : 0 < c) :
    IsBellShaped (fun t ↦ c * f t) :=
  ⟨contDiff_const.mul hf.contDiff, fun t ↦ mul_nonneg hc.le (hf.nonneg t),
    by simpa using hf.tendsto_cocompact.const_mul c, fun n ↦ by
      rw [show iteratedDeriv n (fun t ↦ c * f t) = fun t ↦ c * iteratedDeriv n f t from
        funext fun _ ↦ iteratedDeriv_const_mul_field (f := f) c,
        signChanges_const_mul_of_pos hc, hf.signChanges_iteratedDeriv n]⟩

/-- Every bell-shaped function is strictly positive at some point of `ℝ`. -/
theorem exists_pos {f : ℝ → ℝ} (hf : IsBellShaped f) : ∃ t : ℝ, 0 < f t := by
  by_contra! h; have h1 := hf.signChanges_iteratedDeriv 1
  rw [show f = fun _ ↦ (0 : ℝ) from funext fun t ↦ le_antisymm (h t) (hf.nonneg t),
    show iteratedDeriv 1 (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) by ext; simp,
    signChanges_eq_zero_of_nonneg fun _ ↦ le_rfl] at h1; norm_cast at h1

end IsBellShaped

/-- A smooth nonnegative function that is not identically zero, vanishes at `±∞`, and satisfies
`signChanges (iteratedDeriv n f) ≤ n` for all `n` is bell-shaped. -/
theorem isBellShaped_of_signChanges_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hnonneg : ∀ t, 0 ≤ f t)
    (hne : ∃ t, f t ≠ 0) (htend : Tendsto f (cocompact ℝ) (𝓝 0))
    (hsc : ∀ n : ℕ, signChanges (iteratedDeriv n f) ≤ n) : IsBellShaped f :=
  ⟨hf, hnonneg, htend, signChanges_iteratedDeriv_eq_of_le hf hne htend hsc⟩

/-! ### Exponential convolution and variation diminution -/

/-- One-sided exponential convolution `(E_μ h)(x) = ∫_{y > 0} μ e^{-μ y} h(x - y) dy`. -/
@[expose] noncomputable def expConv (μ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), μ * Real.exp (-(μ * y)) * h (x - y)

theorem expConv_def (μ : ℝ) (h : ℝ → ℝ) :
    expConv μ h = fun x ↦ ∫ y in Ioi (0 : ℝ), μ * Real.exp (-(μ * y)) * h (x - y) := rfl

@[simp, grind =] theorem expConv_apply (μ : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    expConv μ h x = ∫ y in Ioi (0 : ℝ), μ * Real.exp (-(μ * y)) * h (x - y) := rfl

private theorem norm_exp_mul_le {μ M : ℝ} (hμ : 0 < μ) {h : ℝ → ℝ} (hh_bdd : ∀ x, |h x| ≤ M)
    (y z : ℝ) : ‖μ * Real.exp (-(μ * y)) * h z‖ ≤ (μ * M) * Real.exp ((-μ) * y) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hμ, abs_of_pos (Real.exp_pos _), neg_mul]
  exact (mul_le_mul_of_nonneg_left (hh_bdd z) (mul_pos hμ (Real.exp_pos _)).le).trans_eq (by ring)

private theorem integrableOn_exp_mul_sub {μ M : ℝ} (hμ : 0 < μ) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_bdd : ∀ x, |h x| ≤ M) (x : ℝ) :
    IntegrableOn (fun y ↦ μ * Real.exp (-(μ * y)) * h (x - y)) (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0).const_mul (μ * M)).mono'
    ((by fun_prop : Continuous fun y ↦ μ * Real.exp (-(μ * y)) * h (x - y)).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ norm_exp_mul_le hμ hh_bdd y (x - y))

private theorem exp_mul_expConv_eq_integral_Iic {μ : ℝ} {h : ℝ → ℝ} (x : ℝ) :
    Real.exp (μ * x) * expConv μ h x = ∫ z in Iic x, μ * Real.exp (μ * z) * h z := by
  rw [expConv_apply, ← integral_const_mul,
    show (fun y ↦ Real.exp (μ * x) * (μ * Real.exp (-(μ * y)) * h (x - y))) =
      fun y ↦ μ * Real.exp (μ * (x - y)) * h (x - y) from
      funext fun y ↦ by rw [mul_sub, Real.exp_sub, Real.exp_neg]; ring,
    show (∫ y in Ioi (0 : ℝ), μ * Real.exp (μ * (x - y)) * h (x - y)) =
      ∫ w in Iic (0 : ℝ), μ * Real.exp (μ * (x + w)) * h (x + w) from by
        rw [← neg_zero, ← integral_comp_neg_Iic (c := (0 : ℝ))
          (f := fun y ↦ μ * Real.exp (μ * (x - y)) * h (x - y))]; simp,
    show Iic x = (fun w : ℝ ↦ x + w) '' Iic (0 : ℝ) from by
      ext z; simp only [mem_image, mem_Iic]
      exact ⟨fun hz ↦ ⟨z - x, by linarith, by ring⟩, by rintro ⟨w, hw, rfl⟩; linarith⟩]
  exact ((measurePreserving_add_left volume x).setIntegral_image_emb
    (Homeomorph.addLeft x).measurableEmbedding (fun z ↦ μ * Real.exp (μ * z) * h z) (Iic 0)).symm

/-- For `μ > 0` and continuous bounded `h`, the tilted exponential convolution
`x ↦ e^{μ x} (E_μ h)(x)` has derivative `μ e^{μ x} h(x)` at every `x : ℝ`. -/
theorem hasDerivAt_exp_mul_expConv {μ M : ℝ} (hμ : 0 < μ) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_bdd : ∀ x, |h x| ≤ M) (x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (μ * t) * expConv μ h t) (μ * Real.exp (μ * x) * h x) x := by
  let g : ℝ → ℝ := fun z ↦ μ * Real.exp (μ * z) * h z
  have hg_cont : Continuous g := by fun_prop
  have hg_int : ∀ a : ℝ, IntegrableOn g (Iic a) := fun a ↦
    ((integrableOn_exp_mul_Iic hμ a).const_mul (μ * M)).mono' hg_cont.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hμ, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_left (hh_bdd z) (mul_pos hμ (Real.exp_pos _)).le).trans_eq
          (by ring))
  have hunion : ∀ {a b : ℝ}, a ≤ b →
      (∫ z in Iic b, g z) = (∫ z in Iic a, g z) + ∫ z in Ioc a b, g z := fun {a b} hab ↦ by
    rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc (hg_int a)
      ((hg_int b).mono_set Ioc_subset_Iic_self), Iic_union_Ioc_eq_Iic hab]
  refine (show HasDerivAt (fun t ↦ (∫ z in Iic x, g z) + ∫ z in x..t, g z) (g x) x by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable x x)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg_cont.continuousAt).const_add
      (∫ z in Iic x, g z)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
    show Real.exp (μ * t) * expConv μ h t = (∫ z in Iic x, g z) + ∫ z in x..t, g z by
      rw [exp_mul_expConv_eq_integral_Iic t]
      rcases le_total x t with hxt | htx
      · rw [intervalIntegral.integral_of_le hxt, hunion hxt]
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le htx, hunion htx]; ring)

/-- For `μ > 0` and continuous bounded `h`, `e^{μ x} (E_μ h)(x) → 0` as `x → -∞`. -/
theorem tendsto_exp_mul_expConv_atBot {μ M : ℝ} (hμ : 0 < μ) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_bdd : ∀ x, |h x| ≤ M) :
    Tendsto (fun x ↦ Real.exp (μ * x) * expConv μ h x) atBot (𝓝 0) := by
  refine squeeze_zero_norm (fun x ↦ ?_) (by simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atBot hμ tendsto_id)).const_mul M)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), expConv_apply, ← Real.norm_eq_abs]
  have h1 := (norm_integral_le_integral_norm
      (f := fun y ↦ μ * Real.exp (-(μ * y)) * h (x - y)) (μ := volume.restrict (Ioi 0))).trans
    (setIntegral_mono_on (integrableOn_exp_mul_sub hμ hh_cont hh_bdd x).norm
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0).const_mul (μ * M))
      measurableSet_Ioi fun y _ ↦ norm_exp_mul_le hμ hh_bdd y (x - y))
  have hval : (∫ y in Ioi (0 : ℝ), (μ * M) * Real.exp ((-μ) * y)) = M := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0]
    simp only [mul_zero, Real.exp_zero]; field_simp [hμ.ne']
  exact (mul_le_mul_of_nonneg_left (h1.trans_eq hval) (Real.exp_pos _).le).trans_eq (mul_comm _ _)

/-- **Variation diminution for exponential convolution**: for `μ > 0` and continuous bounded `h`,
`signChanges (expConv μ h) ≤ signChanges h`. -/
theorem signChanges_expConv_le {μ M : ℝ} (hμ : 0 < μ) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_bdd : ∀ x, |h x| ≤ M) :
    signChanges (expConv μ h) ≤ signChanges h := by
  let u : ℝ → ℝ := fun x ↦ Real.exp (μ * x) * expConv μ h x
  have hu_deriv := hasDerivAt_exp_mul_expConv hμ hh_cont hh_bdd
  have hsc_u' : signChanges (deriv u) = signChanges h := by
    rw [show deriv u = fun x ↦ (μ * Real.exp (μ * x)) * h x from funext fun x ↦ (hu_deriv x).deriv]
    exact signChanges_mul_pos fun x ↦ mul_pos hμ (Real.exp_pos (μ * x))
  rw [← signChanges_mul_pos (w := fun x ↦ Real.exp (μ * x)) (fun _ ↦ Real.exp_pos _), ← hsc_u']
  exact signChanges_le_deriv_of_tendsto_atBot (fun x ↦ (hu_deriv x).differentiableAt)
    (tendsto_exp_mul_expConv_atBot hμ hh_cont hh_bdd)

/-- For `μ > 0` and `C^1` function `h` with `h` and `deriv h` bounded on `ℝ`,
`deriv (expConv μ h) = expConv μ (deriv h)`. -/
theorem deriv_expConv {μ : ℝ} (hμ : 0 < μ) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {M₀ M₁ : ℝ} (hb₀ : ∀ x, |h x| ≤ M₀) (hb₁ : ∀ x, |deriv h x| ≤ M₁) :
    deriv (expConv μ h) = expConv μ (deriv h) := by
  ext x₀; have : Continuous (deriv h) := hh.continuous_deriv le_rfl
  simpa only [expConv_def, expConv_apply] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x y ↦ μ * Real.exp (-(μ * y)) * h (x - y))
    (F' := fun x y ↦ μ * Real.exp (-(μ * y)) * deriv h (x - y)) univ_mem
    (Eventually.of_forall fun x ↦
      (by fun_prop : Continuous fun y ↦ μ * Real.exp (-(μ * y)) * h (x - y)).aestronglyMeasurable)
    (integrableOn_exp_mul_sub hμ hh.continuous hb₀ x₀)
    ((by fun_prop : Continuous fun y ↦
      μ * Real.exp (-(μ * y)) * deriv h (x₀ - y)).aestronglyMeasurable)
    (ae_of_all _ fun y x _ ↦ norm_exp_mul_le hμ hb₁ y (x - y))
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0).const_mul (μ * M₁))
    (ae_of_all _ fun y x _ ↦ (show HasDerivAt (fun t ↦ h (t - y)) (deriv h (x - y)) x by
      simpa [Function.comp_def] using (hh.differentiable one_ne_zero (x - y)).hasDerivAt.comp x
        ((hasDerivAt_id x).sub_const y)).const_mul (μ * Real.exp (-(μ * y))))).2.deriv

/-- For `μ > 0` and smooth `h` whose iterated derivatives are all bounded on `ℝ`,
`iteratedDeriv n (expConv μ h) = expConv μ (iteratedDeriv n h)` for every `n : ℕ`. -/
theorem iteratedDeriv_expConv {μ : ℝ} (hμ : 0 < μ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hbdd : ∀ k : ℕ, ∃ C, ∀ x, |iteratedDeriv k h x| ≤ C) (n : ℕ) :
    iteratedDeriv n (expConv μ h) = expConv μ (iteratedDeriv n h) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    obtain ⟨M₀, hM₀⟩ := hbdd k; obtain ⟨M₁, hM₁⟩ := hbdd (k + 1)
    have hck : ContDiff ℝ 1 (iteratedDeriv k h) :=
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp
        (hh.of_le (by norm_cast; exact le_top))).2
    simpa [iteratedDeriv_succ] using
      deriv_expConv hμ hck hM₀ (by simpa [iteratedDeriv_succ] using hM₁)

/-- Variation diminution for all iterated derivatives of `expConv μ h`. -/
theorem signChanges_iteratedDeriv_expConv_le {μ : ℝ} (hμ : 0 < μ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hbdd : ∀ k : ℕ, ∃ C, ∀ x, |iteratedDeriv k h x| ≤ C) (n : ℕ) :
    signChanges (iteratedDeriv n (expConv μ h)) ≤ signChanges (iteratedDeriv n h) := by
  rw [iteratedDeriv_expConv hμ hh hbdd n]; obtain ⟨C, hC⟩ := hbdd n
  exact signChanges_expConv_le hμ (hh.continuous_iteratedDeriv n (by norm_cast; exact le_top)) hC

/-! ### Gaussian mollification of compactly supported completely monotone densities -/

/-- Centered Gaussian heat kernel `G_ε(x) = (2 π ε)^{-1/2} exp(-x^2 / (2 ε))`. -/
@[expose] noncomputable def gaussKernel (ε x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-(x ^ 2 / (2 * ε)))

theorem gaussKernel_def (ε : ℝ) :
    gaussKernel ε = fun x ↦ (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-(x ^ 2 / (2 * ε))) := rfl

@[simp, grind =] theorem gaussKernel_apply (ε x : ℝ) :
    gaussKernel ε x = (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-(x ^ 2 / (2 * ε))) := rfl

/-- Half-line Gaussian convolution `(G_ε *_+ g)(x) = ∫_{y > 0} G_ε(x - y) g(y) dy`. -/
@[expose] noncomputable def gaussHalfConv (ε : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), gaussKernel ε (x - y) * g y

theorem gaussHalfConv_def (ε : ℝ) (g : ℝ → ℝ) :
    gaussHalfConv ε g = fun x ↦ ∫ y in Ioi (0 : ℝ), gaussKernel ε (x - y) * g y := rfl

@[simp, grind =] theorem gaussHalfConv_apply (ε : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    gaussHalfConv ε g x = ∫ y in Ioi (0 : ℝ), gaussKernel ε (x - y) * g y := rfl

/-- `gaussKernel ε` is $C^\infty$ on `ℝ`. -/
theorem contDiff_gaussKernel (ε : ℝ) : ContDiff ℝ ∞ (gaussKernel ε) := by
  rw [gaussKernel_def]; fun_prop

private theorem contDiff_poly_eval (p : Polynomial ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  simpa [Polynomial.aeval_def] using (Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) (n := n) p)

/-- Every iterated derivative of `gaussKernel ε` (`ε > 0`) equals a polynomial of degree at most
`m` times `exp (-(x ^ 2 / (2 * ε)))`. -/
theorem iteratedDeriv_gaussKernel_eq_poly_mul {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧
      ∀ x : ℝ, iteratedDeriv m (gaussKernel ε) x = p.eval x * Real.exp (-(x ^ 2 / (2 * ε))) := by
  induction m with
  | zero => exact ⟨Polynomial.C ((Real.sqrt (2 * Real.pi * ε))⁻¹), by simp, fun x ↦ by simp⟩
  | succ k ih =>
    obtain ⟨p, hdeg, hp⟩ := ih
    let q : Polynomial ℝ := Polynomial.derivative p - Polynomial.C (ε⁻¹) * Polynomial.X * p
    refine ⟨q, (Polynomial.natDegree_sub_le _ _).trans (max_le
      ((Polynomial.natDegree_derivative_le p).trans (by omega)) (Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans (by simp; omega)))), fun x ↦ ?_⟩
    rw [iteratedDeriv_succ, show iteratedDeriv k (gaussKernel ε) =
      fun t ↦ p.eval t * Real.exp (-(t ^ 2 / (2 * ε))) from funext hp]
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / (2 * ε))))
        (Real.exp (-(x ^ 2 / (2 * ε))) * (-(x / ε))) x :=
      (show HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / (2 * ε))) (-(x / ε)) x by
        convert ((by simpa using hasDerivAt_pow 2 x :
          HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x).div_const (2 * ε)).fun_neg using 1
        field_simp [hε.ne']).exp
    rw [((p.hasDerivAt x).fun_mul hd2).deriv]
    simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

private theorem iteratedDeriv_eval_eq_zero_of_natDegree_lt {p : Polynomial ℝ} {n : ℕ}
    (hp : p.natDegree < n) : ∀ x : ℝ, iteratedDeriv n (fun t ↦ p.eval t) x = 0 := by
  induction n generalizing p with
  | zero => exact absurd hp (Nat.not_lt_zero _)
  | succ k ih =>
    intro x; rw [iteratedDeriv_succ', show deriv (fun t ↦ p.eval t) =
      fun t ↦ (Polynomial.derivative p).eval t from funext fun t ↦ (p.hasDerivAt t).deriv]
    rcases eq_or_ne p.natDegree 0 with h0 | hne0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0; simp [Polynomial.derivative_C]
    · exact ih ((Polynomial.natDegree_derivative_lt hne0).trans_le (by omega)) x

/-- Any real polynomial multiplied by `x ↦ exp (-b * x ^ 2)` (`b > 0`) is integrable on `ℝ`. -/
theorem integrable_poly_mul_exp_neg_sq {b : ℝ} (hb : 0 < b) (p : Polynomial ℝ) :
    Integrable (fun x : ℝ ↦ p.eval x * Real.exp (-b * x ^ 2)) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp₁ hp₂ =>
    exact (hp₁.add hp₂).congr (ae_of_all _ fun x ↦ by simp [Polynomial.eval_add, add_mul])
  | monomial k c => simpa [Polynomial.eval_monomial, mul_assoc] using
      ((integrable_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).congr
        (ae_of_all _ fun x ↦ by simp [Real.rpow_natCast])).const_mul c

/-- Any real polynomial multiplied by `x ↦ exp (-b * x ^ 2)` (`b > 0`) vanishes at `+∞`. -/
theorem tendsto_poly_mul_exp_neg_sq_atTop {b : ℝ} (hb : 0 < b) (p : Polynomial ℝ) :
    Tendsto (fun x : ℝ ↦ p.eval x * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp₁ hp₂ => simpa [Polynomial.eval_add, add_mul] using hp₁.add hp₂
  | monomial k c =>
    have hprod := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (k : ℝ)).tendsto_div_nhds_zero.mul
      (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) tendsto_id))
    rw [zero_mul] at hprod
    have hmon : Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-b * x ^ 2)) atTop (𝓝 0) :=
      (hprod.congr' (Eventually.of_forall fun _ ↦ div_mul_cancel₀ _ (Real.exp_pos _).ne')).congr'
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with _ _; rw [Real.rpow_natCast])
    simpa [Polynomial.eval_monomial, mul_assoc] using hmon.const_mul c

/-- Every iterated derivative of `gaussKernel ε` (`ε > 0`) is integrable on `ℝ`. -/
theorem integrable_iteratedDeriv_gaussKernel {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    Integrable (iteratedDeriv m (gaussKernel ε)) := by
  obtain ⟨p, _, hp⟩ := iteratedDeriv_gaussKernel_eq_poly_mul hε m
  exact (integrable_poly_mul_exp_neg_sq (inv_pos.mpr (by positivity : 0 < 2 * ε)) p).congr
    (ae_of_all _ fun x ↦ by rw [hp x]; ring_nf)

/-- Every iterated derivative of `gaussKernel ε` (`ε > 0`) vanishes at `±∞` (`cocompact ℝ`). -/
theorem tendsto_iteratedDeriv_gaussKernel_cocompact {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    Tendsto (iteratedDeriv m (gaussKernel ε)) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨p, _, hp⟩ := iteratedDeriv_gaussKernel_eq_poly_mul hε m
  have hb : 0 < (2 * ε)⁻¹ := by positivity
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  exact ⟨((tendsto_poly_mul_exp_neg_sq_atTop hb (p.comp (-Polynomial.X))).comp
      tendsto_neg_atBot_atTop).congr fun x ↦ by
        simp only [Function.comp_apply, Polynomial.eval_comp, Polynomial.eval_neg,
          Polynomial.eval_X, neg_neg, neg_sq, hp x]; ring_nf,
    (tendsto_poly_mul_exp_neg_sq_atTop hb p).congr fun x ↦ by rw [hp x]; ring_nf⟩

private theorem norm_laplace_term_le {a b R t y : ℝ} (ha : 0 < a) (ht : t ∈ Icc a b)
    (hy : |y| ≤ R) (k : ℕ) :
    ‖(-t) ^ k * Real.exp (-(t * y))‖ ≤ (max |a| |b|) ^ k * Real.exp (max |a| |b| * R) := by
  have habs_t : |t| ≤ max |a| |b| := by
    rw [abs_of_pos (ha.trans_le ht.1)]; exact ht.2.trans ((le_abs_self b).trans (le_max_right _ _))
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) habs_t k)
    (Real.exp_le_exp.mpr ((neg_le_abs _).trans ((abs_mul t y).le.trans
      (mul_le_mul habs_t hy (abs_nonneg y) ((abs_nonneg a).trans (le_max_left _ _))))))
    (Real.exp_pos _).le (pow_nonneg ((abs_nonneg a).trans (le_max_left _ _)) k)

private theorem integrableOn_laplace_compact {σ : Measure ℝ} [IsFiniteMeasure σ] {a b : ℝ}
    (ha : 0 < a) (hsupp : σ (Icc a b)ᶜ = 0) (k : ℕ) (y : ℝ) :
    Integrable (fun t : ℝ ↦ (-t) ^ k * Real.exp (-(t * y))) σ :=
  (integrable_const ((max |a| |b|) ^ k * Real.exp (max |a| |b| * |y|))).mono'
    ((by fun_prop : Continuous fun t : ℝ ↦ (-t) ^ k * Real.exp (-(t * y))).aestronglyMeasurable)
    (by filter_upwards [ae_iff.mpr hsupp] with t ht; exact norm_laplace_term_le ha ht le_rfl k)

private theorem contDiff_of_hasDerivAt_family {F : ℕ → ℝ → ℝ}
    (hstep : ∀ k x, HasDerivAt (F k) (F (k + 1) x) x) :
    ContDiff ℝ ∞ (F 0) ∧ ∀ k x, iteratedDeriv k (F 0) x = F k x := by
  have hform : ∀ k x, iteratedDeriv k (F 0) x = F k x := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ r ih => intro x; rw [iteratedDeriv_succ, funext ih]; exact (hstep r x).deriv
  exact ⟨contDiff_iff_iteratedDeriv.mpr
    ⟨fun k _ ↦ (funext (hform k)) ▸ Differentiable.continuous fun x ↦ (hstep k x).differentiableAt,
     fun k _ ↦ (funext (hform k)) ▸ fun x ↦ (hstep k x).differentiableAt⟩, hform⟩

private theorem iteratedDeriv_laplace_compact {σ : Measure ℝ} [IsFiniteMeasure σ] {a b : ℝ}
    (ha : 0 < a) (hsupp : σ (Icc a b)ᶜ = 0) :
    let g : ℝ → ℝ := fun y ↦ ∫ t, Real.exp (-(t * y)) ∂σ
    ContDiff ℝ ∞ g ∧ ∀ k : ℕ, ∀ y : ℝ,
      iteratedDeriv k g y = ∫ t, (-t) ^ k * Real.exp (-(t * y)) ∂σ := by
  simpa only [pow_zero, one_mul] using contDiff_of_hasDerivAt_family
    (F := fun k y ↦ ∫ t, (-t) ^ k * Real.exp (-(t * y)) ∂σ)
    fun k y₀ ↦ (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y t ↦ (-t) ^ k * Real.exp (-(t * y)))
      (F' := fun y t ↦ (-t) ^ (k + 1) * Real.exp (-(t * y))) (Metric.ball_mem_nhds y₀ one_pos)
      (Eventually.of_forall fun y ↦
        (by fun_prop : Continuous fun t : ℝ ↦ (-t) ^ k * Real.exp (-(t * y))).aestronglyMeasurable)
      (integrableOn_laplace_compact ha hsupp k y₀)
      ((by fun_prop : Continuous fun t : ℝ ↦
        (-t) ^ (k + 1) * Real.exp (-(t * y₀))).aestronglyMeasurable)
      (by filter_upwards [ae_iff.mpr hsupp] with t ht y hy
          have hd : |y - y₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
          exact norm_laplace_term_le ha ht (by linarith [abs_sub_abs_le_abs_sub y y₀]) (k + 1))
      (integrable_const ((max |a| |b|) ^ (k + 1) * Real.exp (max |a| |b| * (|y₀| + 1))))
      (ae_of_all _ fun t y _ ↦ by
        convert (show HasDerivAt (fun s : ℝ ↦ -(t * s)) (-t) y by
          simpa using ((hasDerivAt_id y).const_mul t).fun_neg).exp.const_mul ((-t) ^ k) using 1
        ring)).2

private theorem abs_iteratedDeriv_laplace_compact_le {σ : Measure ℝ} [IsFiniteMeasure σ] {a b : ℝ}
    (ha : 0 < a) (hsupp : σ (Icc a b)ᶜ = 0) (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |iteratedDeriv k (fun z ↦ ∫ t, Real.exp (-(t * z)) ∂σ) y| ≤ b ^ k * σ.real univ := by
  rw [(iteratedDeriv_laplace_compact ha hsupp).2 k y, ← Real.norm_eq_abs]
  refine ((norm_integral_le_integral_norm _).trans (integral_mono_ae
    (integrableOn_laplace_compact ha hsupp k y).norm (integrable_const (b ^ k)) ?_)).trans_eq
    (by simp [Measure.real, mul_comm])
  filter_upwards [ae_iff.mpr hsupp] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos (ha.trans_le ht.1),
    abs_of_pos (Real.exp_pos _)]
  exact ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (ha.trans_le ht.1).le hy))) (pow_nonneg (ha.trans_le ht.1).le k)).trans_eq
    (mul_one _)).trans (pow_le_pow_left₀ (ha.trans_le ht.1).le ht.2 k)

private theorem integrableOn_iteratedDeriv_gaussKernel_mul {ε M : ℝ} (hε : 0 < ε) (m : ℕ)
    {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_bdd : ∀ y, 0 ≤ y → |h y| ≤ M) (x : ℝ) :
    IntegrableOn (fun y ↦ iteratedDeriv m (gaussKernel ε) (x - y) * h y) (Ioi 0) := by
  have hcm := (contDiff_gaussKernel ε).continuous_iteratedDeriv m (by norm_cast; exact le_top)
  refine ((integrable_iteratedDeriv_gaussKernel hε m).comp_sub_left x).integrableOn.norm.const_mul M
    |>.mono' ((hcm.comp (continuous_const.sub continuous_id)).mul hh_cont).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hh_bdd y hy.le) (abs_nonneg _)).trans_eq (mul_comm _ _)

private theorem iteratedDeriv_gaussHalfConv_eq_integral_deriv_kernel {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → ℝ} (hg_cont : Continuous g) {M : ℝ} (hg_bdd : ∀ y, 0 ≤ y → |g y| ≤ M) :
    ContDiff ℝ ∞ (gaussHalfConv ε g) ∧ ∀ n : ℕ, ∀ x : ℝ,
      iteratedDeriv n (gaussHalfConv ε g) x =
        ∫ y in Ioi (0 : ℝ), iteratedDeriv n (gaussKernel ε) (x - y) * g y := by
  simpa only [iteratedDeriv_zero, ← gaussHalfConv_def] using contDiff_of_hasDerivAt_family
    (F := fun n x ↦ ∫ y in Ioi (0 : ℝ), iteratedDeriv n (gaussKernel ε) (x - y) * g y)
    fun n x₀ ↦ by
      obtain ⟨p, _, hp⟩ := iteratedDeriv_gaussKernel_eq_poly_mul hε (n + 1)
      let R : ℝ := |x₀| + 1
      let C_p : ℝ := ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|
      have hCp : 0 ≤ C_p := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      let q : Polynomial ℝ := Polynomial.C (M * C_p * Real.exp (R ^ 2 / (2 * ε))) *
        (Polynomial.C (1 + R) + Polynomial.X) ^ p.natDegree
      have hcn := (contDiff_gaussKernel ε).continuous_iteratedDeriv n (by norm_cast; exact le_top)
      have hcn1 :=
        (contDiff_gaussKernel ε).continuous_iteratedDeriv (n + 1) (by norm_cast; exact le_top)
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun x y ↦ iteratedDeriv n (gaussKernel ε) (x - y) * g y)
        (F' := fun x y ↦ iteratedDeriv (n + 1) (gaussKernel ε) (x - y) * g y)
        (Metric.ball_mem_nhds x₀ one_pos)
        (Eventually.of_forall fun x ↦
          ((hcn.comp (continuous_const.sub continuous_id)).mul hg_cont).aestronglyMeasurable)
        (integrableOn_iteratedDeriv_gaussKernel_mul hε n hg_cont hg_bdd x₀)
        ((hcn1.comp (continuous_const.sub continuous_id)).mul hg_cont).aestronglyMeasurable ?_
        (integrable_poly_mul_exp_neg_sq (b := 1 / (4 * ε)) (by positivity) q).integrableOn ?_).2
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy x hx
        have hR : 0 ≤ R := by dsimp [R]; linarith [abs_nonneg x₀]
        have hx_abs : |x| ≤ R := by
          have hd : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
          linarith [abs_sub_abs_le_abs_sub x x₀]
        have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
        have hquad : -((x - y) ^ 2 / (2 * ε)) ≤ R ^ 2 / (2 * ε) - y ^ 2 / (4 * ε) := by
          have hdiv := div_le_div_of_nonneg_right
            (by nlinarith [sq_nonneg (y / 2 - x)] : -((x - y) ^ 2) ≤ R ^ 2 - y ^ 2 / 2)
            (by positivity : (0 : ℝ) ≤ 2 * ε)
          linarith [show -((x - y) ^ 2 / (2 * ε)) = -((x - y) ^ 2) / (2 * ε) by ring,
            show (R ^ 2 - y ^ 2 / 2) / (2 * ε) = R ^ 2 / (2 * ε) - y ^ 2 / (4 * ε) by ring]
        have hp_le : |p.eval (x - y)| ≤ C_p * (1 + R + y) ^ p.natDegree := by
          rw [Polynomial.eval_eq_sum_range]
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm)
          rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub x y).trans (by rw [abs_of_nonneg hy.le]; linarith)) i).trans
            (pow_le_pow_right₀ (by linarith [hy.le])
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) (abs_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, hp (x - y), abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-((x - y) ^ 2 / (2 * ε))) ≤
            Real.exp (R ^ 2 / (2 * ε)) * Real.exp (-(1 / (4 * ε)) * y ^ 2) :=
          (Real.exp_le_exp.mpr hquad).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
        have hpos_pow : 0 ≤ C_p * (1 + R + y) ^ p.natDegree :=
          mul_nonneg hCp (pow_nonneg (by linarith [hy.le]) _)
        refine (mul_le_mul (mul_le_mul hp_le hexp_le (Real.exp_pos _).le hpos_pow) (hg_bdd y hy.le)
          (abs_nonneg _) (mul_nonneg hpos_pow (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le))
          |>.trans_eq (by simp only [q, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]; ring)
      · refine ae_of_all _ fun y x _ ↦
          (show HasDerivAt (fun t ↦ iteratedDeriv n (gaussKernel ε) (t - y))
            (iteratedDeriv (n + 1) (gaussKernel ε) (x - y)) x by
              rw [iteratedDeriv_succ]; simpa [Function.comp_def] using
                ((contDiff_gaussKernel ε).differentiable_iteratedDeriv n
                  (by norm_cast; exact ENat.natCast_lt_top n) (x - y)).hasDerivAt.comp x
                  ((hasDerivAt_id x).sub_const y)).mul_const (g y)

/-- For `ε > 0` and the Laplace transform `g(y) = ∫ e^{-t y} dσ(t)` of a finite Borel measure `σ`
supported on `[a, b]` with `0 < a ≤ b`, `gaussHalfConv ε g` is smooth on `ℝ`. -/
theorem contDiff_gaussHalfConv {ε a b : ℝ} (hε : 0 < ε) (ha : 0 < a)
    {σ : Measure ℝ} [IsFiniteMeasure σ] (hsupp : σ (Icc a b)ᶜ = 0) :
    ContDiff ℝ ∞ (gaussHalfConv ε (fun y ↦ ∫ t, Real.exp (-(t * y)) ∂σ)) :=
  (iteratedDeriv_gaussHalfConv_eq_integral_deriv_kernel hε
    (iteratedDeriv_laplace_compact ha hsupp).1.continuous
    fun _ hy ↦ by simpa using abs_iteratedDeriv_laplace_compact_le ha hsupp 0 hy).1

/-- For `ε > 0` and the Laplace transform `g(y) = ∫ e^{-t y} dσ(t)` of a finite Borel measure `σ`
supported on `[a, b]` with `0 < a ≤ b`, every iterated derivative of `gaussHalfConv ε g` is
uniformly bounded on `ℝ`. -/
theorem exists_abs_iteratedDeriv_gaussHalfConv_le {ε a b : ℝ} (hε : 0 < ε) (ha : 0 < a)
    {σ : Measure ℝ} [IsFiniteMeasure σ] (hsupp : σ (Icc a b)ᶜ = 0) (n : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ,
      |iteratedDeriv n (gaussHalfConv ε (fun y ↦ ∫ t, Real.exp (-(t * y)) ∂σ)) x| ≤ C := by
  let g : ℝ → ℝ := fun y ↦ ∫ t, Real.exp (-(t * y)) ∂σ
  have hg := iteratedDeriv_laplace_compact ha hsupp
  have hbdd : ∀ y, 0 ≤ y → |g y| ≤ σ.real univ := fun _ hy ↦ by
    simpa [g] using abs_iteratedDeriv_laplace_compact_le ha hsupp 0 hy
  refine ⟨σ.real univ * ∫ z : ℝ, ‖iteratedDeriv n (gaussKernel ε) z‖, fun x ↦ ?_⟩
  rw [(iteratedDeriv_gaussHalfConv_eq_integral_deriv_kernel hε hg.1.continuous hbdd).2 n x,
    ← Real.norm_eq_abs]
  have hkn := (integrable_iteratedDeriv_gaussKernel hε n).comp_sub_left x
  have h1 := (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (integrableOn_iteratedDeriv_gaussKernel_mul hε n hg.1.continuous hbdd x).norm
    (hkn.norm.const_mul (σ.real univ)).integrableOn measurableSet_Ioi fun y hy ↦ by
      rw [norm_mul, Real.norm_eq_abs (g y)]
      exact (mul_le_mul_of_nonneg_left (hbdd y hy.le) (norm_nonneg _)).trans_eq (mul_comm _ _))
  exact (h1.trans (setIntegral_le_integral (s := Ioi (0 : ℝ)) (hkn.norm.const_mul (σ.real univ))
    (ae_of_all _ fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)))).trans_eq
    (by rw [integral_const_mul,
      integral_sub_left_eq_self (fun z ↦ ‖iteratedDeriv n (gaussKernel ε) z‖) volume x])

private theorem gaussHalfConv_ibp_expansion {ε a b : ℝ} (hε : 0 < ε) (ha : 0 < a)
    {σ : Measure ℝ} [IsFiniteMeasure σ] (hsupp : σ (Icc a b)ᶜ = 0) (n : ℕ) (x : ℝ) :
    let g : ℝ → ℝ := fun y ↦ ∫ t, Real.exp (-(t * y)) ∂σ
    iteratedDeriv n (gaussHalfConv ε g) x =
      (∑ k ∈ Finset.range n, iteratedDeriv k g 0 * iteratedDeriv (n - 1 - k) (gaussKernel ε) x) +
        ∫ y in Ioi (0 : ℝ), gaussKernel ε (x - y) * iteratedDeriv n g y := by
  intro g; have hg := iteratedDeriv_laplace_compact ha hsupp
  have hgbdd : ∀ k : ℕ, ∀ y : ℝ, 0 ≤ y → |iteratedDeriv k g y| ≤ b ^ k * σ.real univ :=
    fun k _ hy ↦ abs_iteratedDeriv_laplace_compact_le ha hsupp k hy
  have hform := (iteratedDeriv_gaussHalfConv_eq_integral_deriv_kernel hε hg.1.continuous
    (fun y hy ↦ by simpa using hgbdd 0 y hy)).2
  have hibp : ∀ m k : ℕ,
      (∫ y in Ioi (0 : ℝ), iteratedDeriv (m + 1) (gaussKernel ε) (x - y) * iteratedDeriv k g y) =
        iteratedDeriv k g 0 * iteratedDeriv m (gaussKernel ε) x +
        ∫ y in Ioi (0 : ℝ), iteratedDeriv m (gaussKernel ε) (x - y) *
          iteratedDeriv (k + 1) g y := fun m k ↦ by
    let F : ℝ → ℝ := fun y ↦ iteratedDeriv m (gaussKernel ε) (x - y) * iteratedDeriv k g y
    have hF_deriv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt F
        (-(iteratedDeriv (m + 1) (gaussKernel ε) (x - y) * iteratedDeriv k g y) +
          iteratedDeriv m (gaussKernel ε) (x - y) * iteratedDeriv (k + 1) g y) y := fun y _ ↦ by
      have hd1 : HasDerivAt (fun s ↦ iteratedDeriv m (gaussKernel ε) (x - s))
          (-iteratedDeriv (m + 1) (gaussKernel ε) (x - y)) y := by
        rw [iteratedDeriv_succ]; simpa [Function.comp_def] using
          ((contDiff_gaussKernel ε).differentiable_iteratedDeriv m
            (by norm_cast; exact ENat.natCast_lt_top m) (x - y)).hasDerivAt.comp y
            ((hasDerivAt_const y x).sub (hasDerivAt_id y))
      simpa [F] using hd1.fun_mul ((iteratedDeriv_succ (f := g) (n := k)).symm ▸
        (hg.1.differentiable_iteratedDeriv k (by norm_cast; exact ENat.natCast_lt_top k)
          y).hasDerivAt)
    have hint1 : IntegrableOn (fun y ↦ -(iteratedDeriv (m + 1) (gaussKernel ε) (x - y) *
        iteratedDeriv k g y)) (Ioi 0) := (integrableOn_iteratedDeriv_gaussKernel_mul hε (m + 1)
      (hg.1.continuous_iteratedDeriv k (by norm_cast; exact le_top)) (hgbdd k) x).neg
    have hint2 := integrableOn_iteratedDeriv_gaussKernel_mul hε m
      (hg.1.continuous_iteratedDeriv (k + 1) (by norm_cast; exact le_top)) (hgbdd (k + 1)) x
    have hF_tend : Tendsto F atTop (𝓝 0) := by
      have hG := ((tendsto_sup.mp (cocompact_eq_atBot_atTop (α := ℝ) ▸
        tendsto_iteratedDeriv_gaussKernel_cocompact hε m)).1).comp
        (tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot |>.congr fun y ↦ by ring :
          Tendsto (fun y : ℝ ↦ x - y) atTop atBot)
      refine squeeze_zero_norm' ?_ (by simpa using hG.abs.mul_const (b ^ k * σ.real univ))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hgbdd k y hy) (abs_nonneg _)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv (hint1.add hint2) hF_tend
    rw [integral_add hint1 hint2, integral_neg] at hftc; simp only [F, sub_zero] at hftc; linarith
  have hexp : ∀ j : ℕ, j ≤ n → iteratedDeriv n (gaussHalfConv ε g) x =
      (∑ k ∈ Finset.range j, iteratedDeriv k g 0 * iteratedDeriv (n - 1 - k) (gaussKernel ε) x) +
      ∫ y in Ioi (0 : ℝ), iteratedDeriv (n - j) (gaussKernel ε) (x - y) *
        iteratedDeriv j g y := fun j hj ↦ by
    induction j with
    | zero => simpa [g] using hform n x
    | succ r ih =>
      rw [ih (Nat.le_of_succ_le hj), show n - r = (n - (r + 1)) + 1 by omega,
        hibp (n - (r + 1)) r, show n - (r + 1) = n - 1 - r by omega, Finset.sum_range_succ]; ring
  simpa only [Nat.sub_self, iteratedDeriv_zero] using hexp n le_rfl

/-- **Gaussian mollification sign-change bound**: for `ε > 0` and any finite Borel measure `σ`
supported on `[a, b]` with `0 < a ≤ b`, the half-line Gaussian convolution of `y ↦ ∫ e^{-t y} dσ`
satisfies `signChanges (iteratedDeriv n (gaussHalfConv ε g)) ≤ n` for every `n : ℕ`. -/
theorem signChanges_iteratedDeriv_gaussHalfConv_le {ε a b : ℝ} (hε : 0 < ε) (ha : 0 < a)
    {σ : Measure ℝ} [IsFiniteMeasure σ] (hsupp : σ (Icc a b)ᶜ = 0) (n : ℕ) :
    signChanges (iteratedDeriv n (gaussHalfConv ε (fun y ↦ ∫ t, Real.exp (-(t * y)) ∂σ))) ≤ n := by
  let g : ℝ → ℝ := fun y ↦ ∫ t, Real.exp (-(t * y)) ∂σ
  have hg := iteratedDeriv_laplace_compact ha hsupp
  let Cg : ℝ := b ^ n * σ.real univ
  have hgbdd : ∀ y : ℝ, 0 ≤ y → |iteratedDeriv n g y| ≤ Cg :=
    fun _ hy ↦ abs_iteratedDeriv_laplace_compact_le ha hsupp n hy
  let P : ℝ → ℝ := fun x ↦ Real.exp (x ^ 2 / (2 * ε)) *
    ∑ k ∈ Finset.range n, iteratedDeriv k g 0 * iteratedDeriv (n - 1 - k) (gaussKernel ε) x
  let Q : ℝ → ℝ := fun x ↦ (Real.sqrt (2 * Real.pi * ε))⁻¹ * ∫ y in Ioi (0 : ℝ),
    Real.exp (x * y / ε) * Real.exp (-(y ^ 2 / (2 * ε))) * iteratedDeriv n g y
  have hdecomp : ∀ x : ℝ,
      Real.exp (x ^ 2 / (2 * ε)) * iteratedDeriv n (gaussHalfConv ε g) x = P x + Q x := fun x ↦ by
    rw [gaussHalfConv_ibp_expansion hε ha hsupp n x, mul_add]; congr 1
    simp only [Q]; rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hexp_id : Real.exp (x ^ 2 / (2 * ε)) * Real.exp (-((x - y) ^ 2 / (2 * ε))) =
        Real.exp (x * y / ε) * Real.exp (-(y ^ 2 / (2 * ε))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp only [gaussKernel_apply]
    linear_combination (Real.sqrt (2 * Real.pi * ε))⁻¹ * iteratedDeriv n g y * hexp_id
  obtain ⟨pP, hpP_zero, hpP_deg, hpP_eq⟩ : ∃ p : Polynomial ℝ, (n = 0 → p = 0) ∧
      (0 < n → p.natDegree < n) ∧ ∀ x : ℝ, P x = p.eval x := by
    have hterm : ∀ k ∈ Finset.range n, ∃ p : Polynomial ℝ, p.natDegree < n ∧ ∀ x : ℝ,
        Real.exp (x ^ 2 / (2 * ε)) *
          (iteratedDeriv k g 0 * iteratedDeriv (n - 1 - k) (gaussKernel ε) x) = p.eval x :=
      fun k hk ↦ by
        have hk_lt : k < n := Finset.mem_range.mp hk
        obtain ⟨pk, hdeg, hpk⟩ := iteratedDeriv_gaussKernel_eq_poly_mul hε (n - 1 - k)
        refine ⟨Polynomial.C (iteratedDeriv k g 0) * pk,
          Polynomial.natDegree_mul_le.trans_lt (by simp; omega), fun x ↦ ?_⟩
        rw [hpk x, Polynomial.eval_mul, Polynomial.eval_C]
        have hc : Real.exp (x ^ 2 / (2 * ε)) * Real.exp (-(x ^ 2 / (2 * ε))) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linear_combination iteratedDeriv k g 0 * pk.eval x * hc
    choose pk hpk_deg hpk_eq using hterm
    let p : Polynomial ℝ := ∑ k ∈ (Finset.range n).attach, pk k.1 k.2
    refine ⟨p, fun hn0 ↦ by subst hn0; simp [p], fun hn_pos ↦ (Polynomial.natDegree_sum_le _ _
      |>.trans_lt (by
        change ((Finset.range n).attach.sup fun k ↦ (pk k.1 k.2).natDegree) < n
        rw [Finset.sup_lt_iff hn_pos]; exact fun k _ ↦ hpk_deg k.1 k.2)), fun x ↦ by
      simp only [P, p, Finset.mul_sum]
      change ∑ k ∈ Finset.range n, _ =
        (Polynomial.evalRingHom x) (∑ k ∈ (Finset.range n).attach, pk k.1 k.2)
      rw [map_sum, ← Finset.sum_attach]; exact Finset.sum_congr rfl fun k _ ↦ hpk_eq k.1 k.2 x⟩
  have hP_cd : ContDiff ℝ n P := funext hpP_eq ▸ contDiff_poly_eval pP n
  have hP_deriv : ∀ x : ℝ, iteratedDeriv n P x = 0 := fun x ↦ by
    rw [funext hpP_eq]; rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [hpP_zero rfl]
    · exact iteratedDeriv_eval_eq_zero_of_natDegree_lt (hpP_deg hn_pos) x
  have hdom_Q : ∀ (k : ℕ) (R x y : ℝ), |x| ≤ R → 0 < y →
      ‖(y / ε) ^ k * Real.exp (x * y / ε) * Real.exp (-(y ^ 2 / (2 * ε))) * iteratedDeriv n g y‖ ≤
        (Polynomial.C (Cg * Real.exp (R ^ 2 / ε) / ε ^ k) * Polynomial.X ^ k).eval y *
          Real.exp (-(1 / (4 * ε)) * y ^ 2) := fun k R x y hx hy ↦ by
    have hquad : Real.exp (x * y / ε) * Real.exp (-(y ^ 2 / (2 * ε))) ≤
        Real.exp (R ^ 2 / ε) * Real.exp (-(1 / (4 * ε)) * y ^ 2) := by
      have hdiv := div_le_div_of_nonneg_right
        (by nlinarith [le_abs_self x, sq_nonneg (y / 2 - R)] :
          x * y - y ^ 2 / 2 ≤ R ^ 2 - y ^ 2 / 4) hε.le
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [show x * y / ε + -(y ^ 2 / (2 * ε)) =
          (x * y - y ^ 2 / 2) / ε by ring,
        show R ^ 2 / ε + -(1 / (4 * ε)) * y ^ 2 = (R ^ 2 - y ^ 2 / 4) / ε by ring])
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (div_pos hy hε),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_mul_of_nonneg_left hquad (pow_nonneg (div_pos hy hε).le k)
    rw [← mul_assoc] at h1
    refine (mul_le_mul h1 (hgbdd y hy.le) (abs_nonneg _) (mul_nonneg
      (pow_nonneg (div_pos hy hε).le k) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)).trans_eq ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      div_pow]; ring
  have hint_Q : ∀ k : ℕ, ∀ x : ℝ, IntegrableOn (fun y ↦ (y / ε) ^ k * Real.exp (x * y / ε) *
      Real.exp (-(y ^ 2 / (2 * ε))) * iteratedDeriv n g y) (Ioi 0) := fun k x ↦ by
    have hc := hg.1.continuous_iteratedDeriv n (by norm_cast; exact le_top)
    exact (integrable_poly_mul_exp_neg_sq (b := 1 / (4 * ε)) (by positivity)
      (Polynomial.C (Cg * Real.exp ((|x| + 1) ^ 2 / ε) / ε ^ k) * Polynomial.X ^ k)).integrableOn
      |>.mono' ((by fun_prop : Continuous fun y ↦ (y / ε) ^ k * Real.exp (x * y / ε) *
        Real.exp (-(y ^ 2 / (2 * ε))) * iteratedDeriv n g y).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          exact hdom_Q k (|x| + 1) x y (by linarith) hy)
  have hQ_all := contDiff_of_hasDerivAt_family (F := fun m x ↦ (Real.sqrt (2 * Real.pi * ε))⁻¹ *
      ∫ y in Ioi (0 : ℝ), (y / ε) ^ m * Real.exp (x * y / ε) * Real.exp (-(y ^ 2 / (2 * ε))) *
        iteratedDeriv n g y) fun m x₀ ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x y ↦ (y / ε) ^ m * Real.exp (x * y / ε) * Real.exp (-(y ^ 2 / (2 * ε))) *
        iteratedDeriv n g y)
      (F' := fun x y ↦ (y / ε) ^ (m + 1) * Real.exp (x * y / ε) * Real.exp (-(y ^ 2 / (2 * ε))) *
        iteratedDeriv n g y) (Metric.ball_mem_nhds x₀ one_pos)
      (Eventually.of_forall fun x ↦ (hint_Q m x).aestronglyMeasurable)
      (hint_Q m x₀) (hint_Q (m + 1) x₀).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy x hx
          have hd : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
          exact hdom_Q (m + 1) (|x₀| + 1) x y (by linarith [abs_sub_abs_le_abs_sub x x₀]) hy)
      (integrable_poly_mul_exp_neg_sq (b := 1 / (4 * ε)) (by positivity)
        (Polynomial.C (Cg * Real.exp ((|x₀| + 1) ^ 2 / ε) / ε ^ (m + 1)) *
          Polynomial.X ^ (m + 1))).integrableOn
      (ae_of_all _ fun y x _ ↦ by
        convert ((((show HasDerivAt (fun t : ℝ ↦ t * y / ε) (y / ε) x by
          simpa using ((hasDerivAt_id x).mul_const y).div_const ε).exp.const_mul
            ((y / ε) ^ m)).mul_const (Real.exp (-(y ^ 2 / (2 * ε))))).mul_const
              (iteratedDeriv n g y)) using 1; ring)).2.const_mul _
  have hQ_cd : ContDiff ℝ n Q := by
    simpa only [pow_zero, one_mul] using hQ_all.1.of_le (by norm_cast; exact le_top)
  have hQ_form : ∀ x : ℝ, iteratedDeriv n Q x = (Real.sqrt (2 * Real.pi * ε))⁻¹ *
      ∫ y in Ioi (0 : ℝ), (y / ε) ^ n * Real.exp (x * y / ε) * Real.exp (-(y ^ 2 / (2 * ε))) *
        iteratedDeriv n g y := fun x ↦ by simpa only [pow_zero, one_mul] using hQ_all.2 n x
  have hg_sign : ∀ y : ℝ, 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n g y := fun y ↦ by
    rw [hg.2 n y, ← integral_const_mul]; refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.mpr hsupp] with t ht
    rw [show (-1 : ℝ) ^ n * ((-t) ^ n * Real.exp (-(t * y))) = t ^ n * Real.exp (-(t * y)) by
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]]
    exact mul_nonneg (pow_nonneg (ha.trans_le ht.1).le n) (Real.exp_pos _).le
  rw [← signChanges_mul_pos (w := fun x ↦ Real.exp (x ^ 2 / (2 * ε))) (fun _ ↦ Real.exp_pos _),
    signChanges_congr hdecomp]
  refine signChanges_le_of_iteratedDeriv_const_sign (hP_cd.add hQ_cd) ?_
  have hPQ : ∀ x : ℝ, iteratedDeriv n (fun t ↦ P t + Q t) x = iteratedDeriv n Q x := fun x ↦ by
    rw [iteratedDeriv_fun_add hP_cd.contDiffAt hQ_cd.contDiffAt, hP_deriv x, zero_add]
  have hker_nn : ∀ {x y : ℝ}, 0 < y →
      0 ≤ (y / ε) ^ n * Real.exp (x * y / ε) * Real.exp (-(y ^ 2 / (2 * ε))) := fun hy ↦
    mul_nonneg (mul_nonneg (pow_nonneg (div_pos hy hε).le n) (Real.exp_pos _).le)
      (Real.exp_pos _).le
  rcases Nat.even_or_odd n with hev | hodd
  · refine Or.inl fun x ↦ ?_
    rw [hPQ x, hQ_form x]; exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (setIntegral_nonneg measurableSet_Ioi fun y hy ↦
        mul_nonneg (hker_nn hy) (by simpa [hev.neg_one_pow] using hg_sign y))
  · refine Or.inr fun x ↦ ?_
    rw [hPQ x, hQ_form x]; exact mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) (setIntegral_nonpos measurableSet_Ioi fun y hy ↦
        mul_nonpos_of_nonneg_of_nonpos (hker_nn hy)
          (by have := hg_sign y; rw [hodd.neg_one_pow, neg_one_mul] at this; linarith))

/-! ### Exclusion of tangential critical points for real-analytic bell-shaped functions -/

namespace IsBellShaped

/-- **Exclusion of tangential critical points**: if `f` is positive and real-analytic on `(0, ∞)`,
its zero-extension to `ℝ` is bell-shaped, and `f' > 0`, `f'' > 0` on `(0, ε)` for some `ε > 0`,
then `f'` has a unique zero `m > 0`, with `f' > 0` on `(0, m)` and `f' < 0` on `(m, ∞)`. -/
theorem existsUnique_deriv_eq_zero_of_analyticOnNhd {f : ℝ → ℝ}
    (hf_pos : ∀ t : ℝ, 0 < t → 0 < f t) (hf_an : AnalyticOnNhd ℝ f (Ioi 0))
    (hf_bell : IsBellShaped (fun t : ℝ ↦ if 0 < t then f t else 0))
    (hf_init : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, 0 < deriv f t ∧ 0 < iteratedDeriv 2 f t) :
    ∃! m : ℝ, 0 < m ∧ deriv f m = 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) m, 0 < deriv f t) ∧ (∀ t ∈ Ioi m, deriv f t < 0) := by
  let ft : ℝ → ℝ := fun t ↦ if 0 < t then f t else 0
  have hft_ev : ∀ {t : ℝ}, 0 < t → ft =ᶠ[𝓝 t] f := fun ht ↦
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ hs ↦ ite_eq_left hs
  have hsc1 : signChanges (deriv ft) = 1 := by
    simpa [iteratedDeriv_one] using hf_bell.signChanges_iteratedDeriv 1
  have hsc2 : signChanges (iteratedDeriv 2 ft) = 2 := hf_bell.signChanges_iteratedDeriv 2
  have hf_diff := hf_an.differentiableOn
  have hf'_an := hf_an.deriv_of_isOpen isOpen_Ioi
  have hf'_diff := hf'_an.differentiableOn
  obtain ⟨ε, hε, hinit⟩ := hf_init
  obtain ⟨t₁, ht₁_gt, ht₁_neg⟩ : ∃ t₁ > ε / 2, deriv f t₁ < 0 := by
    have htend : Tendsto ft atTop (𝓝 0) :=
      (tendsto_sup.mp (cocompact_eq_atBot_atTop (α := ℝ) ▸ hf_bell.tendsto_cocompact)).2
    obtain ⟨b, hb_lt, hb_gt⟩ := ((htend.eventually
      (Iio_mem_nhds (hf_pos (ε / 2) (by linarith)))).and (eventually_gt_atTop (ε / 2))).exists
    rw [show ft b = f b from ite_eq_left (by linarith)] at hb_lt
    have hsub : Icc (ε / 2) b ⊆ Ioi (0 : ℝ) := fun s hs ↦ show 0 < s by linarith [hs.1]
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f hb_gt
      (hf_diff.continuousOn.mono hsub) (hf_diff.mono (Ioo_subset_Icc_self.trans hsub))
    exact ⟨c, hc_mem.1, hc_eq ▸ div_neg_of_neg_of_pos (sub_neg.mpr hb_lt) (sub_pos.mpr hb_gt)⟩
  have hsep : ∀ a b : ℝ, 0 < a → a < b → deriv f a < 0 → deriv f b ≤ 0 := fun a b ha hab hfa ↦ by
    by_contra hfb; push Not at hfb
    let t₀ : ℝ := min (ε / 2) (a / 2)
    have ht₀_pos : 0 < t₀ := lt_min (by linarith) (by linarith)
    have ht₀_lt_a : t₀ < a := (min_le_right _ _).trans_lt (by linarith)
    have h1 : 0 < deriv ft t₀ := (hft_ev ht₀_pos).deriv_eq.symm ▸
      (hinit t₀ ⟨ht₀_pos, (min_le_left _ _).trans_lt (by linarith)⟩).1
    have h2 : deriv ft a < 0 := (hft_ev ha).deriv_eq.symm ▸ hfa
    have h3 : 0 < deriv ft b := (hft_ev (ha.trans hab)).deriv_eq.symm ▸ hfb
    have hge : (2 : ℕ∞) ≤ signChanges (deriv ft) :=
      natCast_le_signChanges_of_strictMono (x := ![t₀, a, b])
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [ht₀_lt_a.trans hab])
        (fun i ↦ by fin_cases i <;> simp [mul_neg_of_pos_of_neg, mul_neg_of_neg_of_pos, h1, h2, h3])
    rw [hsc1] at hge; norm_cast at hge
  let P : Set ℝ := {t : ℝ | 0 < t ∧ 0 < deriv f t}
  have hε2P : ε / 2 ∈ P := ⟨by linarith, (hinit (ε / 2) ⟨by linarith, by linarith⟩).1⟩
  have hP_le : ∀ t ∈ P, t ≤ t₁ := fun t ht ↦ by
    by_contra hgt; push Not at hgt; exact (hsep t₁ t (by linarith) hgt ht₁_neg).not_gt ht.2
  have hP_bdd : BddAbove P := ⟨t₁, hP_le⟩
  let m : ℝ := sSup P
  have hm_ge : ε / 2 ≤ m := le_csSup hP_bdd hε2P
  have hm_pos : 0 < m := by linarith
  have hm_le : m ≤ t₁ := csSup_le ⟨ε / 2, hε2P⟩ hP_le
  have hnonpos_right : ∀ t : ℝ, m < t → deriv f t ≤ 0 := fun t ht ↦ by
    by_contra hpos; push Not at hpos; exact ht.not_ge (le_csSup hP_bdd ⟨hm_pos.trans ht, hpos⟩)
  have hnonneg_left : ∀ t : ℝ, 0 < t → t < m → 0 ≤ deriv f t := fun t ht htm ↦ by
    by_contra hneg; push Not at hneg
    obtain ⟨u, huP, htu⟩ := exists_lt_of_lt_csSup ⟨ε / 2, hε2P⟩ htm
    exact (hsep t u ht htu hneg).not_gt huP.2
  have hm_zero : deriv f m = 0 := by
    have hcont := (hf'_an m hm_pos).continuousAt
    exact le_antisymm
      (le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi m)))
        (eventually_nhdsWithin_of_forall fun t ht ↦ hnonpos_right t ht))
      (ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio m)))
        (by filter_upwards [Ioo_mem_nhdsLT hm_pos] with t ht; exact hnonneg_left t ht.1 ht.2))
  have hisol : ∀ z : ℝ, 0 < z → ∀ᶠ s in 𝓝[≠] z, deriv f s ≠ 0 := fun z hz ↦ by
    by_contra hnot; rw [Filter.not_eventually] at hnot
    exact hε2P.2.ne' (hf'_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_Ioi (0 : ℝ)).isPreconnected hz (hnot.mono fun _ hs ↦ not_not.mp hs)
      (show 0 < ε / 2 by linarith))
  have hmvt : ∀ {u v : ℝ}, 0 < u → u < v →
      ∃ c ∈ Ioo u v, iteratedDeriv 2 f c = (deriv f v - deriv f u) / (v - u) :=
    fun {u v} hu huv ↦ by
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (deriv f) huv
        (hf'_diff.continuousOn.mono fun _ hs ↦ hu.trans_le hs.1)
        (hf'_diff.mono fun _ hs ↦ hu.trans hs.1)
      exact ⟨c, hc_mem, by simpa [iteratedDeriv_succ] using hc_eq⟩
  have hno_four : ∀ c₀ c₁ c₂ c₃ : ℝ, 0 < c₀ → c₀ < c₁ → c₁ < c₂ → c₂ < c₃ →
      0 < iteratedDeriv 2 f c₀ → iteratedDeriv 2 f c₁ < 0 →
      0 < iteratedDeriv 2 f c₂ → iteratedDeriv 2 f c₃ < 0 → False :=
    fun c₀ c₁ c₂ c₃ hc₀ h01 h12 h23 s0 s1 s2 s3 ↦ by
      have h0 : 0 < iteratedDeriv 2 ft c₀ := (hft_ev hc₀).iteratedDeriv_eq 2 ▸ s0
      have h1 : iteratedDeriv 2 ft c₁ < 0 := (hft_ev (hc₀.trans h01)).iteratedDeriv_eq 2 ▸ s1
      have h2 : 0 < iteratedDeriv 2 ft c₂ :=
        (hft_ev ((hc₀.trans h01).trans h12)).iteratedDeriv_eq 2 ▸ s2
      have h3 : iteratedDeriv 2 ft c₃ < 0 :=
        (hft_ev (((hc₀.trans h01).trans h12).trans h23)).iteratedDeriv_eq 2 ▸ s3
      have hge : (3 : ℕ∞) ≤ signChanges (iteratedDeriv 2 ft) :=
        natCast_le_signChanges_of_strictMono (x := ![c₀, c₁, c₂, c₃])
          (fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
            simp_all [h01.trans h12, h12.trans h23, (h01.trans h12).trans h23])
          (fun i ↦ by fin_cases i <;>
            simp [mul_neg_of_pos_of_neg, mul_neg_of_neg_of_pos, h0, h1, h2, h3])
      rw [hsc2] at hge; norm_cast at hge
  have hpos_left : ∀ t ∈ Ioo (0 : ℝ) m, 0 < deriv f t := fun z hz ↦
    lt_of_le_of_ne (hnonneg_left z hz.1 hz.2) (Ne.symm fun hzero ↦ by
      obtain ⟨a₁, ha₁_mem, ha₁_ne⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hz.1)
        ((hisol z hz.1).filter_mono (nhdsLT_le_nhdsNE z))).exists
      obtain ⟨a₂, ha₂_mem, ha₂_ne⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hz.2)
        ((hisol z hz.1).filter_mono (nhdsGT_le_nhdsNE z))).exists
      have ha₁_pos := lt_of_le_of_ne (hnonneg_left a₁ ha₁_mem.1 (ha₁_mem.2.trans hz.2)) ha₁_ne.symm
      have ha₂_pos := lt_of_le_of_ne (hnonneg_left a₂ (hz.1.trans ha₂_mem.1) ha₂_mem.2) ha₂_ne.symm
      obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := hmvt ha₁_mem.1 ha₁_mem.2
      obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := hmvt hz.1 ha₂_mem.1
      obtain ⟨c₃, hc₃_mem, hc₃_eq⟩ := hmvt (hz.1.trans ha₂_mem.1) (ha₂_mem.2.trans_le hm_le)
      let c₀ : ℝ := min (ε / 2) (c₁ / 2)
      have hc₁_pos : 0 < c₁ := ha₁_mem.1.trans hc₁_mem.1
      have hc₀_pos : 0 < c₀ := lt_min (by linarith) (by linarith)
      exact hno_four c₀ c₁ c₂ c₃ hc₀_pos ((min_le_right _ _).trans_lt (by linarith))
        (hc₁_mem.2.trans hc₂_mem.1) (hc₂_mem.2.trans hc₃_mem.1)
        (hinit c₀ ⟨hc₀_pos, (min_le_left _ _).trans_lt (by linarith)⟩).2
        (by rw [hc₁_eq, hzero]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ha₁_mem.2))
        (by rw [hc₂_eq, hzero]; exact div_pos (by linarith) (sub_pos.mpr ha₂_mem.1))
        (hc₃_eq ▸ div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr (ha₂_mem.2.trans_le hm_le))))
  have hneg_right : ∀ t ∈ Ioi m, deriv f t < 0 := fun z hz ↦
    lt_of_le_of_ne (hnonpos_right z hz) fun hzero ↦ by
      have hz_pos : 0 < z := hm_pos.trans hz
      obtain ⟨b₁, hb₁_mem, hb₁_ne⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hz)
        ((hisol z hz_pos).filter_mono (nhdsLT_le_nhdsNE z))).exists
      obtain ⟨b₂, hb₂_gt, hb₂_ne⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_add_one z))
        ((hisol z hz_pos).filter_mono (nhdsGT_le_nhdsNE z))).exists
      have hb₁_neg := lt_of_le_of_ne (hnonpos_right b₁ hb₁_mem.1) hb₁_ne
      have hb₂_neg := lt_of_le_of_ne (hnonpos_right b₂ (hz.trans hb₂_gt.1)) hb₂_ne
      have hd₀_init := hinit (ε / 2) ⟨by linarith, by linarith⟩
      obtain ⟨d₁, hd₁_mem, hd₁_eq⟩ := hmvt (by linarith) (hm_ge.trans_lt hb₁_mem.1)
      obtain ⟨d₂, hd₂_mem, hd₂_eq⟩ := hmvt (hm_pos.trans hb₁_mem.1) hb₁_mem.2
      obtain ⟨d₃, hd₃_mem, hd₃_eq⟩ := hmvt hz_pos hb₂_gt.1
      exact hno_four (ε / 2) d₁ d₂ d₃ (by linarith) hd₁_mem.1
        (hd₁_mem.2.trans hd₂_mem.1) (hd₂_mem.2.trans hd₃_mem.1) hd₀_init.2
        (hd₁_eq ▸ div_neg_of_neg_of_pos (by linarith [hd₀_init.1])
          (sub_pos.mpr (hm_ge.trans_lt hb₁_mem.1)))
        (by rw [hd₂_eq, hzero]; exact div_pos (by linarith) (sub_pos.mpr hb₁_mem.2))
        (by rw [hd₃_eq, hzero]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hb₂_gt.1))
  refine ⟨m, ⟨hm_pos, hm_zero, hpos_left, hneg_right⟩, fun m' ⟨hm'_pos, hm'_zero, _, _⟩ ↦ ?_⟩
  rcases lt_trichotomy m' m with hlt | rfl | hgt
  · exact absurd hm'_zero (hpos_left m' ⟨hm'_pos, hlt⟩).ne'
  · rfl
  · exact absurd hm'_zero (hneg_right m' hgt).ne

/-- **Strict unimodality corollary**: under the hypotheses of
`IsBellShaped.existsUnique_deriv_eq_zero_of_analyticOnNhd`, there is a unique `m > 0` such that
`f` is strictly increasing on `(0, m]` and strictly decreasing on `[m, ∞)`. -/
theorem strictMonoOn_Ioc_and_strictAntiOn_Ici_of_analyticOnNhd {f : ℝ → ℝ}
    (hf_pos : ∀ t : ℝ, 0 < t → 0 < f t) (hf_an : AnalyticOnNhd ℝ f (Ioi 0))
    (hf_bell : IsBellShaped (fun t : ℝ ↦ if 0 < t then f t else 0))
    (hf_init : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, 0 < deriv f t ∧ 0 < iteratedDeriv 2 f t) :
    ∃! m : ℝ, 0 < m ∧ StrictMonoOn f (Ioc 0 m) ∧ StrictAntiOn f (Ici m) := by
  obtain ⟨m, ⟨hm_pos, _, hpos, hneg⟩, _⟩ :=
    existsUnique_deriv_eq_zero_of_analyticOnNhd hf_pos hf_an hf_bell hf_init
  have hmono : StrictMonoOn f (Ioc 0 m) := strictMonoOn_of_deriv_pos (convex_Ioc 0 m)
    (hf_an.differentiableOn.continuousOn.mono Ioc_subset_Ioi_self)
    fun x hx ↦ by rw [interior_Ioc] at hx; exact hpos x hx
  have hanti : StrictAntiOn f (Ici m) := strictAntiOn_of_deriv_neg (convex_Ici m)
    (hf_an.differentiableOn.continuousOn.mono fun _ hx ↦ hm_pos.trans_le hx)
    fun x hx ↦ by rw [interior_Ici] at hx; exact hneg x hx
  refine ⟨m, ⟨hm_pos, hmono, hanti⟩, fun m' ⟨hm'_pos, hmono', hanti'⟩ ↦ ?_⟩
  rcases lt_trichotomy m' m with hlt | rfl | hgt
  · exact absurd ((hmono ⟨hm'_pos, hlt.le⟩ ⟨hm_pos, le_rfl⟩ hlt).trans
      (hanti' le_rfl hlt.le hlt)) (lt_irrefl _)
  · rfl
  · exact absurd ((hmono' ⟨hm_pos, hgt.le⟩ ⟨hm'_pos, le_rfl⟩ hgt).trans
      (hanti le_rfl hgt.le hgt)) (lt_irrefl _)

end IsBellShaped

/-! ### Positive and negative `[Nontrivial]` witnesses -/

/-- **Positive witness**: the standard Gaussian density `gaussKernel 1` is bell-shaped on `ℝ`. -/
theorem isBellShaped_gaussKernel : IsBellShaped (gaussKernel 1) := by
  refine isBellShaped_of_signChanges_le (contDiff_gaussKernel 1)
    (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
    ⟨0, by simp only [gaussKernel_apply]; positivity⟩
    (by simpa [iteratedDeriv_zero] using tendsto_iteratedDeriv_gaussKernel_cocompact one_pos 0)
    fun n ↦ ?_
  obtain ⟨p, hdeg, hp⟩ := iteratedDeriv_gaussKernel_eq_poly_mul one_pos n
  have heq : (fun x ↦ Real.exp (x ^ 2 / 2) * iteratedDeriv n (gaussKernel 1) x) =
      fun x ↦ p.eval x := funext fun x ↦ by
    rw [hp x]; have hc : Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / (2 * 1))) = 1 := by
      rw [mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination p.eval x * hc
  rw [← signChanges_mul_pos (w := fun x ↦ Real.exp (x ^ 2 / 2)) (fun _ ↦ Real.exp_pos _), heq]
  have hconst : ∀ x : ℝ, iteratedDeriv n (fun t ↦ p.eval t) x =
      iteratedDeriv n (fun t ↦ p.eval t) 0 := fun x ↦
    is_const_of_deriv_eq_zero ((contDiff_poly_eval p ∞).differentiable_iteratedDeriv n
      (by norm_cast; exact ENat.natCast_lt_top n)) (fun t ↦ by
        simpa [iteratedDeriv_succ] using
          iteratedDeriv_eval_eq_zero_of_natDegree_lt (p := p) (n := n + 1) (by omega) t) x 0
  exact signChanges_le_of_iteratedDeriv_const_sign (contDiff_poly_eval p n)
    ((le_total 0 (iteratedDeriv n (fun t ↦ p.eval t) 0)).imp
      (fun h x ↦ (hconst x).symm ▸ h) (fun h x ↦ (hconst x).symm ▸ h))

/-- **Negative witness**: the identically zero function is not bell-shaped. -/
theorem not_isBellShaped_zero : ¬ IsBellShaped (fun _ : ℝ ↦ (0 : ℝ)) := fun h ↦
  let ⟨_, ht⟩ := h.exists_pos; lt_irrefl 0 ht

/-- **Negative witness**: the smooth nonnegative vanishing bimodal function
`x ↦ (1 + 10 x ^ 2) * exp (-x ^ 2)` is not bell-shaped (its first derivative has at least 3 sign
changes). -/
theorem not_isBellShaped_bimodal :
    ¬ IsBellShaped (fun x : ℝ ↦ (1 + 10 * x ^ 2) * Real.exp (-(x ^ 2))) := fun hbell ↦ by
  let f : ℝ → ℝ := fun x ↦ (1 + 10 * x ^ 2) * Real.exp (-(x ^ 2))
  have hderiv : ∀ x : ℝ, deriv f x = 2 * x * (9 - 10 * x ^ 2) * Real.exp (-(x ^ 2)) := fun x ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + 10 * t ^ 2) (20 * x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul 10).const_add 1 using 1; ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2))) (Real.exp (-(x ^ 2)) * (-2 * x)) x :=
      (by convert (hasDerivAt_pow 2 x).fun_neg using 1; ring :
        HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-2 * x) x).exp
    convert (hd1.fun_mul hd2).deriv using 1; ring
  have h1 : deriv f (-2) > 0 := by rw [hderiv]; positivity
  have h2 : deriv f (-(2⁻¹)) < 0 := hderiv _ ▸ mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)
  have h3 : deriv f (2⁻¹) > 0 := by rw [hderiv]; positivity
  have h4 : deriv f 2 < 0 := hderiv _ ▸ mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)
  have hge : (3 : ℕ∞) ≤ signChanges (deriv f) :=
    natCast_le_signChanges_of_strictMono (x := ![-2, -(2⁻¹), 2⁻¹, 2])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num)
      (fun i ↦ by fin_cases i <;>
        simp [mul_neg_of_pos_of_neg, mul_neg_of_neg_of_pos, h1, h2, h3, h4])
  have hsc := hbell.signChanges_iteratedDeriv 1
  rw [iteratedDeriv_one] at hsc; rw [hsc] at hge; norm_cast at hge

end PaperLib.Real
