module

public import PaperLib.Analysis.ODE.SubwavelengthTransmission

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Order.OrderClosed

/-!
# Exact Piecewise Wave Field Construction for Subwavelength Resonator Arrays

Continuous piecewise wave fields on `ℝ` for 1D subwavelength resonator arrays under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), in four layers:
1. `PiecewiseGluing`: `gluePieces` / `gluePiecesOpen` for arbitrary codomains.
2. `DampedHelmholtzGeneral`: unconditional `dampedFundOne` / `dampedFundTwo` on `ℝ`.
3. `GeneralTransferField`: `subwavelengthTransferField` for arbitrary chains and media.
4. `UniformTauAsymptotics`: `gaugeTransferField` bridge and uniform `[-R, R]` bounds.
-/

public section
open Filter Set
open scoped BigOperators Topology
namespace PaperLib.Analysis.ODE
open _root_.ODE

/-! ### 1. Generic Piecewise Gluing -/
section PiecewiseGluing

/-- Recursively glue a family of functions `f : Fin (K + 1) → ℝ → α` across `K` breakpoints
`b : Fin K → ℝ` using closed left-hand thresholds `x ≤ b i`. -/
@[expose] noncomputable def gluePieces {α : Type*} :
    ∀ K : ℕ, (Fin K → ℝ) → (Fin (K + 1) → ℝ → α) → ℝ → α
  | 0, _, f, x => f 0 x
  | K + 1, b, f, x =>
    if x ≤ b 0 then f 0 x else gluePieces K (fun i ↦ b i.succ) (fun i ↦ f i.succ) x

/-- Recursively glue a family of functions `f : Fin (K + 1) → ℝ → α` across `K` breakpoints
`b : Fin K → ℝ` using strict left-hand thresholds `x < b i` (for piecewise derivatives). -/
@[expose] noncomputable def gluePiecesOpen {α : Type*} :
    ∀ K : ℕ, (Fin K → ℝ) → (Fin (K + 1) → ℝ → α) → ℝ → α
  | 0, _, f, x => f 0 x
  | K + 1, b, f, x =>
    if x < b 0 then f 0 x else gluePiecesOpen K (fun i ↦ b i.succ) (fun i ↦ f i.succ) x

/-- Constant-piece evaluation for `gluePieces`. -/
theorem gluePieces_const {α : Type*} :
    ∀ (K : ℕ) (b : Fin K → ℝ) (f : Fin (K + 1) → ℝ → α) (c : α),
      (∀ i x, f i x = c) → ∀ x : ℝ, gluePieces K b f x = c
  | 0, _, f, c, hf, x => hf 0 x
  | K + 1, b, f, c, hf, x => by
    dsimp [gluePieces]
    split_ifs <;> [exact hf 0 x; exact gluePieces_const K _ _ c (fun i ↦ hf i.succ) x]

/-- Vanishing of `gluePieces` when every piece vanishes identically. -/
theorem gluePieces_eq_zero_of_all_zero {α : Type*} [Zero α] (K : ℕ) (b : Fin K → ℝ)
    (f : Fin (K + 1) → ℝ → α) (hf : ∀ i x, f i x = 0) (x : ℝ) : gluePieces K b f x = 0 :=
  gluePieces_const K b f 0 hf x

/-- On `Set.Iic (b ⟨0, hK⟩)`, `gluePieces` agrees with the initial piece `f 0`. -/
theorem gluePieces_eqOn_Iic {α : Type*} {K : ℕ} (hK : 0 < K) (b : Fin K → ℝ)
    (f : Fin (K + 1) → ℝ → α) : Set.EqOn (gluePieces K b f) (f 0) (Set.Iic (b ⟨0, hK⟩)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  exact fun x hx ↦ by change x ≤ b 0 at hx; simp [gluePieces, hx]

/-- On `Set.Iio (b ⟨0, hK⟩)`, `gluePiecesOpen` agrees with the initial piece `f 0`. -/
theorem gluePiecesOpen_eqOn_Iio {α : Type*} {K : ℕ} (hK : 0 < K) (b : Fin K → ℝ)
    (f : Fin (K + 1) → ℝ → α) : Set.EqOn (gluePiecesOpen K b f) (f 0) (Set.Iio (b ⟨0, hK⟩)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  exact fun x hx ↦ by change x < b 0 at hx; simp [gluePiecesOpen, hx]

/-- Continuity of `gluePieces` when breakpoints are strictly increasing, each piece is
continuous, and adjacent pieces match at each breakpoint. -/
theorem continuous_gluePieces {α : Type*} [TopologicalSpace α] :
    ∀ (K : ℕ) (b : Fin K → ℝ) (f : Fin (K + 1) → ℝ → α), StrictMono b →
      (∀ i, Continuous (f i)) → (∀ i : Fin K, f i.castSucc (b i) = f i.succ (b i)) →
      Continuous (gluePieces K b f)
  | 0, _, f, _, hc, _ => hc 0
  | K + 1, b, f, hb, hc, hm => by
    have hc_rest := continuous_gluePieces K (fun i ↦ b i.succ) (fun i ↦ f i.succ)
      (fun _ _ hij ↦ hb (Fin.succ_lt_succ_iff.mpr hij)) (fun i ↦ hc i.succ) (fun i ↦ hm i.succ)
    refine Continuous.if_le (hc 0) hc_rest continuous_id continuous_const fun x hx ↦ ?_
    rw [hx, show f 0 (b 0) = f 1 (b 0) by simpa using hm 0]
    cases K with
    | zero => rfl
    | succ m =>
      have h01 : (0 : Fin (m + 2)) < 1 := Fin.lt_def.mpr <| by
        change 0 < 1 % (m + 2); rw [Nat.mod_eq_of_lt (by omega)]; exact zero_lt_one
      exact (gluePieces_eqOn_Iic (Nat.succ_pos m) (fun i ↦ b i.succ) (fun i ↦ f i.succ)
        (hb h01).le).symm

/-- On the closed interior interval `[b i, b (i + 1)]`, `gluePieces` agrees with `f i.succ`. -/
theorem gluePieces_eqOn_Icc {α : Type*} :
    ∀ (K : ℕ) (b : Fin K → ℝ) (f : Fin (K + 1) → ℝ → α), StrictMono b →
      (∀ i : Fin K, f i.castSucc (b i) = f i.succ (b i)) → ∀ (i : Fin K) (hi : i.1 + 1 < K),
        Set.EqOn (gluePieces K b f) (f i.succ) (Set.Icc (b i) (b ⟨i.1 + 1, hi⟩))
  | 0, _, _, _, _, i, _ => Fin.elim0 i
  | K + 1, b, f, hb, hm, i, hi => fun x hx ↦ by
    cases h : i.1 with
    | zero =>
      obtain rfl : i = 0 := Fin.ext h; dsimp [gluePieces]
      rcases eq_or_lt_of_le hx.1 with rfl | hlt
      · simp [show f 0 (b 0) = f 1 (b 0) by simpa using hm 0]
      · simp only [not_le.mpr hlt, ↓reduceIte]
        exact gluePieces_eqOn_Iic (by omega : 0 < K) (fun j ↦ b j.succ) _ (by simpa using hx.2)
    | succ m =>
      obtain ⟨j, rfl⟩ : ∃ j : Fin K, i = j.succ := ⟨⟨m, by omega⟩, Fin.ext (by simp [h])⟩
      dsimp [gluePieces]; simp only [not_le.mpr ((hb (Fin.succ_pos j)).trans_le hx.1), ↓reduceIte]
      exact gluePieces_eqOn_Icc K _ _ (fun _ _ hij ↦ hb (Fin.succ_lt_succ_iff.mpr hij))
        (fun r ↦ hm r.succ) j (by simpa using hi) hx

/-- On the open interior interval `(b i, b (i + 1))`, `gluePiecesOpen` agrees with `f i.succ`. -/
theorem gluePiecesOpen_eqOn_Ioo {α : Type*} :
    ∀ (K : ℕ) (b : Fin K → ℝ) (f : Fin (K + 1) → ℝ → α), StrictMono b →
      ∀ (i : Fin K) (hi : i.1 + 1 < K),
        Set.EqOn (gluePiecesOpen K b f) (f i.succ) (Set.Ioo (b i) (b ⟨i.1 + 1, hi⟩))
  | 0, _, _, _, i, _ => Fin.elim0 i
  | K + 1, b, f, hb, i, hi => fun x hx ↦ by
    cases h : i.1 with
    | zero =>
      obtain rfl : i = 0 := Fin.ext h; dsimp [gluePiecesOpen]
      simp only [not_lt.mpr hx.1.le, ↓reduceIte]
      exact gluePiecesOpen_eqOn_Iio (by omega : 0 < K) (fun j ↦ b j.succ) _ (by simpa using hx.2)
    | succ m =>
      obtain ⟨j, rfl⟩ : ∃ j : Fin K, i = j.succ := ⟨⟨m, by omega⟩, Fin.ext (by simp [h])⟩
      dsimp [gluePiecesOpen]
      simp only [not_lt.mpr ((hb (Fin.succ_pos j)).trans hx.1).le, ↓reduceIte]
      exact gluePiecesOpen_eqOn_Ioo K _ _ (fun _ _ hij ↦ hb (Fin.succ_lt_succ_iff.mpr hij)) j
        (by simpa using hi) hx

/-- On the final closed half-line `[b (K - 1), ∞)`, `gluePieces` agrees with `f K`. -/
theorem gluePieces_eqOn_Ici {α : Type*} :
    ∀ (K : ℕ) (hK : 0 < K) (b : Fin K → ℝ) (f : Fin (K + 1) → ℝ → α), StrictMono b →
      (∀ i : Fin K, f i.castSucc (b i) = f i.succ (b i)) →
      Set.EqOn (gluePieces K b f) (f ⟨K, Nat.lt_succ_self K⟩) (Set.Ici (b ⟨K - 1, by omega⟩))
  | 0, hK, _, _, _, _ => absurd hK (Nat.lt_irrefl 0)
  | 1, _, b, f, _, hm => fun x hx ↦ by
    change b 0 ≤ x at hx; dsimp [gluePieces]; rcases eq_or_lt_of_le hx with rfl | hlt
    · simp [show f 0 (b 0) = f 1 (b 0) by simpa using hm 0]
    · simp [not_le.mpr hlt]
  | m + 2, _, b, f, hb, hm => fun x hx ↦ by
    have hlt0 : (0 : Fin (m + 2)) < ⟨m + 1, by omega⟩ := Fin.lt_def.mpr (by simp)
    dsimp [gluePieces]; simp only [not_le.mpr ((hb hlt0).trans_le hx), ↓reduceIte]
    exact gluePieces_eqOn_Ici (m + 1) (Nat.succ_pos m) (fun r ↦ b r.succ) (fun r ↦ f r.succ)
      (fun _ _ hij ↦ hb (Fin.succ_lt_succ_iff.mpr hij)) (fun r ↦ hm r.succ) hx

/-- On the final open half-line `(b (K - 1), ∞)`, `gluePiecesOpen` agrees with `f K`. -/
theorem gluePiecesOpen_eqOn_Ioi {α : Type*} :
    ∀ (K : ℕ) (hK : 0 < K) (b : Fin K → ℝ) (f : Fin (K + 1) → ℝ → α), StrictMono b →
      Set.EqOn (gluePiecesOpen K b f) (f ⟨K, Nat.lt_succ_self K⟩) (Set.Ioi (b ⟨K - 1, by omega⟩))
  | 0, hK, _, _, _ => absurd hK (Nat.lt_irrefl 0)
  | 1, _, b, f, _ => fun x hx ↦ by
    change b 0 < x at hx; dsimp [gluePiecesOpen]; simp [not_lt.mpr hx.le]
  | m + 2, _, b, f, hb => fun x hx ↦ by
    have hlt0 : (0 : Fin (m + 2)) < ⟨m + 1, by omega⟩ := Fin.lt_def.mpr (by simp)
    dsimp [gluePiecesOpen]; simp only [not_lt.mpr ((hb hlt0).trans hx).le, ↓reduceIte]
    exact gluePiecesOpen_eqOn_Ioi (m + 1) (Nat.succ_pos m) (fun r ↦ b r.succ) (fun r ↦ f r.succ)
      (fun _ _ hij ↦ hb (Fin.succ_lt_succ_iff.mpr hij)) hx

end PiecewiseGluing

/-! ### 2. Unconditional Damped Helmholtz Fundamental Solutions -/

section DampedHelmholtzGeneral

private noncomputable def dampedHalfDiscSqrt (γ : ℝ) (w : ℂ) : ℂ :=
  if w - (γ : ℂ) ^ 2 / 4 = 0 then 0
  else Complex.exp ((1 / 2 : ℂ) * Complex.log (w - (γ : ℂ) ^ 2 / 4))

private lemma dampedHalfDiscSqrt_sq (γ : ℝ) (w : ℂ) :
    dampedHalfDiscSqrt γ w ^ 2 = w - (γ : ℂ) ^ 2 / 4 := by
  dsimp [dampedHalfDiscSqrt]; split_ifs with hq
  · exact (zero_pow two_ne_zero).trans hq.symm
  · rw [← Complex.exp_nat_mul, show (2 : ℕ) * ((1 / 2 : ℂ) * Complex.log (w - (γ : ℂ) ^ 2 / 4)) =
      Complex.log (w - (γ : ℂ) ^ 2 / 4) by push_cast; ring, Complex.exp_log hq]

/-- Unconditional second fundamental solution `φ₂(t)` of `u'' + γ u' + w u = 0` normalized by
`φ₂(0) = 0`, `φ₂'(0) = 1`, valid for all `γ : ℝ` and all `w : ℂ`. -/
@[expose] noncomputable def dampedFundTwo (γ : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  let q : ℂ := w - (γ : ℂ) ^ 2 / 4
  let z : ℂ := if q = 0 then 0 else Complex.exp ((1 / 2 : ℂ) * Complex.log q)
  Complex.exp (-(γ : ℂ) * (t : ℂ) / 2) * ((t : ℂ) * PaperLib.Complex.sinc (z * (t : ℂ)))

/-- Derivative `φ₂'(t)` of `dampedFundTwo`. -/
@[expose] noncomputable def dampedFundTwoDeriv (γ : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  let q : ℂ := w - (γ : ℂ) ^ 2 / 4
  let z : ℂ := if q = 0 then 0 else Complex.exp ((1 / 2 : ℂ) * Complex.log q)
  Complex.exp (-(γ : ℂ) * (t : ℂ) / 2) * (Complex.cos (z * (t : ℂ)) -
    ((γ : ℂ) / 2) * ((t : ℂ) * PaperLib.Complex.sinc (z * (t : ℂ))))

/-- Unconditional first fundamental solution `φ₁(t)` of `u'' + γ u' + w u = 0` normalized by
`φ₁(0) = 1`, `φ₁'(0) = 0`, valid for all `γ : ℝ` and all `w : ℂ`. -/
@[expose] noncomputable def dampedFundOne (γ : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  let q : ℂ := w - (γ : ℂ) ^ 2 / 4
  let z : ℂ := if q = 0 then 0 else Complex.exp ((1 / 2 : ℂ) * Complex.log q)
  Complex.exp (-(γ : ℂ) * (t : ℂ) / 2) * (Complex.cos (z * (t : ℂ)) +
    ((γ : ℂ) / 2) * ((t : ℂ) * PaperLib.Complex.sinc (z * (t : ℂ))))

/-- Initial value `dampedFundTwo γ w 0 = 0`. -/
@[simp] theorem dampedFundTwo_zero_right (γ : ℝ) (w : ℂ) :
    dampedFundTwo γ w 0 = 0 := by simp [dampedFundTwo]

/-- Initial slope `dampedFundTwoDeriv γ w 0 = 1`. -/
@[simp] theorem dampedFundTwoDeriv_zero_right (γ : ℝ) (w : ℂ) :
    dampedFundTwoDeriv γ w 0 = 1 := by simp [dampedFundTwoDeriv]

/-- Initial value `dampedFundOne γ w 0 = 1`. -/
@[simp] theorem dampedFundOne_zero_right (γ : ℝ) (w : ℂ) :
    dampedFundOne γ w 0 = 1 := by simp [dampedFundOne]

/-- Exact derivative identities showing that `dampedFundOne` and `dampedFundTwo` solve
`u'' + γ u' + w u = 0` on `ℝ` for all `γ : ℝ` and `w : ℂ`. -/
theorem hasDerivAt_dampedFund (γ : ℝ) (w : ℂ) (t : ℝ) :
    HasDerivAt (dampedFundTwo γ w) (dampedFundTwoDeriv γ w t) t ∧
    HasDerivAt (dampedFundTwoDeriv γ w)
      (-(w * dampedFundTwo γ w t + (γ : ℂ) * dampedFundTwoDeriv γ w t)) t ∧
    HasDerivAt (dampedFundOne γ w) (-w * dampedFundTwo γ w t) t ∧
    HasDerivAt (fun x : ℝ ↦ -w * dampedFundTwo γ w x)
      (-(w * dampedFundOne γ w t + (γ : ℂ) * (-w * dampedFundTwo γ w t))) t := by
  set z := dampedHalfDiscSqrt γ w; have hz2 := dampedHalfDiscSqrt_sq γ w
  set e : ℝ → ℂ := fun x ↦ Complex.exp (-(γ : ℂ) * (x : ℂ) / 2)
  set s : ℝ → ℂ := fun x ↦ (x : ℂ) * PaperLib.Complex.sinc (z * (x : ℂ))
  set c : ℝ → ℂ := fun x ↦ Complex.cos (z * (x : ℂ))
  have he : HasDerivAt e ((-(γ : ℂ) / 2) * e t) t := by
    convert ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(γ : ℂ) / 2)).cexp using 1
    · funext x; dsimp [e]; congr 1; ring
    · dsimp [e]; rw [show -(γ : ℂ) / 2 * (t : ℂ) = -(γ : ℂ) * (t : ℂ) / 2 by ring]
      change -(γ : ℂ) / 2 * Complex.exp (-(γ : ℂ) * (t : ℂ) / 2) =
        Complex.exp (-(γ : ℂ) * (t : ℂ) / 2) * (-(γ : ℂ) / 2 * 1); ring
  have hs := hasDerivAt_real_mul_sinc z t; have hc := hasDerivAt_real_cos_mul z t
  have h_d2 : dampedFundTwo γ w = fun x ↦ e x * s x := rfl
  have h_d2' : dampedFundTwoDeriv γ w = fun x ↦ e x * (c x - ((γ : ℂ) / 2) * s x) := rfl
  have hd2 : HasDerivAt (dampedFundTwo γ w) (dampedFundTwoDeriv γ w t) t := by
    rw [h_d2, h_d2']; convert he.mul hs using 1; ring
  have hd2' : HasDerivAt (dampedFundTwoDeriv γ w)
      (-(w * dampedFundTwo γ w t + (γ : ℂ) * dampedFundTwoDeriv γ w t)) t := by
    rw [h_d2, h_d2']; convert he.mul (hc.sub (hs.const_mul ((γ : ℂ) / 2))) using 1
    have hwz : w = z ^ 2 + (γ : ℂ) ^ 2 / 4 := by rw [hz2]; ring
    dsimp [e, s, c]; rw [hwz]; ring
  have h1eq (x : ℝ) : dampedFundOne γ w x =
      dampedFundTwoDeriv γ w x + (γ : ℂ) * dampedFundTwo γ w x := by
    dsimp [dampedFundOne, dampedFundTwoDeriv, dampedFundTwo]; ring
  have hd1 : HasDerivAt (dampedFundOne γ w) (-w * dampedFundTwo γ w t) t := by
    convert hd2'.add (hd2.const_mul (γ : ℂ)) using 1
    · funext x; exact h1eq x
    · ring
  exact ⟨hd2, hd2', hd1, by convert hd2.const_mul (-w) using 1; rw [h1eq t]; ring⟩

private lemma damped_ode_unique {γ : ℝ} {w : ℂ} {u v : ℝ → ℂ}
    (hu : ∀ t : ℝ, HasDerivAt u (v t) t) (hv : ∀ t : ℝ, HasDerivAt v (-(w * u t + (γ : ℂ) * v t)) t)
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) (t : ℝ) : u t = 0 ∧ v t = 0 := by
  let E : ℝ → ℝ := fun x ↦ ‖u x‖ ^ 2 + ‖v x‖ ^ 2; let C : ℝ := 1 + ‖w‖ + 2 * |γ|
  have hnorm_sq : ∀ (f : ℝ → ℂ) (f' : ℂ) (x : ℝ), HasDerivAt f f' x →
      HasDerivAt (fun y ↦ ‖f y‖ ^ 2) (2 * ((f x).re * f'.re + (f x).im * f'.im)) x := by
    intro f f' x hf
    convert ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf).pow 2).add
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf).pow 2) using 1
    · funext y; simp [Complex.sq_norm, Complex.normSq_apply]; ring
    · simp [mul_comm]; ring
  let dE : ℝ → ℝ := fun x ↦ 2 * ((u x).re * (v x).re + (u x).im * (v x).im) +
    2 * ((v x).re * (-(w * u x + (γ : ℂ) * v x)).re +
      (v x).im * (-(w * u x + (γ : ℂ) * v x)).im)
  have hdot : ∀ a b : ℂ, |a.re * b.re + a.im * b.im| ≤ ‖a‖ * ‖b‖ := fun a b ↦ by
    rw [show a.re * b.re + a.im * b.im = (a * starRingEnd ℂ b).re by simp [Complex.mul_re]]
    simpa [Complex.norm_conj] using Complex.abs_re_le_norm (a * starRingEnd ℂ b)
  have hE_bd : ∀ x : ℝ, |dE x| ≤ C * E x := fun x ↦ by
    have h2uv : 2 * ‖u x‖ * ‖v x‖ ≤ E x := by dsimp [E]; linarith [two_mul_le_add_sq ‖u x‖ ‖v x‖]
    have hv2 : ‖v x‖ ^ 2 ≤ E x := by dsimp [E]; linarith [sq_nonneg ‖u x‖]
    have h1 : |2 * ((u x).re * (v x).re + (u x).im * (v x).im)| ≤ E x := by
      rw [abs_mul, abs_of_pos two_pos]
      exact (mul_le_mul_of_nonneg_left (hdot _ _) two_pos.le).trans (by linarith [h2uv])
    have hsub : ‖-(w * u x + (γ : ℂ) * v x)‖ ≤ ‖w‖ * ‖u x‖ + |γ| * ‖v x‖ := by
      rw [norm_neg]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |2 * ((v x).re * (-(w * u x + (γ : ℂ) * v x)).re +
        (v x).im * (-(w * u x + (γ : ℂ) * v x)).im)| ≤ (‖w‖ + 2 * |γ|) * E x := by
      rw [abs_mul, abs_of_pos two_pos]
      have hdot2 := mul_le_mul_of_nonneg_left
        ((hdot (v x) _).trans (mul_le_mul_of_nonneg_left hsub (norm_nonneg (v x)))) two_pos.le
      nlinarith [h2uv, hv2, norm_nonneg w, abs_nonneg γ]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [C]; ring))
  have hE0 : E 0 = 0 := by simp [E, hu0, hv0]
  have hFd : ∀ (σ x : ℝ), HasDerivAt (fun y ↦ Real.exp (σ * y) * E y)
      (Real.exp (σ * x) * (dE x + σ * E x)) x := fun σ x ↦ by
    convert ((Real.hasDerivAt_exp _).comp x ((hasDerivAt_id x).const_mul σ)).mul
      ((hnorm_sq u (v x) x (hu x)).add (hnorm_sq v _ x (hv x))) using 1
    · funext y; dsimp [E]
    · dsimp [E, dE]; simp only [mul_one]; ring
  have hEt : E t = 0 := le_antisymm (by
    by_cases ht : 0 ≤ t
    · have hF := antitone_of_deriv_nonpos (fun x ↦ (hFd (-C) x).differentiableAt) (fun x ↦ by
        rw [(hFd (-C) x).deriv]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (by linarith [(abs_le.mp (hE_bd x)).2])) ht
      by_contra hgt; exact absurd (mul_pos (Real.exp_pos (-C * t)) (not_le.mp hgt))
        (not_lt.mpr (by simpa [hE0] using hF))
    · have hF := monotone_of_deriv_nonneg (fun x ↦ (hFd C x).differentiableAt) (fun x ↦ by
        rw [(hFd C x).deriv]; exact mul_nonneg (Real.exp_pos _).le
          (by linarith [(abs_le.mp (hE_bd x)).1])) (le_of_not_ge ht)
      by_contra hgt; exact absurd (mul_pos (Real.exp_pos (C * t)) (not_le.mp hgt))
        (not_lt.mpr (by simpa [hE0] using hF))) (by positivity)
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by dsimp [E] at hEt; nlinarith [sq_nonneg ‖v t‖])),
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by dsimp [E] at hEt; nlinarith [sq_nonneg ‖u t‖]))⟩

/-- On the damped low-frequency regime `γ ≠ 0` and `‖w‖ ≤ γ^2 / 8`, `dampedFundTwo`,
`dampedFundTwoDeriv`, and `dampedFundOne` coincide identically with `ODE.dampedHelmholtzFund*`. -/
theorem dampedFund_eq_dampedHelmholtzFund {γ : ℝ} (hγ : γ ≠ 0) {w : ℂ}
    (hw : ‖w‖ ≤ γ ^ 2 / 8) (t : ℝ) :
    dampedFundTwo γ w t = dampedHelmholtzFundTwo γ w t ∧
    dampedFundTwoDeriv γ w t = dampedHelmholtzFundTwoDeriv γ w t ∧
    dampedFundOne γ w t = dampedHelmholtzFundOne γ w t := by
  have h2 (x : ℝ) : dampedFundTwo γ w x = dampedHelmholtzFundTwo γ w x ∧
      dampedFundTwoDeriv γ w x = dampedHelmholtzFundTwoDeriv γ w x := by
    have hu := damped_ode_unique (γ := γ) (w := w)
      (u := fun y ↦ dampedFundTwo γ w y - dampedHelmholtzFundTwo γ w y)
      (v := fun y ↦ dampedFundTwoDeriv γ w y - dampedHelmholtzFundTwoDeriv γ w y)
      (fun y ↦ (hasDerivAt_dampedFund γ w y).1.sub (hasDerivAt_dampedHelmholtzFund hγ hw y).1)
      (fun y ↦ by
        convert (hasDerivAt_dampedFund γ w y).2.1.sub
          (hasDerivAt_dampedHelmholtzFund hγ hw y).2.1 using 1
        ring)
      (by simp [(dampedHelmholtzFund_zero_right hγ hw).1])
      (by simp [(dampedHelmholtzFund_zero_right hγ hw).2.1]) x
    exact ⟨sub_eq_zero.mp hu.1, sub_eq_zero.mp hu.2⟩
  let g : ℝ → ℂ := fun x ↦ dampedFundOne γ w x - dampedHelmholtzFundOne γ w x
  have hg (x : ℝ) : HasDerivAt g 0 x := by
    have h := (hasDerivAt_dampedFund γ w x).2.2.1.sub (hasDerivAt_dampedHelmholtzFund hγ hw x).2.2.1
    rwa [(h2 x).1, sub_self] at h
  exact ⟨(h2 t).1, (h2 t).2, sub_eq_zero.mp ((is_const_of_deriv_eq_zero (fun x ↦
    (hg x).differentiableAt) (fun x ↦ (hg x).deriv) t 0).trans
    (by simp [g, (dampedHelmholtzFund_zero_right hγ hw).2.2]))⟩

end DampedHelmholtzGeneral

/-! ### 3. General Piecewise Transfer Wave Field -/

section GeneralTransferField

private noncomputable def chainNodesOf {N : ℕ} (xL xR : Fin N → ℝ) (j : Fin (2 * N)) : ℝ :=
  if j.1 % 2 = 0 then xL ⟨j.1 / 2, by omega⟩ else xR ⟨j.1 / 2, by omega⟩
private lemma chainNodesOf_even {N : ℕ} (xL xR : Fin N → ℝ) (i : Fin N) :
    chainNodesOf xL xR ⟨2 * i.1, by omega⟩ = xL i := by
  simp [chainNodesOf, Nat.mul_div_right _ two_pos]
private lemma chainNodesOf_odd {N : ℕ} (xL xR : Fin N → ℝ) (i : Fin N) :
    chainNodesOf xL xR ⟨2 * i.1 + 1, by omega⟩ = xR i := by
  simp [chainNodesOf, show (2 * i.1 + 1) / 2 = i.1 by omega, show (2 * i.1 + 1) % 2 = 1 by omega]
private lemma strictMono_chainNodesOf {N : ℕ} {xL xR : Fin N → ℝ}
    (hx : ∀ i, xL i < xR i) (hgap : ∀ {a b : Fin N}, a < b → xR a < xL b) :
    StrictMono (chainNodesOf xL xR) := by
  intro a b hab; have hab_nat : a.1 < b.1 := hab; dsimp [chainNodesOf]
  rcases Nat.lt_or_eq_of_le (Nat.div_le_div_right hab_nat.le (c := 2)) with hdiv | hdiv
  · exact (by split_ifs <;> [exact (hx _).le; exact le_rfl] :
      (if a.1 % 2 = 0 then xL ⟨a.1 / 2, by omega⟩ else xR ⟨a.1 / 2, by omega⟩) ≤
        xR ⟨a.1 / 2, by omega⟩).trans_lt ((hgap hdiv).trans_le
      (by split_ifs <;> [exact le_rfl; exact (hx _).le]))
  · simp only [show a.1 % 2 = 0 by omega, ↓reduceIte, show b.1 % 2 ≠ 0 by omega]
    rw [show (⟨a.1 / 2, by omega⟩ : Fin N) = ⟨b.1 / 2, by omega⟩ from Fin.ext hdiv]; exact hx _
private noncomputable def tResPiece {N : ℕ} (xL : Fin N → ℝ) (φ₁ φ₂ : ℝ → ℂ) (ct : ℂ)
    (uL dL : Fin N → ℂ) (i : Fin N) (x : ℝ) : ℂ :=
  uL i * φ₁ (x - xL i) + (ct * dL i) * φ₂ (x - xL i)
private noncomputable def tGapPiece {N : ℕ} (xL xR : Fin N → ℝ) (k : ℂ)
    (uL uR : Fin N → ℂ) (g : Fin (N - 1)) (x : ℝ) : ℂ :=
  let sg : ℝ := xL ⟨g.1 + 1, by omega⟩ - xR ⟨g.1, by omega⟩; let ks : ℂ := k * (sg : ℂ)
  uR ⟨g.1, by omega⟩ * (((xL ⟨g.1 + 1, by omega⟩ - x : ℝ) : ℂ) *
      PaperLib.Complex.sinc (k * ((xL ⟨g.1 + 1, by omega⟩ - x : ℝ) : ℂ)) /
        ((sg : ℂ) * PaperLib.Complex.sinc ks)) +
    uL ⟨g.1 + 1, by omega⟩ * (((x - xR ⟨g.1, by omega⟩ : ℝ) : ℂ) *
      PaperLib.Complex.sinc (k * ((x - xR ⟨g.1, by omega⟩ : ℝ) : ℂ)) /
        ((sg : ℂ) * PaperLib.Complex.sinc ks))
private noncomputable def tLeftPiece {N : ℕ} (xL : Fin N → ℝ) (hN : 0 < N) (k : ℂ)
    (uL : Fin N → ℂ) (x : ℝ) : ℂ :=
  uL ⟨0, hN⟩ * Complex.exp (-Complex.I * k * ((x - xL ⟨0, hN⟩ : ℝ) : ℂ))
private noncomputable def tRightPiece {N : ℕ} (xR : Fin N → ℝ) (hN : 0 < N) (k : ℂ)
    (uR : Fin N → ℂ) (x : ℝ) : ℂ :=
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  uR iLast * Complex.exp (Complex.I * k * ((x - xR iLast : ℝ) : ℂ))
private noncomputable def tFieldPieces {N : ℕ} (xL xR : Fin N → ℝ) (hN : 0 < N)
    (φ₁ φ₂ : ℝ → ℂ) (k ct : ℂ) (uL dL uR : Fin N → ℂ) (r : Fin (2 * N + 1)) (x : ℝ) : ℂ :=
  if hr0 : r.1 = 0 then tLeftPiece xL hN k uL x
  else if hr2N : r.1 = 2 * N then tRightPiece xR hN k uR x
  else if hr_odd : r.1 % 2 = 1 then tResPiece xL φ₁ φ₂ ct uL dL ⟨(r.1 - 1) / 2, by omega⟩ x
  else tGapPiece xL xR k uL uR ⟨r.1 / 2 - 1, by omega⟩ x
private noncomputable def tField {N : ℕ} (xL xR : Fin N → ℝ) (φ₁ φ₂ : ℝ → ℂ) (k ct : ℂ)
    (uL dL uR : Fin N → ℂ) (x : ℝ) : ℂ :=
  if hN : 0 < N then
    gluePieces (2 * N) (chainNodesOf xL xR) (tFieldPieces xL xR hN φ₁ φ₂ k ct uL dL uR) x
  else 0
private lemma tField_zero {N : ℕ} (xL xR : Fin N → ℝ) (φ₁ φ₂ : ℝ → ℂ) (k ct : ℂ)
    (dL uR : Fin N → ℂ) (hdL : dL = 0) (huR : uR = 0) (x : ℝ) :
    tField xL xR φ₁ φ₂ k ct 0 dL uR x = 0 := by
  subst hdL huR; dsimp [tField]; split_ifs with hN
  · refine gluePieces_eq_zero_of_all_zero (2 * N) (chainNodesOf xL xR) _ (fun r y ↦ ?_) x
    unfold tFieldPieces; split_ifs <;> simp [tLeftPiece, tRightPiece, tResPiece, tGapPiece]
  · rfl
private lemma tFieldPieces_res {N : ℕ} (xL xR : Fin N → ℝ) (hN : 0 < N) (φ₁ φ₂ : ℝ → ℂ)
    (k ct : ℂ) (uL dL uR : Fin N → ℂ) (i : Fin N) (x : ℝ) :
    tFieldPieces xL xR hN φ₁ φ₂ k ct uL dL uR ⟨2 * i.1 + 1, by omega⟩ x =
      tResPiece xL φ₁ φ₂ ct uL dL i x := by
  simp [tFieldPieces, show 2 * i.1 + 1 ≠ 2 * N by omega, show (2 * i.1 + 1) % 2 = 1 by omega]
private lemma tFieldPieces_gap {N : ℕ} (xL xR : Fin N → ℝ) (hN : 0 < N) (φ₁ φ₂ : ℝ → ℂ)
    (k ct : ℂ) (uL dL uR : Fin N → ℂ) (g : Fin (N - 1)) (x : ℝ) :
    tFieldPieces xL xR hN φ₁ φ₂ k ct uL dL uR ⟨2 * g.1 + 2, by omega⟩ x =
      tGapPiece xL xR k uL uR g x := by simp [tFieldPieces, show 2 * g.1 + 2 ≠ 2 * N by omega]

private lemma tFieldPieces_match {N : ℕ} (hN : 0 < N) {xL xR : Fin N → ℝ}
    {φ₁ φ₂ : ℝ → ℂ} {k ct : ℂ} {uL dL uR : Fin N → ℂ} (hφ0 : φ₁ 0 = 1 ∧ φ₂ 0 = 0)
    (hR : ∀ i : Fin N, tResPiece xL φ₁ φ₂ ct uL dL i (xR i) = uR i)
    (hgap : ∀ g : Fin (N - 1), xR ⟨g.1, by omega⟩ < xL ⟨g.1 + 1, by omega⟩)
    (hsinc : ∀ g : Fin (N - 1),
      PaperLib.Complex.sinc (k * ((xL ⟨g.1 + 1, by omega⟩ - xR ⟨g.1, by omega⟩ : ℝ) : ℂ)) ≠ 0)
    (j : Fin (2 * N)) :
    tFieldPieces xL xR hN φ₁ φ₂ k ct uL dL uR j.castSucc (chainNodesOf xL xR j) =
      tFieldPieces xL xR hN φ₁ φ₂ k ct uL dL uR j.succ (chainNodesOf xL xR j) := by
  have hcancel : ∀ (g : Fin (N - 1)) (u : ℂ),
      u * (((xL ⟨g.1 + 1, by omega⟩ - xR ⟨g.1, by omega⟩ : ℝ) : ℂ) * PaperLib.Complex.sinc (k *
          ((xL ⟨g.1 + 1, by omega⟩ - xR ⟨g.1, by omega⟩ : ℝ) : ℂ))) /
        (((xL ⟨g.1 + 1, by omega⟩ - xR ⟨g.1, by omega⟩ : ℝ) : ℂ) * PaperLib.Complex.sinc (k *
          ((xL ⟨g.1 + 1, by omega⟩ - xR ⟨g.1, by omega⟩ : ℝ) : ℂ))) = u := fun g u ↦ by
    have hs_ne : ((xL ⟨g.1 + 1, by omega⟩ - xR ⟨g.1, by omega⟩ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_pos.mpr (hgap g)).ne'
    exact mul_div_cancel_right₀ u (mul_ne_zero hs_ne (hsinc g))
  by_cases hpar : j.1 % 2 = 0
  · let i : Fin N := ⟨j.1 / 2, by omega⟩
    have hj_ev : j = ⟨2 * i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    have hnode : chainNodesOf xL xR j = xL i := by rw [hj_ev, chainNodesOf_even]
    by_cases hi0 : i.1 = 0
    · rw [show j.castSucc = 0 from Fin.ext (by simp [hj_ev, hi0]), show j.succ =
          ⟨2 * i.1 + 1, by omega⟩ from Fin.ext (by simp [hj_ev]), hnode, tFieldPieces_res,
        show tFieldPieces xL xR hN φ₁ φ₂ k ct uL dL uR 0 (xL i) = tLeftPiece xL hN k uL (xL i)
          from rfl]
      simp [tResPiece, tLeftPiece, hφ0.1, hφ0.2, show (⟨0, hN⟩ : Fin N) = i from Fin.ext hi0.symm]
    · let g : Fin (N - 1) := ⟨i.1 - 1, by omega⟩
      rw [show j.castSucc = ⟨2 * g.1 + 2, by omega⟩ from Fin.ext (by simp [hj_ev, g]; omega),
        show j.succ = ⟨2 * i.1 + 1, by omega⟩ from Fin.ext (by simp [hj_ev]), hnode,
        tFieldPieces_gap, tFieldPieces_res]
      simp only [tResPiece, sub_self, hφ0.1, hφ0.2, mul_one, mul_zero, add_zero, tGapPiece,
        ← show (⟨g.1 + 1, by omega⟩ : Fin N) = i from Fin.ext (by dsimp [g]; omega),
        Complex.ofReal_zero, zero_mul, zero_div, zero_add]
      rw [← mul_div_assoc]; exact hcancel g _
  · let i : Fin N := ⟨j.1 / 2, by omega⟩
    have hj_odd : j = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    have hnode : chainNodesOf xL xR j = xR i := by rw [hj_odd, chainNodesOf_odd]
    have hc1 : j.castSucc = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by simp [hj_odd])
    by_cases hiN : i.1 + 1 = N
    · rw [hc1, show j.succ = ⟨2 * N, Nat.lt_succ_self _⟩ from Fin.ext (by simp [hj_odd]; omega),
        hnode, tFieldPieces_res, hR]
      simp [tFieldPieces, hN.ne', tRightPiece, show (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N) =
        i from Fin.ext (by change N - 1 = i.1; omega)]
    · let g : Fin (N - 1) := ⟨i.1, by omega⟩
      rw [hc1, show j.succ = ⟨2 * g.1 + 2, by omega⟩ from Fin.ext (by simp [hj_odd, g]),
        hnode, tFieldPieces_res, hR, tFieldPieces_gap]; dsimp [tGapPiece]
      rw [show (⟨g.1, by omega⟩ : Fin N) = i from rfl, sub_self]
      simp only [Complex.ofReal_zero, zero_mul, zero_div, mul_zero, add_zero]
      rw [← mul_div_assoc, hcancel g _]

private lemma tField_eq_left {N : ℕ} (hN : 0 < N) (xL xR : Fin N → ℝ) (φ₁ φ₂ : ℝ → ℂ)
    (k ct : ℂ) (uL dL uR : Fin N → ℂ) {t : ℝ} (ht : t ≤ xL ⟨0, hN⟩) :
    tField xL xR φ₁ φ₂ k ct uL dL uR t = tLeftPiece xL hN k uL t := by
  simp only [tField, hN, ↓reduceDIte]
  rw [gluePieces_eqOn_Iic (by omega : 0 < 2 * N) (chainNodesOf xL xR) _ (by
    rw [show (⟨0, by omega⟩ : Fin (2 * N)) = ⟨2 * (⟨0, hN⟩ : Fin N).1, by omega⟩ from rfl,
      chainNodesOf_even]; exact ht)]; rfl

private lemma tField_eq_right {N : ℕ} (hN : 0 < N) {xL xR : Fin N → ℝ} (φ₁ φ₂ : ℝ → ℂ)
    (k ct : ℂ) (uL dL uR : Fin N → ℂ) (hmono : StrictMono (chainNodesOf xL xR))
    (hmatch : ∀ j : Fin (2 * N),
      tFieldPieces xL xR hN φ₁ φ₂ k ct uL dL uR j.castSucc (chainNodesOf xL xR j) =
        tFieldPieces xL xR hN φ₁ φ₂ k ct uL dL uR j.succ (chainNodesOf xL xR j))
    {t : ℝ} (ht : xR ⟨N - 1, by omega⟩ ≤ t) :
    tField xL xR φ₁ φ₂ k ct uL dL uR t = tRightPiece xR hN k uR t := by
  simp only [tField, hN, ↓reduceDIte]
  rw [gluePieces_eqOn_Ici (2 * N) (by omega) _ _ hmono hmatch (by
    rw [show (⟨2 * N - 1, by omega⟩ : Fin (2 * N)) = ⟨2 * (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ :
      Fin N).1 + 1, by omega⟩ from Fin.ext (by dsimp; omega), chainNodesOf_odd]; exact ht)]
  simp [tFieldPieces, hN.ne']

private lemma tField_eq_res {N : ℕ} (hN : 0 < N) {xL xR : Fin N → ℝ} (φ₁ φ₂ : ℝ → ℂ)
    (k ct : ℂ) (uL dL uR : Fin N → ℂ) (hmono : StrictMono (chainNodesOf xL xR))
    (hmatch : ∀ j : Fin (2 * N),
      tFieldPieces xL xR hN φ₁ φ₂ k ct uL dL uR j.castSucc (chainNodesOf xL xR j) =
        tFieldPieces xL xR hN φ₁ φ₂ k ct uL dL uR j.succ (chainNodesOf xL xR j))
    (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (xL i) (xR i)) :
    tField xL xR φ₁ φ₂ k ct uL dL uR t = tResPiece xL φ₁ φ₂ ct uL dL i t := by
  let j0 : Fin (2 * N) := ⟨2 * i.1, by omega⟩; simp only [tField, hN, ↓reduceDIte]
  rw [gluePieces_eqOn_Icc (2 * N) _ _ hmono hmatch j0 (by dsimp [j0]; omega)
    (by rw [show (⟨j0.1 + 1, by dsimp [j0]; omega⟩ : Fin (2 * N)) = ⟨2 * i.1 + 1, by omega⟩ from
      Fin.ext (by dsimp [j0]), chainNodesOf_even, chainNodesOf_odd]; exact ht),
    show j0.succ = ⟨2 * i.1 + 1, by omega⟩ from Fin.ext rfl, tFieldPieces_res]

private lemma tField_eq_gap {N : ℕ} (hN : 0 < N) {xL xR : Fin N → ℝ} (φ₁ φ₂ : ℝ → ℂ)
    (k ct : ℂ) (uL dL uR : Fin N → ℂ) (hmono : StrictMono (chainNodesOf xL xR))
    (hmatch : ∀ j : Fin (2 * N),
      tFieldPieces xL xR hN φ₁ φ₂ k ct uL dL uR j.castSucc (chainNodesOf xL xR j) =
        tFieldPieces xL xR hN φ₁ φ₂ k ct uL dL uR j.succ (chainNodesOf xL xR j))
    (g : Fin (N - 1)) {t : ℝ} (ht : t ∈ Set.Icc (xR ⟨g.1, by omega⟩) (xL ⟨g.1 + 1, by omega⟩)) :
    tField xL xR φ₁ φ₂ k ct uL dL uR t = tGapPiece xL xR k uL uR g t := by
  let j0 : Fin (2 * N) := ⟨2 * g.1 + 1, by omega⟩; simp only [tField, hN, ↓reduceDIte]
  rw [gluePieces_eqOn_Icc (2 * N) _ _ hmono hmatch j0 (by dsimp [j0]; omega)
    (by rw [show (⟨j0.1 + 1, by dsimp [j0]; omega⟩ : Fin (2 * N)) = ⟨2 * (g.1 + 1), by omega⟩ from
      Fin.ext (by dsimp [j0]; omega), chainNodesOf_odd xL xR ⟨g.1, by omega⟩,
      chainNodesOf_even xL xR ⟨g.1 + 1, by omega⟩]; exact ht),
    show j0.succ = ⟨2 * g.1 + 2, by omega⟩ from Fin.ext rfl, tFieldPieces_gap]

private noncomputable def transferStepUR {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (i : Fin N) (dL : (Fin N → ℂ) →ₗ[ℂ] ℂ) :
    (Fin N → ℂ) →ₗ[ℂ] ℂ :=
  dampedFundOne (m.γ * m.ρb) (ω ^ 2 / (m.κb : ℂ) * (m.ρb : ℂ)) (c.length i) • LinearMap.proj i +
    ((m.contrast : ℂ) * dampedFundTwo (m.γ * m.ρb) (ω ^ 2 / (m.κb : ℂ) * (m.ρb : ℂ))
      (c.length i)) • dL

private noncomputable def transferStepGen {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) : ℕ → ((Fin N → ℂ) →ₗ[ℂ] ℂ) × ((Fin N → ℂ) →ₗ[ℂ] ℂ)
  | 0 => if h0 : 0 < N then
      let dL := (-Complex.I * (ω / (m.waveSpeed : ℂ))) • LinearMap.proj ⟨0, h0⟩
      (dL, transferStepUR c m ω ⟨0, h0⟩ dL) else (0, 0)
  | r + 1 => let prev := transferStepGen c m ω r
    if hr : r + 1 < N then
      let sg : ℝ := c.spacing ⟨r, by omega⟩; let ks : ℂ := (ω / (m.waveSpeed : ℂ)) * (sg : ℂ)
      let dL := (Complex.cos ks / ((sg : ℂ) * PaperLib.Complex.sinc ks)) •
        LinearMap.proj ⟨r + 1, hr⟩ - (1 / ((sg : ℂ) * PaperLib.Complex.sinc ks)) • prev.2
      (dL, transferStepUR c m ω ⟨r + 1, hr⟩ dL) else (0, 0)

/-- Normalized left-boundary resonator slope `d_i^L = u'_+(x_i^L) / δ` for a general resonator
chain `c`, medium `m`, and complex frequency `ω`. -/
noncomputable def subwavelengthTransferLeftSlope {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (i : Fin N) : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
  (transferStepGen c m ω i.1).1

/-- Right-endpoint resonator value `u_i^R = u(x_i^R)` generated by the general damped Helmholtz
transfer recurrence from left boundary values `uL : Fin N → ℂ`. -/
noncomputable def subwavelengthTransferRightVal {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (i : Fin N) : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
  (transferStepGen c m ω i.1).2

/-- Initial left-boundary slope `d_0^L = -i k u_0^L` for `subwavelengthTransferLeftSlope`. -/
theorem subwavelengthTransferLeftSlope_zero {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (i : Fin N) (hi : i.1 = 0) (uL : Fin N → ℂ) :
    subwavelengthTransferLeftSlope c m ω i uL = (-Complex.I * (ω / (m.waveSpeed : ℂ))) * uL i := by
  have h0 : 0 < N := hi ▸ i.isLt; simp [subwavelengthTransferLeftSlope, hi, transferStepGen, h0,
    show (⟨0, h0⟩ : Fin N) = i from Fin.ext hi.symm]

/-- Gap-transfer recurrence for `subwavelengthTransferLeftSlope` at index `r + 1`. -/
theorem subwavelengthTransferLeftSlope_succ {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (r : ℕ) (hr : r + 1 < N) (uL : Fin N → ℂ) :
    let sg : ℝ := c.spacing ⟨r, by omega⟩; let ks : ℂ := (ω / (m.waveSpeed : ℂ)) * (sg : ℂ)
    subwavelengthTransferLeftSlope c m ω ⟨r + 1, hr⟩ uL =
      (Complex.cos ks / ((sg : ℂ) * PaperLib.Complex.sinc ks)) * uL ⟨r + 1, hr⟩ -
        (1 / ((sg : ℂ) * PaperLib.Complex.sinc ks)) *
          subwavelengthTransferRightVal c m ω ⟨r, by omega⟩ uL := by
  simp [subwavelengthTransferLeftSlope, subwavelengthTransferRightVal, transferStepGen, hr]

/-- Endpoint value `u_i^R` for `subwavelengthTransferRightVal` in terms of `u_i^L` and `d_i^L`. -/
theorem subwavelengthTransferRightVal_apply {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (i : Fin N) (uL : Fin N → ℂ) :
    let γb : ℝ := m.γ * m.ρb; let w : ℂ := ω ^ 2 / (m.κb : ℂ) * (m.ρb : ℂ)
    subwavelengthTransferRightVal c m ω i uL = dampedFundOne γb w (c.length i) * uL i +
      ((m.contrast : ℂ) * dampedFundTwo γb w (c.length i)) *
        subwavelengthTransferLeftSlope c m ω i uL := by
  cases h : i.1 with
  | zero => have h0 : 0 < N := h ▸ i.isLt; simp [subwavelengthTransferRightVal,
      subwavelengthTransferLeftSlope, transferStepGen, transferStepUR, h, h0,
      show (⟨0, h0⟩ : Fin N) = i from Fin.ext h.symm]
  | succ r => have hr : r + 1 < N := h ▸ i.isLt; simp [subwavelengthTransferRightVal,
      subwavelengthTransferLeftSlope, transferStepGen, transferStepUR, h, hr,
      show (⟨r + 1, hr⟩ : Fin N) = i from Fin.ext h.symm]

private noncomputable def genRightExtSlope {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (i : Fin N) : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
  let k : ℂ := ω / (m.waveSpeed : ℂ); let uR := subwavelengthTransferRightVal c m ω i
  if hi : i.1 + 1 < N then
    let sg : ℝ := c.spacing ⟨i.1, by omega⟩; let ks : ℂ := k * (sg : ℂ)
    (1 / ((sg : ℂ) * PaperLib.Complex.sinc ks)) • LinearMap.proj ⟨i.1 + 1, hi⟩ -
      (Complex.cos ks / ((sg : ℂ) * PaperLib.Complex.sinc ks)) • uR
  else (Complex.I * k) • uR
private noncomputable def genRightIntSlope {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (i : Fin N) : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
  let γb : ℝ := m.γ * m.ρb; let w : ℂ := ω ^ 2 / (m.κb : ℂ) * (m.ρb : ℂ)
  (-(w * dampedFundTwo γb w (c.length i))) • LinearMap.proj i +
    ((m.contrast : ℂ) * dampedFundTwoDeriv γb w (c.length i)) •
      subwavelengthTransferLeftSlope c m ω i

/-- General right-boundary interface flux-mismatch operator whose `i`-th coordinate is
`rR_i - lR_i / (m.contrast : ℂ)` for arbitrary resonator chains `c`, media `m`, and
frequencies `ω : ℂ`. -/
noncomputable def subwavelengthTransferResidual {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
  LinearMap.pi fun i ↦ genRightExtSlope c m ω i - ((m.contrast : ℂ)⁻¹) • genRightIntSlope c m ω i

private lemma subwavelengthTransferResidual_apply {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (uL : Fin N → ℂ) (i : Fin N) :
    subwavelengthTransferResidual c m ω uL i =
      genRightExtSlope c m ω i uL - genRightIntSlope c m ω i uL / (m.contrast : ℂ) := by
  simp [subwavelengthTransferResidual, div_eq_inv_mul]

/-- Coordinatewise formula for `subwavelengthTransferResidual` as the exterior right slope minus
the contrast-rescaled interior right slope at `c.xR i`. -/
theorem subwavelengthTransferResidual_apply_eq {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (uL : Fin N → ℂ) (i : Fin N) :
    let k : ℂ := ω / (m.waveSpeed : ℂ); let γb : ℝ := m.γ * m.ρb
    let w : ℂ := ω ^ 2 / (m.κb : ℂ) * (m.ρb : ℂ)
    let uR := subwavelengthTransferRightVal c m ω i uL
    let dL := subwavelengthTransferLeftSlope c m ω i uL
    let rExt :=
      if hi : i.1 + 1 < N then
        let sg : ℝ := c.spacing ⟨i.1, by omega⟩; let ks : ℂ := k * (sg : ℂ)
        (1 / ((sg : ℂ) * PaperLib.Complex.sinc ks)) * uL ⟨i.1 + 1, hi⟩ -
          (Complex.cos ks / ((sg : ℂ) * PaperLib.Complex.sinc ks)) * uR
      else (Complex.I * k) * uR
    let rIntScaled :=
      -(w / (m.contrast : ℂ) * dampedFundTwo γb w (c.length i)) * uL i +
        dampedFundTwoDeriv γb w (c.length i) * dL
    subwavelengthTransferResidual c m ω uL i = rExt - rIntScaled := by
  rw [subwavelengthTransferResidual_apply]; dsimp only [genRightExtSlope, genRightIntSlope]
  have hcon : (m.contrast : ℂ) ≠ 0 := by
    rw [SubwavelengthMedium.contrast_def]; push_cast
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr m.ρb_pos.ne')
      (Complex.ofReal_ne_zero.mpr m.ρ_pos.ne')
  split_ifs with hi <;> simp only [LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] <;> field_simp [hcon]
private noncomputable def genResPieceDeriv {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (uL : Fin N → ℂ) (i : Fin N) (x : ℝ) : ℂ :=
  let γb : ℝ := m.γ * m.ρb; let w : ℂ := ω ^ 2 / (m.κb : ℂ) * (m.ρb : ℂ)
  uL i * (-w * dampedFundTwo γb w (x - c.xL i)) +
    ((m.contrast : ℂ) * subwavelengthTransferLeftSlope c m ω i uL) *
      dampedFundTwoDeriv γb w (x - c.xL i)
private noncomputable def genGapPieceDeriv {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (uL : Fin N → ℂ) (g : Fin (N - 1)) (x : ℝ) : ℂ :=
  let k : ℂ := ω / (m.waveSpeed : ℂ); let sg : ℝ := c.spacing g
  (uL ⟨g.1 + 1, by omega⟩ * Complex.cos (k * ((x - c.xR ⟨g.1, by omega⟩ : ℝ) : ℂ)) -
      subwavelengthTransferRightVal c m ω ⟨g.1, by omega⟩ uL *
        Complex.cos (k * ((c.xL ⟨g.1 + 1, by omega⟩ - x : ℝ) : ℂ))) /
    ((sg : ℂ) * PaperLib.Complex.sinc (k * (sg : ℂ)))
private noncomputable def genFieldDerivPieces {N : ℕ} (c : SubwavelengthChain N) (hN : 0 < N)
    (m : SubwavelengthMedium) (ω : ℂ) (uL : Fin N → ℂ) (r : Fin (2 * N + 1)) (x : ℝ) : ℂ :=
  let k : ℂ := ω / (m.waveSpeed : ℂ)
  if hr0 : r.1 = 0 then -Complex.I * k * tLeftPiece c.xL hN k uL x
  else if hr2N : r.1 = 2 * N then
    Complex.I * k * tRightPiece c.xR hN k (fun i ↦ subwavelengthTransferRightVal c m ω i uL) x
  else if hr_odd : r.1 % 2 = 1 then genResPieceDeriv c m ω uL ⟨(r.1 - 1) / 2, by omega⟩ x
  else genGapPieceDeriv c m ω uL ⟨r.1 / 2 - 1, by omega⟩ x
private lemma hasDerivAt_ofReal_sub (a x : ℝ) : HasDerivAt (fun t : ℝ ↦ ((t - a : ℝ) : ℂ)) 1 x := by
  simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).sub_const a)
private lemma hasDerivAt_genLeftPiece {N : ℕ} (c : SubwavelengthChain N) (hN : 0 < N)
    (k : ℂ) (uL : Fin N → ℂ) (x : ℝ) :
    HasDerivAt (tLeftPiece c.xL hN k uL) (-Complex.I * k * tLeftPiece c.xL hN k uL x) x ∧
    HasDerivAt (fun t ↦ -Complex.I * k * tLeftPiece c.xL hN k uL t)
      (-(k ^ 2) * tLeftPiece c.xL hN k uL x) x := by
  have h1 : HasDerivAt (tLeftPiece c.xL hN k uL)
      (-Complex.I * k * tLeftPiece c.xL hN k uL x) x := by
    convert ((hasDerivAt_ofReal_sub (c.xL ⟨0, hN⟩) x).const_mul (-Complex.I * k)).cexp.const_mul
      (uL ⟨0, hN⟩) using 1 <;> [rfl; (simp [tLeftPiece]; ring)]
  exact ⟨h1, by convert h1.const_mul (-Complex.I * k) using 1; rw [show -Complex.I * k *
    (-Complex.I * k * tLeftPiece c.xL hN k uL x) = (-Complex.I) ^ 2 * k ^ 2 *
      tLeftPiece c.xL hN k uL x by ring, neg_sq, Complex.I_sq]; ring⟩

private lemma hasDerivAt_genRightPiece {N : ℕ} (c : SubwavelengthChain N) (hN : 0 < N)
    (k : ℂ) (uR : Fin N → ℂ) (x : ℝ) :
    HasDerivAt (tRightPiece c.xR hN k uR) (Complex.I * k * tRightPiece c.xR hN k uR x) x ∧
    HasDerivAt (fun t ↦ Complex.I * k * tRightPiece c.xR hN k uR t)
      (-(k ^ 2) * tRightPiece c.xR hN k uR x) x := by
  set iLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have h1 : HasDerivAt (tRightPiece c.xR hN k uR)
      (Complex.I * k * tRightPiece c.xR hN k uR x) x := by
    convert ((hasDerivAt_ofReal_sub (c.xR iLast) x).const_mul (Complex.I * k)).cexp.const_mul
      (uR iLast) using 1 <;> [rfl; (simp [tRightPiece, iLast]; ring)]
  exact ⟨h1, by convert h1.const_mul (Complex.I * k) using 1; rw [show Complex.I * k *
    (Complex.I * k * tRightPiece c.xR hN k uR x) = Complex.I ^ 2 * k ^ 2 *
      tRightPiece c.xR hN k uR x by ring, Complex.I_sq]; ring⟩

private lemma hasDerivAt_genResPiece {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (uL : Fin N → ℂ) (i : Fin N) (x : ℝ) :
    let γb : ℝ := m.γ * m.ρb; let w : ℂ := ω ^ 2 / (m.κb : ℂ) * (m.ρb : ℂ)
    HasDerivAt (tResPiece c.xL (dampedFundOne γb w) (dampedFundTwo γb w) m.contrast uL
      (fun j ↦ subwavelengthTransferLeftSlope c m ω j uL) i) (genResPieceDeriv c m ω uL i x) x ∧
    HasDerivAt (genResPieceDeriv c m ω uL i)
      (-(w * tResPiece c.xL (dampedFundOne γb w) (dampedFundTwo γb w) m.contrast uL
        (fun j ↦ subwavelengthTransferLeftSlope c m ω j uL) i x +
        (γb : ℂ) * genResPieceDeriv c m ω uL i x)) x := by
  set γb : ℝ := m.γ * m.ρb; set w : ℂ := ω ^ 2 / (m.κb : ℂ) * (m.ρb : ℂ)
  have hd := hasDerivAt_dampedFund γb w (x - c.xL i)
  have hsh : HasDerivAt (fun t : ℝ ↦ t - c.xL i) 1 x := (hasDerivAt_id x).sub_const _
  refine ⟨?_, ?_⟩
  · convert ((hd.2.2.1.scomp x hsh).const_mul (uL i)).add ((hd.1.scomp x hsh).const_mul
      ((m.contrast : ℂ) * subwavelengthTransferLeftSlope c m ω i uL)) using 1 <;> [rfl;
      (dsimp only [genResPieceDeriv, γb, w]; simp only [one_smul])]
  · convert ((hd.2.2.2.scomp x hsh).const_mul (uL i)).add ((hd.2.1.scomp x hsh).const_mul
      ((m.contrast : ℂ) * subwavelengthTransferLeftSlope c m ω i uL)) using 1
    · funext y; dsimp only [genResPieceDeriv, γb, w]; rfl
    · dsimp only [tResPiece, genResPieceDeriv, γb, w]; simp only [one_smul]; ring

private lemma hasDerivAt_genGapPiece {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (uL : Fin N → ℂ) (g : Fin (N - 1)) (x : ℝ) :
    let k : ℂ := ω / (m.waveSpeed : ℂ)
    HasDerivAt (tGapPiece c.xL c.xR k uL (fun j ↦ subwavelengthTransferRightVal c m ω j uL) g)
      (genGapPieceDeriv c m ω uL g x) x ∧
    HasDerivAt (genGapPieceDeriv c m ω uL g)
      (-(k ^ 2) * tGapPiece c.xL c.xR k uL
        (fun j ↦ subwavelengthTransferRightVal c m ω j uL) g x) x := by
  dsimp only; set k : ℂ := ω / (m.waveSpeed : ℂ); set xR : ℝ := c.xR ⟨g.1, by omega⟩
  set xLn : ℝ := c.xL ⟨g.1 + 1, by omega⟩; set sg : ℝ := xLn - xR; set ks : ℂ := k * (sg : ℂ)
  set uR := subwavelengthTransferRightVal c m ω ⟨g.1, by omega⟩ uL
  have h1 : HasDerivAt (fun t : ℝ ↦ t - xR) 1 x := (hasDerivAt_id x).sub_const xR
  have h2 : HasDerivAt (fun t : ℝ ↦ xLn - t) (-1) x := (hasDerivAt_id x).const_sub xLn
  refine ⟨?_, ?_⟩
  · convert (((hasDerivAt_real_mul_sinc k (xLn - x)).scomp x h2).div_const
      ((sg : ℂ) * PaperLib.Complex.sinc ks)).const_mul uR |>.add ((((hasDerivAt_real_mul_sinc k
      (x - xR)).scomp x h1).div_const ((sg : ℂ) * PaperLib.Complex.sinc ks)).const_mul
      (uL ⟨g.1 + 1, by omega⟩)) using 1 <;> [rfl;
        (dsimp only [genGapPieceDeriv, xR, xLn, uR, k, sg, ks]; rw [SubwavelengthChain.spacing_def];
          simp only [one_smul, neg_smul]; ring)]
  · convert ((((hasDerivAt_real_cos_mul k (x - xR)).scomp x h1).const_mul
      (uL ⟨g.1 + 1, by omega⟩)).sub (((hasDerivAt_real_cos_mul k (xLn - x)).scomp x h2).const_mul
      uR)).div_const ((sg : ℂ) * PaperLib.Complex.sinc ks) using 1
    · funext y; dsimp only [genGapPieceDeriv, xR, xLn, uR, k, sg, ks]
      rw [SubwavelengthChain.spacing_def]; rfl
    · dsimp only [tGapPiece, xR, xLn, uR, k, sg, ks]; simp only [one_smul, neg_smul]; ring

/-- Global continuous piecewise wave field `u : ℝ → ℂ` on `ℝ` generated from left-endpoint
resonator amplitudes `uL : Fin N → ℂ` for an arbitrary chain `c : SubwavelengthChain N`,
medium `m : SubwavelengthMedium`, and frequency `ω : ℂ`. -/
noncomputable def subwavelengthTransferField {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (uL : Fin N → ℂ) (x : ℝ) : ℂ :=
  tField c.xL c.xR (dampedFundOne (m.γ * m.ρb) (ω ^ 2 / (m.κb : ℂ) * (m.ρb : ℂ)))
    (dampedFundTwo (m.γ * m.ρb) (ω ^ 2 / (m.κb : ℂ) * (m.ρb : ℂ))) (ω / (m.waveSpeed : ℂ))
    (m.contrast : ℂ) uL (fun i ↦ subwavelengthTransferLeftSlope c m ω i uL)
    (fun i ↦ subwavelengthTransferRightVal c m ω i uL) x

/-- Vanishing of `subwavelengthTransferField` at `uL = 0`. -/
@[simp] theorem subwavelengthTransferField_zero {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (x : ℝ) : subwavelengthTransferField c m ω 0 x = 0 :=
  tField_zero c.xL c.xR _ _ _ _ _ _ (funext fun _ ↦ map_zero _) (funext fun _ ↦ map_zero _) x

private lemma gen_field_match {N : ℕ} (hN : 0 < N) (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (hsinc : ∀ g : Fin (N - 1),
      PaperLib.Complex.sinc (ω / (m.waveSpeed : ℂ) * (c.spacing g : ℂ)) ≠ 0)
    (uL : Fin N → ℂ) (j : Fin (2 * N)) :
    let γb := m.γ * m.ρb; let w := ω ^ 2 / (m.κb : ℂ) * (m.ρb : ℂ)
    tFieldPieces c.xL c.xR hN (dampedFundOne γb w) (dampedFundTwo γb w)
        (ω / (m.waveSpeed : ℂ)) m.contrast uL (fun i ↦ subwavelengthTransferLeftSlope c m ω i uL)
        (fun i ↦ subwavelengthTransferRightVal c m ω i uL) j.castSucc (chainNodesOf c.xL c.xR j) =
      tFieldPieces c.xL c.xR hN (dampedFundOne γb w) (dampedFundTwo γb w)
        (ω / (m.waveSpeed : ℂ)) m.contrast uL (fun i ↦ subwavelengthTransferLeftSlope c m ω i uL)
        (fun i ↦ subwavelengthTransferRightVal c m ω i uL) j.succ (chainNodesOf c.xL c.xR j) :=
  tFieldPieces_match hN ⟨dampedFundOne_zero_right _ _, dampedFundTwo_zero_right _ _⟩
    (fun i ↦ by dsimp [tResPiece]; rw [← SubwavelengthChain.length_def,
      subwavelengthTransferRightVal_apply]; ring)
    c.gap_lt (by simpa only [SubwavelengthChain.spacing_def] using hsinc) j

/-- Global continuity of `subwavelengthTransferField` whenever gap sinc denominators are nonzero.
-/
theorem continuous_subwavelengthTransferField {N : ℕ} (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (hsinc : ∀ g : Fin (N - 1),
      PaperLib.Complex.sinc (ω / (m.waveSpeed : ℂ) * (c.spacing g : ℂ)) ≠ 0)
    (uL : Fin N → ℂ) : Continuous (subwavelengthTransferField c m ω uL) := by
  by_cases hN : 0 < N
  · unfold subwavelengthTransferField tField; simp only [hN, ↓reduceDIte]
    refine continuous_gluePieces (2 * N) (chainNodesOf c.xL c.xR) _
      (strictMono_chainNodesOf c.lt_bounds (fun h ↦ c.xR_lt_xL_of_lt h)) (fun r ↦ ?_)
      (gen_field_match hN c m ω hsinc uL)
    rw [continuous_iff_continuousAt]; intro x; unfold tFieldPieces; split_ifs
    · exact (hasDerivAt_genLeftPiece c hN (ω / (m.waveSpeed : ℂ)) uL x).1.continuousAt
    · exact (hasDerivAt_genRightPiece c hN (ω / (m.waveSpeed : ℂ)) _ x).1.continuousAt
    · exact (hasDerivAt_genResPiece c m ω uL _ x).1.continuousAt
    · exact (hasDerivAt_genGapPiece c m ω uL _ x).1.continuousAt
  · rw [show subwavelengthTransferField c m ω uL = fun _ ↦ 0 from
      funext fun x ↦ by simp [subwavelengthTransferField, tField, hN]]; exact continuous_const

/-- Left exterior half-line evaluation for `subwavelengthTransferField`. -/
theorem subwavelengthTransferField_apply_le_first {N : ℕ} (hN : 0 < N) (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (uL : Fin N → ℂ) {x : ℝ} (hx : x ≤ c.xL ⟨0, hN⟩) :
    subwavelengthTransferField c m ω uL x = uL ⟨0, hN⟩ *
      Complex.exp (-Complex.I * (ω / (m.waveSpeed : ℂ)) * ((x - c.xL ⟨0, hN⟩ : ℝ) : ℂ)) :=
  tField_eq_left hN c.xL c.xR _ _ _ _ _ _ _ hx

/-- Right exterior half-line evaluation for `subwavelengthTransferField`. -/
theorem subwavelengthTransferField_apply_last_le {N : ℕ} (hN : 0 < N) (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (hsinc : ∀ g : Fin (N - 1),
      PaperLib.Complex.sinc (ω / (m.waveSpeed : ℂ) * (c.spacing g : ℂ)) ≠ 0)
    (uL : Fin N → ℂ) {x : ℝ} (hx : c.xR ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ≤ x) :
    subwavelengthTransferField c m ω uL x = subwavelengthTransferRightVal c m ω
        ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ uL *
      Complex.exp (Complex.I * (ω / (m.waveSpeed : ℂ)) *
        ((x - c.xR ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : ℝ) : ℂ)) :=
  tField_eq_right hN _ _ _ _ _ _ _ (strictMono_chainNodesOf c.lt_bounds fun h ↦
    c.xR_lt_xL_of_lt h) (gen_field_match hN c m ω hsinc uL) hx

/-- Resonator-interval evaluation for `subwavelengthTransferField`. -/
theorem subwavelengthTransferField_apply_mem_Icc {N : ℕ} (hN : 0 < N) (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (hsinc : ∀ g : Fin (N - 1),
      PaperLib.Complex.sinc (ω / (m.waveSpeed : ℂ) * (c.spacing g : ℂ)) ≠ 0)
    (uL : Fin N → ℂ) (i : Fin N) {x : ℝ} (hx : x ∈ Set.Icc (c.xL i) (c.xR i)) :
    let γb := m.γ * m.ρb; let w := ω ^ 2 / (m.κb : ℂ) * (m.ρb : ℂ)
    subwavelengthTransferField c m ω uL x = uL i * dampedFundOne γb w (x - c.xL i) +
      ((m.contrast : ℂ) * subwavelengthTransferLeftSlope c m ω i uL) *
        dampedFundTwo γb w (x - c.xL i) :=
  tField_eq_res hN _ _ _ _ _ _ _ (strictMono_chainNodesOf c.lt_bounds fun h ↦
    c.xR_lt_xL_of_lt h) (gen_field_match hN c m ω hsinc uL) i hx

/-- Inter-resonator gap evaluation for `subwavelengthTransferField`. -/
theorem subwavelengthTransferField_apply_mem_gap {N : ℕ} (hN : 0 < N) (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (hsinc : ∀ g : Fin (N - 1),
      PaperLib.Complex.sinc (ω / (m.waveSpeed : ℂ) * (c.spacing g : ℂ)) ≠ 0) (uL : Fin N → ℂ)
    (g : Fin (N - 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (c.xR ⟨g.1, by omega⟩) (c.xL ⟨g.1 + 1, by omega⟩)) :
    let k : ℂ := ω / (m.waveSpeed : ℂ); let sg : ℝ := c.spacing g; let ks : ℂ := k * (sg : ℂ)
    subwavelengthTransferField c m ω uL x =
      subwavelengthTransferRightVal c m ω ⟨g.1, by omega⟩ uL *
          (((c.xL ⟨g.1 + 1, by omega⟩ - x : ℝ) : ℂ) *
            PaperLib.Complex.sinc (k * ((c.xL ⟨g.1 + 1, by omega⟩ - x : ℝ) : ℂ)) /
            ((sg : ℂ) * PaperLib.Complex.sinc ks)) +
        uL ⟨g.1 + 1, by omega⟩ *
          (((x - c.xR ⟨g.1, by omega⟩ : ℝ) : ℂ) *
            PaperLib.Complex.sinc (k * ((x - c.xR ⟨g.1, by omega⟩ : ℝ) : ℂ)) /
            ((sg : ℂ) * PaperLib.Complex.sinc ks)) := by
  dsimp only; rw [SubwavelengthChain.spacing_def]; exact tField_eq_gap hN _ _ _ _ _ _ _
    (strictMono_chainNodesOf c.lt_bounds (fun h ↦ c.xR_lt_xL_of_lt h))
    (gen_field_match hN c m ω hsinc uL) g hx

/-- Left resonator endpoint evaluation: `subwavelengthTransferField c m ω uL (c.xL i) = uL i`. -/
theorem subwavelengthTransferField_apply_xL {N : ℕ} (hN : 0 < N) (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (hsinc : ∀ g : Fin (N - 1),
      PaperLib.Complex.sinc (ω / (m.waveSpeed : ℂ) * (c.spacing g : ℂ)) ≠ 0)
    (uL : Fin N → ℂ) (i : Fin N) : subwavelengthTransferField c m ω uL (c.xL i) = uL i := by
  rw [subwavelengthTransferField_apply_mem_Icc hN c m ω hsinc uL i ⟨le_rfl, (c.lt_bounds i).le⟩]
  simp

/-- Right resonator endpoint evaluation:
`subwavelengthTransferField c m ω uL (c.xR i) = subwavelengthTransferRightVal c m ω i uL`. -/
theorem subwavelengthTransferField_apply_xR {N : ℕ} (hN : 0 < N) (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (hsinc : ∀ g : Fin (N - 1),
      PaperLib.Complex.sinc (ω / (m.waveSpeed : ℂ) * (c.spacing g : ℂ)) ≠ 0)
    (uL : Fin N → ℂ) (i : Fin N) :
    subwavelengthTransferField c m ω uL (c.xR i) = subwavelengthTransferRightVal c m ω i uL := by
  rw [subwavelengthTransferField_apply_mem_Icc hN c m ω hsinc uL i ⟨(c.lt_bounds i).le, le_rfl⟩,
    ← SubwavelengthChain.length_def, subwavelengthTransferRightVal_apply]; ring

/-- Nonvanishing of `subwavelengthTransferField` whenever `0 < N`, gap sincs are nonzero, and
`uL ≠ 0`. -/
theorem subwavelengthTransferField_ne_zero {N : ℕ} (hN : 0 < N) (c : SubwavelengthChain N)
    (m : SubwavelengthMedium) (ω : ℂ) (hsinc : ∀ g : Fin (N - 1),
      PaperLib.Complex.sinc (ω / (m.waveSpeed : ℂ) * (c.spacing g : ℂ)) ≠ 0)
    {uL : Fin N → ℂ} (huL : uL ≠ 0) : subwavelengthTransferField c m ω uL ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp huL; intro h0
  have hval := congrFun h0 (c.xL i)
  rw [subwavelengthTransferField_apply_xL hN c m ω hsinc uL i] at hval; exact hi hval

/-- Exact resonance verification: whenever `0 < N`, gap sincs are nonzero, and
`subwavelengthTransferResidual c m ω uL = 0`, `subwavelengthTransferField c m ω uL` solves
`IsSubwavelengthResonance c m ω`. -/
theorem isSubwavelengthResonance_subwavelengthTransferField {N : ℕ} (hN : 0 < N)
    (c : SubwavelengthChain N) (m : SubwavelengthMedium) (ω : ℂ) (hsinc : ∀ g : Fin (N - 1),
      PaperLib.Complex.sinc (ω / (m.waveSpeed : ℂ) * (c.spacing g : ℂ)) ≠ 0)
    {uL : Fin N → ℂ} (hres : subwavelengthTransferResidual c m ω uL = 0) :
    IsSubwavelengthResonance c m ω (subwavelengthTransferField c m ω uL) := by
  have hmono := strictMono_chainNodesOf c.lt_bounds (fun h ↦ c.xR_lt_xL_of_lt h)
  have hmatch := gen_field_match hN c m ω hsinc uL
  let u := subwavelengthTransferField c m ω uL
  let du := gluePiecesOpen (2 * N) (chainNodesOf c.xL c.xR) (genFieldDerivPieces c hN m ω uL)
  set k : ℂ := ω / (m.waveSpeed : ℂ); set γb : ℝ := m.γ * m.ρb
  set w : ℂ := ω ^ 2 / (m.κb : ℂ) * (m.ρb : ℂ)
  set dLf : Fin N → ℂ := fun i ↦ subwavelengthTransferLeftSlope c m ω i uL
  set uRf : Fin N → ℂ := fun i ↦ subwavelengthTransferRightVal c m ω i uL
  have hk_eq : ω ^ 2 / (m.κ : ℂ) * (m.ρ : ℂ) = k ^ 2 := by
    have hv_sq : (m.waveSpeed : ℂ) ^ 2 = (m.κ : ℂ) / (m.ρ : ℂ) := by
      rw [SubwavelengthMedium.waveSpeed_def]
      exact_mod_cast Real.sq_sqrt (div_nonneg m.κ_pos.le m.ρ_pos.le)
    dsimp [k]; rw [div_pow, hv_sq]; field_simp [m.κ_pos.ne', m.ρ_pos.ne']
  rw [isSubwavelengthResonance_def]
  refine ⟨continuous_subwavelengthTransferField c m ω hsinc uL, du, ?_, ?_, ?_, ?_⟩
  · intro i x hx; have hiN := i.isLt
    have hEq_u : ∀ᶠ t in 𝓝 x, u t = tResPiece c.xL (dampedFundOne γb w) (dampedFundTwo γb w)
        m.contrast uL dLf i t := (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦
      tField_eq_res hN _ _ _ _ _ _ _ hmono hmatch i (Set.Ioo_subset_Icc_self ht)
    have hEq_du : ∀ᶠ t in 𝓝 x, du t = genResPieceDeriv c m ω uL i t :=
      (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ by
        let j0 : Fin (2 * N) := ⟨2 * i.1, by omega⟩
        have h0 : chainNodesOf c.xL c.xR j0 = c.xL i := by simp [j0, chainNodesOf_even]
        have h1 : chainNodesOf c.xL c.xR ⟨j0.1 + 1, by dsimp [j0]; omega⟩ = c.xR i := by
          have : (⟨j0.1 + 1, by dsimp [j0]; omega⟩ : Fin (2 * N)) = ⟨2 * i.1 + 1, by omega⟩ :=
            Fin.ext rfl
          rw [this, chainNodesOf_odd]
        rw [show du t = _ from gluePiecesOpen_eqOn_Ioo (2 * N) (chainNodesOf c.xL c.xR) _ hmono j0
          (by dsimp [j0]; omega) (by rwa [h0, h1]),
          show j0.succ = ⟨2 * i.1 + 1, by omega⟩ from Fin.ext rfl]
        simp [genFieldDerivPieces, show 2 * i.1 + 1 ≠ 2 * N by omega]
    have hd := hasDerivAt_genResPiece c m ω uL i x
    exact ⟨hEq_du.self_of_nhds ▸ hd.1.congr_of_eventuallyEq hEq_u, by
      convert hd.2.congr_of_eventuallyEq hEq_du using 1
      change -(ω ^ 2 / (m.κb : ℂ) * u x + (m.γ : ℂ) * du x) * (m.ρb : ℂ) = _
      rw [hEq_u.self_of_nhds, hEq_du.self_of_nhds]; push_cast; ring⟩
  · intro g x hx; have hgN := g.isLt
    have hEq_u : ∀ᶠ t in 𝓝 x, u t = tGapPiece c.xL c.xR k uL uRf g t :=
      (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦
        tField_eq_gap hN _ _ _ _ _ _ _ hmono hmatch g (Set.Ioo_subset_Icc_self ht)
    have hEq_du : ∀ᶠ t in 𝓝 x, du t = genGapPieceDeriv c m ω uL g t :=
      (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ by
        let j0 : Fin (2 * N) := ⟨2 * g.1 + 1, by omega⟩
        rw [show du t = _ from gluePiecesOpen_eqOn_Ioo (2 * N) (chainNodesOf c.xL c.xR) _ hmono j0
          (by dsimp [j0]; omega) (by rw [show (⟨j0.1 + 1, by dsimp [j0]; omega⟩ : Fin (2 * N)) =
            ⟨2 * (g.1 + 1), by omega⟩ from Fin.ext (by dsimp [j0]; omega), chainNodesOf_odd
            c.xL c.xR ⟨g.1, by omega⟩, chainNodesOf_even c.xL c.xR ⟨g.1 + 1, by omega⟩]; exact ht),
          show j0.succ = ⟨2 * g.1 + 2, by omega⟩ from Fin.ext rfl]
        simp [genFieldDerivPieces, show 2 * g.1 + 2 ≠ 2 * N by omega]
    have hd := hasDerivAt_genGapPiece c m ω uL g x
    exact ⟨hEq_du.self_of_nhds ▸ hd.1.congr_of_eventuallyEq hEq_u, by
      convert hd.2.congr_of_eventuallyEq hEq_du using 1
      change -(ω ^ 2 / (m.κ : ℂ) * u x) * (m.ρ : ℂ) = _; rw [hEq_u.self_of_nhds, ← hk_eq]; ring⟩
  · intro _; refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hEq_u : ∀ᶠ t in 𝓝 x, u t = tLeftPiece c.xL hN k uL t :=
        (isOpen_Iio.eventually_mem hx).mono fun t ht ↦
          tField_eq_left hN c.xL c.xR _ _ _ _ _ _ _ (le_of_lt ht)
      have hEq_du : ∀ᶠ t in 𝓝 x, du t = (-Complex.I * k) * tLeftPiece c.xL hN k uL t :=
        (isOpen_Iio.eventually_mem hx).mono fun t ht ↦ gluePiecesOpen_eqOn_Iio
          (by omega : 0 < 2 * N) (chainNodesOf c.xL c.xR) (genFieldDerivPieces c hN m ω uL) (by
            rw [show (⟨0, by omega⟩ : Fin (2 * N)) = ⟨2 * (⟨0, hN⟩ : Fin N).1, by omega⟩ from rfl,
              chainNodesOf_even]; exact ht)
      have hd := hasDerivAt_genLeftPiece c hN k uL x
      exact ⟨hEq_du.self_of_nhds ▸ hd.1.congr_of_eventuallyEq hEq_u, by
        convert hd.2.congr_of_eventuallyEq hEq_du using 1
        change -(ω ^ 2 / (m.κ : ℂ) * u x) * (m.ρ : ℂ) = _; rw [hEq_u.self_of_nhds, ← hk_eq]; ring,
        by change du x + Complex.I * (ω / (m.waveSpeed : ℂ)) * u x = 0
           rw [hEq_du.self_of_nhds, hEq_u.self_of_nhds]; dsimp [k]; ring⟩
    · have hEq_u : ∀ᶠ t in 𝓝 x, u t = tRightPiece c.xR hN k uRf t :=
        (isOpen_Ioi.eventually_mem hx).mono fun _ ht ↦
          tField_eq_right hN _ _ _ _ _ _ _ hmono hmatch ht.le
      have hEq_du : ∀ᶠ t in 𝓝 x, du t = (Complex.I * k) * tRightPiece c.xR hN k uRf t :=
        (isOpen_Ioi.eventually_mem hx).mono fun _ ht ↦ by
          have hidx : (⟨2 * N - 1, by omega⟩ : Fin (2 * N)) =
              ⟨2 * (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).1 + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [show du _ = _ from gluePiecesOpen_eqOn_Ioi (2 * N) (by omega) _ _ hmono
            (by rw [hidx, chainNodesOf_odd]; exact ht)]; simp [genFieldDerivPieces, hN.ne', k, uRf]
      have hd := hasDerivAt_genRightPiece c hN k uRf x
      exact ⟨hEq_du.self_of_nhds ▸ hd.1.congr_of_eventuallyEq hEq_u, by
        convert hd.2.congr_of_eventuallyEq hEq_du using 1
        change -(ω ^ 2 / (m.κ : ℂ) * u x) * (m.ρ : ℂ) = _; rw [hEq_u.self_of_nhds, ← hk_eq]; ring,
        by change du x - Complex.I * (ω / (m.waveSpeed : ℂ)) * u x = 0
           rw [hEq_du.self_of_nhds, hEq_u.self_of_nhds]; dsimp [k]; ring⟩
  · intro i; set dL := subwavelengthTransferLeftSlope c m ω i uL
    set lR := genRightIntSlope c m ω i uL; set rR := genRightExtSlope c m ω i uL
    have hRes_i := congrFun hres i
    simp only [Pi.zero_apply, subwavelengthTransferResidual_apply, sub_eq_zero] at hRes_i
    have hrL : HasDerivWithinAt u ((m.contrast : ℂ) * dL) (Set.Ici (c.xL i)) (c.xL i) :=
      ((hasDerivAt_genResPiece c m ω uL i (c.xL i)).1.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
        (eventually_of_mem (Icc_mem_nhdsGE (c.lt_bounds i)) fun t ht ↦ tField_eq_res hN _ _ _ _ _
          _ _ hmono hmatch i ht) le_rfl).congr_deriv (by simp [genResPieceDeriv, dL])
    have hlR : HasDerivWithinAt u lR (Set.Iic (c.xR i)) (c.xR i) :=
      ((hasDerivAt_genResPiece c m ω uL i (c.xR i)).1.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
        (eventually_of_mem (Icc_mem_nhdsLE (c.lt_bounds i)) fun t ht ↦ tField_eq_res hN _ _ _ _ _
          _ _ hmono hmatch i ht) le_rfl).congr_deriv (by
        dsimp only [genResPieceDeriv, lR, genRightIntSlope, dL]; simp only [LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, SubwavelengthChain.length_def]
        ring)
    have hlL : HasDerivWithinAt u dL (Set.Iic (c.xL i)) (c.xL i) := by
      by_cases hi0 : i.1 = 0
      · have hi0' : i = ⟨0, hN⟩ := Fin.ext hi0
        have hd0 := (hasDerivAt_genLeftPiece c hN k uL (c.xL i)).1.hasDerivWithinAt
          (s := Set.Iic (c.xL i))
        refine (hd0.congr_of_eventuallyEq_of_mem (eventually_of_mem self_mem_nhdsWithin fun t ht ↦
          tField_eq_left hN c.xL c.xR _ _ _ _ _ _ _ (by simpa [hi0'] using ht))
          le_rfl).congr_deriv (by
          dsimp only [dL]; rw [subwavelengthTransferLeftSlope_zero c m ω i hi0 uL]
          simp [tLeftPiece, hi0', k])
      · let g : Fin (N - 1) := ⟨i.1 - 1, by omega⟩
        have hg1 : (⟨g.1 + 1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp [g]; omega)
        have hdg := (hasDerivAt_genGapPiece c m ω uL g (c.xL i)).1.hasDerivWithinAt
          (s := Set.Iic (c.xL i))
        refine (hdg.congr_of_eventuallyEq_of_mem (eventually_of_mem (Icc_mem_nhdsLE
          (by simpa [hg1] using c.gap_lt g)) fun t ht ↦ tField_eq_gap hN _ _ _ _ _ _ _ hmono
          hmatch g (by simpa [hg1] using ht)) le_rfl).congr_deriv (by
          dsimp only [dL]; rw [← hg1, subwavelengthTransferLeftSlope_succ]
          dsimp only [genGapPieceDeriv]; rw [sub_self, show c.xL ⟨g.1 + 1, by omega⟩ -
            c.xR ⟨g.1, by omega⟩ = c.spacing g from (SubwavelengthChain.spacing_def c g).symm]
          simp only [Complex.ofReal_zero, mul_zero, Complex.cos_zero, mul_one]; ring)
    have hrR : HasDerivWithinAt u rR (Set.Ici (c.xR i)) (c.xR i) := by
      by_cases hiN : i.1 + 1 < N
      · let g : Fin (N - 1) := ⟨i.1, by omega⟩
        have hdg := (hasDerivAt_genGapPiece c m ω uL g (c.xR i)).1.hasDerivWithinAt
          (s := Set.Ici (c.xR i))
        refine (hdg.congr_of_eventuallyEq_of_mem (eventually_of_mem (Icc_mem_nhdsGE (c.gap_lt g))
          fun t ht ↦ tField_eq_gap hN _ _ _ _ _ _ _ hmono hmatch g (by simpa [g] using ht))
          le_rfl).congr_deriv (by
          dsimp only [rR, genRightExtSlope, genGapPieceDeriv]; simp only [hiN, ↓reduceDIte]
          rw [show (⟨g.1, by omega⟩ : Fin N) = i from rfl, show (⟨i.1, by omega⟩ : Fin (N - 1)) = g
            from rfl, sub_self, show c.xL ⟨g.1 + 1, by omega⟩ - c.xR i = c.spacing g from
            (SubwavelengthChain.spacing_def c g).symm]
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
            Complex.ofReal_zero, mul_zero, Complex.cos_zero, mul_one]; ring)
      · have hN1 : (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N) = i := Fin.ext
          ((Nat.sub_le_of_le_add (not_lt.mp hiN)).antisymm (Nat.le_sub_one_of_lt i.isLt))
        have hdN := (hasDerivAt_genRightPiece c hN k uRf (c.xR i)).1.hasDerivWithinAt
          (s := Set.Ici (c.xR i))
        refine (hdN.congr_of_eventuallyEq_of_mem (eventually_of_mem self_mem_nhdsWithin fun t ht ↦
          tField_eq_right hN _ _ _ _ _ _ _ hmono hmatch (by rwa [← hN1] at ht))
          le_rfl).congr_deriv (by
          dsimp only [rR, genRightExtSlope]; simp only [hiN, ↓reduceDIte]
          simp [tRightPiece, hN1, mul_assoc, uRf, k])
    refine ⟨dL, (m.contrast : ℂ) * dL, lR, rR, hlL, hrL, ?_, hlR, hrR, ?_⟩
    · rw [SubwavelengthMedium.contrast_def]; push_cast; field_simp [m.ρb_pos.ne', m.ρ_pos.ne']
    · rw [show rR = lR / (m.contrast : ℂ) from hRes_i, SubwavelengthMedium.contrast_def]
      push_cast; field_simp [m.ρb_pos.ne', m.ρ_pos.ne']
end GeneralTransferField

/-! ### 4. Uniform `τ`-Asymptotics Layer -/
section UniformTauAsymptotics
private noncomputable def unifXL (N : ℕ) (ℓ s : ℝ) (i : Fin N) : ℝ := (i.1 : ℝ) * (ℓ + s)
private noncomputable def unifXR (N : ℕ) (ℓ s : ℝ) (i : Fin N) : ℝ := (i.1 : ℝ) * (ℓ + s) + ℓ

/-- Global continuous piecewise wave field `u : ℝ → ℂ` on `ℝ` generated from left-endpoint
resonator amplitudes `uL : Fin N → ℂ` via the exact damped Helmholtz transfer problem at contrast
`δ = τ^2` and scaled frequency `ω = τ μ`. -/
noncomputable def gaugeTransferField (N : ℕ) (ℓ s γ v κb ρb : ℝ) (τ : ℝ) (μ : ℂ)
    (uL : Fin N → ℂ) (x : ℝ) : ℂ :=
  let w : ℂ := (τ : ℂ) ^ 2 * μ ^ 2 / (Real.sqrt (κb / ρb) : ℂ) ^ 2
  tField (unifXL N ℓ s) (unifXR N ℓ s) (dampedHelmholtzFundOne (γ * ρb) w)
    (dampedHelmholtzFundTwo (γ * ρb) w) ((τ : ℂ) * μ / (v : ℂ)) ((τ : ℂ) ^ 2) uL
    (fun i ↦ gaugeTransferLeftSlope N ℓ s γ v κb ρb τ μ i uL)
    (fun i ↦ gaugeTransferRightVal N ℓ s γ v κb ρb τ μ i uL) x

/-- Vanishing of `gaugeTransferField` at `uL = 0`. -/
@[simp] theorem gaugeTransferField_zero (N : ℕ) (ℓ s γ v κb ρb : ℝ) (τ : ℝ) (μ : ℂ) (x : ℝ) :
    gaugeTransferField N ℓ s γ v κb ρb τ μ 0 x = 0 :=
  tField_zero (unifXL N ℓ s) (unifXR N ℓ s) _ _ _ _ _ _
    (funext fun _ ↦ map_zero _) (funext fun _ ↦ map_zero _) x
private lemma strictMono_unifNodes {N : ℕ} {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) :
    StrictMono (chainNodesOf (unifXL N ℓ s) (unifXR N ℓ s)) :=
  strictMono_chainNodesOf (fun _ ↦ by dsimp [unifXL, unifXR]; linarith) fun {a b} hab ↦ by
    have : (a.1 : ℝ) + 1 ≤ (b.1 : ℝ) := by exact_mod_cast hab
    dsimp [unifXL, unifXR]; nlinarith
private lemma sqrt_div_sq_cast {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((Real.sqrt (a / b) : ℝ) : ℂ) ^ 2 = ((a / b : ℝ) : ℂ) := by
  exact_mod_cast Real.sq_sqrt (div_nonneg ha hb)
private lemma unif_match {N : ℕ} (hN : 0 < N) {ℓ s γ v κb ρb : ℝ} (_hℓ : 0 < ℓ) (hs : 0 < s)
    (hγρ : γ * ρb ≠ 0) (hκb : 0 < κb) (hρb : 0 < ρb) {τ : ℝ} {μ : ℂ}
    (hsinc : PaperLib.Complex.sinc ((τ : ℂ) * μ / (v : ℂ) * (s : ℂ)) ≠ 0)
    (hw : ‖(τ : ℂ) ^ 2 * μ ^ 2 / ((κb / ρb : ℝ) : ℂ)‖ ≤ (γ * ρb) ^ 2 / 8)
    (uL : Fin N → ℂ) (j : Fin (2 * N)) :
    let w : ℂ := (τ : ℂ) ^ 2 * μ ^ 2 / (Real.sqrt (κb / ρb) : ℂ) ^ 2
    tFieldPieces (unifXL N ℓ s) (unifXR N ℓ s) hN (dampedHelmholtzFundOne (γ * ρb) w)
        (dampedHelmholtzFundTwo (γ * ρb) w) ((τ : ℂ) * μ / (v : ℂ)) ((τ : ℂ) ^ 2) uL
        (fun i ↦ gaugeTransferLeftSlope N ℓ s γ v κb ρb τ μ i uL)
        (fun i ↦ gaugeTransferRightVal N ℓ s γ v κb ρb τ μ i uL)
        j.castSucc (chainNodesOf (unifXL N ℓ s) (unifXR N ℓ s) j) =
      tFieldPieces (unifXL N ℓ s) (unifXR N ℓ s) hN (dampedHelmholtzFundOne (γ * ρb) w)
        (dampedHelmholtzFundTwo (γ * ρb) w) ((τ : ℂ) * μ / (v : ℂ)) ((τ : ℂ) ^ 2) uL
        (fun i ↦ gaugeTransferLeftSlope N ℓ s γ v κb ρb τ μ i uL)
        (fun i ↦ gaugeTransferRightVal N ℓ s γ v κb ρb τ μ i uL)
        j.succ (chainNodesOf (unifXL N ℓ s) (unifXR N ℓ s) j) := by
  have h0 := dampedHelmholtzFund_zero_right hγρ
    (w := (τ : ℂ) ^ 2 * μ ^ 2 / ((Real.sqrt (κb / ρb) : ℝ) : ℂ) ^ 2)
    (by rw [sqrt_div_sq_cast hκb.le hρb.le]; exact hw)
  exact tFieldPieces_match hN ⟨h0.2.2, h0.1⟩ (fun i ↦ by
      dsimp [tResPiece]
      rw [show unifXR N ℓ s i - unifXL N ℓ s i = ℓ by dsimp [unifXL, unifXR]; ring,
        gaugeTransferRightVal_apply]
      ring)
    (fun g ↦ by dsimp [unifXL, unifXR]; push_cast; linarith) (fun g ↦ by
      rw [show unifXL N ℓ s ⟨g.1 + 1, by omega⟩ - unifXR N ℓ s ⟨g.1, by omega⟩ = s by
        dsimp [unifXL, unifXR]; push_cast; ring]; exact hsinc) j

/-- Left resonator endpoint evaluation: `gaugeTransferField ... uL (x_i^L) = uL i`. -/
theorem gaugeTransferField_apply_xL {N : ℕ} (hN : 0 < N) {ℓ s γ v κb ρb : ℝ}
    (hℓ : 0 < ℓ) (hs : 0 < s) (hγρ : γ * ρb ≠ 0) (hκb : 0 < κb) (hρb : 0 < ρb)
    {τ : ℝ} {μ : ℂ} (hsinc : PaperLib.Complex.sinc ((τ : ℂ) * μ / (v : ℂ) * (s : ℂ)) ≠ 0)
    (hw : ‖(τ : ℂ) ^ 2 * μ ^ 2 / ((κb / ρb : ℝ) : ℂ)‖ ≤ (γ * ρb) ^ 2 / 8)
    (uL : Fin N → ℂ) (i : Fin N) :
    gaugeTransferField N ℓ s γ v κb ρb τ μ uL ((SubwavelengthChain.uniform N ℓ s hℓ hs).xL i) =
      uL i := by
  have h0 := dampedHelmholtzFund_zero_right hγρ (w := (τ : ℂ) ^ 2 * μ ^ 2 /
    ((Real.sqrt (κb / ρb) : ℝ) : ℂ) ^ 2) (by rw [sqrt_div_sq_cast hκb.le hρb.le]; exact hw)
  rw [SubwavelengthChain.uniform_xL, gaugeTransferField, tField_eq_res hN _ _ _ _ _ _ _
    (strictMono_unifNodes hℓ hs) (unif_match hN hℓ hs hγρ hκb hρb hsinc hw uL) i
    ⟨by dsimp [unifXL]; exact le_rfl, by dsimp [unifXL, unifXR]; linarith⟩]
  dsimp [tResPiece, unifXL]; simp [h0.1, h0.2.2]

/-- Right resonator endpoint evaluation: `gaugeTransferField ... uL (x_i^R) = u_i^R`. -/
theorem gaugeTransferField_apply_xR {N : ℕ} (hN : 0 < N) {ℓ s γ v κb ρb : ℝ}
    (hℓ : 0 < ℓ) (hs : 0 < s) (hγρ : γ * ρb ≠ 0) (hκb : 0 < κb) (hρb : 0 < ρb)
    {τ : ℝ} {μ : ℂ} (hsinc : PaperLib.Complex.sinc ((τ : ℂ) * μ / (v : ℂ) * (s : ℂ)) ≠ 0)
    (hw : ‖(τ : ℂ) ^ 2 * μ ^ 2 / ((κb / ρb : ℝ) : ℂ)‖ ≤ (γ * ρb) ^ 2 / 8)
    (uL : Fin N → ℂ) (i : Fin N) :
    gaugeTransferField N ℓ s γ v κb ρb τ μ uL ((SubwavelengthChain.uniform N ℓ s hℓ hs).xR i) =
      gaugeTransferRightVal N ℓ s γ v κb ρb τ μ i uL := by
  rw [SubwavelengthChain.uniform_xR, gaugeTransferField, tField_eq_res hN _ _ _ _ _ _ _
    (strictMono_unifNodes hℓ hs) (unif_match hN hℓ hs hγρ hκb hρb hsinc hw uL) i
    ⟨by dsimp [unifXL]; linarith, by dsimp [unifXR]; exact le_rfl⟩, tResPiece,
    show (i.1 : ℝ) * (ℓ + s) + ℓ - unifXL N ℓ s i = ℓ by dsimp [unifXL]; ring,
    gaugeTransferRightVal_apply]; ring

/-- Nonvanishing of `gaugeTransferField` whenever `0 < N`, gap sinc is nonzero, and `uL ≠ 0`. -/
theorem gaugeTransferField_ne_zero {N : ℕ} (hN : 0 < N) {ℓ s γ v κb ρb : ℝ}
    (hℓ : 0 < ℓ) (hs : 0 < s) (hγρ : γ * ρb ≠ 0) (hκb : 0 < κb) (hρb : 0 < ρb)
    {τ : ℝ} {μ : ℂ} (hsinc : PaperLib.Complex.sinc ((τ : ℂ) * μ / (v : ℂ) * (s : ℂ)) ≠ 0)
    (hw : ‖(τ : ℂ) ^ 2 * μ ^ 2 / ((κb / ρb : ℝ) : ℂ)‖ ≤ (γ * ρb) ^ 2 / 8)
    {uL : Fin N → ℂ} (huL : uL ≠ 0) : gaugeTransferField N ℓ s γ v κb ρb τ μ uL ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp huL; intro h0
  have hval := congrFun h0 ((SubwavelengthChain.uniform N ℓ s hℓ hs).xL i)
  rw [gaugeTransferField_apply_xL hN hℓ hs hγρ hκb hρb hsinc hw uL i] at hval; exact hi hval

private lemma uniform_medium_params {γ v κb ρb τ : ℝ} (hv : 0 < v) (hκb : 0 < κb)
    (hρb : 0 < ρb) (hτ : τ ≠ 0) (μ : ℂ) :
    let m : SubwavelengthMedium := ⟨v ^ 2 * ρb / τ ^ 2, κb, ρb / τ ^ 2, ρb, γ,
      div_pos (mul_pos (sq_pos_of_ne_zero hv.ne') hρb) (sq_pos_of_ne_zero hτ),
      hκb, div_pos hρb (sq_pos_of_ne_zero hτ), hρb⟩
    ((Real.sqrt (κb / ρb) : ℝ) : ℂ) ^ 2 = ((κb / ρb : ℝ) : ℂ) ∧ (m.waveSpeed : ℂ) = (v : ℂ) ∧
    (m.contrast : ℂ) = (τ : ℂ) ^ 2 ∧ ((τ : ℂ) * μ) ^ 2 / (m.κb : ℂ) * (m.ρb : ℂ) =
      (τ : ℂ) ^ 2 * μ ^ 2 / ((Real.sqrt (κb / ρb) : ℝ) : ℂ) ^ 2 := by
  intro m; have hvb := sqrt_div_sq_cast hκb.le hρb.le
  have hws : m.waveSpeed = v := by
    rw [SubwavelengthMedium.waveSpeed_def]; dsimp [m]
    rw [show v ^ 2 * ρb / τ ^ 2 / (ρb / τ ^ 2) = v ^ 2 by field_simp [hρb.ne', hτ],
      Real.sqrt_sq hv.le]
  refine ⟨hvb, by exact_mod_cast hws, ?_, ?_⟩
  · rw [SubwavelengthMedium.contrast_def]; dsimp [m]; push_cast; field_simp [hρb.ne', hτ]
  · rw [hvb]; dsimp [m]; push_cast; field_simp [hκb.ne', hρb.ne']
private lemma gauge_transfer_bridge {N : ℕ} {ℓ s γ v κb ρb : ℝ}
    (hℓ : 0 < ℓ) (hs : 0 < s) (hγ : γ ≠ 0) (hv : 0 < v) (hκb : 0 < κb) (hρb : 0 < ρb)
    {τ : ℝ} (hτ : τ ≠ 0) {μ : ℂ}
    (hw : ‖(τ : ℂ) ^ 2 * μ ^ 2 / ((κb / ρb : ℝ) : ℂ)‖ ≤ (γ * ρb) ^ 2 / 8) (uL : Fin N → ℂ) :
    let c := SubwavelengthChain.uniform N ℓ s hℓ hs
    let m : SubwavelengthMedium := ⟨v ^ 2 * ρb / τ ^ 2, κb, ρb / τ ^ 2, ρb, γ,
      div_pos (mul_pos (sq_pos_of_ne_zero hv.ne') hρb) (sq_pos_of_ne_zero hτ),
      hκb, div_pos hρb (sq_pos_of_ne_zero hτ), hρb⟩
    ∀ i : Fin N, subwavelengthTransferLeftSlope c m ((τ : ℂ) * μ) i uL =
        gaugeTransferLeftSlope N ℓ s γ v κb ρb τ μ i uL ∧
      subwavelengthTransferRightVal c m ((τ : ℂ) * μ) i uL =
        gaugeTransferRightVal N ℓ s γ v κb ρb τ μ i uL := by
  intro c m; obtain ⟨hvb, hm_ws, hm_ct, hm_w⟩ := uniform_medium_params (γ := γ) hv hκb hρb hτ μ
  have hfund := dampedFund_eq_dampedHelmholtzFund (mul_ne_zero hγ hρb.ne')
    (w := (τ : ℂ) ^ 2 * μ ^ 2 / ((Real.sqrt (κb / ρb) : ℝ) : ℂ) ^ 2) (by rw [hvb]; exact hw) ℓ
  have hrec : ∀ r : ℕ, (hr : r < N) →
      subwavelengthTransferLeftSlope c m ((τ : ℂ) * μ) ⟨r, hr⟩ uL =
        gaugeTransferLeftSlope N ℓ s γ v κb ρb τ μ ⟨r, hr⟩ uL ∧
      subwavelengthTransferRightVal c m ((τ : ℂ) * μ) ⟨r, hr⟩ uL =
        gaugeTransferRightVal N ℓ s γ v κb ρb τ μ ⟨r, hr⟩ uL := by
    intro r; induction r with
    | zero =>
      intro hr
      have hdL : subwavelengthTransferLeftSlope c m ((τ : ℂ) * μ) ⟨0, hr⟩ uL =
          gaugeTransferLeftSlope N ℓ s γ v κb ρb τ μ ⟨0, hr⟩ uL := by
        rw [subwavelengthTransferLeftSlope_zero _ _ _ _ rfl,
          gaugeTransferLeftSlope_zero _ _ _ _ _ _ _ _ _ rfl, hm_ws]
      exact ⟨hdL, by rw [subwavelengthTransferRightVal_apply, gaugeTransferRightVal_apply,
        SubwavelengthChain.uniform_length N ℓ s hℓ hs _, show m.γ * m.ρb = γ * ρb from rfl,
        hm_w, hfund.1, hfund.2.2, hm_ct, hdL]⟩
    | succ r ih =>
      intro hr
      have hdL : subwavelengthTransferLeftSlope c m ((τ : ℂ) * μ) ⟨r + 1, hr⟩ uL =
          gaugeTransferLeftSlope N ℓ s γ v κb ρb τ μ ⟨r + 1, hr⟩ uL := by
        rw [subwavelengthTransferLeftSlope_succ, gaugeTransferLeftSlope_succ, hm_ws,
          SubwavelengthChain.uniform_spacing N ℓ s hℓ hs _, (ih (by omega)).2]
      exact ⟨hdL, by rw [subwavelengthTransferRightVal_apply, gaugeTransferRightVal_apply,
        SubwavelengthChain.uniform_length N ℓ s hℓ hs _, show m.γ * m.ρb = γ * ρb from rfl,
        hm_w, hfund.1, hfund.2.2, hm_ct, hdL]⟩
  exact fun i ↦ hrec i.1 i.isLt

/-- Exact bridge equating `gaugeTransferField` to `subwavelengthTransferField` for the
uniform resonator chain and high-contrast medium whenever `0 < N`, `0 < ℓ, s, v, κb, ρb`,
`γ ≠ 0`, `τ ≠ 0`, and `‖w‖ ≤ (γ * ρb)^2 / 8`. -/
theorem gaugeTransferField_eq_subwavelengthTransferField {N : ℕ} (hN : 0 < N)
    {ℓ s γ v κb ρb : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) (hγ : γ ≠ 0) (hv : 0 < v)
    (hκb : 0 < κb) (hρb : 0 < ρb) {τ : ℝ} (hτ : τ ≠ 0) {μ : ℂ}
    (hw : ‖(τ : ℂ) ^ 2 * μ ^ 2 / ((κb / ρb : ℝ) : ℂ)‖ ≤ (γ * ρb) ^ 2 / 8)
    (uL : Fin N → ℂ) (x : ℝ) :
    let δ := τ ^ 2; let c := SubwavelengthChain.uniform N ℓ s hℓ hs
    let m : SubwavelengthMedium := ⟨v ^ 2 * ρb / δ, κb, ρb / δ, ρb, γ,
      div_pos (mul_pos (sq_pos_of_ne_zero hv.ne') hρb) (sq_pos_of_ne_zero hτ),
      hκb, div_pos hρb (sq_pos_of_ne_zero hτ), hρb⟩
    gaugeTransferField N ℓ s γ v κb ρb τ μ uL x =
      subwavelengthTransferField c m ((τ : ℂ) * μ) uL x := by
  intro δ c m; have _ := hN
  obtain ⟨hvb, hm_ws, hm_ct, hm_w⟩ := uniform_medium_params (γ := γ) hv hκb hρb hτ μ
  have hbridge := gauge_transfer_bridge hℓ hs hγ hv hκb hρb hτ hw uL
  have hfund (y : ℝ) := dampedFund_eq_dampedHelmholtzFund (mul_ne_zero hγ hρb.ne')
    (w := (τ : ℂ) ^ 2 * μ ^ 2 / ((Real.sqrt (κb / ρb) : ℝ) : ℂ) ^ 2) (by rw [hvb]; exact hw) y
  have hf1 : dampedFundOne (m.γ * m.ρb) (((τ : ℂ) * μ) ^ 2 / (m.κb : ℂ) * (m.ρb : ℂ)) =
      dampedHelmholtzFundOne (γ * ρb)
        ((τ : ℂ) ^ 2 * μ ^ 2 / ((Real.sqrt (κb / ρb) : ℝ) : ℂ) ^ 2) :=
    funext fun y ↦ by rw [show m.γ * m.ρb = γ * ρb from rfl, hm_w, (hfund y).2.2]
  have hf2 : dampedFundTwo (m.γ * m.ρb) (((τ : ℂ) * μ) ^ 2 / (m.κb : ℂ) * (m.ρb : ℂ)) =
      dampedHelmholtzFundTwo (γ * ρb)
        ((τ : ℂ) ^ 2 * μ ^ 2 / ((Real.sqrt (κb / ρb) : ℝ) : ℂ) ^ 2) :=
    funext fun y ↦ by rw [show m.γ * m.ρb = γ * ρb from rfl, hm_w, (hfund y).1]
  dsimp only [gaugeTransferField, subwavelengthTransferField]
  rw [show unifXL N ℓ s = c.xL from funext fun i ↦ (SubwavelengthChain.uniform_xL N ℓ s hℓ hs i
      ).symm, show unifXR N ℓ s = c.xR from funext fun i ↦ (SubwavelengthChain.uniform_xR N ℓ s
      hℓ hs i).symm, hf1, hf2, hm_ws, hm_ct, funext fun i ↦ (hbridge i).1,
    funext fun i ↦ (hbridge i).2]

/-- Exact resonance verification: when `gaugeTransferResidual ... τ μ uL = 0`,
`gaugeTransferField` solves `IsSubwavelengthResonance` for `ω = τ μ` and medium
`κ = v^2 ρ_b / τ^2`, `ρ = ρ_b / τ^2`. -/
theorem isSubwavelengthResonance_gaugeTransferField {N : ℕ} (hN : 0 < N)
    {ℓ s γ v κb ρb : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) (hγ : γ ≠ 0) (hv : 0 < v)
    (hκb : 0 < κb) (hρb : 0 < ρb) {τ : ℝ} (hτ : 0 < τ) {μ : ℂ}
    (hsinc : PaperLib.Complex.sinc ((τ : ℂ) * μ / (v : ℂ) * (s : ℂ)) ≠ 0)
    (hw : ‖(τ : ℂ) ^ 2 * μ ^ 2 / ((κb / ρb : ℝ) : ℂ)‖ ≤ (γ * ρb) ^ 2 / 8)
    {uL : Fin N → ℂ} (hres : gaugeTransferResidual N ℓ s γ v κb ρb τ μ uL = 0) :
    let δ := τ ^ 2; let c := SubwavelengthChain.uniform N ℓ s hℓ hs
    let m : SubwavelengthMedium := ⟨v ^ 2 * ρb / δ, κb, ρb / δ, ρb, γ,
      div_pos (mul_pos (sq_pos_of_ne_zero (ne_of_gt hv)) hρb) (sq_pos_of_ne_zero hτ.ne'),
      hκb, div_pos hρb (sq_pos_of_ne_zero hτ.ne'), hρb⟩
    IsSubwavelengthResonance c m ((τ : ℂ) * μ) (gaugeTransferField N ℓ s γ v κb ρb τ μ uL) := by
  intro δ c m; have hγρ : γ * ρb ≠ 0 := mul_ne_zero hγ hρb.ne'
  rw [show gaugeTransferField N ℓ s γ v κb ρb τ μ uL =
      subwavelengthTransferField c m ((τ : ℂ) * μ) uL from funext fun x ↦
    gaugeTransferField_eq_subwavelengthTransferField hN hℓ hs hγ hv hκb hρb hτ.ne' hw uL x]
  obtain ⟨hvb, hm_ws, hm_ct, hm_w⟩ := uniform_medium_params (γ := γ) hv hκb hρb hτ.ne' μ
  have hfund := dampedFund_eq_dampedHelmholtzFund hγρ
    (w := (τ : ℂ) ^ 2 * μ ^ 2 / ((Real.sqrt (κb / ρb) : ℝ) : ℂ) ^ 2) (by rw [hvb]; exact hw) ℓ
  have hbridge := gauge_transfer_bridge hℓ hs hγ hv hκb hρb hτ.ne' hw uL
  have hres' : subwavelengthTransferResidual c m ((τ : ℂ) * μ) uL = 0 := by
    ext i; have hRes_i := congrFun hres i; rw [gaugeTransferResidual_apply_eq] at hRes_i
    have hscale : (((γ * ρb : ℝ) : ℂ) / (1 - Complex.exp (-((γ * ρb : ℝ) : ℂ) * (ℓ : ℂ)))) ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr hγρ) (by exact_mod_cast (sub_ne_zero.mpr fun h ↦
        mul_ne_zero hγρ hℓ.ne' (by linarith [Real.exp_injective (h.symm.trans Real.exp_zero.symm)])
        : (1 - Real.exp (-(γ * ρb) * ℓ) : ℝ) ≠ 0))
    push_cast at hscale hRes_i; rw [subwavelengthTransferResidual_apply_eq]
    convert (mul_eq_zero.mp hRes_i).resolve_left hscale using 1; dsimp only
    rw [hm_ws, show m.γ * m.ρb = γ * ρb from rfl, SubwavelengthChain.uniform_length, hm_w,
      hfund.1, hfund.2.1, hm_ct, (hbridge i).1, (hbridge i).2, hvb]
    have htau : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    split_ifs <;> (try simp only [c, SubwavelengthChain.uniform_spacing]) <;>
      field_simp [pow_ne_zero 2 htau, hκb.ne', hρb.ne']
  exact isSubwavelengthResonance_subwavelengthTransferField hN c m ((τ : ℂ) * μ)
    (fun g ↦ by rwa [hm_ws, SubwavelengthChain.uniform_spacing N ℓ s hℓ hs g]) hres'

private lemma norm_k_real_mul (v τ : ℝ) (hv : 0 < v) (μ : ℂ) (t : ℝ) :
    ‖((τ : ℂ) * μ / (v : ℂ)) * (t : ℂ)‖ = |τ| * ‖μ‖ / v * |t| := by simp [abs_of_pos hv]
private lemma norm_sign_k_real_mul (σ : ℂ) (hσ : ‖σ‖ = 1) (v τ : ℝ) (hv : 0 < v) (μ : ℂ)
    (t : ℝ) : ‖σ * ((τ : ℂ) * μ / (v : ℂ)) * (t : ℂ)‖ = |τ| * ‖μ‖ / v * |t| := by
  rw [mul_assoc, norm_mul, hσ, one_mul, norm_k_real_mul v τ hv μ t]
private lemma x_partition_uniform {N : ℕ} (c : SubwavelengthChain N) (hN : 0 < N) (x : ℝ)
    (hx0 : ¬ x ≤ c.xL ⟨0, hN⟩) (hxN : ¬ c.xR ⟨N - 1, by omega⟩ ≤ x) :
    (∃ i : Fin N, x ∈ Set.Icc (c.xL i) (c.xR i)) ∨
      (∃ g : Fin (N - 1), x ∈ Set.Icc (c.xR ⟨g.1, by omega⟩) (c.xL ⟨g.1 + 1, by omega⟩)) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ c.xL k ≤ x
  have hSne : S.Nonempty := ⟨⟨0, hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_ge hx0⟩⟩
  let k := S.max' hSne; have hk_le : c.xL k ≤ x := (Finset.mem_filter.mp (S.max'_mem hSne)).2
  by_cases hkxR : x ≤ c.xR k
  · exact Or.inl ⟨k, hk_le, hkxR⟩
  · have hk_lt_N : k.1 + 1 < N := by
      by_contra hge
      have hk_eq : k = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := Fin.ext (Nat.le_antisymm
        (Nat.le_sub_one_of_lt k.isLt) (Nat.sub_le_of_le_add (not_lt.mp hge)))
      rw [hk_eq] at hkxR; exact hxN (le_of_not_ge hkxR)
    exact Or.inr ⟨⟨k.1, by omega⟩, le_of_not_ge hkxR, le_of_lt (lt_of_not_ge fun hm ↦
      absurd (Finset.le_max' S ⟨k.1 + 1, hk_lt_N⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
        (not_le.mpr (Fin.lt_def.mpr (Nat.lt_succ_self k.1))))⟩
private lemma gap_sinc_kernel_bound {s v M τ₀ τ t : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hτ : |τ| ≤ τ₀) {μ : ℂ} (hμ : ‖μ‖ ≤ M) (hks : ‖((τ : ℂ) * μ / (v : ℂ)) * (s : ℂ)‖ ≤ 1 / 2)
    (ht : t ∈ Set.Icc 0 s) : let k : ℂ := (τ : ℂ) * μ / (v : ℂ); let ks : ℂ := k * (s : ℂ)
    ‖((t : ℂ) * PaperLib.Complex.sinc (k * (t : ℂ)) / ((s : ℂ) * PaperLib.Complex.sinc ks))‖ ≤ 4 ∧
    ‖((t : ℂ) * PaperLib.Complex.sinc (k * (t : ℂ)) / ((s : ℂ) * PaperLib.Complex.sinc ks)) -
      ((t / s : ℝ) : ℂ)‖ ≤ (8 / 9 * (M * s / v) ^ 2 * τ₀) * |τ| := by
  dsimp only; set k : ℂ := (τ : ℂ) * μ / (v : ℂ); set ks : ℂ := k * (s : ℂ)
  have hM0 : 0 ≤ M := (norm_nonneg μ).trans hμ
  have ht_abs : |t| ≤ s := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hkt_le : ‖k * (t : ℂ)‖ ≤ |τ| * M * s / v := by
    rw [norm_k_real_mul v τ hv μ t]; exact ((by gcongr : _ ≤ |τ| * M / v * s)).trans_eq (by ring)
  have hks_le : ‖ks‖ ≤ |τ| * M * s / v := by
    dsimp [ks, k]; rw [norm_k_real_mul v τ hv μ s, abs_of_pos hs]
    exact ((by gcongr : _ ≤ |τ| * M / v * s)).trans_eq (by ring)
  have hkt : ‖k * (t : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ht_abs (norm_nonneg _)).trans (by rwa [show ‖k‖ * s = ‖ks‖ by
      dsimp [ks]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]])
  have hb_kt := sinc_ball_bounds hkt; have hb_ks := sinc_ball_bounds hks
  have hts : |t / s| ≤ 1 := by
    rw [abs_div, abs_of_nonneg ht.1, abs_of_pos hs, div_le_one hs]; exact ht.2
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'; refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv, show (t : ℂ) * PaperLib.Complex.sinc (k * (t : ℂ)) *
        ((s : ℂ) * PaperLib.Complex.sinc ks)⁻¹ = ((t : ℂ) / (s : ℂ)) * (PaperLib.Complex.sinc
          (k * (t : ℂ)) * (PaperLib.Complex.sinc ks)⁻¹) by ring, norm_mul, norm_mul, norm_inv,
      norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_div]
    exact (mul_le_mul hts (mul_le_mul hb_kt.2.1 (inv_anti₀ (by norm_num) hb_ks.1) (by positivity)
      (by norm_num)) (by positivity) zero_le_one).trans (by norm_num)
  · rw [show (t : ℂ) * PaperLib.Complex.sinc (k * (t : ℂ)) / ((s : ℂ) * PaperLib.Complex.sinc ks) -
        ((t / s : ℝ) : ℂ) = ((t / s : ℝ) : ℂ) * ((PaperLib.Complex.sinc (k * (t : ℂ)) -
          PaperLib.Complex.sinc ks) / PaperLib.Complex.sinc ks) by push_cast; field_simp [hsc,
            hb_ks.2.2], norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hnum : ‖PaperLib.Complex.sinc (k * (t : ℂ)) - PaperLib.Complex.sinc ks‖ ≤
        4 / 9 * (|τ| * M * s / v) ^ 2 := by
      rw [show PaperLib.Complex.sinc (k * (t : ℂ)) - PaperLib.Complex.sinc ks =
        (PaperLib.Complex.sinc (k * (t : ℂ)) - 1) - (PaperLib.Complex.sinc ks - 1) by ring]
      exact (norm_sub_le _ _).trans ((add_le_add ((norm_sinc_sub_one_le hkt).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hkt_le 2) (by norm_num)))
        ((norm_sinc_sub_one_le hks).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hks_le 2) (by norm_num)))).trans_eq (by ring))
    exact (mul_le_mul hts (div_le_div₀ (by positivity) hnum (by norm_num) hb_ks.1) (by positivity)
      zero_le_one).trans (by rw [show (1 : ℝ) * ((4 / 9 * (|τ| * M * s / v) ^ 2) / (1 / 2)) =
        8 / 9 * (M * s / v) ^ 2 * |τ| * |τ| by ring]; gcongr)

/-- Uniform `O(|τ| * ‖uL‖)` spatial approximation on compact intervals `[-R, R]` comparing
`gaugeTransferField` to the exterior harmonic linear combination `∑ j, uL j * V_j(x)`. -/
theorem norm_gaugeTransferField_sub_exteriorBasis_le {N : ℕ} (hN : 0 < N)
    {ℓ s γ v κb ρb M R : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) (hγ : γ ≠ 0) (hv : 0 < v)
    (hκb : 0 < κb) (hρb : 0 < ρb) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ (τ₀ C : ℝ), 0 < τ₀ ∧ 0 ≤ C ∧
      ∀ {τ : ℝ} {μ : ℂ} (uL : Fin N → ℂ), |τ| ≤ τ₀ → ‖μ‖ ≤ M → ∀ x ∈ Set.Icc (-R) R,
        ‖gaugeTransferField N ℓ s γ v κb ρb τ μ uL x - ∑ j : Fin N, uL j *
          (exteriorBasis (SubwavelengthChain.uniform N ℓ s hℓ hs) j x : ℂ)‖ ≤ C * |τ| * ‖uL‖ := by
  have hγρ : γ * ρb ≠ 0 := mul_ne_zero hγ hρb.ne'
  obtain ⟨τ₁, Bd, Ku, _, hτ₁_pos, _, hKu_nn, _, hks₁, hw₁, hstep, _⟩ :=
    gaugeTransferResidual_error_bounds N hℓ hs hγ hv hκb hρb hM
  obtain ⟨Bφ, hBφ_nn, hφ_bd⟩ := norm_dampedHelmholtzFund_le hγρ hℓ.le
  let τ₀ : ℝ := min τ₁ (v / ((M + 1) * (R + 1)))
  have hτ₀_pos : 0 < τ₀ := lt_min hτ₁_pos (by positivity); have hτ₀_le : τ₀ ≤ τ₁ := min_le_left _ _
  have hw₀ : τ₀ ^ 2 * M ^ 2 / (κb / ρb) ≤ (γ * ρb) ^ 2 / 8 := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by nlinarith [hτ₀_pos.le]) (sq_nonneg M))
    (div_pos hκb hρb).le).trans hw₁
  let C_extL : ℝ := 2 * M * R / v; let C_extR : ℝ := Ku + (1 + Ku * τ₀) * C_extL
  let C_res : ℝ := Bφ * ℓ * M ^ 2 / (κb / ρb) * τ₀ + Bφ * Bd * τ₀
  let C_gap : ℝ := 4 * Ku + 16 / 9 * (M * s / v) ^ 2 * τ₀
  let C : ℝ := max C_extL (max C_extR (max C_res C_gap))
  refine ⟨τ₀, C, hτ₀_pos, le_max_of_le_left (by positivity), fun {τ μ} uL hτ hμ x hx ↦ ?_⟩
  have hτ_le₁ : |τ| ≤ τ₁ := hτ.trans hτ₀_le
  have hks : ‖(τ : ℂ) * μ / (v : ℂ) * (s : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_k_real_mul v τ hv μ s, abs_of_pos hs, div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hτ hμ
      (norm_nonneg _) hτ₀_pos.le) hs.le) hv.le).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ₀_le hM) hs.le) hv.le).trans hks₁)
  have hvb_sq := sqrt_div_sq_cast hκb.le hρb.le
  have hkR : |τ| * M / v * R ≤ 1 := by
    have h1 : τ₀ ≤ v / ((M + 1) * (R + 1)) := min_le_right _ _
    calc |τ| * M / v * R
        ≤ (v / ((M + 1) * (R + 1))) * (M + 1) / v * (R + 1) := by
          gcongr
          exacts [hτ.trans h1, le_add_of_nonneg_right zero_le_one,
            le_add_of_nonneg_right zero_le_one]
      _ = 1 := by field_simp [hv.ne', show M + 1 ≠ 0 by linarith, show R + 1 ≠ 0 by linarith]
  have hw_u : ‖(τ : ℂ) ^ 2 * μ ^ 2 / ((κb / ρb : ℝ) : ℂ)‖ ≤ (γ * ρb) ^ 2 / 8 := by
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hκb hρb)]
    exact (div_le_div_of_nonneg_right (mul_le_mul (by nlinarith [abs_nonneg τ])
      (pow_le_pow_left₀ (norm_nonneg _) hμ 2) (by positivity) (by positivity))
      (div_pos hκb hρb).le).trans hw₀
  have hmono := strictMono_unifNodes (N := N) hℓ hs
  have hmatch := unif_match hN hℓ hs hγρ hκb hρb (sinc_ball_bounds hks).2.2 hw_u uL
  set c := SubwavelengthChain.uniform N ℓ s hℓ hs
  by_cases hx0 : x ≤ c.xL ⟨0, hN⟩
  · have hsum_eq : ∑ j : Fin N, uL j * (exteriorBasis c j x : ℂ) = uL ⟨0, hN⟩ := by
      simp_rw [exteriorBasis_apply_le_first c hN _ hx0]; rw [Finset.sum_eq_single ⟨0, hN⟩]
      exacts [by simp, fun j _ hj ↦ by simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)],
        fun h ↦ absurd (Finset.mem_univ _) h]
    dsimp only [gaugeTransferField]; rw [tField_eq_left hN (unifXL N ℓ s) (unifXR N ℓ s) _ _ _ _ _
      _ _ (by simpa [c, unifXL] using hx0), hsum_eq]; dsimp [tLeftPiece, unifXL]; simp only [
      Nat.cast_zero, zero_mul, sub_zero]
    have hkn := norm_sign_k_real_mul (-Complex.I) (by simp) v τ hv μ x
    have hkn_bd : |τ| * ‖μ‖ / v * |x| ≤ |τ| * M / v * R := by gcongr; exact abs_le.mpr ⟨hx.1, hx.2⟩
    have hexp : ‖Complex.exp (-Complex.I * ((τ : ℂ) * μ / (v : ℂ)) * (x : ℂ)) - 1‖ ≤
        2 * (|τ| * M / v * R) := (Complex.norm_exp_sub_one_le
      (by rw [hkn]; exact hkn_bd.trans hkR)).trans (by rw [hkn]; gcongr)
    rw [show uL ⟨0, hN⟩ * Complex.exp (-Complex.I * ((τ : ℂ) * μ / (v : ℂ)) * (x : ℂ)) -
        uL ⟨0, hN⟩ = uL ⟨0, hN⟩ * (Complex.exp (-Complex.I * ((τ : ℂ) * μ / (v : ℂ)) *
        (x : ℂ)) - 1) by ring, norm_mul]
    exact (mul_le_mul (norm_le_pi_norm uL ⟨0, hN⟩) hexp (norm_nonneg _) (norm_nonneg _)).trans
      (by rw [show ‖uL‖ * (2 * (|τ| * M / v * R)) = C_extL * |τ| * ‖uL‖ by dsimp [C_extL]; ring]
          gcongr; exact le_max_left _ _)
  · let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    by_cases hxN : c.xR iLast ≤ x
    · have hsum_eq : ∑ j : Fin N, uL j * (exteriorBasis c j x : ℂ) = uL iLast := by
        simp_rw [exteriorBasis_apply_last_le c hN _ hxN]; rw [Finset.sum_eq_single iLast]
        exacts [by simp [iLast, show N - 1 + 1 = N by omega], fun j _ hj ↦ by
          simp [show j.1 + 1 ≠ N from fun h ↦ hj (Fin.ext (by dsimp [iLast]; omega))],
          fun h ↦ absurd (Finset.mem_univ _) h]
      dsimp only [gaugeTransferField]; rw [tField_eq_right hN _ _ _ _ _ _ _ hmono hmatch
        (by simpa [c, iLast, unifXR] using hxN), hsum_eq]
      dsimp [tRightPiece, unifXR]; set xRf : ℝ := ((N - 1 : ℕ) : ℝ) * (ℓ + s) + ℓ
      set uRf := gaugeTransferRightVal N ℓ s γ v κb ρb τ μ iLast uL
      have hdiff_abs : |x - xRf| ≤ R := by
        rw [abs_of_nonneg (sub_nonneg.mpr (by simpa [c, iLast, xRf] using hxN))]
        linarith [hx.2, show (0 : ℝ) ≤ xRf by dsimp [xRf]; positivity]
      have hkn := norm_sign_k_real_mul Complex.I (by simp) v τ hv μ (x - xRf)
      have hkn_bd : |τ| * ‖μ‖ / v * |x - xRf| ≤ |τ| * M / v * R := by gcongr
      have hexp : ‖Complex.exp (Complex.I * ((τ : ℂ) * μ / (v : ℂ)) *
          ((x - xRf : ℝ) : ℂ)) - 1‖ ≤ 2 * (|τ| * M / v * R) := (Complex.norm_exp_sub_one_le
        (by rw [hkn]; exact hkn_bd.trans hkR)).trans (by rw [hkn]; gcongr)
      have huR_diff : ‖uRf - uL iLast‖ ≤ Ku * |τ| * ‖uL‖ := (hstep iLast uL hτ_le₁ hμ).2
      have huR_norm : ‖uRf‖ ≤ (1 + Ku * τ₀) * ‖uL‖ := ((norm_add_le (uL iLast)
        (uRf - uL iLast)).trans' (by rw [add_sub_cancel])).trans ((add_le_add (norm_le_pi_norm uL _)
          (huR_diff.trans (by gcongr : Ku * |τ| * ‖uL‖ ≤ Ku * τ₀ * ‖uL‖))).trans_eq (by ring))
      have hpart1 : ‖uRf * (Complex.exp (Complex.I * ((τ : ℂ) * μ / (v : ℂ)) *
          ((x - xRf : ℝ) : ℂ)) - 1)‖ ≤ (1 + Ku * τ₀) * C_extL * |τ| * ‖uL‖ := by
        rw [norm_mul]; exact (mul_le_mul huR_norm hexp (norm_nonneg _) (by positivity)).trans
          (le_of_eq (by dsimp [C_extL]; ring))
      rw [show uRf * Complex.exp (Complex.I * ((τ : ℂ) * μ / (v : ℂ)) * ((x - xRf : ℝ) : ℂ)) -
          uL iLast = uRf * (Complex.exp (Complex.I * ((τ : ℂ) * μ / (v : ℂ)) *
            ((x - xRf : ℝ) : ℂ)) - 1) + (uRf - uL iLast) by ring]
      refine (norm_add_le _ _).trans ((add_le_add hpart1 huR_diff).trans ?_)
      rw [show (1 + Ku * τ₀) * C_extL * |τ| * ‖uL‖ + Ku * |τ| * ‖uL‖ = C_extR * |τ| * ‖uL‖ by
        dsimp [C_extR]; ring]; gcongr; exact le_max_of_le_right (le_max_left _ _)
    · rcases x_partition_uniform c hN x hx0 hxN with ⟨i, hres⟩ | ⟨g, hgap⟩
      · have hsum_eq : ∑ j : Fin N, uL j * (exteriorBasis c j x : ℂ) = uL i := by
          simp_rw [exteriorBasis_apply_mem_Icc c i _ hres]; simp [apply_ite]
        dsimp only [gaugeTransferField]; rw [tField_eq_res hN _ _ _ _ _ _ _ hmono hmatch i
          (by simpa [c, unifXL, unifXR] using hres), hsum_eq]; dsimp [tResPiece, unifXL]
        set w : ℂ := (τ : ℂ) ^ 2 * μ ^ 2 / ((Real.sqrt (κb / ρb) : ℝ) : ℂ) ^ 2
        have hw' : ‖w‖ ≤ (γ * ρb) ^ 2 / 8 := by dsimp [w]; rwa [hvb_sq]
        have hw_bd : ‖w‖ ≤ (τ₀ * M ^ 2 / (κb / ρb)) * |τ| :=
          (by dsimp [w]; rw [hvb_sq, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hκb hρb)]
              gcongr : ‖w‖ ≤ |τ| ^ 2 * M ^ 2 / (κb / ρb)).trans (by
            rw [show |τ| ^ 2 * M ^ 2 / (κb / ρb) = (|τ| * M ^ 2 / (κb / ρb)) * |τ| by ring]; gcongr)
        set t : ℝ := x - (i.1 : ℝ) * (ℓ + s)
        have ht_mem : t ∈ Set.Icc 0 ℓ :=
          ⟨by linarith [(show (i.1 : ℝ) * (ℓ + s) ≤ x by simpa [c] using hres.1)],
           by linarith [(show x ≤ (i.1 : ℝ) * (ℓ + s) + ℓ by simpa [c] using hres.2)]⟩
        have hmvt : ‖dampedHelmholtzFundOne (γ * ρb) w t - dampedHelmholtzFundOne (γ * ρb) w 0‖ ≤
            (τ₀ * M ^ 2 / (κb / ρb)) * |τ| * Bφ * (t - 0) :=
          norm_image_sub_le_of_norm_deriv_right_le_segment (b := ℓ) (fun r _ ↦
              (hasDerivAt_dampedHelmholtzFund hγρ hw' r).2.2.1.continuousAt.continuousWithinAt)
            (fun r _ ↦ (hasDerivAt_dampedHelmholtzFund hγρ hw' r).2.2.1.hasDerivWithinAt)
            (fun r hr_mem ↦ by
              rw [neg_mul, norm_neg, norm_mul]
              exact mul_le_mul hw_bd (hφ_bd hw' (abs_le.mpr
                ⟨(neg_nonpos.mpr hℓ.le).trans hr_mem.1, hr_mem.2.le⟩)).1
                (norm_nonneg _) (by positivity))
            t ht_mem
        rw [(dampedHelmholtzFund_zero_right hγρ hw').2.2, sub_zero] at hmvt
        have hphi1_sub : ‖dampedHelmholtzFundOne (γ * ρb) w t - 1‖ ≤
            (Bφ * ℓ * M ^ 2 / (κb / ρb) * τ₀) * |τ| := hmvt.trans
          ((mul_le_mul_of_nonneg_left ht_mem.2 (by positivity)).trans (le_of_eq (by ring)))
        have hterm1 : ‖uL i * (dampedHelmholtzFundOne (γ * ρb) w t - 1)‖ ≤
            ‖uL‖ * ((Bφ * ℓ * M ^ 2 / (κb / ρb) * τ₀) * |τ|) := by
          rw [norm_mul]; exact mul_le_mul (norm_le_pi_norm uL i) hphi1_sub (norm_nonneg _)
            (norm_nonneg _)
        have hterm2 : ‖((τ : ℂ) ^ 2 * gaugeTransferLeftSlope N ℓ s γ v κb ρb τ μ i uL) *
            dampedHelmholtzFundTwo (γ * ρb) w t‖ ≤ ((τ₀ * |τ|) * (Bd * ‖uL‖)) * Bφ := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (mul_le_mul (by nlinarith [abs_nonneg τ]) (hstep i uL hτ_le₁ hμ).1
            (norm_nonneg _) (by positivity)) (hφ_bd hw' (abs_le.mpr ⟨by linarith [ht_mem.1],
            ht_mem.2⟩)).1 (norm_nonneg _) (by positivity)
        rw [show uL i * dampedHelmholtzFundOne (γ * ρb) w t + ((τ : ℂ) ^ 2 *
            gaugeTransferLeftSlope N ℓ s γ v κb ρb τ μ i uL) *
            dampedHelmholtzFundTwo (γ * ρb) w t - uL i =
          uL i * (dampedHelmholtzFundOne (γ * ρb) w t - 1) + ((τ : ℂ) ^ 2 *
            gaugeTransferLeftSlope N ℓ s γ v κb ρb τ μ i uL) *
            dampedHelmholtzFundTwo (γ * ρb) w t by ring]
        refine (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans ?_)
        rw [show ‖uL‖ * ((Bφ * ℓ * M ^ 2 / (κb / ρb) * τ₀) * |τ|) +
            ((τ₀ * |τ|) * (Bd * ‖uL‖)) * Bφ = C_res * |τ| * ‖uL‖ by dsimp [C_res]; ring]
        gcongr; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      · set g0 : Fin N := ⟨g.1, by omega⟩; set g1 : Fin N := ⟨g.1 + 1, by omega⟩
        have hsum_eq : ∑ j : Fin N, uL j * (exteriorBasis c j x : ℂ) =
            uL g1 * (((x - c.xR g0) / s : ℝ) : ℂ) + uL g0 * (((c.xL g1 - x) / s : ℝ) : ℂ) := by
          simp_rw [exteriorBasis_apply_mem_gap c g _ hgap]
          simp only [c, SubwavelengthChain.uniform_spacing]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ g1),
            Finset.sum_eq_single_of_mem g0 (Finset.mem_erase.mpr
              ⟨Fin.ne_of_val_ne (by dsimp [g0, g1]; omega), Finset.mem_univ _⟩)]
          · simp only [g1, g0, ↓reduceIte, show g0.1 ≠ g.1 + 1 by dsimp [g0]; omega]
          · intro j hjmem hjne; simp [show j.1 ≠ g.1 + 1 from fun h ↦ (Finset.mem_erase.mp
                hjmem).1 (Fin.ext (by dsimp [g1]; omega)),
              show j.1 ≠ g.1 from fun h ↦ hjne (Fin.ext (by dsimp [g0]; omega))]
        dsimp only [gaugeTransferField]; rw [tField_eq_gap hN _ _ _ _ _ _ _ hmono hmatch g
          (by simpa [c, g0, g1, unifXL, unifXR] using hgap), hsum_eq]
        dsimp [tGapPiece, unifXL, unifXR]; set k : ℂ := (τ : ℂ) * μ / (v : ℂ)
        set ks : ℂ := k * (s : ℂ); set uR := gaugeTransferRightVal N ℓ s γ v κb ρb τ μ g0 uL
        set xR : ℝ := (g.1 : ℝ) * (ℓ + s) + ℓ; set xLn : ℝ := ((g.1 + 1 : ℕ) : ℝ) * (ℓ + s)
        have hlen : xLn - xR = s := by dsimp [xLn, xR]; push_cast; ring
        have hxR_le : xR ≤ x := by simpa [c, g0, xR] using hgap.1
        have hx_le_xLn : x ≤ xLn := by simpa [c, g1, xLn] using hgap.2
        have hk1 := gap_sinc_kernel_bound (t := xLn - x) hs hv hτ hμ hks
          ⟨sub_nonneg.mpr hx_le_xLn, by linarith⟩
        have hk0 := gap_sinc_kernel_bound (t := x - xR) hs hv hτ hμ hks
          ⟨sub_nonneg.mpr hxR_le, by linarith⟩
        rw [hlen, show c.xR g0 = xR by simp [c, g0, xR], show c.xL g1 = xLn by simp [c, g1, xLn]]
        set K1 := ((xLn - x : ℝ) : ℂ) * PaperLib.Complex.sinc (k * ((xLn - x : ℝ) : ℂ)) /
          ((s : ℂ) * PaperLib.Complex.sinc ks)
        set K0 := ((x - xR : ℝ) : ℂ) * PaperLib.Complex.sinc (k * ((x - xR : ℝ) : ℂ)) /
          ((s : ℂ) * PaperLib.Complex.sinc ks)
        rw [show (uR * K1 + uL g1 * K0) - (uL g1 * (((x - xR) / s : ℝ) : ℂ) + uL g0 *
            (((xLn - x) / s : ℝ) : ℂ)) = (uR - uL g0) * K1 + uL g0 * (K1 - (((xLn - x) / s : ℝ) :
            ℂ)) + uL g1 * (K0 - (((x - xR) / s : ℝ) : ℂ)) by ring]
        refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
        have hg1 : ‖(uR - uL g0) * K1‖ ≤ (Ku * |τ| * ‖uL‖) * 4 := by
          rw [norm_mul]; exact mul_le_mul (hstep g0 uL hτ_le₁ hμ).2 hk1.1 (norm_nonneg _)
            (by positivity)
        have hg2 : ‖uL g0 * (K1 - (((xLn - x) / s : ℝ) : ℂ))‖ ≤
            ‖uL‖ * (8 / 9 * (M * s / v) ^ 2 * τ₀ * |τ|) := by
          rw [norm_mul]; exact mul_le_mul (norm_le_pi_norm uL g0) hk1.2 (norm_nonneg _)
            (norm_nonneg _)
        have hg3 : ‖uL g1 * (K0 - (((x - xR) / s : ℝ) : ℂ))‖ ≤
            ‖uL‖ * (8 / 9 * (M * s / v) ^ 2 * τ₀ * |τ|) := by
          rw [norm_mul]; exact mul_le_mul (norm_le_pi_norm uL g1) hk0.2 (norm_nonneg _)
            (norm_nonneg _)
        trans (Ku * |τ| * ‖uL‖) * 4 + ‖uL‖ * (8 / 9 * (M * s / v) ^ 2 * τ₀ * |τ|) +
          ‖uL‖ * (8 / 9 * (M * s / v) ^ 2 * τ₀ * |τ|)
        · exact add_le_add (add_le_add hg1 hg2) hg3
        · rw [show (Ku * |τ| * ‖uL‖) * 4 + ‖uL‖ * (8 / 9 * (M * s / v) ^ 2 * τ₀ * |τ|) +
              ‖uL‖ * (8 / 9 * (M * s / v) ^ 2 * τ₀ * |τ|) = C_gap * |τ| * ‖uL‖ by
            dsimp [C_gap]; ring]
          gcongr; exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
end UniformTauAsymptotics
end PaperLib.Analysis.ODE
