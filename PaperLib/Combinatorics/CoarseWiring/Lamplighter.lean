module

public import PaperLib.Combinatorics.CoarseWiring.DiestelLeader
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic-Volume Coarse Wirings into the Lamplighter Group and $\mathrm{DL}(2, 2)$

This module re-exports the canonical lamplighter Cayley graphs, horocyclic binary tree,
Diestel--Leader graph $\mathrm{DL}(2, 2)$, and Woess's isomorphism from
`PaperLib.Combinatorics.CoarseWiring.DiestelLeader`, and proves the Barrett--Hume
logarithmic-volume coarse $2d$-wiring theorems for finite graphs of bounded maximum degree into
$\mathbb{Z}_2 \wr \mathbb{Z}$ (both standard and switch-move Cayley graphs) and
$\mathrm{DL}(2, 2)$.

## Main declarations

- `SimpleGraph.exists_coarse_wiring_lamplighterStandard`: quantitative coarse $2d$-wiring into
  the 3-regular standard Cayley graph $Y_{\mathrm{LL}}$ with
  $\mathrm{diam}(f) \le 6\lceil \log_2 n \rceil$ and
  $\mathrm{vol}(f) \le \max(1, d n (3\lceil \log_2 n \rceil + 1/2))$.
- `SimpleGraph.exists_coarse_wiring_lamplighterSwitchMove`: quantitative coarse $2d$-wiring into
  the 4-regular switch-move Cayley graph with $\mathrm{diam}(f) \le 4(\lceil \log_2 n \rceil + 1)$
  and $\mathrm{vol}(f) \le \max(1, d n (2\lceil \log_2 n \rceil + 3/2))$.
- `SimpleGraph.exists_coarse_wiring_diestelLeaderTwo`: quantitative coarse $2d$-wiring into
  $\mathrm{DL}(2, 2)$ via Woess's isomorphism.
- `SimpleGraph.exists_coarse_wiring_lamplighter_log`,
  `SimpleGraph.exists_coarse_wiring_diestelLeaderTwo_log`: asymptotic
  $O(\ln(1 + n))$ diameter and $O(n \ln(1 + n))$ volume coarse $2d$-wirings.
- `SimpleGraph.exists_coarse_wiring_completeGraph_fin3_diestelLeaderTwo`,
  `SimpleGraph.not_exists_coarse_wiring_zero_diestelLeaderTwo`: concrete `[Nontrivial]` and
  degree-sharpness witnesses.
-/

@[expose] public section

open Set

namespace SimpleGraph

/-! ### 1. Finite-Window Lamp Configurations and Unified Sweeps -/

private abbrev lampOne : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)

private lemma lampOne_ne_one : lampOne ≠ (1 : Multiplicative (ZMod 2)) := by decide

private lemma lampOne_mul_self : lampOne * lampOne = 1 := by
  change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; decide

private lemma mult_zmod2_eq_one_or_lampOne (a : Multiplicative (ZMod 2)) :
    a = 1 ∨ a = lampOne := by
  have hx : Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 1 := by
    generalize Multiplicative.toAdd a = x; fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hx with h | h
  · left; simpa using congrArg Multiplicative.ofAdd h
  · right; simpa using congrArg Multiplicative.ofAdd h

private lemma mul_adj_std {g s : LamplighterGroup} (hs : s ∈ lamplighterStandardGenSet) :
    lamplighterStandardCayleyGraph.Adj g (g * s) := by
  rw [lamplighterStandardCayleyGraph_adj, inv_mul_cancel_left]; exact hs

private lemma mul_adj_swm {g s : LamplighterGroup} (hs : s ∈ lamplighterSwitchMoveGenSet) :
    lamplighterSwitchMoveCayleyGraph.Adj g (g * s) := by
  rw [lamplighterSwitchMoveCayleyGraph_adj, inv_mul_cancel_left]; exact hs

private def lampConfig (m : ℕ) (b : ℕ → Bool) (p : ℕ) : LamplighterGroup :=
  let f : Multiplicative ℤ → Multiplicative (ZMod 2) := fun z ↦
    let idx := Multiplicative.toAdd z
    if 0 ≤ idx ∧ idx < (m : ℤ) then if b idx.toNat then lampOne else 1 else 1
  have hfin : (Function.mulSupport f).Finite := by
    have hsub : Function.mulSupport f ⊆
        (fun s : ℕ ↦ Multiplicative.ofAdd (s : ℤ)) '' ((Finset.range m : Finset ℕ) : Set ℕ) := by
      intro z hz; change f z ≠ 1 at hz
      have hbd : 0 ≤ Multiplicative.toAdd z ∧ Multiplicative.toAdd z < (m : ℤ) := by
        by_contra hnot; exact hz (by simp [f, hnot])
      refine ⟨(Multiplicative.toAdd z).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
        ?_⟩
      apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd]; omega
    exact ((Finset.range m).finite_toSet.image _).subset hsub
  ⟨⟨f, Subgroup.mem_restrictedPi.mpr hfin⟩, Multiplicative.ofAdd (p : ℤ)⟩

private lemma lampConfig_right (m : ℕ) (b : ℕ → Bool) (p : ℕ) :
    Multiplicative.toAdd (lampConfig m b p).right = (p : ℤ) := by simp [lampConfig]

private lemma lampConfig_left_of_lt {m : ℕ} (b : ℕ → Bool) (p s : ℕ) (hs : s < m) :
    ((lampConfig m b p).left : Multiplicative ℤ → Multiplicative (ZMod 2))
      (Multiplicative.ofAdd (s : ℤ)) = if b s then lampOne else 1 := by
  change (if 0 ≤ (s : ℤ) ∧ (s : ℤ) < (m : ℤ) then if b (s : ℤ).toNat then lampOne else 1 else 1) = _
  simp [Int.natCast_nonneg s, Int.ofNat_lt.mpr hs]

private lemma lampConfig_left_of_not_mem {m : ℕ} (b : ℕ → Bool) (p : ℕ) (z : Multiplicative ℤ)
    (hz : ¬ (0 ≤ Multiplicative.toAdd z ∧ Multiplicative.toAdd z < (m : ℤ))) :
    ((lampConfig m b p).left : Multiplicative ℤ → Multiplicative (ZMod 2)) z = 1 := by
  change (if 0 ≤ Multiplicative.toAdd z ∧ Multiplicative.toAdd z < (m : ℤ) then _ else 1) = 1
  simp [hz]

private lemma lampConfig_eq_of_agree {m : ℕ} {b₁ b₂ : ℕ → Bool} {p : ℕ}
    (h : ∀ s < m, b₁ s = b₂ s) : lampConfig m b₁ p = lampConfig m b₂ p := by
  refine SemidirectProduct.ext (RestrictedBase.ext fun z ↦ ?_) rfl
  by_cases hz : 0 ≤ Multiplicative.toAdd z ∧ Multiplicative.toAdd z < (m : ℤ)
  · change (if 0 ≤ Multiplicative.toAdd z ∧ Multiplicative.toAdd z < (m : ℤ) then
        if b₁ (Multiplicative.toAdd z).toNat then lampOne else 1 else 1) =
      if 0 ≤ Multiplicative.toAdd z ∧ Multiplicative.toAdd z < (m : ℤ) then
        if b₂ (Multiplicative.toAdd z).toNat then lampOne else 1 else 1
    have hlt : (Multiplicative.toAdd z).toNat < m := by omega
    simp [hz, h _ hlt]
  · rw [lampConfig_left_of_not_mem _ _ _ hz, lampConfig_left_of_not_mem _ _ _ hz]

private def setBit (b : ℕ → Bool) (q : ℕ) (val : Bool) : ℕ → Bool :=
  fun s ↦ if s = q then val else b s

private def doubleBits (k i : ℕ) : ℕ → Bool :=
  fun s ↦ if s < k then i.testBit s else i.testBit (s - k)

private def sweepBits (k i j t : ℕ) : ℕ → Bool :=
  fun s ↦ if s < t then doubleBits k j s else doubleBits k i s

private lemma lampConfig_mul_stepPos (m : ℕ) (b : ℕ → Bool) (p : ℕ) :
    lampConfig m b p * lamplighterStepPos = lampConfig m b (p + 1) := by
  refine SemidirectProduct.ext (RestrictedBase.ext fun z ↦ ?_)
    (Multiplicative.toAdd.injective (by simp [lampConfig]))
  rw [RestrictedWreathProduct.mul_left_apply]; simp; rfl

private lemma lampConfig_mul_stepNeg (m : ℕ) (b : ℕ → Bool) (p : ℕ) :
    lampConfig m b (p + 1) * lamplighterStepNeg = lampConfig m b p := by
  rw [← lampConfig_mul_stepPos, mul_assoc, ← lamplighterStepPos_inv, mul_inv_cancel, mul_one]

private lemma lampConfig_mul_switch {m : ℕ} (b : ℕ → Bool) {p : ℕ} (hp : p < m) :
    lampConfig m b p * lamplighterSwitch = lampConfig m (setBit b p (!(b p))) p := by
  refine SemidirectProduct.ext (RestrictedBase.ext fun z ↦ ?_) (by simp [lampConfig])
  rw [RestrictedWreathProduct.mul_left_apply]
  have hr : (lampConfig m b p).right = Multiplicative.ofAdd (p : ℤ) := rfl
  have hsw : (lamplighterSwitch.left : Multiplicative ℤ → Multiplicative (ZMod 2))
      ((lampConfig m b p).right⁻¹ • z) =
      if z = Multiplicative.ofAdd (p : ℤ) then lampOne else 1 := by
    simp only [lamplighterSwitch_left, smul_eq_mul, hr]
    by_cases hz : z = Multiplicative.ofAdd (p : ℤ)
    · subst hz; simp [RestrictedBase.single_apply_self]
    · have hne : (Multiplicative.ofAdd (p : ℤ))⁻¹ * z ≠ 1 := fun h ↦ hz <| by
        simpa [mul_inv_cancel_left] using congrArg (Multiplicative.ofAdd (p : ℤ) * ·) h
      simp [hz, RestrictedBase.single_apply_of_ne hne]
  rw [hsw]
  by_cases hz : z = Multiplicative.ofAdd (p : ℤ)
  · subst hz; simp only [↓reduceIte]
    rw [lampConfig_left_of_lt b p p hp, lampConfig_left_of_lt _ p p hp]
    simp only [setBit, ↓reduceIte]
    cases b p; · simp
    · simp [lampOne_mul_self]
  · simp only [hz, ↓reduceIte, mul_one]
    by_cases hbd : 0 ≤ Multiplicative.toAdd z ∧ Multiplicative.toAdd z < (m : ℤ)
    · have hlt : (Multiplicative.toAdd z).toNat < m := by omega
      have hzm : z = Multiplicative.ofAdd ((Multiplicative.toAdd z).toNat : ℤ) := by
        apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd]; omega
      have hne : (Multiplicative.toAdd z).toNat ≠ p := fun heq ↦ hz (by rw [hzm, heq])
      rw [hzm, lampConfig_left_of_lt b p _ hlt, lampConfig_left_of_lt _ p _ hlt]; simp [setBit, hne]
    · rw [lampConfig_left_of_not_mem _ _ _ hbd, lampConfig_left_of_not_mem _ _ _ hbd]

private lemma standard_adj_stepPos (m : ℕ) (b : ℕ → Bool) (p : ℕ) :
    lamplighterStandardCayleyGraph.Adj (lampConfig m b p) (lampConfig m b (p + 1)) := by
  rw [← lampConfig_mul_stepPos]; exact mul_adj_std (Or.inr (Or.inl rfl))

private lemma standard_adj_stepNeg (m : ℕ) (b : ℕ → Bool) (p : ℕ) :
    lamplighterStandardCayleyGraph.Adj (lampConfig m b (p + 1)) (lampConfig m b p) := by
  conv => rhs; rw [← lampConfig_mul_stepNeg m b p]
  exact mul_adj_std (Or.inr (Or.inr rfl))

private lemma standard_adj_switch {m : ℕ} (b : ℕ → Bool) {p : ℕ} (hp : p < m) :
    lamplighterStandardCayleyGraph.Adj (lampConfig m b p)
      (lampConfig m (setBit b p (!(b p))) p) := by
  rw [← lampConfig_mul_switch b hp]; exact mul_adj_std (Or.inl rfl)

private lemma switchMove_adj_stepPos (m : ℕ) (b : ℕ → Bool) (p : ℕ) :
    lamplighterSwitchMoveCayleyGraph.Adj (lampConfig m b p) (lampConfig m b (p + 1)) := by
  rw [← lampConfig_mul_stepPos]; exact mul_adj_swm (Or.inl rfl)

private lemma switchMove_adj_stepNeg (m : ℕ) (b : ℕ → Bool) (p : ℕ) :
    lamplighterSwitchMoveCayleyGraph.Adj (lampConfig m b (p + 1)) (lampConfig m b p) := by
  conv => rhs; rw [← lampConfig_mul_stepNeg m b p]
  exact mul_adj_swm (Or.inr (Or.inr (Or.inl rfl)))

private lemma switchMove_adj_switchStepPos {m : ℕ} (b : ℕ → Bool) {p : ℕ} (hp : p < m) :
    lamplighterSwitchMoveCayleyGraph.Adj (lampConfig m b p)
      (lampConfig m (setBit b p (!(b p))) (p + 1)) := by
  have heq : lampConfig m (setBit b p (!(b p))) (p + 1) =
      lampConfig m b p * lamplighterSwitchStepPos := by
    rw [lamplighterSwitchStepPos_def, ← mul_assoc, lampConfig_mul_switch b hp,
      lampConfig_mul_stepPos]
  rw [heq]; exact mul_adj_swm (Or.inr (Or.inl rfl))

private def InLampWindow (m : ℕ) (w : LamplighterGroup) : Prop :=
  (0 ≤ Multiplicative.toAdd w.right ∧ Multiplicative.toAdd w.right < (m : ℤ)) ∧
    ∀ z : Multiplicative ℤ, (w.left : Multiplicative ℤ → Multiplicative (ZMod 2)) z ≠ 1 →
      0 ≤ Multiplicative.toAdd z ∧ Multiplicative.toAdd z < (m : ℤ)

private lemma lampConfig_inLampWindow {m M : ℕ} (b : ℕ → Bool) {p : ℕ}
    (hm : m ≤ M) (hp : p < M) : InLampWindow M (lampConfig m b p) := by
  refine ⟨⟨by rw [lampConfig_right]; omega, by rw [lampConfig_right]; omega⟩, fun z hz ↦ ?_⟩
  by_contra hnot; exact hz (lampConfig_left_of_not_mem b p z (by omega))

private lemma setBit_sweep_step (a b : ℕ → Bool) {t : ℕ} (hne : a t ≠ b t) :
    ∀ s : ℕ, (if s < t + 1 then b s else a s) =
      setBit (fun r ↦ if r < t then b r else a r) t (!(if t < t then b t else a t)) s := by
  intro s; dsimp only [setBit]
  by_cases hst : s = t
  · subst hst; simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self]
    cases ha : a s <;> cases hb : b s <;> simp_all
  · simp only [hst, ↓reduceIte]
    by_cases hlt : s < t
    · simp [hlt, show s < t + 1 by omega]
    · simp [hlt, show ¬ s < t + 1 by omega]

private lemma window_dist_le {Y : SimpleGraph LamplighterGroup} (hY : Y.Connected) {m c : ℕ}
    (hstepPos : ∀ (b : ℕ → Bool) (p : ℕ), Y.Adj (lampConfig m b p) (lampConfig m b (p + 1)))
    (hsweepStep : ∀ (b : ℕ → Bool) (t : ℕ), t < m →
      Y.dist (lampConfig m b t) (lampConfig m (setBit b t (!(b t))) (t + 1)) ≤ c)
    (hc1 : 1 ≤ c) {u v : LamplighterGroup} (hu : InLampWindow m u) (hv : InLampWindow m v) :
    Y.dist u v ≤ (c + 1) * m := by
  have hrep : ∀ {w : LamplighterGroup}, InLampWindow m w →
      ∃ (b : ℕ → Bool) (p : ℕ), p < m ∧ w = lampConfig m b p := fun {w} hw ↦ by
    let b : ℕ → Bool := fun s ↦ decide ((w.left : Multiplicative ℤ → Multiplicative (ZMod 2))
      (Multiplicative.ofAdd (s : ℤ)) ≠ 1)
    let p : ℕ := (Multiplicative.toAdd w.right).toNat
    refine ⟨b, p, by have := hw.1; omega, SemidirectProduct.ext (RestrictedBase.ext fun z ↦ ?_) ?_⟩
    · by_cases hz : 0 ≤ Multiplicative.toAdd z ∧ Multiplicative.toAdd z < (m : ℤ)
      · have hlt : (Multiplicative.toAdd z).toNat < m := by omega
        have hzm : z = Multiplicative.ofAdd ((Multiplicative.toAdd z).toNat : ℤ) := by
          apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd]; omega
        rw [hzm, lampConfig_left_of_lt b p _ hlt]; dsimp only [b]
        have hval : ∀ x : Multiplicative (ZMod 2), x = if decide (x ≠ 1) then lampOne else 1 := by
          intro x; rcases mult_zmod2_eq_one_or_lampOne x with rfl | rfl <;> simp
        exact hval _
      · rw [lampConfig_left_of_not_mem b p z hz]; by_contra hne; exact hz (hw.2 z hne)
    · apply Multiplicative.toAdd.injective; rw [lampConfig_right]; have := hw.1; omega
  obtain ⟨bu, pu, hpu, rfl⟩ := hrep hu; obtain ⟨bv, pv, hpv, rfl⟩ := hrep hv
  have hmove : ∀ (b : ℕ → Bool) (p q : ℕ), Y.dist (lampConfig m b p) (lampConfig m b q) ≤
      max p q - min p q := by
    intro b p q
    suffices hle : ∀ a d : ℕ, Y.dist (lampConfig m b a) (lampConfig m b (a + d)) ≤ d by
      rcases le_total p q with hpq | hqp
      · have h := hle p (q - p); rw [show p + (q - p) = q by omega] at h; omega
      · have h := hle q (p - q); rw [show q + (p - q) = p by omega, dist_comm] at h; omega
    intro a d; induction d with
    | zero => simp
    | succ d ih =>
      have htri := hY.dist_triangle (u := lampConfig m b a) (v := lampConfig m b (a + d))
        (w := lampConfig m b (a + d + 1))
      have h1 := dist_eq_one_iff_adj.mpr (hstepPos b (a + d))
      rw [← Nat.add_assoc]; omega
  have hsweep : ∀ (a b : ℕ → Bool) (t : ℕ), t ≤ m →
      Y.dist (lampConfig m a 0) (lampConfig m (fun s ↦ if s < t then b s else a s) t) ≤
        c * t := by
    intro a b t; induction t with
    | zero =>
      intro _
      have h0 : lampConfig m (fun s ↦ if s < 0 then b s else a s) 0 = lampConfig m a 0 :=
        lampConfig_eq_of_agree fun _ _ ↦ by simp
      rw [h0]; simp
    | succ t ih =>
      intro htm; have ih' := ih (by omega)
      set bt : ℕ → Bool := fun s ↦ if s < t then b s else a s
      set bt1 : ℕ → Bool := fun s ↦ if s < t + 1 then b s else a s
      have hstep : Y.dist (lampConfig m bt t) (lampConfig m bt1 (t + 1)) ≤ c := by
        by_cases hsame : a t = b t
        · have heq : lampConfig m bt1 (t + 1) = lampConfig m bt (t + 1) :=
            lampConfig_eq_of_agree fun s _ ↦ by
              dsimp only [bt, bt1]; split_ifs with h1 h2
              · rfl
              · have : s = t := by omega
                subst this; exact hsame.symm
              · omega
              · rfl
          rw [heq]; exact (dist_eq_one_iff_adj.mpr (hstepPos bt t)).le.trans hc1
        · have heq : lampConfig m bt1 (t + 1) = lampConfig m (setBit bt t (!(bt t))) (t + 1) :=
            lampConfig_eq_of_agree fun s _ ↦ setBit_sweep_step a b hsame s
          rw [heq]; exact hsweepStep bt t (by omega)
      have htri := hY.dist_triangle (u := lampConfig m a 0) (v := lampConfig m bt t)
        (w := lampConfig m bt1 (t + 1))
      have hmul : c * (t + 1) = c * t + c := by ring
      omega
  have hord : ∀ (a b : ℕ → Bool) (pa pb : ℕ), pa < m → pb < m → pa ≤ pb →
      Y.dist (lampConfig m a pa) (lampConfig m b pb) ≤ (c + 1) * m := by
    intro a b pa pb hpa hpb hpab
    have h1 := hmove a pa 0; have h2 := hsweep a b m le_rfl; have h3 := hmove b m pb
    have heqm : lampConfig m (fun s ↦ if s < m then b s else a s) m = lampConfig m b m :=
      lampConfig_eq_of_agree fun s hs ↦ by simp [hs]
    rw [heqm] at h2
    have ht1 := hY.dist_triangle (u := lampConfig m a pa) (v := lampConfig m a 0)
      (w := lampConfig m b pb)
    have ht2 := hY.dist_triangle (u := lampConfig m a 0) (v := lampConfig m b m)
      (w := lampConfig m b pb)
    have hmul : (c + 1) * m = c * m + m := by ring
    omega
  rcases le_total pu pv with hpuv | hpvu
  · exact hord bu bv pu pv hpu hpv hpuv
  · rw [dist_comm]; exact hord bv bu pv pu hpv hpu hpvu

private def HasSweepBits (k i j : ℕ) (w : LamplighterGroup) : Prop :=
  (∀ s < k, ((w.left : Multiplicative ℤ → Multiplicative (ZMod 2))
      (Multiplicative.ofAdd ((k + s : ℕ) : ℤ)) = if i.testBit s then lampOne else 1)) ∨
  (∀ s < k, ((w.left : Multiplicative ℤ → Multiplicative (ZMod 2))
      (Multiplicative.ofAdd (s : ℤ)) = if j.testBit s then lampOne else 1))

private lemma lampConfig_sweepBits_hasSweepBits (k i j u p : ℕ) :
    HasSweepBits k i j (lampConfig (2 * k) (sweepBits k i j u) p) := by
  by_cases huk : u ≤ k
  · left; intro s hs; rw [lampConfig_left_of_lt _ p (k + s) (by omega)]
    simp [sweepBits, doubleBits, show ¬ (k + s < u) by omega, show ¬ (k + s < k) by omega]
  · right; intro s hs; rw [lampConfig_left_of_lt _ p s (by omega)]
    simp [sweepBits, doubleBits, show s < u by omega, hs]

private noncomputable def returnSweep {Y : SimpleGraph LamplighterGroup}
    (hstepNeg : ∀ (m : ℕ) (b : ℕ → Bool) (p : ℕ),
      Y.Adj (lampConfig m b (p + 1)) (lampConfig m b p))
    (m : ℕ) (b : ℕ → Bool) : ∀ p : ℕ, Y.Walk (lampConfig m b p) (lampConfig m b 0)
  | 0 => Walk.nil
  | p + 1 => Walk.cons (hstepNeg m b p) (returnSweep hstepNeg m b p)

private lemma returnSweep_spec {Y : SimpleGraph LamplighterGroup}
    (hstepNeg : ∀ (m : ℕ) (b : ℕ → Bool) (p : ℕ),
      Y.Adj (lampConfig m b (p + 1)) (lampConfig m b p)) (m : ℕ) (b : ℕ → Bool) (p : ℕ) :
    (returnSweep hstepNeg m b p).length = p ∧
      ∀ w ∈ (returnSweep hstepNeg m b p).support, ∃ q ≤ p, w = lampConfig m b q := by
  induction p with
  | zero =>
    exact ⟨rfl, fun w hw ↦ by
      simp only [returnSweep, Walk.support_nil, List.mem_singleton] at hw; exact ⟨0, le_rfl, hw⟩⟩
  | succ p ih =>
    refine ⟨by simp [returnSweep, ih.1], fun w hw ↦ ?_⟩
    simp only [returnSweep, Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact ⟨p + 1, le_rfl, rfl⟩
    · obtain ⟨q, hqp, rfl⟩ := ih.2 w hw'; exact ⟨q, by omega, rfl⟩

private lemma lampConfig_setBit_sweepBits (k i j t p : ℕ)
    (hdiff : doubleBits k i t ≠ doubleBits k j t) :
    lampConfig (2 * k) (setBit (sweepBits k i j t) t (!(sweepBits k i j t t))) p =
      lampConfig (2 * k) (sweepBits k i j (t + 1)) p :=
  (lampConfig_eq_of_agree fun s _ ↦
    setBit_sweep_step (doubleBits k i) (doubleBits k j) hdiff s).symm

private noncomputable def forwardSweep {Y : SimpleGraph LamplighterGroup} {c : ℕ}
    (hstepPos : ∀ (m : ℕ) (b : ℕ → Bool) (p : ℕ), Y.Adj (lampConfig m b p) (lampConfig m b (p + 1)))
    (hflipMove : ∀ (m : ℕ) (b : ℕ → Bool) (p : ℕ), p < m →
      ∃ w : Y.Walk (lampConfig m b p) (lampConfig m (setBit b p (!(b p))) (p + 1)),
        w.length ≤ c ∧ ∀ x ∈ w.support, x = lampConfig m b p ∨
          x = lampConfig m (setBit b p (!(b p))) p ∨
          x = lampConfig m (setBit b p (!(b p))) (p + 1))
    (k i j : ℕ) : ∀ (r t : ℕ), t + r ≤ 2 * k →
      Y.Walk (lampConfig (2 * k) (sweepBits k i j t) t)
        (lampConfig (2 * k) (sweepBits k i j (t + r)) (t + r))
  | 0, _, _ => Walk.nil
  | r + 1, t, ht =>
    let rest := (forwardSweep hstepPos hflipMove k i j r (t + 1) (by omega)).copy rfl
      (by rw [show t + 1 + r = t + (r + 1) by omega])
    if hdiff : doubleBits k i t = doubleBits k j t then
      have heq : lampConfig (2 * k) (sweepBits k i j t) (t + 1) =
          lampConfig (2 * k) (sweepBits k i j (t + 1)) (t + 1) :=
        lampConfig_eq_of_agree fun s _ ↦ by
          dsimp only [sweepBits]; split_ifs with h1 h2
          · rfl
          · omega
          · have : s = t := by omega
            subst this; exact hdiff
          · rfl
      Walk.cons (heq ▸ hstepPos (2 * k) (sweepBits k i j t) t) rest
    else
      ((Classical.choose (hflipMove (2 * k) (sweepBits k i j t) t (by omega))).copy rfl
        (lampConfig_setBit_sweepBits k i j t (t + 1) hdiff)).append rest

private lemma forwardSweep_spec {Y : SimpleGraph LamplighterGroup} {c : ℕ} (hc1 : 1 ≤ c)
    (hstepPos : ∀ (m : ℕ) (b : ℕ → Bool) (p : ℕ), Y.Adj (lampConfig m b p) (lampConfig m b (p + 1)))
    (hflipMove : ∀ (m : ℕ) (b : ℕ → Bool) (p : ℕ), p < m →
      ∃ w : Y.Walk (lampConfig m b p) (lampConfig m (setBit b p (!(b p))) (p + 1)),
        w.length ≤ c ∧ ∀ x ∈ w.support, x = lampConfig m b p ∨
          x = lampConfig m (setBit b p (!(b p))) p ∨
          x = lampConfig m (setBit b p (!(b p))) (p + 1))
    (k i j : ℕ) : ∀ (r t : ℕ) (ht : t + r ≤ 2 * k),
      (forwardSweep hstepPos hflipMove k i j r t ht).length ≤ c * r ∧
      ∀ w ∈ (forwardSweep hstepPos hflipMove k i j r t ht).support,
        (∃ u p, p ≤ t + r ∧ w = lampConfig (2 * k) (sweepBits k i j u) p) ∧ HasSweepBits k i j w
  | 0, t, _ =>
    ⟨by simp [forwardSweep], fun _ hw ↦ by
      simp only [forwardSweep, Walk.support_nil, List.mem_singleton] at hw; subst hw
      exact ⟨⟨t, t, le_rfl, rfl⟩, lampConfig_sweepBits_hasSweepBits k i j t t⟩⟩
  | r + 1, t, ht => by
    have ⟨ihL, ihS⟩ := forwardSweep_spec hc1 hstepPos hflipMove k i j r (t + 1) (by omega)
    dsimp only [forwardSweep]
    by_cases hdiff : doubleBits k i t = doubleBits k j t
    · simp only [hdiff, ↓reduceDIte, Walk.length_cons, Walk.length_copy, Walk.support_cons,
        Walk.support_copy, List.mem_cons]
      refine ⟨by have hmul : c * (r + 1) = c * r + c := by ring
                 omega, fun w hw ↦ ?_⟩
      rcases hw with rfl | hw'
      · exact ⟨⟨t, t, by omega, rfl⟩, lampConfig_sweepBits_hasSweepBits k i j t t⟩
      · obtain ⟨⟨u, p, hp, rfl⟩, hs⟩ := ihS w hw'; exact ⟨⟨u, p, by omega, rfl⟩, hs⟩
    · simp only [hdiff, ↓reduceDIte, Walk.length_append, Walk.length_copy, Walk.support_append,
        Walk.support_copy, List.mem_append]
      have hspec := Classical.choose_spec (hflipMove (2 * k) (sweepBits k i j t) t (by omega))
      refine ⟨by have hmul : c * (r + 1) = c * r + c := by ring
                 have hcl := hspec.1
                 omega, fun w hw ↦ ?_⟩
      rcases hw with h1 | h2
      · rcases hspec.2 w h1 with rfl | rfl | rfl
        · exact ⟨⟨t, t, by omega, rfl⟩, lampConfig_sweepBits_hasSweepBits k i j t t⟩
        · rw [lampConfig_setBit_sweepBits k i j t t hdiff]
          exact ⟨⟨t + 1, t, by omega, rfl⟩, lampConfig_sweepBits_hasSweepBits k i j (t + 1) t⟩
        · rw [lampConfig_setBit_sweepBits k i j t (t + 1) hdiff]
          exact ⟨⟨t + 1, t + 1, by omega, rfl⟩,
            lampConfig_sweepBits_hasSweepBits k i j (t + 1) (t + 1)⟩
      · obtain ⟨⟨u, p, hp, rfl⟩, hs⟩ := ihS w (List.mem_of_mem_tail h2)
        exact ⟨⟨u, p, by omega, rfl⟩, hs⟩

/-! ### 2. Unified Barrett--Hume Coarse $2d$-Wiring Engine -/

private lemma exists_coarse_wiring_of_bitWalk {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d) (hΓ : Γ.HasMaxDegreeLE d)
    {Y : SimpleGraph LamplighterGroup} (hY : Y.Connected)
    (M : ℕ → ℕ) (D : ℕ → ℝ) (L : ℕ → ℕ) (hD_nonneg : ∀ k, 0 ≤ D k)
    (hbitWalk : ∀ k, 1 ≤ k → ∀ i j : ℕ,
      Y.Walk (lampConfig (2 * k) (doubleBits k i) 0) (lampConfig (2 * k) (doubleBits k j) 0))
    (hwalk_len : ∀ k (hk : 1 ≤ k) i j, (hbitWalk k hk i j).length ≤ L k)
    (hwalk_supp : ∀ k (hk : 1 ≤ k) i j {w}, w ∈ (hbitWalk k hk i j).support →
      InLampWindow (M k) w ∧ HasSweepBits k i j w)
    (hwin_dist : ∀ k, 1 ≤ k → ∀ {u v}, InLampWindow (M k) u → InLampWindow (M k) v →
      (Y.dist u v : ℝ) ≤ D k)
    (hwin_vert : ∀ k, 1 ≤ k → ∀ i, InLampWindow (M k) (lampConfig (2 * k) (doubleBits k i) 0)) :
    ∃ f : Wiring Γ Y, f.IsCoarse (2 * d) ∧ f.diam ≤ D (Nat.clog 2 (Fintype.card V)) ∧
      (f.volume : ℝ) ≤ max 1 ((Fintype.card V : ℝ) +
        ((d : ℝ) * Fintype.card V / 2) * ((L (Nat.clog 2 (Fintype.card V)) + 1 : ℕ) : ℝ)) := by
  classical
  set n := Fintype.card V
  by_cases hn1 : n ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1
    let f : Wiring Γ Y :=
      { vertexMap := fun _ ↦ 1
        edgeWalk := fun e ↦ False.elim (edgeFst_ne_edgeSnd Γ e (Subsingleton.elim _ _)) }
    have himg : f.imageVerts ⊆ {1} := fun w hw ↦ by
      rcases Wiring.mem_imageVerts_iff.mp hw with ⟨_, rfl⟩ | ⟨e, _⟩; · rfl
      · exact False.elim (edgeFst_ne_edgeSnd Γ e (Subsingleton.elim _ _))
    refine ⟨f, ⟨fun w ↦ (Set.encard_le_one_iff.mpr fun a b _ _ ↦ Subsingleton.elim a b).trans
      (Nat.cast_le.mpr (by omega)), fun e' ↦ by
      have hemp : {e : Γ.edgeSet | e' ∈ (f.edgeWalk e).edges} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun e _ ↦ edgeFst_ne_edgeSnd Γ e (Subsingleton.elim _ _)
      rw [hemp, Set.encard_empty]; exact zero_le⟩,
      Wiring.diam_le_of_forall_dist_le hY (hD_nonneg _) fun x hx y hy ↦ by
        rw [Set.mem_singleton_iff.mp (himg hx), Set.mem_singleton_iff.mp (himg hy)]
        simpa using hD_nonneg _,
      (by exact_mod_cast ((Set.ncard_le_ncard himg (Set.finite_singleton 1)).trans_eq
        (Set.ncard_singleton 1)) : (f.volume : ℝ) ≤ 1).trans (le_max_left _ _)⟩
  · set k := Nat.clog 2 n; have hk1 : 1 ≤ k := Nat.clog_pos (by decide) (by omega)
    have hn_le : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
    have hbitEq : ∀ {a b : ℕ}, a < 2 ^ k → b < 2 ^ k →
        (∀ s < k, (if a.testBit s then lampOne else (1 : Multiplicative (ZMod 2))) =
          if b.testBit s then lampOne else 1) → a = b := fun {a b} ha hb h ↦ by
      apply Nat.eq_of_testBit_eq; intro s
      by_cases hs : s < k
      · have h1 := h s hs
        cases ha' : a.testBit s <;> cases hb' : b.testBit s <;>
          simp_all [lampOne_ne_one.symm]
      · have h2 : 2 ^ k ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_eq_false_of_lt (ha.trans_le h2),
          Nat.testBit_eq_false_of_lt (hb.trans_le h2)]
    let enum : V ≃ Fin n := Fintype.equivFin V
    let vMap : V → LamplighterGroup := fun v ↦ lampConfig (2 * k) (doubleBits k (enum v).1) 0
    have hvMap_inj : Function.Injective vMap := fun u v huv ↦ enum.injective <| Fin.ext <|
      hbitEq ((enum u).2.trans_le hn_le) ((enum v).2.trans_le hn_le) fun s hs ↦ by
        have hval := congrFun (congrArg (fun g : LamplighterGroup ↦
          (g.left : Multiplicative ℤ → Multiplicative (ZMod 2))) huv) (Multiplicative.ofAdd (s : ℤ))
        dsimp only [vMap] at hval
        rw [lampConfig_left_of_lt _ 0 s (by omega), lampConfig_left_of_lt _ 0 s (by omega)] at hval
        simpa [doubleBits, hs] using hval
    let f : Wiring Γ Y :=
      { vertexMap := vMap
        edgeWalk := fun e ↦ hbitWalk k hk1 (enum (edgeFst Γ e)).1 (enum (edgeSnd Γ e)).1 }
    have hcoarse : f.IsCoarse (2 * d) := by
      refine ⟨fun w ↦ (Set.encard_le_one_iff.mpr fun a b ha hb ↦
          hvMap_inj (Eq.trans ha (Eq.symm hb))).trans (Nat.cast_le.mpr (by omega)), fun e' ↦ ?_⟩
      induction e' using Sym2.ind with
      | _ a b =>
        let upperM : Set V := {u | ∀ s < k, (a.left : Multiplicative ℤ → Multiplicative (ZMod 2))
            (Multiplicative.ofAdd ((k + s : ℕ) : ℤ)) = if (enum u).1.testBit s then lampOne else 1}
        let lowerM : Set V := {v | ∀ s < k, (a.left : Multiplicative ℤ → Multiplicative (ZMod 2))
            (Multiplicative.ofAdd (s : ℤ)) = if (enum v).1.testBit s then lampOne else 1}
        have hcard1 : ∀ (S : Set V), (∀ u₁ ∈ S, ∀ u₂ ∈ S, ∀ s < k,
            (if (enum u₁).1.testBit s then lampOne else (1 : Multiplicative (ZMod 2))) =
            if (enum u₂).1.testBit s then lampOne else 1) → S.encard ≤ 1 := fun S hS ↦
          Set.encard_le_one_iff.mpr fun u₁ u₂ h1 h2 ↦ enum.injective <| Fin.ext <|
            hbitEq ((enum u₁).2.trans_le hn_le) ((enum u₂).2.trans_le hn_le) (hS u₁ h1 u₂ h2)
        let incFst : V → Set Γ.edgeSet := fun u ↦ {e | edgeFst Γ e = u}
        let incSnd : V → Set Γ.edgeSet := fun v ↦ {e | edgeSnd Γ e = v}
        have hincFst : ∀ u, (incFst u).encard ≤ d := fun u ↦ by
          have hinj : Set.InjOn (edgeSnd Γ) (incFst u) := fun e₁ h1 e₂ h2 hs ↦ Subtype.ext <| by
            rw [← mk_edgeFst_edgeSnd Γ e₁, ← mk_edgeFst_edgeSnd Γ e₂, h1, h2, hs]
          have hsub : edgeSnd Γ '' incFst u ⊆ Γ.neighborSet u := by
            rintro _ ⟨e, he, rfl⟩; exact he ▸ edgeFst_adj_edgeSnd Γ e
          exact hinj.encard_image.symm.trans_le ((Set.encard_le_encard hsub).trans (hΓ u))
        have hincSnd : ∀ v, (incSnd v).encard ≤ d := fun v ↦ by
          have hinj : Set.InjOn (edgeFst Γ) (incSnd v) := fun e₁ h1 e₂ h2 hs ↦ Subtype.ext <| by
            rw [← mk_edgeFst_edgeSnd Γ e₁, ← mk_edgeFst_edgeSnd Γ e₂, h1, h2, hs]
          have hsub : edgeFst Γ '' incSnd v ⊆ Γ.neighborSet v := by
            rintro _ ⟨e, he, rfl⟩; exact (he ▸ edgeFst_adj_edgeSnd Γ e).symm
          exact hinj.encard_image.symm.trans_le ((Set.encard_le_encard hsub).trans (hΓ v))
        have hsub : {e : Γ.edgeSet | s(a, b) ∈ (f.edgeWalk e).edges} ⊆
            (⋃ u ∈ upperM, incFst u) ∪ (⋃ v ∈ lowerM, incSnd v) := fun e he ↦ by
          rcases (hwalk_supp k hk1 _ _ ((f.edgeWalk e).fst_mem_support_of_mem_edges he)).2 with
            hup | hlo
          · exact Or.inl (Set.mem_biUnion hup rfl)
          · exact Or.inr (Set.mem_biUnion hlo rfl)
        have hbd : ∀ (S : Set V) (inc : V → Set Γ.edgeSet), S.encard ≤ 1 →
            (∀ u, (inc u).encard ≤ d) → (⋃ u ∈ S, inc u).encard ≤ d := fun S inc hS hi ↦ by
          rcases Set.encard_le_one_iff_eq.mp hS with rfl | ⟨u, rfl⟩; · simp
          · simpa using hi u
        calc _ ≤ ((⋃ u ∈ upperM, incFst u) ∪ (⋃ v ∈ lowerM, incSnd v)).encard :=
              Set.encard_le_encard hsub
          _ ≤ (⋃ u ∈ upperM, incFst u).encard + (⋃ v ∈ lowerM, incSnd v).encard :=
              Set.encard_union_le _ _
          _ ≤ (d : ℕ∞) + (d : ℕ∞) := add_le_add
              (hbd _ _ (hcard1 upperM fun _ h1 _ h2 s hs ↦ (h1 s hs).symm.trans (h2 s hs)) hincFst)
              (hbd _ _ (hcard1 lowerM fun _ h1 _ h2 s hs ↦ (h1 s hs).symm.trans (h2 s hs)) hincSnd)
          _ = ((2 * d : ℕ) : ℕ∞) := by push_cast; ring
    have hwin : ∀ w ∈ f.imageVerts, InLampWindow (M k) w := fun w hw ↦ by
      rcases Wiring.mem_imageVerts_iff.mp hw with ⟨_, rfl⟩ | ⟨_, he⟩
      · exact hwin_vert k hk1 _
      · exact (hwalk_supp k hk1 _ _ he).1
    have hdiam : f.diam ≤ D k := Wiring.diam_le_of_forall_dist_le hY (hD_nonneg k) fun x hx y hy ↦
      hwin_dist k hk1 (hwin x hx) (hwin y hy)
    let suppSet : Γ.edgeSet → Set LamplighterGroup := fun e ↦ {w | w ∈ (f.edgeWalk e).support}
    have hsub : f.imageVerts ⊆ Set.range f.vertexMap ∪ ⋃ e : Γ.edgeSet, suppSet e := fun w hw ↦ by
      rcases Wiring.mem_imageVerts_iff.mp hw with ⟨u, rfl⟩ | ⟨e, he⟩
      · exact Or.inl ⟨u, rfl⟩
      · exact Or.inr (Set.mem_iUnion.mpr ⟨e, he⟩)
    have hvol_nat : f.volume ≤ n + Fintype.card Γ.edgeSet * (L k + 1) := by
      have h1 : f.volume ≤ (Set.range f.vertexMap).ncard + (⋃ e : Γ.edgeSet, suppSet e).ncard :=
        (Set.ncard_le_ncard hsub ((Set.finite_range _).union
          (Set.finite_iUnion fun e ↦ (f.edgeWalk e).support.finite_toSet))).trans
          (Set.ncard_union_le _ _)
      have hrg : (Set.range f.vertexMap).ncard ≤ n := by
        rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans_eq (by simp [n])
      have hbi : (⋃ e : Γ.edgeSet, suppSet e).ncard ≤ ∑ e : Γ.edgeSet, (suppSet e).ncard := by
        rw [show (⋃ e : Γ.edgeSet, suppSet e) =
          ⋃ e ∈ ((Finset.univ : Finset Γ.edgeSet) : Set Γ.edgeSet), suppSet e by simp]
        induction (Finset.univ : Finset Γ.edgeSet) using Finset.induction with
        | empty => simp
        | insert e s hes ih =>
          rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hes]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      have hsum : ∑ e : Γ.edgeSet, (suppSet e).ncard ≤ Fintype.card Γ.edgeSet * (L k + 1) := by
        refine (Finset.sum_le_sum (g := fun _ ↦ L k + 1) fun e _ ↦ ?_).trans_eq (by simp)
        have hnc : (suppSet e).ncard ≤ (f.edgeWalk e).support.length :=
          (Set.ncard_le_ncard (fun _ hw ↦ Finset.mem_coe.mpr (List.mem_toFinset.mpr hw))
            (Finset.finite_toSet _)).trans
            (by rw [Set.ncard_coe_finset]; exact List.toFinset_card_le _)
        rw [Walk.length_support] at hnc
        exact hnc.trans (Nat.add_le_add_right (hwalk_len k hk1 _ _) 1)
      omega
    have hE : (Fintype.card Γ.edgeSet : ℝ) ≤ (d : ℝ) * n / 2 := by
      have hc : Fintype.card Γ.edgeSet = Γ.edgeFinset.card :=
        (Fintype.card_congr
          ⟨fun e : Γ.edgeSet ↦ (⟨e.1, Γ.mem_edgeFinset.mpr e.2⟩ : Γ.edgeFinset),
            fun e ↦ ⟨e.1, Γ.mem_edgeFinset.mp e.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
          (Fintype.card_coe Γ.edgeFinset)
      have h2m : (2 : ℝ) * Fintype.card Γ.edgeSet ≤ (d : ℝ) * n := by
        rw [hc]; exact_mod_cast hΓ.two_mul_card_edgeFinset_le
      linarith
    have hcast : (f.volume : ℝ) ≤ (n : ℝ) + (Fintype.card Γ.edgeSet : ℝ) * ((L k + 1 : ℕ) : ℝ) := by
      exact_mod_cast hvol_nat
    exact ⟨f, hcoarse, hdiam, (hcast.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hE
      (Nat.cast_nonneg _)))).trans (le_max_right _ _)⟩

/-! ### 3. Quantitative and Asymptotic Barrett--Hume Wiring Theorems -/

/-- **Barrett--Hume Lamplighter Wiring Theorem** (`thm:cw-lamplighter-wiring`): every finite graph
$\Gamma$ on $n = |V(\Gamma)|$ vertices with maximum degree at most $d \ge 1$ admits a coarse
$2d$-wiring $f : \Gamma \to Y_{\mathrm{LL}}$ into the standard lamplighter Cayley graph with
$\mathrm{diam}(f) \le 6\lceil \log_2 n \rceil$ and
$\mathrm{vol}(f) \le \max(1, d n (3\lceil \log_2 n \rceil + 1/2))$. -/
theorem exists_coarse_wiring_lamplighterStandard {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d) (hΓ : Γ.HasMaxDegreeLE d) :
    ∃ f : Wiring Γ lamplighterStandardCayleyGraph,
      f.IsCoarse (2 * d) ∧
      f.diam ≤ 6 * (Nat.clog 2 (Fintype.card V) : ℝ) ∧
      (f.volume : ℝ) ≤
        max 1 ((d : ℝ) * Fintype.card V * (3 * (Nat.clog 2 (Fintype.card V) : ℝ) + 1 / 2)) := by
  have hfm : ∀ (m : ℕ) (b : ℕ → Bool) (p : ℕ), p < m →
      ∃ w : lamplighterStandardCayleyGraph.Walk (lampConfig m b p)
          (lampConfig m (setBit b p (!(b p))) (p + 1)),
        w.length ≤ 2 ∧ ∀ x ∈ w.support, x = lampConfig m b p ∨
          x = lampConfig m (setBit b p (!(b p))) p ∨
          x = lampConfig m (setBit b p (!(b p))) (p + 1) := fun m b p hp ↦
    ⟨Walk.cons (standard_adj_switch b hp) (Walk.cons (standard_adj_stepPos m _ p) .nil), le_rfl,
      fun _ hx ↦ by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx; exact hx⟩
  have hlastFlip : ∀ (k i j : ℕ), 1 ≤ k → doubleBits k i (2 * k - 1) ≠ doubleBits k j (2 * k - 1) →
      lampConfig (2 * k) (setBit (sweepBits k i j (2 * k - 1)) (2 * k - 1)
        (!(sweepBits k i j (2 * k - 1) (2 * k - 1)))) (2 * k - 1) =
      lampConfig (2 * k) (doubleBits k j) (2 * k - 1) := fun k i j hk hdiff ↦
    lampConfig_eq_of_agree fun s hs ↦ by
      have h := setBit_sweep_step (doubleBits k i) (doubleBits k j) hdiff s
      have hlt : s < 2 * k - 1 + 1 := by omega
      change setBit (fun r ↦ if r < 2 * k - 1 then doubleBits k j r else doubleBits k i r)
        (2 * k - 1) (!(if 2 * k - 1 < 2 * k - 1 then doubleBits k j (2 * k - 1)
          else doubleBits k i (2 * k - 1))) s = doubleBits k j s
      rw [← h]; simp only [hlt, ↓reduceIte]
  let bitWalk : ∀ k, 1 ≤ k → ∀ i j : ℕ, lamplighterStandardCayleyGraph.Walk
      (lampConfig (2 * k) (doubleBits k i) 0) (lampConfig (2 * k) (doubleBits k j) 0) :=
    fun k hk i j ↦
      let w0 := (forwardSweep standard_adj_stepPos hfm k i j (2 * k - 1) 0 (by omega)).copy
        (by rw [show sweepBits k i j 0 = doubleBits k i by funext s; simp [sweepBits]])
        (by rw [zero_add])
      let wLast : lamplighterStandardCayleyGraph.Walk
          (lampConfig (2 * k) (sweepBits k i j (2 * k - 1)) (2 * k - 1))
          (lampConfig (2 * k) (doubleBits k j) (2 * k - 1)) :=
        if hdiff : doubleBits k i (2 * k - 1) = doubleBits k j (2 * k - 1) then
          Walk.nil.copy rfl (lampConfig_eq_of_agree fun s hs ↦ by
            dsimp only [sweepBits]; split_ifs with hlt; · rfl
            · have : s = 2 * k - 1 := by omega
              subst this; exact hdiff)
        else
          (Walk.cons (standard_adj_switch (sweepBits k i j (2 * k - 1)) (by omega)) Walk.nil).copy
            rfl (hlastFlip k i j hk hdiff)
      (w0.append wLast).append
        (returnSweep standard_adj_stepNeg (2 * k) (doubleBits k j) (2 * k - 1))
  obtain ⟨f, hc, hdiam, hvol⟩ := exists_coarse_wiring_of_bitWalk hd hΓ
    connected_lamplighterStandardCayleyGraph (fun k ↦ 2 * k) (fun k ↦ 6 * (k : ℝ))
    (fun k ↦ 6 * k - 2) (fun _ ↦ by positivity) bitWalk
    (fun k hk i j ↦ by
      dsimp only [bitWalk]
      rw [Walk.length_append, Walk.length_append, Walk.length_copy,
        (returnSweep_spec standard_adj_stepNeg _ _ _).1]
      have h1 := (forwardSweep_spec (by decide) standard_adj_stepPos hfm k i j (2 * k - 1) 0
        (by omega)).1
      split_ifs <;> simp only [Walk.length_copy, Walk.length_nil, Walk.length_cons] <;> omega)
    (fun k hk i j w hw ↦ by
      dsimp only [bitWalk] at hw; rw [Walk.support_append, List.mem_append] at hw
      rcases hw with h12 | h3
      · rw [Walk.support_append, List.mem_append] at h12
        rcases h12 with h1 | h2
        · rw [Walk.support_copy] at h1
          obtain ⟨⟨_, p, hp, rfl⟩, hs⟩ := (forwardSweep_spec (by decide) standard_adj_stepPos hfm
            k i j (2 * k - 1) 0 (by omega)).2 w h1
          exact ⟨lampConfig_inLampWindow _ le_rfl (by omega), hs⟩
        · have h2' := List.mem_of_mem_tail h2
          by_cases hdiff : doubleBits k i (2 * k - 1) = doubleBits k j (2 * k - 1)
          · simp only [hdiff, ↓reduceDIte, Walk.support_copy, Walk.support_nil,
              List.mem_singleton] at h2'; subst h2'
            exact ⟨lampConfig_inLampWindow _ le_rfl (by omega),
              lampConfig_sweepBits_hasSweepBits k i j (2 * k - 1) (2 * k - 1)⟩
          · simp only [hdiff, ↓reduceDIte, Walk.support_copy, Walk.support_cons, Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at h2'
            rcases h2' with rfl | rfl
            · exact ⟨lampConfig_inLampWindow _ le_rfl (by omega),
                lampConfig_sweepBits_hasSweepBits k i j (2 * k - 1) (2 * k - 1)⟩
            · rw [hlastFlip k i j hk hdiff,
                show lampConfig (2 * k) (doubleBits k j) (2 * k - 1) =
                  lampConfig (2 * k) (sweepBits k i j (2 * k)) (2 * k - 1) from
                  lampConfig_eq_of_agree fun s hs ↦ by simp [sweepBits, hs]]
              exact ⟨lampConfig_inLampWindow _ le_rfl (by omega),
                lampConfig_sweepBits_hasSweepBits k i j (2 * k) (2 * k - 1)⟩
      · obtain ⟨q, hq, rfl⟩ := (returnSweep_spec standard_adj_stepNeg _ _ _).2 w
          (List.mem_of_mem_tail h3)
        refine ⟨lampConfig_inLampWindow _ le_rfl (by omega), Or.inr fun s hs ↦ ?_⟩
        rw [lampConfig_left_of_lt _ q s (by omega)]; simp [doubleBits, hs])
    (fun k _ u v hu hv ↦ by
      have hdist := window_dist_le connected_lamplighterStandardCayleyGraph (c := 2)
        (standard_adj_stepPos (2 * k))
        (fun b t ht ↦ by
          have htri := connected_lamplighterStandardCayleyGraph.dist_triangle
            (u := lampConfig (2 * k) b t) (v := lampConfig (2 * k) (setBit b t (!(b t))) t)
            (w := lampConfig (2 * k) (setBit b t (!(b t))) (t + 1))
          have h1 := dist_eq_one_iff_adj.mpr (standard_adj_switch b ht)
          have h2 := dist_eq_one_iff_adj.mpr (standard_adj_stepPos (2 * k) (setBit b t (!(b t))) t)
          omega) (by decide) hu hv
      have hd_r : (lamplighterStandardCayleyGraph.dist u v : ℝ) ≤ (3 * (2 * k) : ℕ) := by
        exact_mod_cast hdist
      push_cast at hd_r; linarith)
    (fun k hk _ ↦ lampConfig_inLampWindow _ le_rfl (by omega))
  set n := Fintype.card V
  by_cases hn1 : n ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1
    have hvol1 : f.volume ≤ 1 := by
      have himg : f.imageVerts ⊆ Set.range f.vertexMap := fun w hw ↦ by
        rcases Wiring.mem_imageVerts_iff.mp hw with ⟨u, rfl⟩ | ⟨e, _⟩; · exact ⟨u, rfl⟩
        · exact False.elim (edgeFst_ne_edgeSnd Γ e (Subsingleton.elim _ _))
      have hle1 : (Set.range f.vertexMap).ncard ≤ 1 := by
        rw [← Set.image_univ]
        exact (Set.ncard_image_le Set.finite_univ).trans (by simpa [n] using hn1)
      exact (Set.ncard_le_ncard himg (Set.finite_range _)).trans hle1
    exact ⟨f, hc, hdiam, (by exact_mod_cast hvol1 : (f.volume : ℝ) ≤ 1).trans (le_max_left _ _)⟩
  · refine ⟨f, hc, hdiam, hvol.trans (max_le (le_max_left _ _) (le_trans ?_ (le_max_right 1 _)))⟩
    set k := Nat.clog 2 n; have hk1 : 1 ≤ k := Nat.clog_pos (by decide) (by omega)
    have h6k : ((6 * k - 2 + 1 : ℕ) : ℝ) = 6 * (k : ℝ) - 1 := by
      rw [show 6 * k - 2 + 1 = 6 * k - 1 by omega, Nat.cast_sub (by omega)]; push_cast; rfl
    rw [h6k]; have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : (n : ℝ) + (d : ℝ) * n / 2 * (6 * (k : ℝ) - 1) =
        (n : ℝ) * (1 + 3 * (d : ℝ) * k - (d : ℝ) / 2) := by ring
    rw [h1]
    have hmul := mul_le_mul_of_nonneg_left
      (show 1 + 3 * (d : ℝ) * k - (d : ℝ) / 2 ≤ (d : ℝ) * (3 * (k : ℝ) + 1 / 2) by linarith)
      (Nat.cast_nonneg n)
    linarith

/-- Quantitative coarse $2d$-wiring into the $4$-regular switch-and-move lamplighter Cayley graph:
every finite graph $\Gamma$ on $n = |V(\Gamma)|$ vertices with maximum degree at most $d \ge 1$
admits a coarse $2d$-wiring $f$ with $\mathrm{diam}(f) \le 4(\lceil \log_2 n \rceil + 1)$ and
$\mathrm{vol}(f) \le \max(1, d n (2\lceil \log_2 n \rceil + 3/2))$. -/
theorem exists_coarse_wiring_lamplighterSwitchMove {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d) (hΓ : Γ.HasMaxDegreeLE d) :
    ∃ f : Wiring Γ lamplighterSwitchMoveCayleyGraph,
      f.IsCoarse (2 * d) ∧
      f.diam ≤ 4 * ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) ∧
      (f.volume : ℝ) ≤
        max 1 ((d : ℝ) * Fintype.card V * (2 * (Nat.clog 2 (Fintype.card V) : ℝ) + 3 / 2)) := by
  have hfm : ∀ (m : ℕ) (b : ℕ → Bool) (p : ℕ), p < m →
      ∃ w : lamplighterSwitchMoveCayleyGraph.Walk (lampConfig m b p)
          (lampConfig m (setBit b p (!(b p))) (p + 1)),
        w.length ≤ 1 ∧ ∀ x ∈ w.support, x = lampConfig m b p ∨
          x = lampConfig m (setBit b p (!(b p))) p ∨
          x = lampConfig m (setBit b p (!(b p))) (p + 1) := fun m b p hp ↦
    ⟨Walk.cons (switchMove_adj_switchStepPos b hp) .nil, le_rfl, fun _ hx ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl; · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)⟩
  let bitWalk : ∀ k, 1 ≤ k → ∀ i j : ℕ, lamplighterSwitchMoveCayleyGraph.Walk
      (lampConfig (2 * k) (doubleBits k i) 0) (lampConfig (2 * k) (doubleBits k j) 0) :=
    fun k _ i j ↦
      ((forwardSweep switchMove_adj_stepPos hfm k i j (2 * k) 0 (by omega)).copy
        (by rw [show sweepBits k i j 0 = doubleBits k i by funext s; simp [sweepBits]])
        (by rw [zero_add]; exact lampConfig_eq_of_agree fun s hs ↦ by simp [sweepBits, hs])).append
        (returnSweep switchMove_adj_stepNeg (2 * k) (doubleBits k j) (2 * k))
  obtain ⟨f, hc, hdiam, hvol⟩ := exists_coarse_wiring_of_bitWalk hd hΓ
    connected_lamplighterSwitchMoveCayleyGraph (fun k ↦ 2 * k + 1)
    (fun k ↦ 4 * ((k : ℝ) + 1)) (fun k ↦ 4 * k) (fun _ ↦ by positivity) bitWalk
    (fun k _ i j ↦ by
      dsimp only [bitWalk]
      rw [Walk.length_append, Walk.length_copy, (returnSweep_spec switchMove_adj_stepNeg _ _ _).1]
      have h1 := (forwardSweep_spec le_rfl switchMove_adj_stepPos hfm k i j (2 * k) 0 (by omega)).1
      omega)
    (fun k _ i j w hw ↦ by
      dsimp only [bitWalk] at hw; rw [Walk.support_append, List.mem_append] at hw
      rcases hw with h1 | h2
      · rw [Walk.support_copy] at h1
        obtain ⟨⟨_, p, hp, rfl⟩, hs⟩ :=
          (forwardSweep_spec le_rfl switchMove_adj_stepPos hfm k i j (2 * k) 0 (by omega)).2 w h1
        exact ⟨lampConfig_inLampWindow _ (by omega) (by omega), hs⟩
      · obtain ⟨q, hq, rfl⟩ := (returnSweep_spec switchMove_adj_stepNeg _ _ _).2 w
          (List.mem_of_mem_tail h2)
        refine ⟨lampConfig_inLampWindow _ (by omega) (by omega), Or.inr fun s hs ↦ ?_⟩
        rw [lampConfig_left_of_lt _ q s (by omega)]; simp [doubleBits, hs])
    (fun k _ u v hu hv ↦ by
      have hdist := window_dist_le connected_lamplighterSwitchMoveCayleyGraph (c := 1)
        (switchMove_adj_stepPos (2 * k + 1))
        (fun b _ ht ↦ (dist_eq_one_iff_adj.mpr (switchMove_adj_switchStepPos b ht)).le)
        le_rfl hu hv
      have hd_r : (lamplighterSwitchMoveCayleyGraph.dist u v : ℝ) ≤ (2 * (2 * k + 1) : ℕ) := by
        exact_mod_cast hdist
      push_cast at hd_r; linarith)
    (fun k _ _ ↦ lampConfig_inLampWindow _ (by omega) (by omega))
  refine ⟨f, hc, hdiam, hvol.trans (max_le (le_max_left _ _) (le_trans ?_ (le_max_right 1 _)))⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcast : ((4 * Nat.clog 2 (Fintype.card V) + 1 : ℕ) : ℝ) =
      4 * (Nat.clog 2 (Fintype.card V) : ℝ) + 1 := by push_cast; rfl
  rw [hcast]
  have h1 : (Fintype.card V : ℝ) + (d : ℝ) * Fintype.card V / 2 *
      (4 * (Nat.clog 2 (Fintype.card V) : ℝ) + 1) =
      (Fintype.card V : ℝ) * (1 + 2 * (d : ℝ) * Nat.clog 2 (Fintype.card V) + (d : ℝ) / 2) := by
    ring
  rw [h1]
  have hmul := mul_le_mul_of_nonneg_left
    (show 1 + 2 * (d : ℝ) * Nat.clog 2 (Fintype.card V) + (d : ℝ) / 2 ≤
      (d : ℝ) * (2 * (Nat.clog 2 (Fintype.card V) : ℝ) + 3 / 2) by linarith)
    (Nat.cast_nonneg (Fintype.card V))
  linarith

/-- Quantitative coarse $2d$-wiring into the Diestel--Leader graph $\mathrm{DL}(2, 2)$:
every finite graph $\Gamma$ on $n = |V(\Gamma)|$ vertices with maximum degree at most $d \ge 1$
admits a coarse $2d$-wiring $f : \Gamma \to \mathrm{DL}(2, 2)$ with
$\mathrm{diam}(f) \le 4(\lceil \log_2 n \rceil + 1)$ and
$\mathrm{vol}(f) \le \max(1, d n (2\lceil \log_2 n \rceil + 3/2))$. -/
theorem exists_coarse_wiring_diestelLeaderTwo {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d) (hΓ : Γ.HasMaxDegreeLE d) :
    ∃ f : Wiring Γ diestelLeaderTwo,
      f.IsCoarse (2 * d) ∧
      f.diam ≤ 4 * ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) ∧
      (f.volume : ℝ) ≤
        max 1 ((d : ℝ) * Fintype.card V * (2 * (Nat.clog 2 (Fintype.card V) : ℝ) + 3 / 2)) := by
  obtain ⟨f₀, hc, hd_le, hv_le⟩ := exists_coarse_wiring_lamplighterSwitchMove hd hΓ
  let eY := lamplighterSwitchMoveIsoDiestelLeaderTwo
  let f : Wiring Γ diestelLeaderTwo :=
    { vertexMap := fun v ↦ eY (f₀.vertexMap v)
      edgeWalk := fun e ↦ (f₀.edgeWalk e).map eY.toHom }
  have himg : f.imageVerts = eY '' f₀.imageVerts := by
    ext w₂; constructor
    · intro hw; rcases Wiring.mem_imageVerts_iff.mp hw with ⟨v, rfl⟩ | ⟨e, he⟩
      · exact ⟨f₀.vertexMap v, f₀.vertexMap_mem_imageVerts v, rfl⟩
      · simp only [f, Walk.support_map, List.mem_map] at he
        obtain ⟨w₁, hw₁, rfl⟩ := he
        exact ⟨w₁, Wiring.mem_imageVerts_iff.mpr (Or.inr ⟨e, hw₁⟩), rfl⟩
    · rintro ⟨w₁, hw₁, rfl⟩; rcases Wiring.mem_imageVerts_iff.mp hw₁ with ⟨v, rfl⟩ | ⟨e, he⟩
      · exact Wiring.mem_imageVerts_iff.mpr (Or.inl ⟨v, rfl⟩)
      · exact Wiring.mem_imageVerts_iff.mpr (Or.inr ⟨e, by simp [f, he]⟩)
  refine ⟨f, ⟨fun w₂ ↦ (Set.encard_le_encard fun v hv ↦ by
      simpa [f, eY.eq_symm_apply] using hv).trans (hc.1 (eY.symm w₂)),
    fun e₂' ↦ (Set.encard_le_encard fun e he ↦ by
      simp only [f, Set.mem_ofPred_eq, Walk.edges_map, List.mem_map] at he
      obtain ⟨e₁', he₁', heq⟩ := he
      have heq' : Sym2.map eY.symm e₂' = e₁' := by rw [← heq, Sym2.map_map]; simp
      exact heq' ▸ he₁').trans (hc.2 (Sym2.map eY.symm e₂'))⟩, ?_, ?_⟩
  · refine Wiring.diam_le_of_forall_dist_le connected_diestelLeaderTwo (f₀.diam_nonneg.trans hd_le)
      fun x hx y hy ↦ ?_
    rw [himg] at hx hy; obtain ⟨x₁, hx₁, rfl⟩ := hx; obtain ⟨y₁, hy₁, rfl⟩ := hy
    rw [eY.dist_eq]
    have hsup : (lamplighterSwitchMoveCayleyGraph.edist x₁ y₁ : ENNReal) ≤
        ⨆ a ∈ f₀.imageVerts, ⨆ b ∈ f₀.imageVerts,
          (lamplighterSwitchMoveCayleyGraph.edist a b : ENNReal) :=
      le_iSup₂_of_le x₁ hx₁ (le_iSup₂_of_le y₁ hy₁ le_rfl)
    have hcoe : ∀ a b, (lamplighterSwitchMoveCayleyGraph.edist a b : ENNReal) =
        (lamplighterSwitchMoveCayleyGraph.dist a b : ENNReal) := fun a b ↦ by
      rw [← (connected_lamplighterSwitchMoveCayleyGraph a b).coe_dist_eq_edist, ENat.toENNReal_coe]
    have hne : (⨆ a ∈ f₀.imageVerts, ⨆ b ∈ f₀.imageVerts,
        (lamplighterSwitchMoveCayleyGraph.edist a b : ENNReal)) ≠ ⊤ := by
      classical
      have hfin := f₀.imageVerts_finite; let S := hfin.toFinset
      refine ne_top_of_le_ne_top
        (ENNReal.natCast_ne_top (S.sup fun a ↦ S.sup fun b ↦
          lamplighterSwitchMoveCayleyGraph.dist a b))
        (iSup₂_le fun a ha ↦ iSup₂_le fun b hb ↦ ?_)
      rw [hcoe]
      exact Nat.cast_le.mpr (le_trans (Finset.le_sup (f := fun z ↦
          lamplighterSwitchMoveCayleyGraph.dist a z) (hfin.mem_toFinset.mpr hb))
        (Finset.le_sup (f := fun z ↦ S.sup fun w ↦ lamplighterSwitchMoveCayleyGraph.dist z w)
          (hfin.mem_toFinset.mpr ha)))
    have htr := ENNReal.toReal_mono hne hsup
    rw [hcoe, ENNReal.toReal_natCast] at htr; exact htr.trans hd_le
  · rw [Wiring.volume_def, himg, Set.ncard_image_of_injective _ eY.injective, ← Wiring.volume_def]
    exact hv_le

private lemma asymptotic_bounds_of_clog {V W : Type*} [Fintype V]
    {Γ : SimpleGraph V} {Y : SimpleGraph W} (hY : Y.Connected) {d : ℕ} (hd : 1 ≤ d)
    (f : Wiring Γ Y) {a b c₀ c₁ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hdiam : f.diam ≤ a * (Nat.clog 2 (Fintype.card V) : ℝ) + b)
    (hvol : (f.volume : ℝ) ≤
      max 1 ((d : ℝ) * Fintype.card V * (c₀ * (Nat.clog 2 (Fintype.card V) : ℝ) + c₁))) :
    let C := max (2 * (a + b) + 2 * a) (max 2 (2 * c₀ + 2 * (c₀ + c₁)) * (d : ℝ))
    f.diam ≤ C * Real.log (1 + Fintype.card V) ∧
    (f.volume : ℝ) ≤ C * Fintype.card V * Real.log (1 + Fintype.card V) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  have hclog_fn : ∀ m : ℕ, (Nat.clog 2 m : ℝ) ≤ 2 * Real.log (1 + (m : ℝ)) + 1 := fun m ↦ by
    by_cases hm : m ≤ 1
    · rw [Nat.clog_of_right_le_one hm 2, Nat.cast_zero]
      have h1 : (1 : ℝ) ≤ 1 + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      linarith [Real.log_nonneg h1]
    · have hpow : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < (m : ℝ) := by
        exact_mod_cast Nat.pow_pred_clog_lt_self 2 (by omega : 1 < m)
      have hlog_lt := Real.log_lt_log (by positivity)
        (show (2 : ℝ) ^ (Nat.clog 2 m - 1) < 1 + m by linarith)
      rw [Real.log_pow] at hlog_lt
      have hk1 : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by decide) (by omega)
      rw [show ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 by
        rw [Nat.cast_sub hk1]; simp] at hlog_lt
      have hk1_r : (1 : ℝ) ≤ Nat.clog 2 m := by exact_mod_cast hk1
      nlinarith
  set n := Fintype.card V
  set C := max (2 * (a + b) + 2 * a) (max 2 (2 * c₀ + 2 * (c₀ + c₁)) * (d : ℝ))
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hC1 : 2 * (a + b) + 2 * a ≤ C := le_max_left _ _
  have hC2 : max 2 (2 * c₀ + 2 * (c₀ + c₁)) * (d : ℝ) ≤ C := le_max_right _ _
  have hC_nn : 0 ≤ C := le_trans (by positivity) hC1
  constructor
  · by_cases hn1 : n ≤ 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1
      have hdiam0 : f.diam = 0 := le_antisymm
        (Wiring.diam_le_of_forall_dist_le hY le_rfl fun x hx y hy ↦ by
          have hmem : ∀ w ∈ f.imageVerts, ∃ v : V, f.vertexMap v = w := fun w hw ↦ by
            rcases Wiring.mem_imageVerts_iff.mp hw with ⟨v, hv⟩ | ⟨e, _⟩; · exact ⟨v, hv⟩
            · exact False.elim (edgeFst_ne_edgeSnd Γ e (Subsingleton.elim _ _))
          obtain ⟨vx, rfl⟩ := hmem x hx; obtain ⟨vy, rfl⟩ := hmem y hy
          rw [Subsingleton.elim vx vy]; simp) f.diam_nonneg
      rw [hdiam0]
      exact mul_nonneg hC_nn (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    · have hlogn : (1 / 2 : ℝ) ≤ Real.log (1 + (n : ℝ)) :=
        hlog2.trans (Real.log_le_log (by norm_num) (by
          have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
          linarith))
      have hclog := hclog_fn n
      have h1 : a * (Nat.clog 2 n : ℝ) + b ≤ (2 * (a + b) + 2 * a) * Real.log (1 + (n : ℝ)) := by
        nlinarith
      exact hdiam.trans (h1.trans (mul_le_mul_of_nonneg_right hC1 (by linarith)))
  · by_cases hn0 : n = 0
    · have hE : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
      have hemp : f.imageVerts = ∅ := by
        ext w; simp only [Wiring.mem_imageVerts_iff, Set.mem_empty_iff_false, iff_false, not_or]
        exact ⟨fun ⟨v, _⟩ ↦ isEmptyElim v, fun ⟨e, _⟩ ↦ isEmptyElim (edgeFst Γ e)⟩
      rw [Wiring.volume_def, hemp, Set.ncard_empty, Nat.cast_zero, hn0]; simp
    · have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hlogn : (1 / 2 : ℝ) ≤ Real.log (1 + (n : ℝ)) :=
        hlog2.trans (Real.log_le_log (by norm_num) (by linarith))
      have hclog := hclog_fn n; have hdn : (1 : ℝ) ≤ (d : ℝ) * n := by nlinarith
      refine hvol.trans (max_le ?_ ?_)
      · have h2d : 2 * (d : ℝ) ≤ C := (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity)).trans hC2
        have hstep : 1 ≤ (2 * (d : ℝ)) * (n : ℝ) * Real.log (1 + (n : ℝ)) := by nlinarith
        exact hstep.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2d (by positivity)) (by linarith))
      · have hcoef : (2 * c₀ + 2 * (c₀ + c₁)) * (d : ℝ) ≤ C :=
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hC2
        have hinner : c₀ * (Nat.clog 2 n : ℝ) + c₁ ≤
            (2 * c₀ + 2 * (c₀ + c₁)) * Real.log (1 + (n : ℝ)) := by nlinarith
        have hmul1 : (d : ℝ) * n * (c₀ * (Nat.clog 2 n : ℝ) + c₁) ≤
            ((2 * c₀ + 2 * (c₀ + c₁)) * (d : ℝ)) * (n : ℝ) * Real.log (1 + (n : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hinner (show (0 : ℝ) ≤ (d : ℝ) * n by positivity)
          linarith
        exact hmul1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by linarith))

/-- **Asymptotic Barrett--Hume theorem into the standard lamplighter Cayley graph**
(`thm:cw-lamplighter-wiring` / `thm:wirDL22`): for every $d \ge 1$ there exists $C > 0$ such that
every finite graph $\Gamma$ on $n = |V(\Gamma)|$ vertices with maximum degree at most $d$ admits a
coarse $2d$-wiring $f : \Gamma \to Y_{\mathrm{LL}}$ with $\mathrm{diam}(f) \le C \ln(1 + n)$ and
$\mathrm{vol}(f) \le C n \ln(1 + n)$. -/
theorem exists_coarse_wiring_lamplighter_log {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] (Γ : SimpleGraph V), Γ.HasMaxDegreeLE d →
      ∃ f : Wiring Γ lamplighterStandardCayleyGraph,
        f.IsCoarse (2 * d) ∧
        f.diam ≤ C * Real.log (1 + Fintype.card V) ∧
        (f.volume : ℝ) ≤ C * Fintype.card V * Real.log (1 + Fintype.card V) := by
  refine ⟨max (2 * (6 + 0) + 2 * 6) (max 2 (2 * 3 + 2 * (3 + 1 / 2)) * (d : ℝ)),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun {V} _ Γ hΓ ↦ ?_⟩
  obtain ⟨f, hc, hdiam, hvol⟩ := exists_coarse_wiring_lamplighterStandard hd hΓ
  have ⟨hd', hv'⟩ := asymptotic_bounds_of_clog connected_lamplighterStandardCayleyGraph hd f
    (a := 6) (b := 0) (c₀ := 3) (c₁ := 1 / 2) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by simpa using hdiam) hvol
  exact ⟨f, hc, hd', hv'⟩

/-- **Asymptotic Barrett--Hume theorem into $\mathrm{DL}(2, 2)$** (`thm:cw-lamplighter-wiring` /
`thm:wirDL22`): for every $d \ge 1$ there exists $C > 0$ such that every finite graph $\Gamma$ on
$n = |V(\Gamma)|$ vertices with maximum degree at most $d$ admits a coarse $2d$-wiring
$f : \Gamma \to \mathrm{DL}(2, 2)$ with $\mathrm{diam}(f) \le C \ln(1 + n)$ and
$\mathrm{vol}(f) \le C n \ln(1 + n)$. -/
theorem exists_coarse_wiring_diestelLeaderTwo_log {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] (Γ : SimpleGraph V), Γ.HasMaxDegreeLE d →
      ∃ f : Wiring Γ diestelLeaderTwo,
        f.IsCoarse (2 * d) ∧
        f.diam ≤ C * Real.log (1 + Fintype.card V) ∧
        (f.volume : ℝ) ≤ C * Fintype.card V * Real.log (1 + Fintype.card V) := by
  refine ⟨max (2 * (4 + 4) + 2 * 4) (max 2 (2 * 2 + 2 * (2 + 3 / 2)) * (d : ℝ)),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun {V} _ Γ hΓ ↦ ?_⟩
  obtain ⟨f, hc, hdiam, hvol⟩ := exists_coarse_wiring_diestelLeaderTwo hd hΓ
  have ⟨hd', hv'⟩ := asymptotic_bounds_of_clog connected_diestelLeaderTwo hd f
    (a := 4) (b := 4) (c₀ := 2) (c₁ := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) hvol
  exact ⟨f, hc, hd', hv'⟩

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

/-- Positive `[Nontrivial]` witness: the complete graph $K_3$ (max degree $2$) admits a coarse
$4$-wiring into $\mathrm{DL}(2, 2)$ with diameter at most $12$ and volume at most $33$. -/
theorem exists_coarse_wiring_completeGraph_fin3_diestelLeaderTwo :
    ∃ f : Wiring (⊤ : SimpleGraph (Fin 3)) diestelLeaderTwo,
      f.IsCoarse 4 ∧ f.diam ≤ 12 ∧ f.volume ≤ 33 := by
  have hdeg : (⊤ : SimpleGraph (Fin 3)).HasMaxDegreeLE 2 := by
    rw [hasMaxDegreeLE_iff_degree_le]; intro v; fin_cases v <;> decide
  obtain ⟨f, hc, hdiam, hvol⟩ := exists_coarse_wiring_diestelLeaderTwo (d := 2) (by decide) hdeg
  have hclog : Nat.clog 2 (Fintype.card (Fin 3)) = 2 := by decide
  rw [hclog] at hdiam hvol
  rw [Fintype.card_fin] at hvol
  refine ⟨f, hc, by norm_num at hdiam ⊢; linarith, ?_⟩
  norm_num at hvol; exact_mod_cast hvol

/-- Sharpness witness: the hypothesis `1 ≤ d` cannot be dropped to `d = 0`, because no nonempty
graph (e.g., `(⊥ : SimpleGraph (Fin 1))`) admits a coarse `(2 * 0)`-wiring into
$\mathrm{DL}(2, 2)$. -/
theorem not_exists_coarse_wiring_zero_diestelLeaderTwo :
    ¬ ∃ f : Wiring (⊥ : SimpleGraph (Fin 1)) diestelLeaderTwo, f.IsCoarse (2 * 0) := by
  rintro ⟨f, hf⟩; exact not_isCoarse_zero_of_nonempty f hf

end SimpleGraph

end
