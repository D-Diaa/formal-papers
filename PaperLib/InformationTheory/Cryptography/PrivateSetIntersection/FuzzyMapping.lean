module

public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation

import CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fuzzy Mapping, Fuzzy OPRF, and General-`L_p` Fuzzy PSI with Large Hyperballs

Formalization of the black-box Fuzzy Mapping, Fuzzy OPRF, and general-`L_p` Fuzzy Private Set
Intersection (PSI) framework of van Baarsen and Pu (EUROCRYPT 2024, ePrint 2024/330) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions & results

1. **Exact integer `L_p` Minkowski metric**: `distLpPow`, `distL1`, `distLinf`, `ballLp`, `ballL1`,
   `ballLinf`, `IsSeparatedLp`, `ballLp_eq_ballL1_of_p1`, `coord_dist_le_of_distLpPow_le`,
   `ballLp_subset_ballLinf`, `distLp_minkowski`, and `disjoint_ballLp_of_separated`.
2. **Black-box two-message `FuzzyMapping` & `FuzzyOPRF` (vBP '24 Def. 3.1)**: unified execution
   PMF `FuzzyMapping.exec` shared across `IsConsistent`, `IsOutOfBallUniform`, and
   `IsReceiverPrivate`, together with `FuzzyOPRF`.
3. **Black-box compilers (vBP '24 Thms. 3.3 & 4.1)**: `toFuzzyOPRF` & `fuzzyOPRF_of_fuzzyMapping`
   (exact preservation of consistency, out-of-ball uniformity, and receiver privacy),
   `fuzzyPSIFunctionality`, `fuzzyPSI_of_fuzzyMapping_correct`
   (`≤ nS * ε_corr + (nS * nR : ℝ) / |Y| + nS * ε_out`),
   `fuzzyPSI_of_fuzzyMapping_receiver_private` (`≤ ε_hide`),
   `fuzzyPSI_of_fuzzyMapping_sender_private` (`≤ nS * ε_out + (nS * nR : ℝ) / |Y|`), and
   `dhOPRF2ExactFuzzyMapping` via `Cslib.Crypto.Protocols.OPRF`.
4. **General-`L_p` additive-share threshold instantiation**: `distLpPowMod`, `coordShare`,
   `receiverMaskSum`, `senderDistShare`, `distLpPowMod_val_eq_distLpPow`,
   `senderDistShare_threshold_iff`, `coordShare_uniform`, `senderDistShare_uniform`,
   `lp_wraparound_false_match` (sharpness counterexample when `d * maxDiff ^ p ≥ M`), and
   `vbp24LpFuzzyMapping` with exact consistency and out-of-ball uniformity under
   `d * (B - 1) ^ p < M`.
5. **Non-vacuity witness**: `witness_vbp24_L2_d2_delta2` at `p = 2, d = 2, δ = 2, M = 101`,
   `Y = ZMod 17`, plus wraparound counterexample at `M = 72`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Cslib.Probability.PMF
open Cslib.Probability.PMF (uniformOfFintype)

namespace PaperLib.InformationTheory.Cryptography.PrivateSetIntersection

/-- Black-box two-message fuzzy mapping protocol (van Baarsen–Pu, EUROCRYPT '24, Def. 3.1). -/
structure FuzzyMapping (nR : ℕ) (X Y Msg1 Msg2 St K : Type) where
  /-- Receiver first-message and state generator on `nR` centers. -/
  fmGen : (Fin nR → X) → PMF (St × Msg1)
  /-- Sender key and second-message generator on `Msg1`. -/
  fmEval : Msg1 → PMF (K × Msg2)
  /-- Sender evaluation on any point `x : X` under key `k : K`. -/
  fmSenderMap : K → X → Y
  /-- Receiver output derivation on all `nR` centers from `(st, m2)`. -/
  fmReceiverDerive : St → Msg2 → Fin nR → Y

namespace FuzzyMapping

/-! ### Section 1: Exact Integer `L_p` Minkowski Metric -/

section LpMetric

/-- Exact integer `p`-th power `L_p` Minkowski distance `∑ i, |x i - y i|^p` on `Fin d → ℤ`. -/
def distLpPow {d : ℕ} (p : ℕ) (x y : Fin d → ℤ) : ℕ := ∑ i : Fin d, (x i - y i).natAbs ^ p

/-- Exact integer `L_1` distance `∑ i, |x i - y i|` on `Fin d → ℤ`. -/
def distL1 {d : ℕ} (x y : Fin d → ℤ) : ℕ := ∑ i : Fin d, (x i - y i).natAbs

/-- Exact integer `L_∞` distance `max_i |x i - y i|` on `Fin d → ℤ`. -/
def distLinf {d : ℕ} (x y : Fin d → ℤ) : ℕ := Finset.univ.sup fun i : Fin d => (x i - y i).natAbs

/-- Closed integer `L_p` hyperball of radius `δ` centered at `c`: `{x | distLpPow p x c ≤ δ^p}`. -/
def ballLp {d : ℕ} (p δ : ℕ) (c : Fin d → ℤ) : Set (Fin d → ℤ) := {x | distLpPow p x c ≤ δ ^ p}

/-- Closed integer `L_1` ball of radius `δ` centered at `c`. -/
def ballL1 {d : ℕ} (δ : ℕ) (c : Fin d → ℤ) : Set (Fin d → ℤ) := {x | distL1 x c ≤ δ}

/-- Closed integer `L_∞` hypercube of radius `δ` centered at `c`. -/
def ballLinf {d : ℕ} (δ : ℕ) (c : Fin d → ℤ) : Set (Fin d → ℤ) := {x | distLinf x c ≤ δ}

/-- Pairwise strict `2 * δ`-separation of `n` integer centers in the `L_p` metric. -/
def IsSeparatedLp {d n : ℕ} (p δ : ℕ) (X : Fin n → Fin d → ℤ) : Prop :=
  ∀ i j : Fin n, i ≠ j → (2 * δ) ^ p < distLpPow p (X i) (X j)

/-- Symmetry of `distLpPow`. -/
theorem distLpPow_comm {d : ℕ} (p : ℕ) (x y : Fin d → ℤ) :
    distLpPow p x y = distLpPow p y x :=
  Finset.sum_congr rfl fun i _ => by rw [show x i - y i = -(y i - x i) by ring, Int.natAbs_neg]

/-- Zero self-distance for `1 ≤ p`. -/
theorem distLpPow_self {d p : ℕ} (hp : 1 ≤ p) (x : Fin d → ℤ) : distLpPow p x x = 0 := by
  simp [distLpPow, show p ≠ 0 by omega]

/-- For `1 ≤ p`, `distLpPow p x y = 0` if and only if `x = y`. -/
theorem distLpPow_eq_zero_iff {d p : ℕ} (hp : 1 ≤ p) (x y : Fin d → ℤ) :
    distLpPow p x y = 0 ↔ x = y := by
  have hp0 : p ≠ 0 := by omega
  constructor
  · intro h; funext i
    have hi := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp ((pow_eq_zero_iff hp0).mp hi))
  · rintro rfl; exact distLpPow_self hp x

/-- For `p = 1`, the `L_p` hyperball coincides with the `L_1` ball. -/
theorem ballLp_eq_ballL1_of_p1 {d : ℕ} (δ : ℕ) (c : Fin d → ℤ) :
    ballLp 1 δ c = ballL1 δ c := by ext x; simp [ballLp, ballL1, distLpPow, distL1]

/-- Every point in `ballLp p δ c` (for `1 ≤ p`) has every coordinate within `δ` of `c`. -/
theorem coord_dist_le_of_distLpPow_le {d p δ : ℕ} (hp : 1 ≤ p) {x c : Fin d → ℤ}
    (h : distLpPow p x c ≤ δ ^ p) (i : Fin d) : (x i - c i).natAbs ≤ δ := by
  have hterm : (x i - c i).natAbs ^ p ≤ distLpPow p x c :=
    Finset.single_le_sum (f := fun j => (x j - c j).natAbs ^ p)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact (Nat.pow_le_pow_iff_left (by omega : p ≠ 0)).mp (hterm.trans h)

/-- For `1 ≤ p`, every `L_p` hyperball of radius `δ` is contained in `ballLinf δ c`. -/
theorem ballLp_subset_ballLinf {d p δ : ℕ} (hp : 1 ≤ p) (c : Fin d → ℤ) :
    ballLp p δ c ⊆ ballLinf δ c := by
  intro x hx; change distLinf x c ≤ δ
  exact Finset.sup_le fun i _ => coord_dist_le_of_distLpPow_le hp hx i

/-- Minkowski triangle inequality for integer `L_p` distances (`1 ≤ p`). -/
theorem distLp_minkowski {d p : ℕ} (hp : 1 ≤ p) (x y z : Fin d → ℤ) :
    (distLpPow p x z : ℝ) ^ (1 / (p : ℝ)) ≤
      (distLpPow p x y : ℝ) ^ (1 / (p : ℝ)) + (distLpPow p y z : ℝ) ^ (1 / (p : ℝ)) := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hconv : ∀ (u v : Fin d → ℤ),
      (∑ i : Fin d, (((u i - v i).natAbs : ℝ) ^ (p : ℝ))) = (distLpPow p u v : ℝ) := fun u v => by
    rw [distLpPow, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.cast_pow, Real.rpow_natCast]
  have hsum_le : (distLpPow p x z : ℝ) ≤
      ∑ i : Fin d, (((x i - y i).natAbs : ℝ) + ((y i - z i).natAbs : ℝ)) ^ (p : ℝ) := by
    rw [← hconv x z]
    refine Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by positivity)
    have htri : (x i - z i).natAbs ≤ (x i - y i).natAbs + (y i - z i).natAbs := by
      rw [show x i - z i = (x i - y i) + (y i - z i) by ring]; exact Int.natAbs_add_le _ _
    exact_mod_cast htri
  have hmink := Real.Lp_add_le_of_nonneg (Finset.univ : Finset (Fin d)) hpR
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
    (f := fun i => ((x i - y i).natAbs : ℝ)) (g := fun i => ((y i - z i).natAbs : ℝ))
  simpa only [hconv] using
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hsum_le (by positivity)).trans hmink

/-- Pairwise disjointness of `L_p` hyperballs of radius `δ` around strictly `(2 * δ)`-separated
centers (`1 ≤ p`), proved via Minkowski's inequality. -/
theorem disjoint_ballLp_of_separated {d n p δ : ℕ} (hp : 1 ≤ p) (X : Fin n → Fin d → ℤ)
    (hsep : ∀ i j : Fin n, i ≠ j → (2 * δ) ^ p < distLpPow p (X i) (X j)) :
    Pairwise fun i j => Disjoint (ballLp p δ (X i)) (ballLp p δ (X j)) := by
  intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound : ∀ u v : Fin d → ℤ, distLpPow p u v ≤ δ ^ p →
      (distLpPow p u v : ℝ) ^ (1 / (p : ℝ)) ≤ (δ : ℝ) := fun u v huv => by
    have h1 : (distLpPow p u v : ℝ) ≤ (δ : ℝ) ^ (p : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast huv
    calc (distLpPow p u v : ℝ) ^ (1 / (p : ℝ))
        ≤ ((δ : ℝ) ^ (p : ℝ)) ^ (1 / (p : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
      _ = (δ : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have h1 := hbound (X i) x (by rw [distLpPow_comm]; exact hxi)
  have h2 := hbound x (X j) hxj
  have htri : (distLpPow p (X i) (X j) : ℝ) ^ (1 / (p : ℝ)) ≤ ((2 * δ : ℕ) : ℝ) := by
    have hm := distLp_minkowski hp (X i) x (X j); push_cast; linarith
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) htri p
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one, ← Nat.cast_pow] at hpow
  exact (not_le_of_gt (hsep i j hij)) (Nat.cast_le.mp hpow)

/-- Upper bound on `distLpPow` when every coordinate difference is bounded by `maxDiff`. -/
theorem distLpPow_le_of_coord_bound {d p maxDiff : ℕ} {x y : Fin d → ℤ}
    (h : ∀ i : Fin d, (x i - y i).natAbs ≤ maxDiff) : distLpPow p x y ≤ d * maxDiff ^ p :=
  (Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (h i) p).trans_eq (by simp)

end LpMetric

/-! ### Internal PMF & Statistical Distance Helpers -/

section Helpers

private theorem map_const_eq_pure {α β : Type*} (p : PMF α) (b : β) :
    p.map (fun _ => b) = PMF.pure b := by
  rw [← PMF.bind_pure_comp]; exact PMF.bind_const p (PMF.pure b)

private theorem toOuterMeasure_eq_zero_of_support {α : Type*} (p : PMF α) (E : Set α)
    (h : ∀ a ∈ p.support, a ∉ E) : p.toOuterMeasure E = 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]; intro a
  by_cases ha : a ∈ p.support
  · simp [h a ha]
  · simp [show p a = 0 by simpa [PMF.mem_support_iff] using ha]

private theorem toOuterMeasure_univ {α : Type*} (p : PMF α) : p.toOuterMeasure Set.univ = 1 := by
  simp [PMF.toOuterMeasure_apply, p.tsum_coe]

private theorem toOuterMeasure_bind_map_pullback {α β γ : Type*} (p : PMF α) (q : PMF β)
    (f : α → β → γ) (E : Set γ) (A : Set α)
    (h : ∀ a b, f a b ∈ E ↔ a ∈ A) :
    (p.bind fun a => q.map fun b => f a b).toOuterMeasure E = p.toOuterMeasure A := by
  rw [PMF.toOuterMeasure_bind_apply]
  have hinner : ∀ a : α, (q.map fun b => f a b).toOuterMeasure E = A.indicator 1 a := fun a => by
    rw [PMF.toOuterMeasure_map_apply]
    by_cases ha : a ∈ A
    · rw [show (f a ⁻¹' E) = Set.univ by ext b; simp [h a b, ha],
        toOuterMeasure_univ, Set.indicator_of_mem ha, Pi.one_apply]
    · rw [show (f a ⁻¹' E) = ∅ by ext b; simp [h a b, ha],
        Set.indicator_of_notMem ha]; simp
  simp_rw [hinner]; rw [← Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]

private theorem map_uniformOfFintype_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (uniformOfFintype α).map e = uniformOfFintype β := by
  have h := Cslib.Probability.PMF.uniformOfFintype_bind_bijective
    (f := e) e.bijective (k := PMF.pure) (k' := PMF.pure ∘ e) (fun _ => rfl)
  simpa only [PMF.bind_pure, PMF.bind_pure_comp] using h

private theorem uniformOfFintype_prod_bind {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (F : α → β → PMF γ) :
    (uniformOfFintype (α × β)).bind (fun p => F p.1 p.2) =
      (uniformOfFintype α).bind fun a => (uniformOfFintype β).bind fun b => F a b :=
  (Cslib.Probability.PMF.uniformOfFintype_bind_bind_equiv
    (Equiv.refl (α × β)) fun p => F p.1 p.2).symm

private theorem abs_toOuterMeasure_sub_le_dist {α : Type*} [Fintype α]
    (p q : PMF α) (E : Set α) :
    |(p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal| ≤ dist p q := by
  classical
  let score : α → ℝ := fun a => if a ∈ E then (1 / 2 : ℝ) else -1 / 2
  have hmean : ∀ r : PMF α, ∑ a, (r a).toReal * score a = (r.toOuterMeasure E).toReal - 1 / 2 :=
    fun r => by
      have hsplit : ∀ a, (r a).toReal * score a =
          (r a).toReal * (if a ∈ E then (1 : ℝ) else 0) - (r a).toReal * (1 / 2 : ℝ) :=
        fun a => by dsimp [score]; split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Cslib.Probability.PMF.sum_toReal, one_mul,
        ← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hbound := Cslib.Probability.PMF.abs_sum_mul_sub_le p q score (bound := 1 / 2)
    (fun a => by dsimp [score]; split_ifs <;> norm_num)
  rw [hmean p, hmean q] at hbound; linarith [show |(p.toOuterMeasure E).toReal - 1 / 2 -
    ((q.toOuterMeasure E).toReal - 1 / 2)| =
    |(p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal| by ring_nf]

private theorem abs_bool_true_sub_le_dist (p q : PMF Bool) :
    |(p true).toReal - (q true).toReal| ≤ dist p q := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using abs_toOuterMeasure_sub_le_dist p q {true}

private theorem dist_map_le_toOuterMeasure_ne {Ω β : Type*} [Fintype β]
    (p : PMF Ω) (f g : Ω → β) :
    dist (p.map f) (p.map g) ≤ (p.toOuterMeasure {ω | f ω ≠ g ω}).toReal := by
  classical
  let S : Finset β := Finset.univ.filter fun b => ((p.map g) b).toReal < ((p.map f) b).toReal
  have hsum : ∀ r : PMF β, ∑ b ∈ S, (r b).toReal = (r.toOuterMeasure (S : Set β)).toReal :=
    fun r => by rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]; simp [Finset.sum_ite_mem]
  have hsub : f ⁻¹' (S : Set β) ⊆ g ⁻¹' (S : Set β) ∪ {ω | f ω ≠ g ω} := fun ω hω =>
    if hfg : f ω = g ω then Or.inl (by simpa [hfg] using hω) else Or.inr hfg
  have hle_enn := (MeasureTheory.measure_mono hsub).trans
    (MeasureTheory.measure_union_le (μ := p.toOuterMeasure) _ _)
  have hne := fun E => Cslib.Probability.PMF.toOuterMeasure_ne_top p E
  have hle_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne _, hne _⟩) hle_enn
  rw [ENNReal.toReal_add (hne _) (hne _)] at hle_real
  rw [Cslib.Probability.PMF.dist_eq_sum_filter_lt, Finset.sum_sub_distrib, hsum, hsum,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  linarith

private theorem uniform_hit_range_le {nR : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    (rTags : Fin nR → Y) :
    ((uniformOfFintype Y).toOuterMeasure {u | ∃ j : Fin nR, u = rTags j}).toReal ≤
      (nR : ℝ) / (Fintype.card Y : ℝ) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    show (Finset.univ.filter (· ∈ {u : Y | ∃ j : Fin nR, u = rTags j})) =
      Finset.univ.image rTags by ext u; simp [eq_comm]]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))) (Nat.cast_nonneg _)

private def piUpdateInv {ι α : Type*} [DecidableEq ι] (x : ι) :
    Equiv.Perm ((ι → α) × α) where
  toFun p := (Function.update p.1 x p.2, p.1 x)
  invFun p := (Function.update p.1 x p.2, p.1 x)
  left_inv := fun ⟨f, a⟩ => by ext <;> simp [Function.update_idem, Function.update_eq_self]
  right_inv := fun ⟨f, a⟩ => by ext <;> simp [Function.update_idem, Function.update_eq_self]

private theorem uniformOfFintype_pi_update_swap {ι α γ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (x : ι) (g : (ι → α) → α → PMF γ) :
    ((uniformOfFintype (ι → α)).bind fun f =>
      (uniformOfFintype α).bind fun a => g (Function.update f x a) (f x)) =
    ((uniformOfFintype (ι → α)).bind fun f =>
      (uniformOfFintype α).bind fun a => g f a) := by
  rw [← uniformOfFintype_prod_bind (fun f a => g (Function.update f x a) (f x)),
    ← uniformOfFintype_prod_bind g]
  exact Cslib.Probability.PMF.uniformOfFintype_bind_equiv (piUpdateInv x) fun p => g p.1 p.2

private theorem uniformOfFintype_pi_coord {n : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    (i : Fin n) :
    (uniformOfFintype (Fin n → Y)).map (fun u => u i) = uniformOfFintype Y := by
  let emb : Fin 1 ↪ Fin n := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩
  have h := Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := Y) emb
  have h1 := map_uniformOfFintype_equiv (Equiv.funUnique (Fin 1) Y)
  rw [← h1, ← h, PMF.map_comp]; rfl

private theorem toOuterMeasure_bind_toReal_le {α β : Type*} (p : PMF α) (k : α → PMF β)
    (E : Set β) {B : ℝ} (hB : 0 ≤ B) (h : ∀ a, ((k a).toOuterMeasure E).toReal ≤ B) :
    ((p.bind k).toOuterMeasure E).toReal ≤ B := by
  have henn : (p.bind k).toOuterMeasure E ≤ ENNReal.ofReal B :=
    Cslib.Probability.PMF.toOuterMeasure_bind_le p k E fun a => by
      rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top (k a) E)]
      exact ENNReal.ofReal_le_ofReal (h a)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans_eq (ENNReal.toReal_ofReal hB)

end Helpers

/-! ### Section 2: Black-Box 2-Message `FuzzyMapping` & `FuzzyOPRF` (vBP '24 Def. 3.1) -/

section FuzzyMappingDef

variable {nR : ℕ} {X Y Z Msg1 Msg2 St K : Type}

/-- Single unified execution distribution of a `FuzzyMapping` on receiver set `R`, returning
`(st, m1, k, m2)`. Correctness, receiver privacy, and out-of-ball uniformity all use `exec`. -/
def exec (fm : FuzzyMapping nR X Y Msg1 Msg2 St K) (R : Fin nR → X) :
    PMF (St × Msg1 × K × Msg2) :=
  (fm.fmGen R).bind fun p => (fm.fmEval p.2).map fun q => (p.1, p.2, q.1, q.2)

/-- Marginalizing `FuzzyMapping.exec R` to `Msg1` recovers `(fm.fmGen R).map Prod.snd`. -/
theorem exec_map_msg1 (fm : FuzzyMapping nR X Y Msg1 Msg2 St K) (R : Fin nR → X) :
    (fm.exec R).map (fun t => t.2.1) = (fm.fmGen R).map Prod.snd := by
  simp only [exec, PMF.map_bind, PMF.map_comp, Function.comp_def, map_const_eq_pure]
  exact PMF.bind_pure_comp Prod.snd (fm.fmGen R)

/-- `ε_corr`-consistency of a `FuzzyMapping` over `fm.exec`. -/
def IsConsistent (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop) (ε_corr : ℝ) : Prop :=
  ∀ R, ValidR R → ∀ j : Fin nR, ∀ x : X, x ∈ ball (R j) →
    ((fm.exec R).toOuterMeasure
      {t | fm.fmSenderMap t.2.2.1 x ≠ fm.fmReceiverDerive t.1 t.2.2.2 j}).toReal ≤ ε_corr

/-- Real joint distribution of receiver view, `q` auxiliary queries, and target query on `x`. -/
def outOfBallReal (fm : FuzzyMapping nR X Y Msg1 Msg2 St K) (R : Fin nR → X) {q : ℕ}
    (qs : Fin q → X) (x : X) : PMF ((St × Msg2) × (Fin q → Y) × Y) :=
  (fm.exec R).map fun t =>
    ((t.1, t.2.2.2), (fun i => fm.fmSenderMap t.2.2.1 (qs i)), fm.fmSenderMap t.2.2.1 x)

/-- Ideal out-of-ball distribution pairing receiver view and auxiliary queries with uniform `Y`. -/
def outOfBallIdeal [Fintype Y] [Nonempty Y] (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) {q : ℕ} (qs : Fin q → X) : PMF ((St × Msg2) × (Fin q → Y) × Y) :=
  (fm.exec R).bind fun t =>
    (uniformOfFintype Y).map fun u =>
      ((t.1, t.2.2.2), (fun i => fm.fmSenderMap t.2.2.1 (qs i)), u)

/-- Multi-query `ε_out`-out-of-ball uniformity of a `FuzzyMapping` over `fm.exec`. -/
def IsOutOfBallUniform [Fintype St] [Fintype Msg2] [Fintype Y] [Nonempty Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop) (ε_out : ℝ) : Prop :=
  ∀ R, ValidR R → ∀ x : X, (∀ j : Fin nR, x ∉ ball (R j)) →
    ∀ (q : ℕ) (qs : Fin q → X), (∀ i : Fin q, qs i ≠ x) →
      dist (fm.outOfBallReal R qs x) (fm.outOfBallIdeal R qs) ≤ ε_out

/-- Statistical `ε_hide`-receiver privacy of a `FuzzyMapping` over `fm.exec`. -/
def IsReceiverPrivate [Fintype Msg1] (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ValidR : (Fin nR → X) → Prop) (ε_hide : ℝ) : Prop :=
  ∀ R₁ R₂, ValidR R₁ → ValidR R₂ →
    dist ((fm.exec R₁).map fun t => t.2.1) ((fm.exec R₂).map fun t => t.2.1) ≤ ε_hide

/-- Black-box two-message fuzzy oblivious pseudorandom function (vBP '24, Def. 3.1). -/
structure FuzzyOPRF (nR : ℕ) (X Z Msg1 Msg2 St K : Type) where
  /-- Receiver first-message and state generator on `nR` centers. -/
  foprfGen : (Fin nR → X) → PMF (St × Msg1)
  /-- Sender key and reply generator on `Msg1`. -/
  foprfEval : Msg1 → PMF (K × Msg2)
  /-- Sender OPRF evaluation on any point `x : X`. -/
  foprfSenderEval : K → X → Z
  /-- Receiver derived OPRF outputs on all `nR` centers from `(st, m2)`. -/
  foprfReceiverEval : St → Msg2 → Fin nR → Z

/-- View a `FuzzyOPRF` as its underlying two-message `FuzzyMapping`. -/
def FuzzyOPRF.toFuzzyMapping (fo : FuzzyOPRF nR X Z Msg1 Msg2 St K) :
    FuzzyMapping nR X Z Msg1 Msg2 St K where
  fmGen := fo.foprfGen
  fmEval := fo.foprfEval
  fmSenderMap := fo.foprfSenderEval
  fmReceiverDerive := fo.foprfReceiverEval

/-- Unified execution distribution of a `FuzzyOPRF` on receiver set `R`. -/
def FuzzyOPRF.exec (fo : FuzzyOPRF nR X Z Msg1 Msg2 St K) (R : Fin nR → X) :
    PMF (St × Msg1 × K × Msg2) :=
  fo.toFuzzyMapping.exec R

/-- `ε_corr`-consistency of a `FuzzyOPRF` over `fo.exec`. -/
def FuzzyOPRF.IsConsistent (fo : FuzzyOPRF nR X Z Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop) (ε_corr : ℝ) : Prop :=
  fo.toFuzzyMapping.IsConsistent ball ValidR ε_corr

/-- Real joint distribution for `FuzzyOPRF` out-of-ball uniformity. -/
def FuzzyOPRF.outOfBallReal (fo : FuzzyOPRF nR X Z Msg1 Msg2 St K) (R : Fin nR → X) {q : ℕ}
    (qs : Fin q → X) (x : X) : PMF ((St × Msg2) × (Fin q → Z) × Z) :=
  fo.toFuzzyMapping.outOfBallReal R qs x

/-- Ideal joint distribution for `FuzzyOPRF` out-of-ball uniformity. -/
def FuzzyOPRF.outOfBallIdeal [Fintype Z] [Nonempty Z] (fo : FuzzyOPRF nR X Z Msg1 Msg2 St K)
    (R : Fin nR → X) {q : ℕ} (qs : Fin q → X) : PMF ((St × Msg2) × (Fin q → Z) × Z) :=
  fo.toFuzzyMapping.outOfBallIdeal R qs

/-- Multi-query `ε_out`-out-of-ball uniformity of a `FuzzyOPRF` over `fo.exec`. -/
def FuzzyOPRF.IsOutOfBallUniform [Fintype St] [Fintype Msg2] [Fintype Z] [Nonempty Z]
    (fo : FuzzyOPRF nR X Z Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop) (ε_out : ℝ) : Prop :=
  fo.toFuzzyMapping.IsOutOfBallUniform ball ValidR ε_out

/-- Statistical `ε_hide`-receiver privacy of a `FuzzyOPRF` over `fo.exec`. -/
def FuzzyOPRF.IsReceiverPrivate [Fintype Msg1] (fo : FuzzyOPRF nR X Z Msg1 Msg2 St K)
    (ValidR : (Fin nR → X) → Prop) (ε_hide : ℝ) : Prop :=
  fo.toFuzzyMapping.IsReceiverPrivate ValidR ε_hide

end FuzzyMappingDef

/-! ### Section 3: Black-Box Compilers (vBP '24 Thms. 3.3 & 4.1) -/

section Compilers

variable {nR nS : ℕ} {X Y Msg1 Msg2 St K K_ext Z : Type}

/-- Black-box compiler transforming any `FuzzyMapping` and any keyed bijection family
`(pExt, ext)` into a `FuzzyOPRF` (van Baarsen–Pu, EUROCRYPT '24, Thm. 3.3). -/
def toFuzzyOPRF (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (pExt : PMF K_ext) (ext : K_ext → Y ≃ Z) :
    FuzzyOPRF nR X Z Msg1 (Msg2 × K_ext) St (K × K_ext) where
  foprfGen := fm.fmGen
  foprfEval m1 := (fm.fmEval m1).bind fun q => pExt.map fun ke => ((q.1, ke), (q.2, ke))
  foprfSenderEval k x := ext k.2 (fm.fmSenderMap k.1 x)
  foprfReceiverEval st m2 j := ext m2.2 (fm.fmReceiverDerive st m2.1 j)

private theorem toFuzzyOPRF_exec (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (pExt : PMF K_ext) (ext : K_ext → Y ≃ Z) (R : Fin nR → X) :
    (fm.toFuzzyOPRF pExt ext).toFuzzyMapping.exec R =
      (fm.exec R).bind fun t =>
        pExt.map fun ke => (t.1, t.2.1, (t.2.2.1, ke), (t.2.2.2, ke)) := by
  simp [FuzzyOPRF.toFuzzyMapping, exec, toFuzzyOPRF,
    PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

/-- `toFuzzyOPRF` preserves consistency `ε_corr` exactly. -/
theorem fuzzyOPRF_of_fuzzyMapping_consistent (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (pExt : PMF K_ext) (ext : K_ext → Y ≃ Z)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop) {ε_corr : ℝ}
    (hcorr : fm.IsConsistent ball ValidR ε_corr) :
    (fm.toFuzzyOPRF pExt ext).IsConsistent ball ValidR ε_corr := by
  intro R hR j x hx
  rw [toFuzzyOPRF_exec, toOuterMeasure_bind_map_pullback (fm.exec R) pExt _ _
    {t | fm.fmSenderMap t.2.2.1 x ≠ fm.fmReceiverDerive t.1 t.2.2.2 j}
    (fun t ke => by simp [FuzzyOPRF.toFuzzyMapping, toFuzzyOPRF])]
  exact hcorr R hR j x hx

/-- `toFuzzyOPRF` preserves multi-query out-of-ball uniformity `ε_out` exactly. -/
theorem fuzzyOPRF_of_fuzzyMapping_outOfBallUniform
    [Fintype St] [Fintype Msg2] [Fintype Y] [Nonempty Y]
    [Fintype K_ext] [Fintype Z] [Nonempty Z]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (pExt : PMF K_ext) (ext : K_ext → Y ≃ Z)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop) {ε_out : ℝ}
    (hout : fm.IsOutOfBallUniform ball ValidR ε_out) :
    (fm.toFuzzyOPRF pExt ext).IsOutOfBallUniform ball ValidR ε_out := by
  intro R hR x hx q qs hqs
  let lift : K_ext → ((St × Msg2) × (Fin q → Y) × Y) →
      ((St × (Msg2 × K_ext)) × (Fin q → Z) × Z) :=
    fun ke v => ((v.1.1, (v.1.2, ke)), (fun i => ext ke (v.2.1 i)), ext ke v.2.2)
  have hreal :
      (fm.toFuzzyOPRF pExt ext).toFuzzyMapping.outOfBallReal R qs x =
        (fm.outOfBallReal R qs x).bind fun v => pExt.map fun ke => lift ke v := by
    rw [outOfBallReal, toFuzzyOPRF_exec, outOfBallReal]
    simp [FuzzyOPRF.toFuzzyMapping, toFuzzyOPRF, lift, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
  have hideal :
      (fm.toFuzzyOPRF pExt ext).toFuzzyMapping.outOfBallIdeal R qs =
        (fm.outOfBallIdeal R qs).bind fun v => pExt.map fun ke => lift ke v := by
    rw [outOfBallIdeal, toFuzzyOPRF_exec, outOfBallIdeal]
    simp only [FuzzyOPRF.toFuzzyMapping, toFuzzyOPRF, lift, PMF.bind_bind, PMF.bind_map,
      Function.comp_def]
    refine congrArg ((fm.exec R).bind) (funext fun t => ?_)
    simp_rw [← PMF.bind_pure_comp, Function.comp_def]
    symm; rw [PMF.bind_comm]; symm
    refine congrArg (pExt.bind) (funext fun ke => ?_)
    rw [← map_uniformOfFintype_equiv (ext ke), PMF.bind_map]; rfl
  rw [hreal, hideal]
  exact (Cslib.Probability.PMF.dist_bind_le _ _ _).trans (hout R hR x hx q qs hqs)

/-- `toFuzzyOPRF` preserves receiver privacy `ε_hide` exactly. -/
theorem fuzzyOPRF_of_fuzzyMapping_receiver_private [Fintype Msg1]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (pExt : PMF K_ext) (ext : K_ext → Y ≃ Z)
    (ValidR : (Fin nR → X) → Prop) {ε_hide : ℝ}
    (hpriv : fm.IsReceiverPrivate ValidR ε_hide) :
    (fm.toFuzzyOPRF pExt ext).IsReceiverPrivate ValidR ε_hide := by
  intro R₁ R₂ hR₁ hR₂
  have hmap : ∀ R, ((fm.toFuzzyOPRF pExt ext).toFuzzyMapping.exec R).map (fun t => t.2.1) =
      (fm.exec R).map (fun t => t.2.1) := fun R => by
    rw [toFuzzyOPRF_exec]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, map_const_eq_pure]
    exact PMF.bind_pure_comp (fun t => t.2.1) (fm.exec R)
  rw [hmap R₁, hmap R₂]; exact hpriv R₁ R₂ hR₁ hR₂

/-- Black-box compiler theorem (van Baarsen–Pu, EUROCRYPT '24, Thm. 3.3): `fm.toFuzzyOPRF`
transforms any `FuzzyMapping` into a `FuzzyOPRF` preserving exact consistency, out-of-ball
uniformity, and receiver privacy. -/
theorem fuzzyOPRF_of_fuzzyMapping
    [Fintype Msg1] [Fintype St] [Fintype Msg2] [Fintype Y] [Nonempty Y]
    [Fintype K_ext] [Fintype Z] [Nonempty Z]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (pExt : PMF K_ext) (ext : K_ext → Y ≃ Z)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop) {ε_corr ε_out ε_hide : ℝ}
    (hcorr : fm.IsConsistent ball ValidR ε_corr)
    (hout : fm.IsOutOfBallUniform ball ValidR ε_out)
    (hpriv : fm.IsReceiverPrivate ValidR ε_hide) :
    (fm.toFuzzyOPRF pExt ext).IsConsistent ball ValidR ε_corr ∧
    (fm.toFuzzyOPRF pExt ext).IsOutOfBallUniform ball ValidR ε_out ∧
    (fm.toFuzzyOPRF pExt ext).IsReceiverPrivate ValidR ε_hide :=
  ⟨fuzzyOPRF_of_fuzzyMapping_consistent fm pExt ext ball ValidR hcorr,
   fuzzyOPRF_of_fuzzyMapping_outOfBallUniform fm pExt ext ball ValidR hout,
   fuzzyOPRF_of_fuzzyMapping_receiver_private fm pExt ext ValidR hpriv⟩

/-- Ideal fuzzy intersection (sender-index form): indices `i` with `∃ j, S i ∈ ball (R j)`. -/
def fuzzyInter (ball : X → Set X) (R : Fin nR → X) (S : Fin nS → X) : Finset (Fin nS) := by
  classical
  exact Finset.univ.filter fun i => ∃ j : Fin nR, S i ∈ ball (R j)

/-- Two-party deterministic Fuzzy PSI ideal functionality in `Cslib.Crypto.Protocols.MPC`. -/
def fuzzyPSIFunctionality (ball : X → Set X) :
    Cslib.Crypto.Protocols.MPC.Functionality 2
      (fun i : Fin 2 => match i with | ⟨0, _⟩ => (Fin nR → X) | ⟨1, _⟩ => (Fin nS → X))
      (fun i : Fin 2 => match i with | ⟨0, _⟩ => Finset (Fin nS) | ⟨1, _⟩ => Unit) :=
  Cslib.Crypto.Protocols.MPC.Functionality.ofDeterministic fun inp i =>
    match i with
    | ⟨0, _⟩ => fuzzyInter ball (inp ⟨0, by omega⟩) (inp ⟨1, by omega⟩)
    | ⟨1, _⟩ => ()

/-- Receiver's Fuzzy PSI output extracted from receiver tags `rTags` and sender tags `sTags`. -/
def psiOutput [DecidableEq Y] (rTags : Fin nR → Y) (sTags : Fin nS → Y) : Finset (Fin nS) :=
  Finset.univ.filter fun i => ∃ j : Fin nR, sTags i = rTags j

/-- Output distribution of the Fuzzy PSI protocol compiled from `fm` via `fm.exec R`. -/
def psiOutputDist [DecidableEq Y] (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) (S : Fin nS → X) : PMF (Finset (Fin nS)) :=
  (fm.exec R).map fun t => psiOutput (fm.fmReceiverDerive t.1 t.2.2.2) (fm.fmSenderMap t.2.2.1 ∘ S)

/-- Full sender view `(m1, k, m2, sTags)` in the Fuzzy PSI protocol compiled from `fm`. -/
def psiSenderView (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) (S : Fin nS → X) : PMF (Msg1 × K × Msg2 × (Fin nS → Y)) :=
  (fm.exec R).map fun t => (t.2.1, t.2.2.1, t.2.2.2, fun i => fm.fmSenderMap t.2.2.1 (S i))

/-- Real receiver view `((st, m2), sTags)` in the Fuzzy PSI protocol compiled from `fm`. -/
def psiRealReceiverView (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) (S : Fin nS → X) : PMF ((St × Msg2) × (Fin nS → Y)) :=
  (fm.exec R).map fun t => ((t.1, t.2.2.2), fun i => fm.fmSenderMap t.2.2.1 (S i))

/-- Real receiver joint `(view, output)` distribution in the Fuzzy PSI protocol. -/
def psiRealReceiverJoint [DecidableEq Y] (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) (S : Fin nS → X) :
    PMF (((St × Msg2) × (Fin nS → Y)) × Finset (Fin nS)) :=
  (psiRealReceiverView fm R S).map fun v => (v, psiOutput (fm.fmReceiverDerive v.1.1 v.1.2) v.2)

/-- Concrete receiver-view simulator for Fuzzy PSI sender privacy: keeps `rTags (matchIdx i)` on
`i ∈ inter` and replaces every non-matching sender tag with an independent uniform draw in `Y`. -/
def psiSimReceiverView [Fintype Y] [Nonempty Y] (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) (inter : Finset (Fin nS)) (matchIdx : Fin nS → Fin nR) :
    PMF ((St × Msg2) × (Fin nS → Y)) :=
  (fm.exec R).bind fun t =>
    (uniformOfFintype (Fin nS → Y)).map fun u =>
      ((t.1, t.2.2.2), fun i =>
        if i ∈ inter then fm.fmReceiverDerive t.1 t.2.2.2 (matchIdx i) else u i)

/-- Ideal receiver joint `(simulated view, ideal intersection)` distribution. -/
def psiIdealReceiverJoint [Fintype Y] [Nonempty Y] (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) (inter : Finset (Fin nS)) (matchIdx : Fin nS → Fin nR) :
    PMF (((St × Msg2) × (Fin nS → Y)) × Finset (Fin nS)) :=
  (psiSimReceiverView fm R inter matchIdx).map fun v => (v, inter)

private theorem outOfBall_collision_le [Fintype St] [Fintype Msg2] [Fintype Y] [Nonempty Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop) {ε_out : ℝ}
    (hout : fm.IsOutOfBallUniform ball ValidR ε_out)
    {R : Fin nR → X} (hR : ValidR R) {x : X} (hx : ∀ j : Fin nR, x ∉ ball (R j)) :
    ((fm.exec R).toOuterMeasure
      {t | ∃ j : Fin nR, fm.fmSenderMap t.2.2.1 x = fm.fmReceiverDerive t.1 t.2.2.2 j}).toReal ≤
      (nR : ℝ) / (Fintype.card Y : ℝ) + ε_out := by
  let E : Set ((St × Msg2) × (Fin 0 → Y) × Y) :=
    {z | ∃ j : Fin nR, z.2.2 = fm.fmReceiverDerive z.1.1 z.1.2 j}
  have hreal_eq : (fm.outOfBallReal R Fin.elim0 x).toOuterMeasure E =
      (fm.exec R).toOuterMeasure
        {t | ∃ j : Fin nR, fm.fmSenderMap t.2.2.1 x = fm.fmReceiverDerive t.1 t.2.2.2 j} :=
    PMF.toOuterMeasure_map_apply _ _ E
  have hideal_le :
      ((fm.outOfBallIdeal R Fin.elim0).toOuterMeasure E).toReal ≤
        (nR : ℝ) / (Fintype.card Y : ℝ) :=
    toOuterMeasure_bind_toReal_le (fm.exec R) _ E (by positivity) fun t => by
      rw [PMF.toOuterMeasure_map_apply]
      exact uniform_hit_range_le (fm.fmReceiverDerive t.1 t.2.2.2)
  have htv := abs_toOuterMeasure_sub_le_dist
    (fm.outOfBallReal R Fin.elim0 x) (fm.outOfBallIdeal R Fin.elim0) E
  have hdist := hout R hR x hx 0 Fin.elim0 (fun i => i.elim0)
  rw [hreal_eq] at htv
  linarith [(abs_le.mp htv).2]

private theorem psiOutput_ne_inter_subset [DecidableEq Y]
    (rTags : Fin nR → Y) (sTags : Fin nS → Y) (inter : Finset (Fin nS))
    (hne : psiOutput rTags sTags ≠ inter) :
    ∃ i : Fin nS, (i ∈ inter ∧ ∀ j : Fin nR, sTags i ≠ rTags j) ∨
      (i ∉ inter ∧ ∃ j : Fin nR, sTags i = rTags j) := by
  have ⟨i, hi⟩ : ∃ i : Fin nS, (i ∈ psiOutput rTags sTags) ≠ (i ∈ inter) := by
    by_contra hall; push Not at hall; exact hne (Finset.ext fun i => iff_of_eq (hall i))
  by_cases hmi : i ∈ inter
  · have hnot : i ∉ psiOutput rTags sTags := fun hm => hi (by simp [hm, hmi])
    exact ⟨i, Or.inl ⟨hmi, by simpa [psiOutput] using hnot⟩⟩
  · refine ⟨i, Or.inr ⟨hmi, ?_⟩⟩
    have hm : i ∈ psiOutput rTags sTags := by by_contra hn; exact hi (by simp [hn, hmi])
    simpa [psiOutput] using hm

/-- Correctness of the black-box Fuzzy PSI compiler (van Baarsen–Pu, EUROCRYPT '24, Thm. 4.1):
`Pr[output ≠ fuzzyInter] ≤ nS * ε_corr + (nS * nR : ℝ) / Fintype.card Y + nS * ε_out`. -/
theorem fuzzyPSI_of_fuzzyMapping_correct
    [Fintype St] [Fintype Msg2] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop)
    {ε_corr ε_out : ℝ} (hεc : 0 ≤ ε_corr) (hεo : 0 ≤ ε_out)
    (hcorr : fm.IsConsistent ball ValidR ε_corr)
    (hout : fm.IsOutOfBallUniform ball ValidR ε_out)
    {R : Fin nR → X} (hR : ValidR R) (S : Fin nS → X) :
    ((psiOutputDist fm R S).toOuterMeasure {out | out ≠ fuzzyInter ball R S}).toReal ≤
      (nS : ℝ) * ε_corr + ((nS : ℝ) * (nR : ℝ)) / (Fintype.card Y : ℝ) +
        (nS : ℝ) * ε_out := by
  classical
  let bad : Fin nS → Set (St × Msg1 × K × Msg2) := fun i =>
    {t | (i ∈ fuzzyInter ball R S ∧
            ∀ j : Fin nR, fm.fmSenderMap t.2.2.1 (S i) ≠ fm.fmReceiverDerive t.1 t.2.2.2 j) ∨
         (i ∉ fuzzyInter ball R S ∧
            ∃ j : Fin nR, fm.fmSenderMap t.2.2.1 (S i) = fm.fmReceiverDerive t.1 t.2.2.2 j)}
  have hreal_pre :
      ((psiOutputDist fm R S).toOuterMeasure {out | out ≠ fuzzyInter ball R S}).toReal ≤
        ((fm.exec R).toOuterMeasure (⋃ i ∈ (Finset.univ : Finset (Fin nS)), bad i)).toReal := by
    rw [psiOutputDist, PMF.toOuterMeasure_map_apply]
    refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono (fm.exec R) fun t hne => ?_
    rcases psiOutput_ne_inter_subset _ _ _ hne with ⟨i, hi⟩
    exact Set.mem_biUnion (Finset.mem_univ i) hi
  have hterm : ∀ i : Fin nS, ((fm.exec R).toOuterMeasure (bad i)).toReal ≤
      ε_corr + (nR : ℝ) / (Fintype.card Y : ℝ) + ε_out := fun i => by
    by_cases hmi : i ∈ fuzzyInter ball R S
    · rcases (by simpa [fuzzyInter] using hmi : ∃ j : Fin nR, S i ∈ ball (R j)) with ⟨j, hj⟩
      have h1 := (Cslib.Probability.PMF.toOuterMeasure_toReal_mono (fm.exec R)
        (fun t (ht : t ∈ bad i) => ht.elim (fun h => h.2 j) (fun h => absurd hmi h.1))).trans
        (hcorr R hR j (S i) hj)
      have : (0 : ℝ) ≤ (nR : ℝ) / (Fintype.card Y : ℝ) := by positivity
      linarith
    · have hnot : ∀ j : Fin nR, S i ∉ ball (R j) := by simpa [fuzzyInter] using hmi
      have h1 := (Cslib.Probability.PMF.toOuterMeasure_toReal_mono (fm.exec R)
        (fun t (ht : t ∈ bad i) => ht.elim (fun h => absurd h.1 hmi) (fun h => h.2))).trans
        (outOfBall_collision_le fm ball ValidR hout hR hnot)
      linarith
  calc ((psiOutputDist fm R S).toOuterMeasure {out | out ≠ fuzzyInter ball R S}).toReal
      ≤ ∑ i : Fin nS, ((fm.exec R).toOuterMeasure (bad i)).toReal :=
        hreal_pre.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ _ _)
    _ ≤ ∑ _i : Fin nS, (ε_corr + (nR : ℝ) / (Fintype.card Y : ℝ) + ε_out) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (nS : ℝ) * ε_corr + ((nS : ℝ) * (nR : ℝ)) / (Fintype.card Y : ℝ) + (nS : ℝ) * ε_out := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private theorem psiSenderView_eq_bind_msg1 (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) (S : Fin nS → X) :
    psiSenderView fm R S =
      ((fm.exec R).map fun t => t.2.1).bind fun m1 =>
        (fm.fmEval m1).map fun q => (m1, q.1, q.2, fun i => fm.fmSenderMap q.1 (S i)) := by
  rw [exec_map_msg1]
  simp [psiSenderView, exec, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

/-- Receiver privacy of the black-box Fuzzy PSI compiler (van Baarsen–Pu, EUROCRYPT '24,
Thm. 4.1): full sender view hides the valid receiver set up to statistical distance `ε_hide`. -/
theorem fuzzyPSI_of_fuzzyMapping_receiver_private
    [Fintype Msg1] [Fintype K] [Fintype Msg2] [Fintype Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ValidR : (Fin nR → X) → Prop) {ε_hide : ℝ}
    (hpriv : fm.IsReceiverPrivate ValidR ε_hide)
    {R₁ R₂ : Fin nR → X} (hR₁ : ValidR R₁) (hR₂ : ValidR R₂) (S : Fin nS → X) :
    dist (psiSenderView fm R₁ S) (psiSenderView fm R₂ S) ≤ ε_hide := by
  rw [psiSenderView_eq_bind_msg1 fm R₁ S, psiSenderView_eq_bind_msg1 fm R₂ S]
  exact (Cslib.Probability.PMF.dist_bind_le _ _ _).trans (hpriv R₁ R₂ hR₁ hR₂)

/-- Distinguisher-advantage form of Fuzzy PSI receiver privacy (`≤ ε_hide`). -/
theorem fuzzyPSI_of_fuzzyMapping_receiver_private_adv [Fintype Msg1]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ValidR : (Fin nR → X) → Prop) {ε_hide : ℝ}
    (hpriv : fm.IsReceiverPrivate ValidR ε_hide)
    {R₁ R₂ : Fin nR → X} (hR₁ : ValidR R₁) (hR₂ : ValidR R₂)
    (S : Fin nS → X) (D : Msg1 × K × Msg2 × (Fin nS → Y) → PMF Bool) :
    |(((psiSenderView fm R₁ S).bind D) true).toReal -
      (((psiSenderView fm R₂ S).bind D) true).toReal| ≤ ε_hide := by
  let kernel : Msg1 → PMF Bool := fun m1 =>
    ((fm.fmEval m1).map fun q => (m1, q.1, q.2, fun i => fm.fmSenderMap q.1 (S i))).bind D
  have hfac : ∀ R, (psiSenderView fm R S).bind D = ((fm.exec R).map fun t => t.2.1).bind kernel :=
    fun R => by rw [psiSenderView_eq_bind_msg1, PMF.bind_bind]
  rw [hfac R₁, hfac R₂]
  exact (abs_bool_true_sub_le_dist _ _).trans
    ((Cslib.Probability.PMF.dist_bind_le _ _ kernel).trans (hpriv R₁ R₂ hR₁ hR₂))

private def psiHybridView [Fintype Y] [Nonempty Y] (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (R : Fin nR → X) (S : Fin nS → X) (r : ℕ) :
    PMF ((St × Msg2) × (Fin nS → Y)) :=
  (fm.exec R).bind fun t =>
    (uniformOfFintype (Fin nS → Y)).map fun u =>
      ((t.1, t.2.2.2), fun i =>
        if i ∈ fuzzyInter ball R S then fm.fmSenderMap t.2.2.1 (S i)
        else if i.val < r then u i
        else fm.fmSenderMap t.2.2.1 (S i))

private def psiHybridAssemble {m : ℕ} [Fintype Y] [Nonempty Y]
    (inter : Finset (Fin (m + 1))) (idx : Fin (m + 1)) :
    ((St × Msg2) × (Fin m → Y) × Y) → PMF ((St × Msg2) × (Fin (m + 1) → Y)) := fun z =>
  (uniformOfFintype (Fin (m + 1) → Y)).map fun u =>
    (z.1, fun i =>
      if hne : i = idx then z.2.2
      else if i ∈ inter then z.2.1 (Classical.choose (Fin.exists_succAbove_eq hne))
      else if i.val < idx.val then u i
      else z.2.1 (Classical.choose (Fin.exists_succAbove_eq hne)))

private theorem psiHybridView_succ_eq_ideal_bind {m : ℕ} [Fintype Y] [Nonempty Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K) (ball : X → Set X)
    (R : Fin nR → X) (S : Fin (m + 1) → X) (idx : Fin (m + 1))
    (hmem : idx ∉ fuzzyInter ball R S) :
    psiHybridView fm ball R S (idx.val + 1) =
      (fm.outOfBallIdeal R fun j => S (idx.succAbove j)).bind
        (psiHybridAssemble (fuzzyInter ball R S) idx) := by
  let qs : Fin m → X := fun j => S (idx.succAbove j)
  simp only [psiHybridView, outOfBallIdeal, PMF.bind_bind, PMF.bind_map]
  refine congrArg ((fm.exec R).bind) (funext fun t => ?_)
  let body := fun (u : Fin (m + 1) → Y) (y : Y) =>
    ((t.1, t.2.2.2), fun i =>
      if hne : i = idx then y
      else if i ∈ fuzzyInter ball R S then
        fm.fmSenderMap t.2.2.1 (qs (Classical.choose (Fin.exists_succAbove_eq hne)))
      else if i.val < idx.val then u i
      else fm.fmSenderMap t.2.2.1 (qs (Classical.choose (Fin.exists_succAbove_eq hne))))
  have hbody : ∀ u y, body (Function.update u idx y) (u idx) =
      ((t.1, t.2.2.2), fun i =>
        if i ∈ fuzzyInter ball R S then fm.fmSenderMap t.2.2.1 (S i)
        else if i.val < idx.val + 1 then u i else fm.fmSenderMap t.2.2.1 (S i)) := fun u y => by
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases hne : i = idx
    · subst hne; simp [body, hmem]
    · have hv : i.val ≠ idx.val := fun hv => hne (Fin.ext hv)
      have hlt : (i.val < idx.val) ↔ (i.val < idx.val + 1) := by omega
      simp only [body, hne, ↓reduceDIte, Function.update_of_ne hne, qs,
        Classical.choose_spec (Fin.exists_succAbove_eq hne), hlt]
  have hswap := uniformOfFintype_pi_update_swap (α := Y) idx (fun u y => PMF.pure (body u y))
  simp_rw [hbody, PMF.bind_const] at hswap
  rw [← PMF.bind_pure_comp]; simp only [Function.comp_def]; rw [hswap, PMF.bind_comm]; rfl

private theorem psiHybridView_step [Fintype St] [Fintype Msg2] [Fintype Y] [Nonempty Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop) {ε_out : ℝ} (hεo : 0 ≤ ε_out)
    (hout : fm.IsOutOfBallUniform ball ValidR ε_out)
    {R : Fin nR → X} (hR : ValidR R) {S : Fin nS → X} (hS : Function.Injective S)
    {r : ℕ} (hr : r < nS) :
    dist (psiHybridView fm ball R S r) (psiHybridView fm ball R S (r + 1)) ≤ ε_out := by
  cases nS with
  | zero => omega
  | succ m =>
    let idx : Fin (m + 1) := ⟨r, hr⟩
    by_cases hmem : idx ∈ fuzzyInter ball R S
    · have heq : psiHybridView fm ball R S r = psiHybridView fm ball R S (r + 1) := by
        refine congrArg ((fm.exec R).bind) (funext fun t => congrArg
          ((uniformOfFintype (Fin (m + 1) → Y)).map) (funext fun u =>
            Prod.ext rfl (funext fun i => ?_)))
        by_cases hi : i ∈ fuzzyInter ball R S
        · simp [hi]
        · have : i.val ≠ r := fun hv => hi (by rwa [show i = idx from Fin.ext hv])
          have hlt : (i.val < r) ↔ (i.val < r + 1) := by omega
          simp [hi, hlt]
      rw [heq, dist_self]; exact hεo
    · let qs : Fin m → X := fun j => S (idx.succAbove j)
      have hL : psiHybridView fm ball R S r =
          (fm.outOfBallReal R qs (S idx)).bind (psiHybridAssemble (fuzzyInter ball R S) idx) := by
        simp only [psiHybridView, outOfBallReal, PMF.bind_map]
        refine congrArg ((fm.exec R).bind) (funext fun t => congrArg
          ((uniformOfFintype (Fin (m + 1) → Y)).map) (funext fun u =>
            Prod.ext rfl (funext fun i => ?_)))
        by_cases hne : i = idx
        · subst hne; simp [hmem, idx]
        · simp only [hne, ↓reduceDIte, qs,
            Classical.choose_spec (Fin.exists_succAbove_eq hne), idx]
      rw [hL, psiHybridView_succ_eq_ideal_bind fm ball R S idx hmem]
      exact (Cslib.Probability.PMF.dist_bind_le _ _ _).trans
        (hout R hR (S idx) (by simpa [fuzzyInter, idx] using hmem) m qs
          (fun j h => Fin.succAbove_ne idx j (hS h)))

private theorem psiRealView_dist_hybrid_le [Fintype St] [Fintype Msg2] [Fintype Y] [Nonempty Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop) {ε_out : ℝ} (hεo : 0 ≤ ε_out)
    (hout : fm.IsOutOfBallUniform ball ValidR ε_out)
    {R : Fin nR → X} (hR : ValidR R) {S : Fin nS → X} (hS : Function.Injective S) :
    dist (psiRealReceiverView fm R S) (psiHybridView fm ball R S nS) ≤ (nS : ℝ) * ε_out := by
  have hhyb : ∀ r ≤ nS,
      dist (psiHybridView fm ball R S 0) (psiHybridView fm ball R S r) ≤ (r : ℝ) * ε_out := by
    intro r; induction r with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := psiHybridView_step fm ball ValidR hεo hout hR hS (Nat.lt_of_succ_le hk)
      have ht := dist_triangle (psiHybridView fm ball R S 0)
        (psiHybridView fm ball R S k) (psiHybridView fm ball R S (k + 1))
      push_cast; linarith
  have h0 : psiRealReceiverView fm R S = psiHybridView fm ball R S 0 := by
    simp only [psiRealReceiverView, psiHybridView, Nat.not_lt_zero, ↓reduceIte, ite_self,
      map_const_eq_pure]
    exact (PMF.bind_pure_comp _ (fm.exec R)).symm
  rw [h0]; exact hhyb nS le_rfl

private theorem psiHybridView_dist_sim_le [Fintype St] [Fintype Msg2] [Fintype Y] [Nonempty Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop) {ε_corr : ℝ} (hεc : 0 ≤ ε_corr)
    (hcorr : fm.IsConsistent ball ValidR ε_corr)
    {R : Fin nR → X} (hR : ValidR R) (S : Fin nS → X) (matchIdx : Fin nS → Fin nR)
    (hmatch : ∀ i, i ∈ fuzzyInter ball R S → S i ∈ ball (R (matchIdx i))) :
    dist (psiHybridView fm ball R S nS)
      (psiSimReceiverView fm R (fuzzyInter ball R S) matchIdx) ≤ (nS : ℝ) * ε_corr := by
  let inter := fuzzyInter ball R S
  let base := (fm.exec R).bind fun t => (uniformOfFintype (Fin nS → Y)).map fun u => (t, u)
  let fH := fun p : (St × Msg1 × K × Msg2) × (Fin nS → Y) =>
    ((p.1.1, p.1.2.2.2), fun i => if i ∈ inter then fm.fmSenderMap p.1.2.2.1 (S i) else p.2 i)
  let fS := fun p : (St × Msg1 × K × Msg2) × (Fin nS → Y) =>
    ((p.1.1, p.1.2.2.2), fun i =>
      if i ∈ inter then fm.fmReceiverDerive p.1.1 p.1.2.2.2 (matchIdx i) else p.2 i)
  have hH_eq : psiHybridView fm ball R S nS = base.map fH := by
    simp only [psiHybridView, base, fH, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg ((fm.exec R).bind) (funext fun t => congrArg
      ((uniformOfFintype (Fin nS → Y)).map) (funext fun u =>
        Prod.ext rfl (funext fun i => by simp [inter, i.isLt])))
  have hS_eq : psiSimReceiverView fm R inter matchIdx = base.map fS := by
    simp [psiSimReceiverView, base, fS, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hH_eq, hS_eq]
  refine (dist_map_le_toOuterMeasure_ne base fH fS).trans ?_
  let ev : Fin nS → Set (St × Msg1 × K × Msg2) := fun i =>
    {t | i ∈ inter ∧ fm.fmSenderMap t.2.2.1 (S i) ≠ fm.fmReceiverDerive t.1 t.2.2.2 (matchIdx i)}
  have hsub : {p | fH p ≠ fS p} ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin nS)), {p | p.1 ∈ ev i} := by
    intro p hp
    have hex : ∃ i : Fin nS, (fH p).2 i ≠ (fS p).2 i := by
      by_contra hall; push Not at hall; exact hp (Prod.ext rfl (funext hall))
    rcases hex with ⟨i, hi⟩
    refine Set.mem_biUnion (Finset.mem_univ i) ?_
    by_cases hmi : i ∈ inter
    · exact ⟨hmi, by simpa [fH, fS, hmi] using hi⟩
    · exact absurd (by simp [fH, fS, hmi]) hi
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono base hsub).trans
    ((Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le base _ _).trans ?_)
  calc ∑ i : Fin nS, (base.toOuterMeasure {p | p.1 ∈ ev i}).toReal
      ≤ ∑ _i : Fin nS, ε_corr := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [toOuterMeasure_bind_map_pullback (fm.exec R) _ Prod.mk _ (ev i) (fun _ _ => Iff.rfl)]
        by_cases hmi : i ∈ inter
        · rw [show ev i = {t | fm.fmSenderMap t.2.2.1 (S i) ≠
              fm.fmReceiverDerive t.1 t.2.2.2 (matchIdx i)} by ext t; simp [ev, hmi]]
          exact hcorr R hR (matchIdx i) (S i) (hmatch i hmi)
        · rw [show ev i = ∅ by ext t; simp [ev, hmi]]; simpa using hεc
    _ = (nS : ℝ) * ε_corr := by simp

private theorem psiSimView_output_dist_ideal_le
    [Fintype St] [Fintype Msg2] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) (inter : Finset (Fin nS)) (matchIdx : Fin nS → Fin nR) :
    dist ((psiSimReceiverView fm R inter matchIdx).map fun v =>
        (v, psiOutput (fm.fmReceiverDerive v.1.1 v.1.2) v.2))
      (psiIdealReceiverJoint fm R inter matchIdx) ≤
      ((nS : ℝ) * (nR : ℝ)) / (Fintype.card Y : ℝ) := by
  rw [psiIdealReceiverJoint]
  refine (dist_map_le_toOuterMeasure_ne _ _ (fun v => (v, inter))).trans ?_
  rw [psiSimReceiverView]
  refine toOuterMeasure_bind_toReal_le (fm.exec R) _ _ (by positivity) fun t => ?_
  let rTags := fm.fmReceiverDerive t.1 t.2.2.2
  let mapU : (Fin nS → Y) → (St × Msg2) × (Fin nS → Y) :=
    fun u => ((t.1, t.2.2.2), fun i => if i ∈ inter then rTags (matchIdx i) else u i)
  rw [PMF.toOuterMeasure_map_apply]
  have hsub : mapU ⁻¹' {v | (v, psiOutput (fm.fmReceiverDerive v.1.1 v.1.2) v.2) ≠ (v, inter)} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin nS)), {u | ∃ j : Fin nR, u i = rTags j} := by
    intro u hne
    rcases psiOutput_ne_inter_subset rTags (mapU u).2 inter (fun h => hne (Prod.ext rfl h)) with
      ⟨i, ⟨hmi, hall⟩ | ⟨hmi, hex⟩⟩
    · exact absurd (by simp [mapU, hmi] : (mapU u).2 i = rTags (matchIdx i)) (hall (matchIdx i))
    · refine Set.mem_biUnion (Finset.mem_univ i) ?_; simpa [mapU, hmi] using hex
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans
    ((Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ _ _).trans ?_)
  calc ∑ i : Fin nS, ((uniformOfFintype (Fin nS → Y)).toOuterMeasure
          {u | ∃ j : Fin nR, u i = rTags j}).toReal
      ≤ ∑ _i : Fin nS, ((nR : ℝ) / (Fintype.card Y : ℝ)) := Finset.sum_le_sum fun i _ => by
        rw [show {u : Fin nS → Y | ∃ j : Fin nR, u i = rTags j} =
              (fun u : Fin nS → Y => u i) ⁻¹' {y | ∃ j : Fin nR, y = rTags j} from rfl,
          ← PMF.toOuterMeasure_map_apply, uniformOfFintype_pi_coord i]
        exact uniform_hit_range_le rTags
    _ = ((nS : ℝ) * (nR : ℝ)) / (Fintype.card Y : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

/-- General sender privacy of the black-box Fuzzy PSI compiler (with arbitrary `ε_corr ≥ 0`):
statistical distance at most `nS * ε_corr + nS * ε_out + (nS * nR : ℝ) / Fintype.card Y`. -/
theorem fuzzyPSI_of_fuzzyMapping_sender_private_general
    [Fintype St] [Fintype Msg2] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop)
    {ε_corr ε_out : ℝ} (hεc : 0 ≤ ε_corr) (hεo : 0 ≤ ε_out)
    (hcorr : fm.IsConsistent ball ValidR ε_corr)
    (hout : fm.IsOutOfBallUniform ball ValidR ε_out)
    {R : Fin nR → X} (hR : ValidR R) {S : Fin nS → X} (hS : Function.Injective S)
    (matchIdx : Fin nS → Fin nR)
    (hmatch : ∀ i, i ∈ fuzzyInter ball R S → S i ∈ ball (R (matchIdx i))) :
    dist (psiRealReceiverJoint fm R S)
      (psiIdealReceiverJoint fm R (fuzzyInter ball R S) matchIdx) ≤
      (nS : ℝ) * ε_corr + (nS : ℝ) * ε_out +
        ((nS : ℝ) * (nR : ℝ)) / (Fintype.card Y : ℝ) := by
  have hview : dist (psiRealReceiverView fm R S)
      (psiSimReceiverView fm R (fuzzyInter ball R S) matchIdx) ≤
      (nS : ℝ) * ε_corr + (nS : ℝ) * ε_out := by
    have h1 := psiRealView_dist_hybrid_le fm ball ValidR hεo hout hR hS
    have h2 := psiHybridView_dist_sim_le fm ball ValidR hεc hcorr hR S matchIdx hmatch
    have ht := dist_triangle (psiRealReceiverView fm R S)
      (psiHybridView fm ball R S nS) (psiSimReceiverView fm R (fuzzyInter ball R S) matchIdx)
    linarith
  let addOut : ((St × Msg2) × (Fin nS → Y)) →
      (((St × Msg2) × (Fin nS → Y)) × Finset (Fin nS)) :=
    fun v => (v, psiOutput (fm.fmReceiverDerive v.1.1 v.1.2) v.2)
  exact (dist_triangle _ _ _).trans (add_le_add
    ((Cslib.Probability.PMF.dist_map_le _ _ addOut).trans hview)
    (psiSimView_output_dist_ideal_le fm R (fuzzyInter ball R S) matchIdx))

/-- Sender privacy of the black-box Fuzzy PSI compiler under exact consistency (`IsConsistent 0`,
van Baarsen–Pu, EUROCRYPT '24, Thm. 4.1): replacing non-matching sender outputs with uniform `Y`
yields statistical distance `≤ nS * ε_out + (nS * nR : ℝ) / Fintype.card Y`. -/
theorem fuzzyPSI_of_fuzzyMapping_sender_private
    [Fintype St] [Fintype Msg2] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop)
    {ε_out : ℝ} (hεo : 0 ≤ ε_out)
    (hcorr : fm.IsConsistent ball ValidR 0)
    (hout : fm.IsOutOfBallUniform ball ValidR ε_out)
    {R : Fin nR → X} (hR : ValidR R) {S : Fin nS → X} (hS : Function.Injective S)
    (matchIdx : Fin nS → Fin nR)
    (hmatch : ∀ i, i ∈ fuzzyInter ball R S → S i ∈ ball (R (matchIdx i))) :
    dist (psiRealReceiverJoint fm R S)
      (psiIdealReceiverJoint fm R (fuzzyInter ball R S) matchIdx) ≤
      (nS : ℝ) * ε_out + ((nS : ℝ) * (nR : ℝ)) / (Fintype.card Y : ℝ) := by
  simpa using fuzzyPSI_of_fuzzyMapping_sender_private_general fm ball ValidR
    (le_refl 0) hεo hcorr hout hR hS matchIdx hmatch

/-- Exact-equality (`δ = 0`) Diffie–Hellman `OPRF2` instantiation of `FuzzyMapping` built on
`Cslib.Crypto.Protocols.OPRF.maskedBlind` and `maskedUnblind`. -/
def dhOPRF2ExactFuzzyMapping {q : ℕ} {G : Type} [AddCommGroup G] [NeZero q]
    [Module (ZMod q) G] (g : G) (H : X → G) :
    FuzzyMapping nR X G (Fin nR → G) (G × (Fin nR → G))
      ((Fin nR → (ZMod q)ˣ) × (Fin nR → ZMod q)) (ZMod q) where
  fmGen R :=
    (uniformOfFintype ((Fin nR → (ZMod q)ˣ) × (Fin nR → ZMod q))).map fun p =>
      (p, fun j => Cslib.Crypto.Protocols.OPRF.maskedBlind g (p.1 j) (p.2 j) (H (R j)))
  fmEval m1 :=
    (uniformOfFintype (ZMod q)).map fun k => (k, (k • g, fun j => k • m1 j))
  fmSenderMap k x := k • H x
  fmReceiverDerive st m2 j :=
    Cslib.Crypto.Protocols.OPRF.maskedUnblind m2.1 (st.1 j) (st.2 j) (m2.2 j)

/-- Exact consistency (`ε_corr = 0`) of `dhOPRF2ExactFuzzyMapping` on singleton balls. -/
theorem dhOPRF2ExactFuzzyMapping_consistent {q : ℕ} {G : Type} [AddCommGroup G] [NeZero q]
    [Module (ZMod q) G] (g : G) (H : X → G) :
    (dhOPRF2ExactFuzzyMapping (nR := nR) (q := q) g H).IsConsistent
      (fun c => {x | x = c}) (fun _ => True) 0 := by
  intro R _ j x hx; subst hx
  have hzero : ((dhOPRF2ExactFuzzyMapping (nR := nR) (q := q) g H).exec R).toOuterMeasure
      {t | (dhOPRF2ExactFuzzyMapping (nR := nR) (q := q) g H).fmSenderMap t.2.2.1 (R j) ≠
        (dhOPRF2ExactFuzzyMapping (nR := nR) (q := q) g H).fmReceiverDerive t.1 t.2.2.2 j} = 0 := by
    refine toOuterMeasure_eq_zero_of_support _ _ fun t ht => ?_
    simp only [exec, dhOPRF2ExactFuzzyMapping, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff] at ht
    rcases ht with ⟨_, ⟨p, _, rfl⟩, _, ⟨a, _, rfl⟩, rfl⟩
    simp [dhOPRF2ExactFuzzyMapping,
      Cslib.Crypto.Protocols.OPRF.maskedUnblind_smul_maskedBlind g (p.1 j) (p.2 j) a (H (R j))]
  simp [hzero]

/-- Exact statistical receiver privacy (`ε_hide = 0`) of `dhOPRF2ExactFuzzyMapping` when `g`
generates `G`. -/
theorem dhOPRF2ExactFuzzyMapping_receiver_private {q : ℕ} {G : Type}
    [AddCommGroup G] [Fintype G] [NeZero q] [Module (ZMod q) G]
    {g : G} (hg : Function.Surjective fun c : ZMod q => c • g) (H : X → G) :
    (dhOPRF2ExactFuzzyMapping (nR := nR) (q := q) g H).IsReceiverPrivate (fun _ => True) 0 := by
  have hlaw : ∀ R : Fin nR → X,
      ((dhOPRF2ExactFuzzyMapping (nR := nR) (q := q) g H).exec R).map (fun t => t.2.1) =
        (uniformOfFintype (Fin nR → ZMod q)).map fun τ j => τ j • g := fun R => by
    rw [exec_map_msg1]
    simp only [dhOPRF2ExactFuzzyMapping, PMF.map_comp, Function.comp_def]
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_map
      (fun (ρ : Fin nR → (ZMod q)ˣ) (τ : Fin nR → ZMod q) j =>
        Cslib.Crypto.Protocols.OPRF.maskedBlind g (ρ j) (τ j) (H (R j)))]
    have hfixed : ∀ ρ : Fin nR → (ZMod q)ˣ,
        ((uniformOfFintype (Fin nR → ZMod q)).map fun τ j =>
          Cslib.Crypto.Protocols.OPRF.maskedBlind g (ρ j) (τ j) (H (R j))) =
        (uniformOfFintype (Fin nR → ZMod q)).map fun τ j => τ j • g := fun ρ => by
      let shift : Fin nR → ZMod q := fun j => Classical.choose (hg (ρ j • H (R j)))
      rw [show (fun τ : Fin nR → ZMod q => fun j =>
            Cslib.Crypto.Protocols.OPRF.maskedBlind g (ρ j) (τ j) (H (R j))) =
          (fun τ : Fin nR → ZMod q => fun j => τ j • g) ∘ (Equiv.addRight shift) by
            funext τ j
            simp only [Function.comp_apply, Equiv.coe_addRight, Pi.add_apply, add_smul,
              Cslib.Crypto.Protocols.OPRF.maskedBlind, add_comm]
            congr 1; exact (Classical.choose_spec (hg (ρ j • H (R j)))).symm,
        ← PMF.map_comp, map_uniformOfFintype_equiv]
    simp_rw [hfixed]; exact PMF.bind_const _ _
  intro R₁ R₂ _ _; rw [hlaw R₁, hlaw R₂, dist_self]

end Compilers

/-! ### Section 4: Concrete General-`L_p` Additive-Share Threshold Instantiation -/

section AdditiveShareLp

/-- Modular `L_p` power distance `∑ i, |x_i - y_i|^p` in `ZMod M`. -/
def distLpPowMod {d : ℕ} (M p : ℕ) (x y : Fin d → ℤ) : ZMod M :=
  ∑ i : Fin d, (((x i - y i).natAbs ^ p : ℕ) : ZMod M)

/-- Coordinatewise additive secret share of `|x_i - R_{j,i}|^p` over `ZMod M`. -/
def coordShare {d nR : ℕ} (M p : ℕ) (R : Fin nR → Fin d → ℤ)
    (s : Fin nR → Fin d → ZMod M) (j : Fin nR) (i : Fin d) (x : Fin d → ℤ) : ZMod M :=
  (((x i - R j i).natAbs ^ p : ℕ) : ZMod M) + s j i

/-- Receiver's aggregated additive mask `∑ i, s j i` in `ZMod M` for center `j`. -/
def receiverMaskSum {d nR M : ℕ} (s : Fin nR → Fin d → ZMod M) (j : Fin nR) : ZMod M := ∑ i, s j i

/-- Sender's aggregated distance share `∑ i, coordShare M p R s j i x` in `ZMod M`. -/
def senderDistShare {d nR : ℕ} (M p : ℕ) (R : Fin nR → Fin d → ℤ)
    (s : Fin nR → Fin d → ZMod M) (j : Fin nR) (x : Fin d → ℤ) : ZMod M :=
  ∑ i : Fin d, coordShare M p R s j i x

/-- Exact additive reconstruction of `distLpPowMod M p x (R j)`. -/
theorem senderDistShare_sub_receiverMaskSum {d nR : ℕ} (M p : ℕ)
    (R : Fin nR → Fin d → ℤ) (s : Fin nR → Fin d → ZMod M) (j : Fin nR) (x : Fin d → ℤ) :
    senderDistShare M p R s j x - receiverMaskSum s j = distLpPowMod M p x (R j) := by
  simp [senderDistShare, coordShare, receiverMaskSum, distLpPowMod, Finset.sum_add_distrib]

/-- No-wraparound exactness: under `d * maxDiff ^ p < M`, `(distLpPowMod M p x y).val` equals
the exact integer distance `distLpPow p x y`. -/
theorem distLpPowMod_val_eq_distLpPow {d M p maxDiff : ℕ} (hM : d * maxDiff ^ p < M)
    {x y : Fin d → ℤ} (hbound : ∀ i : Fin d, (x i - y i).natAbs ≤ maxDiff) :
    (distLpPowMod M p x y).val = distLpPow p x y := by
  have : NeZero M := ⟨by omega⟩
  rw [show distLpPowMod M p x y = ((distLpPow p x y : ℕ) : ZMod M) by
    simp [distLpPowMod, distLpPow]]
  exact ZMod.val_natCast_of_lt ((distLpPow_le_of_coord_bound hbound).trans_lt hM)

/-- Under `d * maxDiff ^ p < M`, the modular threshold check on reconstructed additive shares
holds if and only if `x ∈ ballLp p δ (R j)`. -/
theorem senderDistShare_threshold_iff {d nR M p δ maxDiff : ℕ} (hM : d * maxDiff ^ p < M)
    (R : Fin nR → Fin d → ℤ) (s : Fin nR → Fin d → ZMod M) (j : Fin nR) {x : Fin d → ℤ}
    (hbound : ∀ i : Fin d, (x i - R j i).natAbs ≤ maxDiff) :
    (senderDistShare M p R s j x - receiverMaskSum s j).val ≤ δ ^ p ↔
      x ∈ ballLp p δ (R j) := by
  rw [senderDistShare_sub_receiverMaskSum, distLpPowMod_val_eq_distLpPow hM hbound]; rfl

/-- Exact single-query uniformity of coordinatewise additive shares over `ZMod M`. -/
theorem coordShare_uniform {d nR M : ℕ} [NeZero M] (p : ℕ)
    (R : Fin nR → Fin d → ℤ) (x : Fin d → ℤ) :
    (uniformOfFintype (Fin nR → Fin d → ZMod M)).map
      (fun s j i => coordShare M p R s j i x) =
      uniformOfFintype (Fin nR → Fin d → ZMod M) :=
  map_uniformOfFintype_equiv
    (Equiv.addLeft fun j i => (((x i - R j i).natAbs ^ p : ℕ) : ZMod M))

private theorem sum_subtype_ne_eq_erase {d M : ℕ} (i0 : Fin d) (f : Fin d → ZMod M) :
    ∑ k : {k : Fin d // k ≠ i0}, f k.1 = ∑ k ∈ Finset.univ.erase i0, f k :=
  Finset.sum_bij (fun k _ => k.1)
    (fun k _ => Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun k hk => ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)

private def sumSplitEquiv {d nR M : ℕ} (hd : 1 ≤ d) :
    (Fin nR → Fin d → ZMod M) ≃
      (Fin nR → ZMod M) × (Fin nR → {i : Fin d // i ≠ ⟨0, hd⟩} → ZMod M) :=
  let i0 : Fin d := ⟨0, hd⟩
  { toFun := fun c => (fun j => ∑ i : Fin d, c j i, fun j i => c j i.1)
    invFun := fun p j i =>
      if h : i = i0 then p.1 j - ∑ k : {k : Fin d // k ≠ i0}, p.2 j k else p.2 j ⟨i, h⟩
    left_inv := fun c => by
      funext j i; by_cases h : i = i0
      · subst h; simp only [↓reduceDIte, sum_subtype_ne_eq_erase i0 (c j)]
        exact (eq_sub_of_add_eq (Finset.add_sum_erase Finset.univ (c j) (Finset.mem_univ i0))).symm
      · simp [h]
    right_inv := fun ⟨a, b⟩ => by
      refine Prod.ext (funext fun j => ?_) (funext fun j => funext fun k => by
        have hk : (k : Fin d) ≠ i0 := k.2; simp [hk])
      let g : Fin d → ZMod M :=
        fun i => if h : i = i0 then a j - ∑ k : {k : Fin d // k ≠ i0}, b j k else b j ⟨i, h⟩
      change ∑ i : Fin d, g i = a j
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i0),
        ← sum_subtype_ne_eq_erase i0 g]
      have hsub : ∑ k : {k : Fin d // k ≠ i0}, g k.1 = ∑ k : {k : Fin d // k ≠ i0}, b j k :=
        Finset.sum_congr rfl fun k _ => by have hk : (k : Fin d) ≠ i0 := k.2; simp [g, hk]
      rw [hsub]; simp [g] }

/-- Exact single-query uniformity of aggregated sender distance shares (for `1 ≤ d`). -/
theorem senderDistShare_uniform {d nR M : ℕ} [NeZero M] (hd : 1 ≤ d) (p : ℕ)
    (R : Fin nR → Fin d → ℤ) (x : Fin d → ℤ) :
    (uniformOfFintype (Fin nR → Fin d → ZMod M)).map
      (fun s j => senderDistShare M p R s j x) =
      uniformOfFintype (Fin nR → ZMod M) := by
  rw [show (fun s : Fin nR → Fin d → ZMod M => fun j => senderDistShare M p R s j x) =
      (fun c j => ∑ i : Fin d, c j i) ∘ (fun s j i => coordShare M p R s j i x) from rfl,
    ← PMF.map_comp, coordShare_uniform,
    show (fun c : Fin nR → Fin d → ZMod M => fun j => ∑ i : Fin d, c j i) =
      Prod.fst ∘ sumSplitEquiv (nR := nR) (M := M) hd from rfl,
    ← PMF.map_comp, map_uniformOfFintype_equiv]
  exact Cslib.Probability.PMF.uniformOfFintype_prod_map_fst

/-- Sharpness counterexample for the no-wraparound guard `d * maxDiff ^ p < M`:
whenever `δ ^ p < d * maxDiff ^ p` and `M = d * maxDiff ^ p`, there exist `x, y : Fin d → ℤ`
with coordinate differences `≤ maxDiff` outside `ballLp p δ y` whose modular distance wraps
around modulo `M` to `0 ≤ δ ^ p`, causing a false match for every additive mask `s`. -/
theorem lp_wraparound_false_match {d p maxDiff δ : ℕ} (h : δ ^ p < d * maxDiff ^ p) :
    ∃ (x y : Fin d → ℤ),
      (∀ i : Fin d, (x i - y i).natAbs ≤ maxDiff) ∧
      x ∉ ballLp p δ y ∧
      (distLpPowMod (d * maxDiff ^ p) p x y).val ≤ δ ^ p ∧
      (∀ s : Fin 1 → Fin d → ZMod (d * maxDiff ^ p),
        (senderDistShare (d * maxDiff ^ p) p (fun _ => y) s 0 x -
          receiverMaskSum s 0).val ≤ δ ^ p) := by
  have hmod : distLpPowMod (d * maxDiff ^ p) p
      (fun _ : Fin d => (maxDiff : ℤ)) (fun _ => 0) = 0 := by
    rw [show distLpPowMod (d * maxDiff ^ p) p (fun _ : Fin d => (maxDiff : ℤ)) (fun _ => 0) =
        ((d * maxDiff ^ p : ℕ) : ZMod (d * maxDiff ^ p)) by
      simp only [distLpPowMod, sub_zero, Int.natAbs_natCast, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul], ZMod.natCast_self]
  refine ⟨fun _ => (maxDiff : ℤ), fun _ => 0, fun _ => by simp, ?_, by simp [hmod], fun s => by
    rw [senderDistShare_sub_receiverMaskSum, hmod]; simp⟩
  intro hmem
  have hle : d * maxDiff ^ p ≤ δ ^ p := by simpa [ballLp, distLpPow] using hmem
  omega

/-- Embed a bounded-box integer vector `Fin d → Fin B` into `Fin d → ℤ`. -/
def toIntVec {d B : ℕ} (x : Fin d → Fin B) : Fin d → ℤ := fun i => (x i : ℤ)

/-- Every pair of bounded-box vectors in `Fin d → Fin B` has coordinatewise distance `≤ B - 1`. -/
theorem toIntVec_coord_diff_le {d B : ℕ} (x y : Fin d → Fin B) (i : Fin d) :
    (toIntVec x i - toIntVec y i).natAbs ≤ B - 1 := by
  have hx := (x i).isLt; have hy := (y i).isLt; dsimp [toIntVec]; omega

/-- Closed `L_p` ball of radius `δ` on the bounded integer box `Fin d → Fin B`. -/
def boxBall {d B : ℕ} (p δ : ℕ) (c : Fin d → Fin B) : Set (Fin d → Fin B) :=
  {x | toIntVec x ∈ ballLp p δ (toIntVec c)}

/-- Pairwise strict `(2 * δ)`-separation of `nR` centers in `Fin d → Fin B`. -/
def IsSeparatedBox {d B nR : ℕ} (p δ : ℕ) (R : Fin nR → Fin d → Fin B) : Prop :=
  IsSeparatedLp p δ (toIntVec ∘ R)

/-- First-message type of `vbp24LpFuzzyMapping`: additive-share tables + per-center mask sums. -/
abbrev Vbp24Msg1 (nR d B M : ℕ) : Type := (Fin nR → Fin d → Fin B → ZMod M) × (Fin nR → ZMod M)

private def vbp24Eval {nR d B M δ : ℕ} {Y : Type}
    (m1 : Vbp24Msg1 nR d B M) (tag : Fin nR → Y) (outKey : (Fin d → Fin B) → Y)
    (p : ℕ) (x : Fin d → Fin B) : Y :=
  let pred : Fin nR → Prop := fun j => ((∑ i : Fin d, m1.1 j i (x i)) - m1.2 j).val ≤ δ ^ p
  if h : ∃ j : Fin nR, pred j then tag (Fin.find pred h) else outKey x

/-- Concrete general-`L_p` additive-share threshold `FuzzyMapping` instantiation
(van Baarsen–Pu, EUROCRYPT '24) over `ZMod M` with threshold check `≤ δ ^ p`. -/
def vbp24LpFuzzyMapping (nR d B M p δ : ℕ) (Y : Type)
    [Fintype Y] [Nonempty Y] [NeZero M] :
    FuzzyMapping nR (Fin d → Fin B) Y (Vbp24Msg1 nR d B M) (Fin nR → Y)
      (Fin nR → Fin d → ZMod M)
      (Vbp24Msg1 nR d B M × (Fin nR → Y) × ((Fin d → Fin B) → Y)) where
  fmGen R :=
    (uniformOfFintype (Fin nR → Fin d → ZMod M)).map fun s =>
      (s, (fun j i t => (((t : ℤ) - (R j i : ℤ)).natAbs ^ p : ℕ) + s j i, receiverMaskSum s))
  fmEval m1 :=
    (uniformOfFintype ((Fin nR → Y) × ((Fin d → Fin B) → Y))).map fun q =>
      ((m1, q.1, q.2), q.1)
  fmSenderMap k x := vbp24Eval (δ := δ) k.1 k.2.1 k.2.2 p x
  fmReceiverDerive _ m2 j := m2 j

private theorem vbp24_threshold_check_iff {nR d B M p δ : ℕ}
    (hM : d * (B - 1) ^ p < M) (R : Fin nR → Fin d → Fin B)
    (s : Fin nR → Fin d → ZMod M) (j : Fin nR) (x : Fin d → Fin B) :
    ((∑ i : Fin d, ((((x i : ℤ) - (R j i : ℤ)).natAbs ^ p : ℕ) + s j i : ZMod M)) -
      receiverMaskSum s j).val ≤ δ ^ p ↔ x ∈ boxBall p δ (R j) :=
  senderDistShare_threshold_iff hM (fun k => toIntVec (R k)) s j
    (toIntVec_coord_diff_le x (R j))

/-- Exact consistency (`ε_corr = 0`) of `vbp24LpFuzzyMapping` for `(2 * δ)`-separated centers
under the no-wraparound guard `d * (B - 1) ^ p < M`. -/
theorem vbp24LpFuzzyMapping_consistent {nR d B M p δ : ℕ} {Y : Type}
    [Fintype Y] [Nonempty Y] [NeZero M] (hp : 1 ≤ p) (hM : d * (B - 1) ^ p < M) :
    (vbp24LpFuzzyMapping nR d B M p δ Y).IsConsistent
      (boxBall p δ) (IsSeparatedBox p δ) 0 := by
  intro R hR j x hx
  have hdisj := disjoint_ballLp_of_separated hp (toIntVec ∘ R) hR
  have hzero : ((vbp24LpFuzzyMapping nR d B M p δ Y).exec R).toOuterMeasure
      {t | (vbp24LpFuzzyMapping nR d B M p δ Y).fmSenderMap t.2.2.1 x ≠
        (vbp24LpFuzzyMapping nR d B M p δ Y).fmReceiverDerive t.1 t.2.2.2 j} = 0 := by
    refine toOuterMeasure_eq_zero_of_support _ _ fun t ht => ?_
    simp only [exec, vbp24LpFuzzyMapping, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff] at ht
    rcases ht with ⟨_, ⟨s, _, rfl⟩, _, ⟨a, _, rfl⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, not_not, vbp24LpFuzzyMapping, vbp24Eval]
    split_ifs with h
    · exact congrArg a.1 (by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne)
          ((vbp24_threshold_check_iff hM R s _ x).mp (Fin.find_spec h)) hx)
    · exact absurd ⟨j, (vbp24_threshold_check_iff hM R s j x).mpr hx⟩ h
  simp [hzero]

/-- Exact multi-query out-of-ball uniformity (`ε_out = 0`) of `vbp24LpFuzzyMapping` under the
no-wraparound guard `d * (B - 1) ^ p < M`. -/
theorem vbp24LpFuzzyMapping_outOfBallUniform {nR d B M p δ : ℕ} {Y : Type}
    [Fintype Y] [Nonempty Y] [NeZero M] (hM : d * (B - 1) ^ p < M) :
    (vbp24LpFuzzyMapping nR d B M p δ Y).IsOutOfBallUniform
      (boxBall p δ) (IsSeparatedBox p δ) 0 := by
  intro R _ x hx q qs hqs
  have heq : (vbp24LpFuzzyMapping nR d B M p δ Y).outOfBallReal R qs x =
      (vbp24LpFuzzyMapping nR d B M p δ Y).outOfBallIdeal R qs := by
    simp only [outOfBallReal, outOfBallIdeal, exec, vbp24LpFuzzyMapping,
      PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine congrArg ((uniformOfFintype (Fin nR → Fin d → ZMod M)).bind) (funext fun s => ?_)
    let m1 : Vbp24Msg1 nR d B M :=
      (fun j i t => (((t : ℤ) - (R j i : ℤ)).natAbs ^ p : ℕ) + s j i, receiverMaskSum s)
    rw [← PMF.bind_pure_comp]; simp only [Function.comp_def]
    rw [uniformOfFintype_prod_bind (fun tag outKey => PMF.pure
        ((s, tag), (fun i => vbp24Eval (δ := δ) m1 tag outKey p (qs i)),
          vbp24Eval (δ := δ) m1 tag outKey p x)),
      uniformOfFintype_prod_bind (fun tag outKey => (uniformOfFintype Y).map fun u =>
        ((s, tag), (fun i => vbp24Eval (δ := δ) m1 tag outKey p (qs i)), u))]
    refine congrArg ((uniformOfFintype (Fin nR → Y)).bind) (funext fun tag => ?_)
    have hnone : ∀ outKey : (Fin d → Fin B) → Y,
        vbp24Eval (δ := δ) m1 tag outKey p x = outKey x := fun outKey => by
      have hnot : ¬ ∃ j : Fin nR, ((∑ i : Fin d, m1.1 j i (x i)) - m1.2 j).val ≤ δ ^ p := by
        rintro ⟨j, hj⟩; exact hx j ((vbp24_threshold_check_iff hM R s j x).mp hj)
      simp [vbp24Eval, hnot]
    have hupd : ∀ (outKey : (Fin d → Fin B) → Y) (u : Y) (i : Fin q),
        vbp24Eval (δ := δ) m1 tag (Function.update outKey x u) p (qs i) =
          vbp24Eval (δ := δ) m1 tag outKey p (qs i) := fun outKey u i => by
      dsimp only [vbp24Eval]; split_ifs with h
      · rfl
      · exact Function.update_of_ne (hqs i) u outKey
    have hswap := uniformOfFintype_pi_update_swap (α := Y) x
      (fun outKey u => PMF.pure ((s, tag), (fun i => vbp24Eval (δ := δ) m1 tag outKey p (qs i)), u))
    simp_rw [hupd, PMF.bind_const] at hswap
    simp_rw [hnone]; rw [hswap]
    refine congrArg ((uniformOfFintype ((Fin d → Fin B) → Y)).bind) (funext fun outKey => ?_)
    exact (PMF.bind_pure_comp _ (uniformOfFintype Y)).symm
  rw [heq, dist_self]

end AdditiveShareLp

/-! ### Section 5: Concrete Non-Vacuity Witness -/

section Witness

private def witnessR : Fin 2 → Fin 2 → Fin 6 := ![ ![(0 : Fin 6), 0], ![(5 : Fin 6), 0] ]
private def witnessS : Fin 2 → Fin 2 → Fin 6 := ![ ![(1 : Fin 6), 1], ![(2 : Fin 6), 2] ]

private theorem witness_sep : IsSeparatedBox 2 2 witnessR := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private theorem witness_inter_eq : fuzzyInter (boxBall 2 2) witnessR witnessS = {0} := by
  ext i; fin_cases i <;>
    simp only [fuzzyInter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  · exact ⟨fun _ => rfl, fun _ => ⟨0, by change distLpPow 2 _ _ ≤ 4; decide⟩⟩
  · refine ⟨?_, fun h => absurd h (by decide)⟩
    rintro ⟨j, hj⟩; fin_cases j
    · exact absurd hj (by change ¬ distLpPow 2 _ _ ≤ 4; decide)
    · exact absurd hj (by change ¬ distLpPow 2 _ _ ≤ 4; decide)

/-- Concrete non-vacuity witness for van Baarsen–Pu (EUROCRYPT '24) at `p = 2, d = 2, δ = 2`,
`δ^2 = 4, M = 101, B = 6, Y = ZMod 17` with separated `R = [(0,0), (5,0)]` (`dist^2 = 25 > 16`)
and `S = [(1,1), (2,2)]` (`(1,1)` matches `(0,0)` with `dist^2 = 2 ≤ 4`; `(2,2)` misses both with
`dist^2 ∈ {8, 13}`), verifying FP and simulation bounds `≤ 4 / 17 < 1`, exact `OPRF2` receiver
hiding over `ZMod 17`, and `lp_wraparound_false_match` at `M = 72`. -/
theorem witness_vbp24_L2_d2_delta2 :
    let R : Fin 2 → Fin 2 → Fin 6 := ![ ![(0 : Fin 6), 0], ![(5 : Fin 6), 0] ]
    let S : Fin 2 → Fin 2 → Fin 6 := ![ ![(1 : Fin 6), 1], ![(2 : Fin 6), 2] ]
    let fm := vbp24LpFuzzyMapping 2 2 6 101 2 2 (ZMod 17)
    let inter := fuzzyInter (boxBall 2 2) R S
    let matchIdx : Fin 2 → Fin 2 := fun _ => 0
    let dh := dhOPRF2ExactFuzzyMapping (nR := 2) (q := 17) (X := Fin 2 → Fin 6)
      (1 : ZMod 17) (fun v => ((v 0 : ℕ) : ZMod 17))
    Pairwise (fun i j => Disjoint (ballLp 2 2 (toIntVec (R i))) (ballLp 2 2 (toIntVec (R j)))) ∧
    distLpPow 2 (toIntVec (S 0)) (toIntVec (R 0)) = 2 ∧
    distLpPow 2 (toIntVec (S 1)) (toIntVec (R 0)) = 8 ∧
    distLpPow 2 (toIntVec (S 1)) (toIntVec (R 1)) = 13 ∧
    inter = {0} ∧
    ((psiOutputDist fm R S).toOuterMeasure {out | out ≠ inter}).toReal ≤ (4 : ℝ) / 17 ∧
    dist (psiRealReceiverJoint fm R S) (psiIdealReceiverJoint fm R inter matchIdx) ≤
      (4 : ℝ) / 17 ∧
    ((4 : ℝ) / 17 < 1) ∧
    (∃ x y : Fin 2 → ℤ, (∀ i : Fin 2, (x i - y i).natAbs ≤ 6) ∧
      x ∉ ballLp 2 2 y ∧ (distLpPowMod 72 2 x y).val ≤ 2 ^ 2) ∧
    dist (psiSenderView dh R S) (psiSenderView dh S S) = 0 := by
  intro R S fm inter matchIdx dh
  have hM : 2 * (6 - 1) ^ 2 < 101 := by norm_num
  have hcorr := vbp24LpFuzzyMapping_consistent (nR := 2) (δ := 2) (Y := ZMod 17) (by omega) hM
  have hout := vbp24LpFuzzyMapping_outOfBallUniform (nR := 2) (δ := 2) (Y := ZMod 17) hM
  have hsep : IsSeparatedBox 2 2 R := witness_sep
  have hinter : inter = {0} := witness_inter_eq
  have hpsi_corr :
      ((psiOutputDist fm R S).toOuterMeasure {out | out ≠ inter}).toReal ≤ (4 : ℝ) / 17 :=
    (fuzzyPSI_of_fuzzyMapping_correct fm (boxBall 2 2) (IsSeparatedBox 2 2)
      (le_refl 0) (le_refl 0) hcorr hout hsep S).trans_eq (by rw [ZMod.card]; norm_num)
  have hS_inj : Function.Injective S := fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (congrFun hij 0) (by decide)
  have hmatch : ∀ i, i ∈ inter → S i ∈ boxBall 2 2 (R (matchIdx i)) := by
    intro i hi; rw [hinter, Finset.mem_singleton] at hi; subst hi
    change distLpPow 2 (toIntVec (S 0)) (toIntVec (R 0)) ≤ 2 ^ 2; decide
  have hpsi_sim :
      dist (psiRealReceiverJoint fm R S) (psiIdealReceiverJoint fm R inter matchIdx) ≤
        (4 : ℝ) / 17 :=
    (fuzzyPSI_of_fuzzyMapping_sender_private fm (boxBall 2 2) (IsSeparatedBox 2 2)
      (le_refl 0) hcorr hout hsep hS_inj matchIdx hmatch).trans_eq (by rw [ZMod.card]; norm_num)
  have hwrap : ∃ x y : Fin 2 → ℤ, (∀ i : Fin 2, (x i - y i).natAbs ≤ 6) ∧
      x ∉ ballLp 2 2 y ∧ (distLpPowMod 72 2 x y).val ≤ 2 ^ 2 := by
    rcases lp_wraparound_false_match (d := 2) (p := 2) (maxDiff := 6) (δ := 2) (by norm_num) with
      ⟨x, y, hb, hnot, hmod, _⟩
    exact ⟨x, y, hb, hnot, hmod⟩
  have hpriv := dhOPRF2ExactFuzzyMapping_receiver_private (nR := 2) (q := 17)
    (X := Fin 2 → Fin 6) (g := (1 : ZMod 17)) (fun z => ⟨z, by simp⟩)
    (fun v => ((v 0 : ℕ) : ZMod 17))
  have hdh : dist (psiSenderView dh R S) (psiSenderView dh S S) = 0 :=
    le_antisymm
      (fuzzyPSI_of_fuzzyMapping_receiver_private _ (fun _ => True) hpriv trivial trivial S)
      dist_nonneg
  exact ⟨disjoint_ballLp_of_separated (by omega : 1 ≤ 2) (fun j => toIntVec (R j)) hsep,
    by decide, by decide, by decide, hinter, hpsi_corr, hpsi_sim, by norm_num, hwrap, hdh⟩

end Witness

end FuzzyMapping

end PaperLib.InformationTheory.Cryptography.PrivateSetIntersection
