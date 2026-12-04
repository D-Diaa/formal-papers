module

public import PaperLib.Dynamics.NilfactorGowers.EulerApproximation
public import PaperLib.Dynamics.NilfactorGowers.GoldstonYildirim
public import PaperLib.NumberTheory.Sieve.Majorant

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Goldston–Yıldırım Lattice-Box Sieve and Multivariate Integral Representation

This module establishes the finite-box congruence counting and exact multivariate Fourier–Laplace
representation for the Goldston–Yıldırım / Tao–Ziegler sieve majorant:

1. Integer-argument sieve divisor sum `intSieveDivisorSum`, integer-argument majorant
   `gyMajorantInt`, and cyclic majorant `gyMajorant`.
2. Lattice-box congruence counting modulo squarefree `M ≤ R ^ (2 * t)` via CRT
   (`abs_boxCongr_sub_localBeta_le`).
3. Exact multivariate Fourier–Laplace integral identity (`sum_localBeta_gyCutoff_eq_integral`).
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory Set Real Complex
open scoped BigOperators Topology

/-! ### Section 1: Integer Sieve Divisor Sum and Goldston–Yıldırım Majorant -/

/-- Integer-argument truncated Möbius sieve divisor sum
`∑_{d ∈ [1, R], d ∣ n} μ(d) χ(log d / log R)`. -/
noncomputable def intSieveDivisorSum (R : ℕ) (χ : ℝ → ℝ) (n : ℤ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R,
    if (d : ℤ) ∣ n then (ArithmeticFunction.moebius d : ℝ) * χ (Real.log d / Real.log R) else 0

lemma intSieveDivisorSum_def (R : ℕ) (χ : ℝ → ℝ) (n : ℤ) :
    intSieveDivisorSum R χ n =
      ∑ d ∈ Finset.Icc 1 R,
        if (d : ℤ) ∣ n then
          (ArithmeticFunction.moebius d : ℝ) * χ (Real.log d / Real.log R)
        else 0 := rfl

/-- On every positive natural number `n ≥ 1`, `intSieveDivisorSum` with `gyCutoff m` (`m ≥ 1`,
`R ≥ 2`) agrees identically with `Nat.sieveDivisorSum`. -/
theorem intSieveDivisorSum_eq_nat {m R n : ℕ} (hm : 1 ≤ m) (hR : 2 ≤ R) (hn : 1 ≤ n) :
    intSieveDivisorSum R (gyCutoff m) (n : ℤ) = Nat.sieveDivisorSum R (gyCutoff m) n := by
  rw [intSieveDivisorSum_def, Nat.sieveDivisorSum_def]
  rw [← Finset.sum_filter]
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hsub : (Finset.Icc 1 R).filter (fun d : ℕ ↦ (d : ℤ) ∣ (n : ℤ)) ⊆ n.divisors := by
    intro d hd
    obtain ⟨hdI, hdvd⟩ := Finset.mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp hdvd, by omega⟩
  refine Finset.sum_subset hsub fun d hd hnot ↦ ?_
  have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hgt : R < d := by
    by_contra hle
    have hmem : d ∈ (Finset.Icc 1 R).filter (fun d : ℕ ↦ (d : ℤ) ∣ (n : ℤ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, not_lt.mp hle⟩,
        Int.natCast_dvd_natCast.mpr hdvd⟩
    exact hnot hmem
  have hge1 : 1 ≤ Real.log (d : ℝ) / Real.log (R : ℝ) := by
    rw [le_div_iff₀ hlogR, one_mul]
    exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hgt.le)
  rw [gyCutoff_eq_zero_of_ge_one hm hge1, mul_zero]

/-- Normalized Goldston–Yıldırım integer-argument sieve majorant
`ν_ℤ(n) = (gyNormConst m)⁻¹ * (φ(W)/W) * log R * (S_ℤ(n))^2`. -/
noncomputable def gyMajorantInt (m W R : ℕ) (n : ℤ) : ℝ :=
  (gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Real.log R *
    (intSieveDivisorSum R (gyCutoff m) n) ^ 2

lemma gyMajorantInt_def (m W R : ℕ) (n : ℤ) :
    gyMajorantInt m W R n =
      (gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Real.log R *
        (intSieveDivisorSum R (gyCutoff m) n) ^ 2 := rfl

lemma gyMajorantInt_nonneg {m W R : ℕ} (hm : 1 ≤ m) (hW : 1 ≤ W) (hR : 2 ≤ R) (n : ℤ) :
    0 ≤ gyMajorantInt m W R n := by
  rw [gyMajorantInt_def]
  have hc : 0 < gyNormConst m := gyNormConst_pos hm
  have htot : 0 < (W.totient : ℝ) / (W : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)) (Nat.cast_pos.mpr hW)
  have hlog : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  positivity

/-- Normalized Goldston–Yıldırım sieve majorant on `ZMod N`:
`gyMajorant m W N R b x = (gyNormConst m)⁻¹ * ZMod.sieveMajorant W N R b (gyCutoff m) x`. -/
noncomputable def gyMajorant (m W N R b : ℕ) [NeZero N] (x : ZMod N) : ℝ :=
  (gyNormConst m)⁻¹ * ZMod.sieveMajorant W N R b (gyCutoff m) x

lemma gyMajorant_def (m W N R b : ℕ) [NeZero N] (x : ZMod N) :
    gyMajorant m W N R b x =
      (gyNormConst m)⁻¹ * ZMod.sieveMajorant W N R b (gyCutoff m) x := rfl

lemma gyMajorant_nonneg {m W N R : ℕ} [NeZero N] (hm : 1 ≤ m) (hW : 1 ≤ W) (hR : 2 ≤ R)
    (b : ℕ) (x : ZMod N) : 0 ≤ gyMajorant m W N R b x :=
  mul_nonneg (inv_pos.mpr (gyNormConst_pos hm)).le (ZMod.sieveMajorant_nonneg hW hR b _ x)

lemma gyMajorant_eq_gyMajorantInt {m W N R b : ℕ} [NeZero N] (hm : 1 ≤ m) (hR : 2 ≤ R)
    (hb : 1 ≤ b) (x : ZMod N) :
    gyMajorant m W N R b x = gyMajorantInt m W R ((W * x.val + b : ℕ) : ℤ) := by
  rw [gyMajorant_def, ZMod.sieveMajorant_apply, gyMajorantInt_def,
    intSieveDivisorSum_eq_nat hm hR (by omega)]
  ring

/-! ### Section 2: Lattice-Box Congruence Counting via CRT -/

/-- Discrete `D`-dimensional lattice box `∏ a, [lo a, lo a + H)`. -/
def latticeBox {D : ℕ} (lo : Fin D → ℕ) (H : ℕ) : Finset (Fin D → ℕ) :=
  Fintype.piFinset fun a ↦ Finset.Ico (lo a) (lo a + H)

lemma mem_latticeBox {D : ℕ} {lo : Fin D → ℕ} {H : ℕ} {v : Fin D → ℕ} :
    v ∈ latticeBox lo H ↔ ∀ a : Fin D, lo a ≤ v a ∧ v a < lo a + H := by
  simp [latticeBox, Fintype.mem_piFinset, Finset.mem_Ico]

lemma card_latticeBox {D : ℕ} (lo : Fin D → ℕ) (H : ℕ) :
    (latticeBox lo H).card = H ^ D := by
  simp [latticeBox, Fintype.card_piFinset]

lemma localBeta_le_one {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ) (q : Fin t → ℤ)
    (d d' : Fin t → ℕ) : localBeta c W b N q d d' ≤ 1 := by
  rw [localBeta_def]
  split_ifs
  · exact Finset.prod_le_one₀ (fun _ _ ↦ localBetaPrime_nonneg _ _ _ _ _ _ _)
      (fun _ _ ↦ localBetaPrime_le_one _ _ _ _ _ _ _)
  · exact zero_le_one

private lemma pow_sub_pow_le_mul_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    ∀ D : ℕ, b ^ D - a ^ D ≤ (D : ℝ) * b ^ (D - 1) * (b - a)
  | 0 => by simp
  | D + 1 => by
    have ih := pow_sub_pow_le_mul_sub ha hb hab D
    have hpow : a ^ D ≤ b ^ D := pow_le_pow_left₀ ha hab D
    have hsplit : b ^ (D + 1) - a ^ (D + 1) =
        b * (b ^ D - a ^ D) + (b - a) * a ^ D := by ring
    rw [hsplit]
    have hstep1 : b * (b ^ D - a ^ D) ≤ (D : ℝ) * b ^ D * (b - a) := by
      cases D with
      | zero => simp
      | succ k =>
        have h1 : b * (b ^ (k + 1) - a ^ (k + 1)) ≤
            b * (((k + 1 : ℕ) : ℝ) * b ^ k * (b - a)) :=
          mul_le_mul_of_nonneg_left ih hb
        have h2 : b * (((k + 1 : ℕ) : ℝ) * b ^ k * (b - a)) =
            ((k + 1 : ℕ) : ℝ) * b ^ (k + 1) * (b - a) := by
          rw [pow_succ]; ring
        linarith
    have hstep2 : (b - a) * a ^ D ≤ b ^ D * (b - a) := by
      have : a ^ D * (b - a) ≤ b ^ D * (b - a) :=
        mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hab)
      linarith
    have hcast : ((D + 1 : ℕ) : ℝ) = (D : ℝ) + 1 := by push_cast; ring
    simp only [Nat.add_sub_cancel]
    rw [hcast]
    linarith

private lemma card_latticeBox_mul_congr {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) (d d' : Fin t → ℕ) (hsq : ∀ i, Squarefree (d i) ∧ Squarefree (d' i))
    {M : ℕ} [NeZero M] (hM_sq : Squarefree M) (hM_dvd : ∀ i, d i ∣ M ∧ d' i ∣ M)
    (lo : Fin D → ℕ) (Q : ℕ) :
    (((latticeBox lo (Q * M)).filter (fun v : Fin D → ℕ ↦
      ∀ i : Fin t,
        (d i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
          (W : ℤ) * (N : ℤ) * q i) ∧
        (d' i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
          (W : ℤ) * (N : ℤ) * q i))).card : ℝ) =
      ((Q * M : ℕ) : ℝ) ^ D * localBeta c W b N q d d' := by
  have hMpos : 0 < M := NeZero.pos M
  let P_nat : (Fin D → ℕ) → Prop := fun v ↦
    ∀ i : Fin t,
      (d i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
        (W : ℤ) * (N : ℤ) * q i) ∧
      (d' i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
        (W : ℤ) * (N : ℤ) * q i)
  let P_mod : (Fin D → ZMod M) → Prop := fun u ↦
    ∀ i : Fin t,
      (d i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * ((u a).val : ℤ)) + (b : ℤ) -
        (W : ℤ) * (N : ℤ) * q i) ∧
      (d' i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * ((u a).val : ℤ)) + (b : ℤ) -
        (W : ℤ) * (N : ℤ) * q i)
  have hP_iff : ∀ v : Fin D → ℕ, P_nat v ↔ P_mod (fun a ↦ (v a : ZMod M)) := by
    intro v
    have hcongr_val : ∀ (m : ℕ), m ∣ M → ∀ i : Fin t,
        ((m : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
          (W : ℤ) * (N : ℤ) * q i)) ↔
        ((m : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * (((v a : ZMod M).val : ℤ))) + (b : ℤ) -
          (W : ℤ) * (N : ℤ) * q i)) := by
      intro m hm i
      have hdiff :
          ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) - (W : ℤ) * (N : ℤ) * q i) -
          ((W : ℤ) * (∑ a : Fin D, c i a * (((v a : ZMod M).val : ℤ))) + (b : ℤ) -
            (W : ℤ) * (N : ℤ) * q i) =
          (W : ℤ) * ∑ a : Fin D, c i a * ((v a : ℤ) - ((v a : ZMod M).val : ℤ)) := by
        simp only [mul_sub, Finset.sum_sub_distrib]; ring
      have hdvd_diff : (m : ℤ) ∣
          ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) - (W : ℤ) * (N : ℤ) * q i) -
          ((W : ℤ) * (∑ a : Fin D, c i a * (((v a : ZMod M).val : ℤ))) + (b : ℤ) -
            (W : ℤ) * (N : ℤ) * q i) := by
        rw [hdiff]
        refine dvd_mul_of_dvd_right (Finset.dvd_sum fun a _ ↦ dvd_mul_of_dvd_right ?_ _) _
        have hmod : ((v a : ZMod M).val : ℕ) = v a % M := by rw [ZMod.val_natCast]
        rw [hmod]
        have hsub : (v a : ℤ) - ((v a % M : ℕ) : ℤ) = (M : ℤ) * ((v a / M : ℕ) : ℤ) := by
          have hdiv := Nat.div_add_mod (v a) M
          have hcast : (M : ℤ) * ((v a / M : ℕ) : ℤ) + ((v a % M : ℕ) : ℤ) = (v a : ℤ) := by
            exact_mod_cast hdiv
          linarith
        rw [hsub]
        exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hm) _
      constructor
      · intro h1
        have := dvd_sub h1 hdvd_diff
        rwa [sub_sub_cancel] at this
      · intro h2
        have := dvd_add hdvd_diff h2
        rwa [sub_add_cancel] at this
    exact forall_congr' fun i ↦
      and_congr (hcongr_val _ (hM_dvd i).1 i) (hcongr_val _ (hM_dvd i).2 i)
  -- Clean bijection directly on `v ∈ latticeBox lo (Q * M)`:
  have hcard_bij :
      ((latticeBox lo (Q * M)).filter P_nat).card =
        Q ^ D * (Finset.univ.filter P_mod).card := by
    have hprod_card :
        ((Fintype.piFinset (fun _ : Fin D ↦ Finset.range Q)) ×ˢ
          (Finset.univ.filter P_mod)).card = Q ^ D * (Finset.univ.filter P_mod).card := by
      rw [Finset.card_product, Fintype.card_piFinset]
      simp
    rw [← hprod_card]
    refine Finset.card_bij
      (fun v _ ↦ (fun a ↦ (v a - lo a) / M, fun a ↦ (v a : ZMod M))) ?_ ?_ ?_
    · intro v hv
      obtain ⟨hvB, hvP⟩ := Finset.mem_filter.mp hv
      rw [mem_latticeBox] at hvB
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun a ↦ ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP_iff v).mp hvP⟩⟩
      refine Finset.mem_range.mpr ?_
      have h1 := hvB a
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    · intro v₁ hv₁ v₂ hv₂ heq
      obtain ⟨hv₁B, _⟩ := Finset.mem_filter.mp hv₁
      obtain ⟨hv₂B, _⟩ := Finset.mem_filter.mp hv₂
      rw [mem_latticeBox] at hv₁B hv₂B
      have hq : ∀ a, (v₁ a - lo a) / M = (v₂ a - lo a) / M :=
        congrFun (congrArg Prod.fst heq)
      have hr : ∀ a, (v₁ a : ZMod M) = (v₂ a : ZMod M) :=
        congrFun (congrArg Prod.snd heq)
      ext a
      have hmod_eq : (v₁ a - lo a) % M = (v₂ a - lo a) % M := by
        have hz : ((v₁ a - lo a : ℕ) : ZMod M) = ((v₂ a - lo a : ℕ) : ZMod M) := by
          rw [Nat.cast_sub (hv₁B a).1, Nat.cast_sub (hv₂B a).1, hr a]
        have hval := congrArg ZMod.val hz
        rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
      have hsub_eq : v₁ a - lo a = v₂ a - lo a := by
        rw [← Nat.div_add_mod (v₁ a - lo a) M, ← Nat.div_add_mod (v₂ a - lo a) M,
          hq a, hmod_eq]
      have h1 := (hv₁B a).1
      have h2 := (hv₂B a).1
      omega
    · intro ⟨qvec, uvec⟩ hmem
      obtain ⟨hq, hu⟩ := Finset.mem_product.mp hmem
      rw [Fintype.mem_piFinset] at hq
      obtain ⟨_, huP⟩ := Finset.mem_filter.mp hu
      let r : Fin D → ℕ := fun a ↦ ((uvec a - (lo a : ZMod M)).val)
      let v : Fin D → ℕ := fun a ↦ lo a + qvec a * M + r a
      have hr_lt : ∀ a, r a < M := fun a ↦ ZMod.val_lt _
      have hv_cast : ∀ a, (v a : ZMod M) = uvec a := by
        intro a
        simp only [v, r, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
          ZMod.natCast_zmod_val, add_sub_cancel]
      have hvB : v ∈ latticeBox lo (Q * M) := by
        rw [mem_latticeBox]
        intro a
        have hqa : qvec a < Q := Finset.mem_range.mp (hq a)
        have hra := hr_lt a
        dsimp only [v]
        constructor
        · omega
        · have hqm : qvec a * M + M ≤ Q * M := by
            have : qvec a + 1 ≤ Q := hqa
            calc qvec a * M + M = (qvec a + 1) * M := by ring
              _ ≤ Q * M := Nat.mul_le_mul_right M this
          omega
      refine ⟨v, Finset.mem_filter.mpr ⟨hvB, (hP_iff v).mpr (by simpa [hv_cast] using huP)⟩, ?_⟩
      refine Prod.ext (funext fun a ↦ ?_) (funext hv_cast)
      have hsub : v a - lo a = qvec a * M + r a := by simp only [v]; omega
      dsimp only
      rw [hsub, mul_comm (qvec a) M, Nat.mul_add_div hMpos, Nat.div_eq_of_lt (hr_lt a), add_zero]
  have hcrt := card_mod_congr_eq_localBeta c W b N q d d' hsq hM_sq hM_dvd
  have hMne : ((M : ℝ) ^ D) ≠ 0 := pow_ne_zero D (Nat.cast_ne_zero.mpr hMpos.ne')
  have hcard_mod : ((Finset.univ.filter P_mod).card : ℝ) =
      (M : ℝ) ^ D * localBeta c W b N q d d' := by
    have := (div_eq_iff hMne).mp hcrt
    linarith
  rw [hcard_bij]
  push_cast
  rw [hcard_mod, mul_pow]
  ring

/-- Lattice-box congruence discrepancy bound: for any box `latticeBox lo H` (`H ≥ 1`), any
squarefree tuples `d, d'` with `1 ≤ d i, d' i ≤ R`, the empirical congruence frequency differs
from `localBeta c W b N q d d'` by at most `D * R ^ (2 * t) / H`, uniformly in `lo` and `q`. -/
theorem abs_boxCongr_sub_localBeta_le {D t : ℕ} (c : Fin t → Fin D → ℤ) (W b N : ℕ)
    (q : Fin t → ℤ) {R H : ℕ} (hH : 1 ≤ H) (lo : Fin D → ℕ)
    {d d' : Fin t → ℕ} (hsq : ∀ i, Squarefree (d i) ∧ Squarefree (d' i))
    (hdR : ∀ i, d i ≤ R ∧ d' i ≤ R) :
    |(((latticeBox lo H).filter (fun v : Fin D → ℕ ↦
        ∀ i : Fin t,
          (d i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
            (W : ℤ) * (N : ℤ) * q i) ∧
          (d' i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
            (W : ℤ) * (N : ℤ) * q i))).card : ℝ) / ((H : ℝ) ^ D) -
      localBeta c W b N q d d'| ≤ (D : ℝ) * (R : ℝ) ^ (2 * t) / (H : ℝ) := by
  let P_nat : (Fin D → ℕ) → Prop := fun v ↦
    ∀ i : Fin t,
      (d i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
        (W : ℤ) * (N : ℤ) * q i) ∧
      (d' i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
        (W : ℤ) * (N : ℤ) * q i)
  let prod_dd : ℕ := ∏ i : Fin t, d i * d' i
  have hprod_pos : 0 < prod_dd :=
    Finset.prod_pos fun i _ ↦ Nat.mul_pos (Nat.pos_of_ne_zero (hsq i).1.ne_zero)
      (Nat.pos_of_ne_zero (hsq i).2.ne_zero)
  let M : ℕ := ∏ p ∈ prod_dd.primeFactors, p
  have hM_dvd_prod : M ∣ prod_dd := Nat.prod_primeFactors_dvd prod_dd
  have hM_pos : 0 < M := Nat.pos_of_dvd_of_pos hM_dvd_prod hprod_pos
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hM_sq : Squarefree M := by
    -- Direct proof that a product of distinct primes is squarefree.
    have hPr : ∀ p ∈ prod_dd.primeFactors, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
    have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hps ih =>
        intro hs
        have hp := hs p (Finset.mem_insert_self p s)
        have hs' : ∀ r ∈ s, r.Prime := fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
        rw [Finset.prod_insert hps]
        refine (Nat.squarefree_mul ?_).mpr ⟨hp.squarefree, ih hs'⟩
        refine Nat.Coprime.prod_right fun r hr ↦ ?_
        exact hp.coprime_iff_not_dvd.mpr fun hd ↦
          hps (((Nat.prime_dvd_prime_iff_eq hp (hs' r hr)).mp hd) ▸ hr)
    exact haux prod_dd.primeFactors hPr
  have hM_dvd : ∀ i, d i ∣ M ∧ d' i ∣ M := by
    intro i
    have hsub : ∀ m : ℕ, Squarefree m → m ∣ prod_dd → m ∣ M := by
      intro m hm hmp
      rw [← Nat.prod_primeFactors_of_squarefree hm]
      refine Finset.prod_dvd_prod_of_subset m.primeFactors prod_dd.primeFactors id ?_
      exact Nat.primeFactors_mono hmp hprod_pos.ne'
    have hdi : d i ∣ prod_dd := dvd_trans (dvd_mul_right _ _)
      (Finset.dvd_prod_of_mem (fun j : Fin t ↦ d j * d' j) (Finset.mem_univ i))
    have hd'i : d' i ∣ prod_dd := dvd_trans (dvd_mul_left _ _)
      (Finset.dvd_prod_of_mem (fun j : Fin t ↦ d j * d' j) (Finset.mem_univ i))
    exact ⟨hsub _ (hsq i).1 hdi, hsub _ (hsq i).2 hd'i⟩
  have hM_le : (M : ℝ) ≤ (R : ℝ) ^ (2 * t) := by
    have h1 : M ≤ prod_dd := Nat.le_of_dvd hprod_pos hM_dvd_prod
    have h2 : prod_dd ≤ R ^ (2 * t) := by
      calc prod_dd = ∏ i : Fin t, d i * d' i := rfl
        _ ≤ ∏ _i : Fin t, R * R := Finset.prod_le_prod fun i _ ↦
            Nat.mul_le_mul (hdR i).1 (hdR i).2
        _ = (R * R) ^ t := by simp
        _ = R ^ (2 * t) := by rw [← sq, ← pow_mul]
    exact_mod_cast h1.trans h2
  set Q : ℕ := H / M
  set K : ℕ := Q * M
  have hK_le : K ≤ H := Nat.div_mul_le_self H M
  have hH_sub_K : (H : ℝ) - (K : ℝ) ≤ (M : ℝ) := by
    have hmod : H % M < M := Nat.mod_lt H hM_pos
    have hdiv : K + H % M = H := by
      dsimp only [K, Q]
      rw [mul_comm]
      exact Nat.div_add_mod H M
    have hcast : (K : ℝ) + ((H % M : ℕ) : ℝ) = (H : ℝ) := by exact_mod_cast hdiv
    have hlt : ((H % M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmod.le
    linarith
  have hsub_box : latticeBox lo K ⊆ latticeBox lo H := by
    intro v hv
    rw [mem_latticeBox] at hv ⊢
    exact fun a ↦ ⟨(hv a).1, lt_of_lt_of_le (hv a).2 (Nat.add_le_add_left hK_le _)⟩
  have hmain := card_latticeBox_mul_congr c W b N q d d' hsq hM_sq hM_dvd lo Q
  have hcnt_ge : ((K : ℝ) ^ D) * localBeta c W b N q d d' ≤
      (((latticeBox lo H).filter P_nat).card : ℝ) := by
    have h1 : ((latticeBox lo K).filter P_nat).card ≤ ((latticeBox lo H).filter P_nat).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub_box)
    have h1' : (((latticeBox lo K).filter P_nat).card : ℝ) ≤
        (((latticeBox lo H).filter P_nat).card : ℝ) := Nat.cast_le.mpr h1
    linarith
  have hcnt_le : (((latticeBox lo H).filter P_nat).card : ℝ) ≤
      ((K : ℝ) ^ D) * localBeta c W b N q d d' + ((H : ℝ) ^ D - (K : ℝ) ^ D) := by
    have hsplit : (latticeBox lo H).filter P_nat =
        ((latticeBox lo K).filter P_nat) ∪
          (((latticeBox lo H) \ (latticeBox lo K)).filter P_nat) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ⟨hvH, hvP⟩
        by_cases hvK : v ∈ latticeBox lo K
        · exact Or.inl ⟨hvK, hvP⟩
        · exact Or.inr ⟨⟨hvH, hvK⟩, hvP⟩
      · rintro (⟨hvK, hvP⟩ | ⟨⟨hvH, _⟩, hvP⟩)
        · exact ⟨hsub_box hvK, hvP⟩
        · exact ⟨hvH, hvP⟩
    have hcard_le : ((latticeBox lo H).filter P_nat).card ≤
        ((latticeBox lo K).filter P_nat).card + (latticeBox lo H \ latticeBox lo K).card := by
      rw [hsplit]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_filter_le _ _) _)
    have hsdiff : (latticeBox lo H \ latticeBox lo K).card = H ^ D - K ^ D := by
      rw [Finset.card_sdiff_of_subset hsub_box, card_latticeBox, card_latticeBox]
    have hpow_le : K ^ D ≤ H ^ D := Nat.pow_le_pow_left hK_le D
    have hcast_le : (((latticeBox lo H).filter P_nat).card : ℝ) ≤
        (((latticeBox lo K).filter P_nat).card : ℝ) + ((H : ℝ) ^ D - (K : ℝ) ^ D) := by
      have h0 : ((H ^ D - K ^ D : ℕ) : ℝ) = (H : ℝ) ^ D - (K : ℝ) ^ D := by
        rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow]
      rw [hsdiff] at hcard_le
      have h1 : (((latticeBox lo H).filter P_nat).card : ℝ) ≤
          (((latticeBox lo K).filter P_nat).card : ℝ) + ((H ^ D - K ^ D : ℕ) : ℝ) := by
        exact_mod_cast hcard_le
      linarith
    linarith
  have hpow_diff : (H : ℝ) ^ D - (K : ℝ) ^ D ≤ (D : ℝ) * (H : ℝ) ^ (D - 1) * (M : ℝ) := by
    have h1 := pow_sub_pow_le_mul_sub (Nat.cast_nonneg K) (Nat.cast_nonneg H)
      (Nat.cast_le.mpr hK_le) D
    exact h1.trans (mul_le_mul_of_nonneg_left hH_sub_K (by positivity))
  have hβ0 : 0 ≤ localBeta c W b N q d d' := localBeta_nonneg _ _ _ _ _ _ _
  have hβ1 : localBeta c W b N q d d' ≤ 1 := localBeta_le_one _ _ _ _ _ _ _
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hHDpos : (0 : ℝ) < (H : ℝ) ^ D := pow_pos hHpos D
  have hKpow_le : (K : ℝ) ^ D ≤ (H : ℝ) ^ D :=
    pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.cast_le.mpr hK_le) D
  have habs_num :
      |(((latticeBox lo H).filter P_nat).card : ℝ) -
          (H : ℝ) ^ D * localBeta c W b N q d d'| ≤ (H : ℝ) ^ D - (K : ℝ) ^ D := by
    rw [abs_le]
    constructor
    · have h1 : ((H : ℝ) ^ D - (K : ℝ) ^ D) * localBeta c W b N q d d' ≤
          (H : ℝ) ^ D - (K : ℝ) ^ D := by
        nlinarith
      linarith
    · have h1 : ((K : ℝ) ^ D) * localBeta c W b N q d d' ≤
          (H : ℝ) ^ D * localBeta c W b N q d d' :=
        mul_le_mul_of_nonneg_right hKpow_le hβ0
      linarith
  have hdiv_abs :
      |(((latticeBox lo H).filter P_nat).card : ℝ) / ((H : ℝ) ^ D) -
          localBeta c W b N q d d'| =
      |(((latticeBox lo H).filter P_nat).card : ℝ) -
          (H : ℝ) ^ D * localBeta c W b N q d d'| / ((H : ℝ) ^ D) := by
    have hrew :
        (((latticeBox lo H).filter P_nat).card : ℝ) / ((H : ℝ) ^ D) -
            localBeta c W b N q d d' =
          ((((latticeBox lo H).filter P_nat).card : ℝ) -
            (H : ℝ) ^ D * localBeta c W b N q d d') / ((H : ℝ) ^ D) := by
      field_simp [hHDpos.ne']
    rw [hrew, abs_div, abs_of_pos hHDpos]
  rw [hdiv_abs]
  calc
    |(((latticeBox lo H).filter P_nat).card : ℝ) - (H : ℝ) ^ D * localBeta c W b N q d d'| /
        ((H : ℝ) ^ D)
      ≤ ((H : ℝ) ^ D - (K : ℝ) ^ D) / ((H : ℝ) ^ D) :=
        div_le_div_of_nonneg_right habs_num hHDpos.le
    _ ≤ ((D : ℝ) * (H : ℝ) ^ (D - 1) * (M : ℝ)) / ((H : ℝ) ^ D) :=
        div_le_div_of_nonneg_right hpow_diff hHDpos.le
    _ ≤ (D : ℝ) * (M : ℝ) / (H : ℝ) := by
        cases D with
        | zero => simp
        | succ d0 =>
          simp only [Nat.add_sub_cancel, pow_succ]
          have hd_ne : (H : ℝ) ^ d0 ≠ 0 := pow_ne_zero d0 hHpos.ne'
          have hrew : ((d0 + 1 : ℕ) : ℝ) * (H : ℝ) ^ d0 * (M : ℝ) / ((H : ℝ) ^ d0 * (H : ℝ)) =
              ((d0 + 1 : ℕ) : ℝ) * (M : ℝ) / (H : ℝ) := by
            field_simp [hd_ne, hHpos.ne']
          exact hrew.le
    _ ≤ (D : ℝ) * (R : ℝ) ^ (2 * t) / (H : ℝ) := by
        gcongr

/-! ### Section 3: Exact Multivariate Fourier–Laplace Integral Representation -/

/-- Scaled complex frequency `z(ξ) = gyFreq(ξ) / log R`. -/
noncomputable def gyScaledFreq (R : ℕ) (ξ : ℝ) : ℂ :=
  gyFreq ξ / (Real.log (R : ℝ) : ℂ)

lemma gyScaledFreq_def (R : ℕ) (ξ : ℝ) :
    gyScaledFreq R ξ = gyFreq ξ / (Real.log (R : ℝ) : ℂ) := rfl

@[simp]
lemma gyScaledFreq_one (ξ : ℝ) : gyScaledFreq 1 ξ = 0 := by
  simp [gyScaledFreq]

lemma gyScaledFreq_re {R : ℕ} (hR : 2 ≤ R) (ξ : ℝ) :
    (gyScaledFreq R ξ).re = (Real.log (R : ℝ))⁻¹ := by
  have _ := hR
  rw [gyScaledFreq, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, gyFreq_re, mul_zero, sub_zero, one_mul]

lemma norm_gyScaledFreq {R : ℕ} (hR : 2 ≤ R) (ξ : ℝ) :
    ‖gyScaledFreq R ξ‖ = ‖gyFreq ξ‖ / Real.log (R : ℝ) := by
  have hlog : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  rw [gyScaledFreq, norm_div, Complex.norm_real, Real.norm_of_nonneg hlog.le]

lemma gyCutoff_log_div_eq_integral {m R d : ℕ} (hm : 1 ≤ m) (hR : 2 ≤ R) (hd : 1 ≤ d) :
    (gyCutoff m (Real.log (d : ℝ) / Real.log (R : ℝ)) : ℂ) =
      ∫ ξ : ℝ, gyWeight m ξ * (d : ℂ) ^ (-gyScaledFreq R ξ) := by
  have _ := hR
  rw [gyCutoff_eq_integral hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  congr 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hd_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hd_pos.le, gyScaledFreq]
  congr 1
  push_cast
  ring

lemma continuous_natCast_cpow_neg_gyScaledFreq {R d : ℕ} (hd : 1 ≤ d) :
    Continuous fun ξ : ℝ ↦ (d : ℂ) ^ (-gyScaledFreq R ξ) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (fun ξ : ℝ ↦ (d : ℂ) ^ (-gyScaledFreq R ξ)) =
      fun ξ ↦ Complex.exp (Complex.log (d : ℂ) * (-gyScaledFreq R ξ)) :=
    funext fun ξ ↦ Complex.cpow_def_of_ne_zero hd_ne _
  rw [heq]
  simp only [gyScaledFreq_def]
  fun_prop

lemma continuous_gyWeight (m : ℕ) : Continuous (gyWeight m) := by
  have heq : gyWeight m = fun ξ ↦
      (Nat.factorial m : ℂ) * Complex.exp (gyFreq ξ) / (gyFreq ξ) ^ (m + 1) :=
    funext (gyWeight_def m)
  rw [heq]
  exact Continuous.div (by fun_prop) (by fun_prop) (fun ξ ↦ pow_ne_zero _ (gyFreq_ne_zero ξ))

lemma integrable_gyWeight_prod {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    Integrable (fun ξ : Fin t → ℝ × ℝ ↦
      ∏ i : Fin t, ‖gyWeight m (ξ i).1‖ * ‖gyWeight m (ξ i).2‖) := by
  have h1 : Integrable (fun p : ℝ × ℝ ↦ ‖gyWeight m p.1‖ * ‖gyWeight m p.2‖) :=
    (integrable_gyWeight hm).norm.mul_prod (integrable_gyWeight hm).norm
  exact Integrable.fintype_prod (E := ℝ × ℝ) (fun _ : Fin t ↦ h1)

lemma integral_norm_gyWeight_prod {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    ∫ ξ : Fin t → ℝ × ℝ, (∏ i : Fin t, ‖gyWeight m (ξ i).1‖ * ‖gyWeight m (ξ i).2‖) =
      (∫ x : ℝ, ‖gyWeight m x‖) ^ (2 * t) := by
  have _ := hm
  rw [MeasureTheory.integral_fintype_prod_volume_eq_pow (E := ℝ × ℝ)
    (fun p : ℝ × ℝ ↦ ‖gyWeight m p.1‖ * ‖gyWeight m p.2‖)]
  have hprod :
      ∫ p : ℝ × ℝ, ‖gyWeight m p.1‖ * ‖gyWeight m p.2‖ =
        (∫ x : ℝ, ‖gyWeight m x‖) * (∫ y : ℝ, ‖gyWeight m y‖) :=
    MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun x : ℝ ↦ ‖gyWeight m x‖) (fun y : ℝ ↦ ‖gyWeight m y‖)
  rw [hprod, Fintype.card_fin, ← sq, ← pow_mul]

/-- Exact multivariate Fourier–Laplace integral identity: for `m ≥ 1`, `R ≥ 2`, and admissible
linear forms `c`, the finite truncated main term over `(Icc 1 R)^t × (Icc 1 R)^t` equals the
`2t`-fold integral of `(∏ φ_m(ξ_i) φ_m(ξ'_i)) * sieveDirichletSum`. -/
theorem sum_localBeta_gyCutoff_eq_integral {D t L m W b w R : ℕ}
    (c : Fin t → Fin D → ℤ) (N : ℕ) (q : Fin t → ℤ)
    (hm : 1 ≤ m) (hR : 2 ≤ R) (hw : 2 * L ^ 2 ≤ w)
    (hW_dvd : ∀ p, p.Prime → p ≤ w → p ∣ W) (hbW : Nat.Coprime b W)
    (hnz : ∀ i, ∃ a, c i a ≠ 0)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ r a, |c r a| ≤ L) :
    ∑ dd ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
        (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R),
      (localBeta c W b N q dd.1 dd.2 : ℂ) *
        ∏ i : Fin t,
          ((ArithmeticFunction.moebius (dd.1 i) : ℂ) *
            (gyCutoff m (Real.log (dd.1 i : ℝ) / Real.log (R : ℝ)) : ℂ)) *
          ((ArithmeticFunction.moebius (dd.2 i) : ℂ) *
            (gyCutoff m (Real.log (dd.2 i : ℝ) / Real.log (R : ℝ)) : ℂ)) =
    ∫ ξ : Fin t → ℝ × ℝ,
      (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
        sieveDirichletSum c W b N q
          (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2) := by
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  set σ : ℝ := (Real.log (R : ℝ))⁻¹
  have hσ : 0 < σ := inv_pos.mpr hlogR
  let F : ((Fin t → ℕ) × (Fin t → ℕ)) → (Fin t → ℝ × ℝ) → ℂ := fun dd ξ ↦
    (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
      sieveDirichletTerm c W b N q
        (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2) dd
  let G : ((Fin t → ℕ) × (Fin t → ℕ)) → ℂ := fun dd ↦
    (localBeta c W b N q dd.1 dd.2 : ℂ) *
      ∏ i : Fin t,
        ((ArithmeticFunction.moebius (dd.1 i) : ℂ) *
          (gyCutoff m (Real.log (dd.1 i : ℝ) / Real.log (R : ℝ)) : ℂ)) *
        ((ArithmeticFunction.moebius (dd.2 i) : ℂ) *
          (gyCutoff m (Real.log (dd.2 i : ℝ) / Real.log (R : ℝ)) : ℂ))
  -- Step 1: Identify each single term `G dd` with `∫ ξ, F dd ξ`.
  have hterm_eq : ∀ dd : (Fin t → ℕ) × (Fin t → ℕ), G dd = ∫ ξ : Fin t → ℝ × ℝ, F dd ξ := by
    intro dd
    by_cases hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)
    · let fac : Fin t → ℝ × ℝ → ℂ := fun i p ↦
        ((ArithmeticFunction.moebius (dd.1 i) : ℂ) *
          (gyWeight m p.1 * (dd.1 i : ℂ) ^ (-gyScaledFreq R p.1))) *
        ((ArithmeticFunction.moebius (dd.2 i) : ℂ) *
          (gyWeight m p.2 * (dd.2 i : ℂ) ^ (-gyScaledFreq R p.2)))
      have hF_rew : ∀ ξ : Fin t → ℝ × ℝ, F dd ξ =
          (localBeta c W b N q dd.1 dd.2 : ℂ) * ∏ i : Fin t, fac i (ξ i) := by
        intro ξ
        simp only [F, fac, sieveDirichletTerm_def]
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ by ring
      simp_rw [hF_rew]
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_fintype_prod_volume_eq_prod (E := fun _ : Fin t ↦ ℝ × ℝ) fac]
      dsimp only [G]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hpair :
          ∫ p : ℝ × ℝ, fac i p =
            (∫ x : ℝ, (ArithmeticFunction.moebius (dd.1 i) : ℂ) *
              (gyWeight m x * (dd.1 i : ℂ) ^ (-gyScaledFreq R x))) *
            (∫ y : ℝ, (ArithmeticFunction.moebius (dd.2 i) : ℂ) *
              (gyWeight m y * (dd.2 i : ℂ) ^ (-gyScaledFreq R y))) :=
        MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
          (fun x : ℝ ↦ (ArithmeticFunction.moebius (dd.1 i) : ℂ) *
            (gyWeight m x * (dd.1 i : ℂ) ^ (-gyScaledFreq R x)))
          (fun y : ℝ ↦ (ArithmeticFunction.moebius (dd.2 i) : ℂ) *
            (gyWeight m y * (dd.2 i : ℂ) ^ (-gyScaledFreq R y)))
      rw [hpair, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        ← gyCutoff_log_div_eq_integral hm hR (Nat.pos_of_ne_zero (hsq i).1.ne_zero),
        ← gyCutoff_log_div_eq_integral hm hR (Nat.pos_of_ne_zero (hsq i).2.ne_zero)]
    · have hG0 : G dd = 0 := by simp [G, localBeta_def, hsq]
      have hF0 : ∀ ξ, F dd ξ = 0 := fun ξ ↦ by
        simp [F, sieveDirichletTerm_of_not_squarefree c W b N q _ _ hsq]
      simp [hG0, hF0]
  -- Step 2: `G dd = 0` outside the finite box `(Icc 1 R)^t × (Icc 1 R)^t`.
  set Sfin : Finset ((Fin t → ℕ) × (Fin t → ℕ)) :=
    (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
      (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R)
  have hG_zero_outside : ∀ dd, dd ∉ Sfin → G dd = 0 := by
    intro dd hnot
    by_cases hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)
    · have hpos : ∀ i, 1 ≤ dd.1 i ∧ 1 ≤ dd.2 i := fun i ↦
        ⟨Nat.pos_of_ne_zero (hsq i).1.ne_zero, Nat.pos_of_ne_zero (hsq i).2.ne_zero⟩
      have hex : ∃ i : Fin t, R < dd.1 i ∨ R < dd.2 i := by
        by_contra hall
        push Not at hall
        apply hnot
        refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
          Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
        · exact Finset.mem_Icc.mpr ⟨(hpos i).1, (hall i).1⟩
        · exact Finset.mem_Icc.mpr ⟨(hpos i).2, (hall i).2⟩
      obtain ⟨i₀, hi₀⟩ := hex
      have hfac0 :
          ((ArithmeticFunction.moebius (dd.1 i₀) : ℂ) *
            (gyCutoff m (Real.log (dd.1 i₀ : ℝ) / Real.log (R : ℝ)) : ℂ)) *
          ((ArithmeticFunction.moebius (dd.2 i₀) : ℂ) *
            (gyCutoff m (Real.log (dd.2 i₀ : ℝ) / Real.log (R : ℝ)) : ℂ)) = 0 := by
        rcases hi₀ with hgt | hgt
        · have hge1 : 1 ≤ Real.log (dd.1 i₀ : ℝ) / Real.log (R : ℝ) := by
            rw [le_div_iff₀ hlogR, one_mul]
            exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hgt.le)
          simp [gyCutoff_eq_zero_of_ge_one hm hge1]
        · have hge1 : 1 ≤ Real.log (dd.2 i₀ : ℝ) / Real.log (R : ℝ) := by
            rw [le_div_iff₀ hlogR, one_mul]
            exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hgt.le)
          simp [gyCutoff_eq_zero_of_ge_one hm hge1]
      dsimp only [G]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hfac0, mul_zero]
    · simp [G, localBeta_def, hsq]
  -- Step 3: Norm of `F dd ξ` factors as `(∏ ‖gyWeight‖) * ‖sieveDirichletTerm(σ, σ) dd‖`.
  have hnorm_F : ∀ dd ξ, ‖F dd ξ‖ =
      (∏ i : Fin t, ‖gyWeight m (ξ i).1‖ * ‖gyWeight m (ξ i).2‖) *
        ‖sieveDirichletTerm c W b N q (fun _ ↦ (σ : ℂ)) (fun _ ↦ (σ : ℂ)) dd‖ := by
    intro dd ξ
    by_cases hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)
    · have hnorm_term : ∀ (z z' : Fin t → ℂ),
          (∀ i, (z i).re = σ ∧ (z' i).re = σ) →
          ‖sieveDirichletTerm c W b N q z z' dd‖ =
            localBeta c W b N q dd.1 dd.2 *
              ∏ i : Fin t, (dd.1 i : ℝ) ^ (-σ) * (dd.2 i : ℝ) ^ (-σ) := by
        intro z z' hz
        rw [sieveDirichletTerm_def, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (localBeta_nonneg _ _ _ _ _ _ _), norm_prod]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have h1 : ∀ (n : ℕ) (w : ℂ), Squarefree n → w.re = σ →
            ‖(ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-w)‖ = (n : ℝ) ^ (-σ) := by
          intro n w hnsq hw
          rw [norm_mul, ArithmeticFunction.moebius_apply_of_squarefree hnsq]
          simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one,
            one_pow, one_mul]
          have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnsq.ne_zero)
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos,
            Complex.neg_re, hw]
        rw [norm_mul, h1 _ _ (hsq i).1 (hz i).1, h1 _ _ (hsq i).2 (hz i).2]
      dsimp only [F]
      rw [norm_mul, norm_prod]
      simp_rw [norm_mul]
      rw [hnorm_term _ _ (fun i ↦ ⟨gyScaledFreq_re hR _, gyScaledFreq_re hR _⟩),
        hnorm_term _ _ (fun _ ↦ ⟨by simp, by simp⟩)]
    · simp [F, sieveDirichletTerm_of_not_squarefree c W b N q _ _ hsq]
  -- Step 4: Verify hypotheses of `integral_tsum_of_summable_integral_norm`.
  have hF_int : ∀ dd, Integrable (F dd) := by
    intro dd
    refine ((integrable_gyWeight_prod hm t).mul_const
      ‖sieveDirichletTerm c W b N q (fun _ ↦ (σ : ℂ)) (fun _ ↦ (σ : ℂ)) dd‖).mono' ?_ ?_
    · by_cases hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)
      · refine Continuous.aestronglyMeasurable ?_
        have hcont1 : Continuous fun ξ : Fin t → ℝ × ℝ ↦
            ∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2 :=
          continuous_finsetProd _ fun i _ ↦
            ((continuous_gyWeight m).comp
              (continuous_fst.comp (continuous_apply i :
                Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i))).mul
              ((continuous_gyWeight m).comp
                (continuous_snd.comp (continuous_apply i :
                  Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i)))
        have hcont2 : Continuous fun ξ : Fin t → ℝ × ℝ ↦
            sieveDirichletTerm c W b N q
              (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2) dd := by
          simp only [sieveDirichletTerm_def]
          refine continuous_const.mul (continuous_finsetProd _ fun i _ ↦ ?_)
          have h1 := (continuous_natCast_cpow_neg_gyScaledFreq
            (R := R) (Nat.pos_of_ne_zero (hsq i).1.ne_zero)).comp
            (continuous_fst.comp (continuous_apply i : Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i))
          have h2 := (continuous_natCast_cpow_neg_gyScaledFreq
            (R := R) (Nat.pos_of_ne_zero (hsq i).2.ne_zero)).comp
            (continuous_snd.comp (continuous_apply i : Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i))
          exact (continuous_const.mul h1).mul (continuous_const.mul h2)
        exact hcont1.mul hcont2
      · have hzero : F dd = 0 := funext fun ξ ↦ by
          simp [F, sieveDirichletTerm_of_not_squarefree c W b N q _ _ hsq]
        rw [hzero]
        exact aestronglyMeasurable_const
    · filter_upwards with ξ
      rw [hnorm_F dd ξ]
  have hF_sum : Summable fun dd ↦ ∫ ξ : Fin t → ℝ × ℝ, ‖F dd ξ‖ := by
    have heq : (fun dd ↦ ∫ ξ : Fin t → ℝ × ℝ, ‖F dd ξ‖) =
        fun dd ↦ (∫ x : ℝ, ‖gyWeight m x‖) ^ (2 * t) *
          ‖sieveDirichletTerm c W b N q (fun _ ↦ (σ : ℂ)) (fun _ ↦ (σ : ℂ)) dd‖ := by
      ext dd
      simp_rw [hnorm_F dd]
      rw [MeasureTheory.integral_mul_const, integral_norm_gyWeight_prod hm t]
    rw [heq]
    exact (summable_norm_sieveDirichletTerm c N q hw hW_dvd hbW hnz hlin hcL hσ
      (fun _ ↦ by simp) (fun _ ↦ by simp)).mul_left _
  have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hfin_eq : ∑ dd ∈ Sfin, G dd = ∑' dd, G dd :=
    (tsum_eq_sum hG_zero_outside).symm
  rw [hfin_eq]
  simp_rw [hterm_eq]
  rw [htsum_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [F]
  rw [tsum_mul_left, sieveDirichletSum_def]


end Dynamics
