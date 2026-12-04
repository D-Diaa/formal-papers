module

public import PaperLib.NumberTheory.Analytic.LargeSieve.Basic

import PaperLib.NumberTheory.Prime.LargeSieveBrunTitchmarsh.WeightedFareySieve
import PaperLib.NumberTheory.Prime.LargeSieveBrunTitchmarsh.HarmonicSieveSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Sharp Montgomery–Vaughan Brun–Titchmarsh Theorem

This module proves the sharp Montgomery–Vaughan Brun–Titchmarsh inequality
$$\pi(x + y; q, a) - \pi(x; q, a) \le \frac{2 y}{\varphi(q) \log(y / q)}$$
valid for every modulus $q \ge 1$, every residue class $a \in \mathbb{Z} / q \mathbb{Z}$, and
all real numbers $x \ge 0$ and $y > q$, combining explicit small-modulus block sieves with the
weighted Farey large sieve (`WeightedFareySieve`) and explicit reciprocal-totient lower bounds
(`HarmonicSieveSum`), entirely under standard Lean axioms.

## Main declarations

- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.montgomeryVaughan_brunTitchmarsh_isUnit`: sharp
  Brun–Titchmarsh bound for coprime residue classes.
- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.montgomeryVaughan_brunTitchmarsh_twoOverPhi`: sharp
  Brun–Titchmarsh bound for all residue classes $a : \mathrm{ZMod}\, q$.
- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.montgomeryVaughan_brunTitchmarsh_small_wit`:
  concrete numerical non-vacuity witness at $q = 3, a = 1, x = 0, y = 10$.
-/

public section

open scoped Finset

namespace PaperLib.NumberTheory.LargeSieveSelbergPiltz

private lemma log_le_pow_two_bound {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.log x ≤ (k : ℝ) * (6931471808 / 10000000000) + x / (2 : ℝ) ^ k - 1 := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hrew : x = (2 : ℝ) ^ k * (x / (2 : ℝ) ^ k) := by field_simp [h2k.ne']
  conv_lhs => rw [hrew]
  rw [Real.log_mul h2k.ne' (div_pos hx h2k).ne', Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx h2k)
  have hlt : Real.log 2 ≤ 6931471808 / 10000000000 := by linarith [Real.log_two_lt_d9]
  have h2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (6931471808 / 10000000000) :=
    mul_le_mul_of_nonneg_left hlt (Nat.cast_nonneg k)
  linarith

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha := hf a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).1
    have ht1 : ∏ i ∈ t, f i ≤ 1 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma prod_le_prod_subset_real {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    (f : ι → ℝ) (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff hst]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ by linarith [hf i (hst hi)]
  have hd1 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_real _ f fun i hi ↦ hf i (Finset.sdiff_subset hi)
  nlinarith

private lemma concave_two_sub_lin_log {M C a b u : ℝ} (hM : 0 < M) (_hC : 0 ≤ C) (ha : 0 < a)
    (hMC : M * C ≤ a) (hab : a ≤ b) (hua : a ≤ u) (hub : u ≤ b)
    (hga : (a / M + C) * Real.log a ≤ 2 * a) (hgb : (b / M + C) * Real.log b ≤ 2 * b) :
    (u / M + C) * Real.log u ≤ 2 * u := by
  let g : ℝ → ℝ := fun x ↦ 2 * x - (x / M + C) * Real.log x
  let g' : ℝ → ℝ := fun x ↦ 2 - Real.log x / M - 1 / M - C / x
  suffices 0 ≤ g u by dsimp [g] at this; linarith
  rcases eq_or_lt_of_le hua with rfl | hau
  · dsimp [g]; linarith
  rcases eq_or_lt_of_le hub with rfl | hub_lt
  · dsimp [g]; linarith
  have hdg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 : HasDerivAt (fun y ↦ y / M + C) (1 / M) x := by
      simpa using ((hasDerivAt_id' x).div_const M).add_const C
    have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
    have h3 : HasDerivAt (fun y ↦ (y / M + C) * Real.log y)
        (1 / M * Real.log x + (x / M + C) * x⁻¹) x := h1.mul h2
    convert ((hasDerivAt_id' x).const_mul 2).sub h3 using 1
    dsimp [g']; field_simp [hM.ne', hx0.ne']; ring
  have hdg' : ∀ x ∈ Set.Icc a b, HasDerivAt g' ((M * C - x) / (M * x ^ 2)) x := fun x hx ↦ by
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 : HasDerivAt (fun y ↦ 2 - Real.log y / M - 1 / M) (-(x⁻¹ / M)) x := by
      have hl : HasDerivAt (fun y ↦ Real.log y / M) (x⁻¹ / M) x :=
        (Real.hasDerivAt_log hx0.ne').div_const M
      convert ((hasDerivAt_const x (2 : ℝ)).sub hl).sub_const (1 / M) using 1; ring
    have h2 : HasDerivAt (fun y ↦ C / y) (-C / x ^ 2) x := by
      convert (hasDerivAt_const x C).div (hasDerivAt_id' x) hx0.ne' using 1
      field_simp [hx0.ne']; ring
    convert h1.sub h2 using 1; field_simp [hM.ne', hx0.ne']; ring
  have hanti : AntitoneOn g' (Set.Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx ↦ (hdg' x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdg' x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      have hxm := interior_subset hx
      rw [(hdg' x hxm).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hxm.1]) (by positivity))
  by_contra hneg; push Not at hneg
  obtain ⟨c₁, hc₁, hslope1⟩ := exists_hasDerivAt_eq_slope g g' hau
    (fun x hx ↦ (hdg x ⟨hx.1, hx.2.trans hub⟩).continuousAt.continuousWithinAt)
    (fun x hx ↦ hdg x ⟨hx.1.le, hx.2.le.trans hub⟩)
  obtain ⟨c₂, hc₂, hslope2⟩ := exists_hasDerivAt_eq_slope g g' hub_lt
    (fun x hx ↦ (hdg x ⟨hua.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt)
    (fun x hx ↦ hdg x ⟨hua.trans hx.1.le, hx.2.le⟩)
  have h1 : g' c₁ < 0 := by
    rw [hslope1]; exact div_neg_of_neg_of_pos (by dsimp [g] at hneg ⊢; linarith) (by linarith)
  have h2 : 0 < g' c₂ := by
    rw [hslope2]; exact div_pos (by dsimp [g] at hneg ⊢; linarith) (by linarith)
  have hle := hanti ⟨hc₁.1.le, hc₁.2.le.trans hub⟩ ⟨hua.trans hc₂.1.le, hc₂.2.le⟩
    (hc₁.2.le.trans hc₂.1.le)
  linarith

private lemma primeCountMod_diff_eq_card {q : ℕ} {a : ZMod q} {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 < y) :
    (LargeSieve.primeCountMod q a (x + y) : ℝ) - (LargeSieve.primeCountMod q a x : ℝ) =
      (#((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun p ↦ Nat.Prime p ∧ (p : ZMod q) = a)) : ℝ) := by
  rw [LargeSieve.primeCountMod_def, LargeSieve.primeCountMod_def]
  have hle : ⌊x⌋₊ ≤ ⌊x + y⌋₊ := Nat.floor_mono (by linarith)
  have hunion : (Finset.Icc 1 ⌊x + y⌋₊).filter (fun p ↦ Nat.Prime p ∧ (p : ZMod q) = a) =
      (Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ Nat.Prime p ∧ (p : ZMod q) = a) ∪
        (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun p ↦ Nat.Prime p ∧ (p : ZMod q) = a) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpr⟩
      by_cases h : p ≤ ⌊x⌋₊
      · exact Or.inl ⟨⟨h1, h⟩, hpr⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hpr⟩
    · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩)
      · exact ⟨⟨h1, h2.trans hle⟩, hpr⟩
      · exact ⟨⟨hpr.1.pos, h2⟩, hpr⟩
  have hdisj : Disjoint ((Finset.Icc 1 ⌊x⌋₊).filter (fun p ↦ Nat.Prime p ∧ (p : ZMod q) = a))
      ((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun p ↦ Nat.Prime p ∧ (p : ZMod q) = a)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]; ring

private lemma interval_ap_embed {q : ℕ} (hq : 1 ≤ q) (a : ZMod q) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) :
    let a₀ : ℕ := a.val
    let M : ℤ := ⌊(x - (a₀ : ℝ)) / (q : ℝ)⌋
    let N : ℕ := ⌊y / (q : ℝ)⌋₊ + 1
    ∀ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun p : ℕ ↦ (p : ZMod q) = a),
      p = q * (p / q) + a₀ ∧ ((p / q : ℕ) : ℤ) ∈ Finset.Ioc M (M + (N : ℤ)) := by
  have : NeZero q := ⟨by omega⟩
  intro a₀ M N p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  have ha0_lt : a₀ < q := ZMod.val_lt a
  have hmod : p % q = a₀ := by
    have h1 : (p : ZMod q) = (a₀ : ZMod q) := by simpa [a₀] using hp.2
    have h2 : p % q = a₀ % q := (ZMod.natCast_eq_natCast_iff' p a₀ q).mp h1
    rwa [Nat.mod_eq_of_lt ha0_lt] at h2
  have hpeq : p = q * (p / q) + a₀ := by rw [← hmod, Nat.div_add_mod]
  refine ⟨hpeq, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
  · have hxp : x < (p : ℝ) := (Nat.floor_lt hx).mp hp.1.1
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (x - (a₀ : ℝ)) / (q : ℝ) < ((p / q : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hq_pos]; have hpr : (p : ℝ) = (q : ℝ) * ((p / q : ℕ) : ℝ) + (a₀ : ℝ) := by
        exact_mod_cast hpeq
      linarith
    exact Int.floor_lt.mpr (by exact_mod_cast hlt)
  · have hpxy : (p : ℝ) ≤ x + y := (Nat.le_floor_iff (by linarith)).mp hp.1.2
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpr : (p : ℝ) = (q : ℝ) * ((p / q : ℕ) : ℝ) + (a₀ : ℝ) := by exact_mod_cast hpeq
    have hM : (x - (a₀ : ℝ)) / (q : ℝ) < (M : ℝ) + 1 := Int.lt_floor_add_one _
    have hu : y / (q : ℝ) < (N : ℝ) := by
      dsimp [N]; push_cast; exact Nat.lt_floor_add_one (y / (q : ℝ))
    have hle_r : (((p / q : ℕ) : ℤ) : ℝ) < ((M + (N : ℤ) + 1 : ℤ) : ℝ) := by
      have hdiv : ((p / q : ℕ) : ℝ) ≤ (x - (a₀ : ℝ)) / (q : ℝ) + y / (q : ℝ) := by
        rw [← add_div, le_div_iff₀ hq_pos]; linarith
      rw [Int.cast_natCast, Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_one]; linarith
    have hlt_int : ((p / q : ℕ) : ℤ) < M + (N : ℤ) + 1 := Int.cast_lt.mp hle_r
    omega

private lemma primeCountMod_diff_le_u_add_one {q : ℕ} (hq : 1 ≤ q) (a : ZMod q) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) :
    (LargeSieve.primeCountMod q a (x + y) : ℝ) - (LargeSieve.primeCountMod q a x : ℝ) ≤
      y / (q : ℝ) + 1 := by
  rw [primeCountMod_diff_eq_card hx hy]
  let M : ℤ := ⌊(x - (a.val : ℝ)) / (q : ℝ)⌋
  let N : ℕ := ⌊y / (q : ℝ)⌋₊ + 1
  let S := (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun p ↦ Nat.Prime p ∧ (p : ZMod q) = a)
  have hcard : #S ≤ #(Finset.Ioc M (M + (N : ℤ))) := by
    refine Finset.card_le_card_of_injOn (fun p ↦ ((p / q : ℕ) : ℤ)) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · simp only [S, Finset.mem_coe, Finset.mem_filter] at hp
      exact Finset.mem_coe.mpr (interval_ap_embed hq a hx hy p (Finset.mem_filter.mpr ⟨hp.1,
        hp.2.2⟩)).2
    · simp only [S, Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have h1 := (interval_ap_embed hq a hx hy p₁ (Finset.mem_filter.mpr ⟨hp₁.1, hp₁.2.2⟩)).1
      have h2 := (interval_ap_embed hq a hx hy p₂ (Finset.mem_filter.mpr ⟨hp₂.1, hp₂.2.2⟩)).1
      have hd : p₁ / q = p₂ / q := Int.ofNat.inj heq
      rw [h1, h2, hd]
  have hIoc : #(Finset.Ioc M (M + (N : ℤ))) = N := by
    rw [Int.card_Ioc]; omega
  have hN : (N : ℝ) ≤ y / (q : ℝ) + 1 := by
    dsimp [N]; push_cast; linarith [Nat.floor_le (div_nonneg hy.le (Nat.cast_nonneg q))]
  exact (Nat.cast_le.mpr (hcard.trans_eq hIoc)).trans hN

private lemma block_sieve_primeCountMod {q : ℕ} (hq : 1 ≤ q) {a : ZMod q} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (S : List ℕ) (h2 : 2 ∈ S) (_hnd : S.Nodup)
    (hpr : ∀ p ∈ S, Nat.Prime p) :
    let M_S : ℝ := ∏ p ∈ S.toFinset, ((p : ℝ) / ((p : ℝ) - 1))
    let P_phi : ℕ := ∏ p ∈ S.toFinset, (p - 1)
    (LargeSieve.primeCountMod q a (x + y) : ℝ) - (LargeSieve.primeCountMod q a x : ℝ) ≤
      ((q : ℝ) / (q.totient : ℝ)) * ((y / (q : ℝ)) / M_S + (P_phi : ℝ) + (S.length : ℝ) +
        1 / 2) := by
  classical
  have : NeZero q := ⟨by omega⟩
  intro M_S P_phi
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hφq_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hq_ratio_ge1 : (1 : ℝ) ≤ (q : ℝ) / (q.totient : ℝ) :=
    (one_le_div hφq_pos).mpr (Nat.cast_le.mpr (Nat.totient_le q))
  have hM_pos : 0 < M_S := Finset.prod_pos fun p hp ↦ by
    have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hpr p (List.mem_toFinset.mp hp)).two_le
    exact div_pos (by linarith) (by linarith)
  let T : Finset ℕ := S.toFinset.filter (fun p ↦ ¬ (p ∣ q))
  let D : Finset ℕ := S.toFinset.filter (fun p ↦ p ∣ q)
  have hD_sub : D ⊆ q.primeFactors := fun p hp ↦ by
    simp only [D, Finset.mem_filter, List.mem_toFinset] at hp
    exact Nat.mem_primeFactors.mpr ⟨hpr p hp.1, hp.2, by omega⟩
  have hD_prod_le : ∏ p ∈ D, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (q : ℝ) / (q.totient : ℝ) := by
    have htot_q : (q : ℝ) / (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
      have htot_r : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
        simpa using congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors q)
      rw [htot_r, div_mul_eq_div_div, div_self hq_pos.ne', one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    rw [htot_q]
    exact prod_le_prod_subset_real hD_sub _ fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact (one_le_div (by linarith)).mpr (by linarith)
  by_cases hT_empty : T = ∅
  · have hD_eq : D = S.toFinset := by
      ext p; simp only [D, Finset.mem_filter]; constructor
      · exact fun h ↦ h.1
      · intro hp; refine ⟨hp, ?_⟩; by_contra hndvd
        have : p ∈ T := Finset.mem_filter.mpr ⟨hp, hndvd⟩
        rw [hT_empty] at this; exact Finset.notMem_empty p this
    have hM_le : M_S ≤ (q : ℝ) / (q.totient : ℝ) := by dsimp only [M_S]; rwa [← hD_eq]
    have htriv := primeCountMod_diff_le_u_add_one hq a hx hy
    have hP_pos : (1 : ℝ) ≤ (P_phi : ℝ) := by
      exact_mod_cast Finset.one_le_prod fun p hp ↦
        Nat.sub_pos_of_lt (hpr p (List.mem_toFinset.mp hp)).one_lt
    have h1 : y / (q : ℝ) ≤ ((q : ℝ) / (q.totient : ℝ)) * ((y / (q : ℝ)) / M_S) := by
      rw [mul_div_assoc', ← div_mul_eq_mul_div]
      exact le_mul_of_one_le_left (div_nonneg hy.le hq_pos.le) ((one_le_div hM_pos).mpr hM_le)
    have h2' : (1 : ℝ) ≤ ((q : ℝ) / (q.totient : ℝ)) * ((P_phi : ℝ) + (S.length : ℝ) + 1 / 2) :=
      (show (1 : ℝ) ≤ (P_phi : ℝ) + (S.length : ℝ) + 1 / 2 by
        linarith [Nat.cast_nonneg (α := ℝ) S.length]).trans
        (le_mul_of_one_le_left (by positivity) hq_ratio_ge1)
    linarith
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hT_empty
    let P : ℕ := ∏ p ∈ T, p
    have hT_pr : ∀ p ∈ T, Nat.Prime p := fun p hp ↦
      hpr p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
    have hP_sq : Squarefree P :=
      Finset.squarefree_prod_of_pairwise_isCoprime
        (fun p hp q hq hpq _ hdp hdq ↦ Nat.isUnit_iff.mpr (Nat.dvd_one.mp
          ((Nat.dvd_gcd hdp hdq).trans
            (dvd_of_eq ((Nat.coprime_primes (hT_pr p hp) (hT_pr q hq)).mpr hpq)))))
        (fun p hp ↦ (hT_pr p hp).squarefree)
    have hP_pf : P.primeFactors = T := Nat.primeFactors_prod hT_pr
    have hP_ge2 : 2 ≤ P := by
      have hdvd : p₀ ∣ P := Finset.dvd_prod_of_mem _ hp₀
      have hpos : 0 < P := Finset.prod_pos fun p hp ↦ (hT_pr p hp).pos
      exact (hT_pr p₀ hp₀).two_le.trans (Nat.le_of_dvd hpos hdvd)
    have hP_cop_q : Nat.Coprime P q := Nat.Coprime.prod_left fun p hp ↦
      ((hT_pr p hp).coprime_iff_not_dvd).mpr (Finset.mem_filter.mp hp).2
    have hP_tot_ratio : (P.totient : ℝ) / (P : ℝ) = ∏ p ∈ T, (((p : ℝ) - 1) / (p : ℝ)) := by
      have htot_r : (P.totient : ℝ) = (P : ℝ) * ∏ p ∈ T, (1 - (p : ℝ)⁻¹) := by
        simpa [hP_pf] using congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors P)
      rw [htot_r, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hT_pr p hp).two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith]
    have hP_tot_half : (P.totient : ℝ) / (P : ℝ) ≤ ((q : ℝ) / (q.totient : ℝ)) * (1 / 2) := by
      by_cases h2T : 2 ∈ T
      · have hle : (P.totient : ℝ) / (P : ℝ) ≤ 1 / 2 := by
          rw [hP_tot_ratio, ← Finset.mul_prod_erase T _ h2T]
          have hrest : ∏ p ∈ T.erase 2, (((p : ℝ) - 1) / (p : ℝ)) ≤ 1 :=
            prod_le_one_real _ _ fun p hp ↦ by
              have h2p : (2 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (hT_pr p (Finset.mem_of_mem_erase hp)).two_le
              exact ⟨div_nonneg (by linarith) (by linarith),
                (div_le_one (by linarith)).mpr (by linarith)⟩
          have h2c : (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
          rw [h2c]; linarith
        exact hle.trans (le_mul_of_one_le_left (by norm_num) hq_ratio_ge1)
      · have h2D : 2 ∈ D := Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr h2, by
            by_contra hndvd; exact h2T (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h2, hndvd⟩)⟩
        have h2le : (2 : ℝ) ≤ ∏ p ∈ D, ((p : ℝ) / ((p : ℝ) - 1)) := by
          rw [← Finset.mul_prod_erase D _ h2D]
          have hge1 : 1 ≤ ∏ p ∈ D.erase 2, ((p : ℝ) / ((p : ℝ) - 1)) :=
            one_le_prod_real _ _ fun p hp ↦ by
              have h2p : (2 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (hpr p (List.mem_toFinset.mp
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).1)).two_le
              exact (one_le_div (by linarith)).mpr (by linarith)
          have h2c : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
          rw [h2c]; linarith
        have h1 : (P.totient : ℝ) / (P : ℝ) ≤ 1 :=
          (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (Nat.totient_le P))
        linarith
    have hP_tot_le_phi : (P.totient : ℝ) ≤ (P_phi : ℝ) := by
      have htot_eq : P.totient = ∏ p ∈ T, (p - 1) := by
        have h1 : (P.totient : ℝ) = (P : ℝ) * ∏ p ∈ T, (((p : ℝ) - 1) / (p : ℝ)) := by
          rw [← hP_tot_ratio, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
        have h2 : (P : ℝ) = ∏ p ∈ T, (p : ℝ) := by dsimp [P]; rw [Nat.cast_prod]
        have h3 : (P.totient : ℝ) = ∏ p ∈ T, ((p : ℝ) - 1) := by
          rw [h1, h2, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hT_pr p hp).two_le
          field_simp [show (p : ℝ) ≠ 0 by linarith]
        have h4 : ((∏ p ∈ T, (p - 1) : ℕ) : ℝ) = ∏ p ∈ T, ((p : ℝ) - 1) := by
          rw [Nat.cast_prod]
          exact Finset.prod_congr rfl fun p hp ↦ by
            rw [Nat.cast_sub (hT_pr p hp).one_lt.le, Nat.cast_one]
        exact Nat.cast_injective (h3.trans h4.symm)
      rw [htot_eq]
      exact_mod_cast Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun p hp _ ↦
        Nat.sub_pos_of_lt (hpr p (List.mem_toFinset.mp hp)).one_lt
    have hP_ratio_le : (P.totient : ℝ) / (P : ℝ) ≤ ((q : ℝ) / (q.totient : ℝ)) / M_S := by
      have hsplit : M_S = (∏ p ∈ T, ((p : ℝ) / ((p : ℝ) - 1))) *
          ∏ p ∈ D, ((p : ℝ) / ((p : ℝ) - 1)) := by
        dsimp only [M_S, T, D]
        rw [← Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
        congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hT_inv : (P.totient : ℝ) / (P : ℝ) * ∏ p ∈ T, ((p : ℝ) / ((p : ℝ) - 1)) = 1 := by
        rw [hP_tot_ratio, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun p hp ↦ ?_
        have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hT_pr p hp).two_le
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      rw [le_div_iff₀ hM_pos, hsplit, ← mul_assoc, hT_inv, one_mul]; exact hD_prod_le
    rw [primeCountMod_diff_eq_card hx hy]
    let Qset := (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun p ↦ Nat.Prime p ∧ (p : ZMod q) = a)
    let Qsmall := Qset.filter (fun p ↦ p ∈ T)
    let Qcop := Qset.filter (fun p ↦ p ∉ T)
    have hsplit_card : #Qset = #Qsmall + #Qcop := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
      congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hsmall_le : #Qsmall ≤ S.length := by
      calc #Qsmall ≤ #T := Finset.card_le_card fun p hp ↦ (Finset.mem_filter.mp hp).2
        _ ≤ #S.toFinset := Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ S.length := List.toFinset_card_le S
    let a₀ : ℕ := a.val
    let M : ℤ := ⌊(x - (a.val : ℝ)) / (q : ℝ)⌋
    let N : ℕ := ⌊y / (q : ℝ)⌋₊ + 1
    let B : ℕ := N / P + 1
    have hcop_card : #Qcop ≤ B * P.totient := by
      let f : ℕ → ℕ × ℕ := fun p ↦ ((((p / q : ℕ) : ℤ) - (M + 1)).toNat / P, p % P)
      let R := (Finset.range B) ×ˢ ((Finset.range P).filter (Nat.Coprime P))
      have hf_mem : ∀ p ∈ Qcop, f p ∈ R := fun p hp ↦ by
        simp only [Qcop, Qset, Finset.mem_filter] at hp
        have hemb := interval_ap_embed hq a hx hy p (Finset.mem_filter.mpr ⟨hp.1.1, hp.1.2.2⟩)
        simp only [Finset.mem_Ioc] at hemb
        have hdiff_lt : (((p / q : ℕ) : ℤ) - (M + 1)).toNat < N := by omega
        have hj_lt : (((p / q : ℕ) : ℤ) - (M + 1)).toNat / P < B := by
          dsimp [B]; exact Nat.lt_succ_of_le (Nat.div_le_div_right hdiff_lt.le)
        have hcop_pP : Nat.Coprime p P := Nat.Coprime.prod_right fun r hr ↦
          (hp.1.2.1.coprime_iff_not_dvd).mpr fun hdvd ↦ by
            have hreq : p = r := ((hT_pr r hr).eq_one_or_self_of_dvd p hdvd).resolve_left
              hp.1.2.1.ne_one
            exact hp.2 (hreq ▸ hr)
        simp only [R, Finset.mem_product, Finset.mem_range, Finset.mem_filter, f]
        exact ⟨hj_lt, Nat.mod_lt p (by omega),
          (show Nat.Coprime (p % P) P by
            rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact hcop_pP).symm⟩
      have hf_inj : Set.InjOn f Qcop := fun p₁ hp₁ p₂ hp₂ heq ↦ by
        simp only [Finset.mem_coe, Qcop, Qset, Finset.mem_filter] at hp₁ hp₂
        have he1 := interval_ap_embed hq a hx hy p₁ (Finset.mem_filter.mpr ⟨hp₁.1.1, hp₁.1.2.2⟩)
        have he2 := interval_ap_embed hq a hx hy p₂ (Finset.mem_filter.mpr ⟨hp₂.1.1, hp₂.1.2.2⟩)
        simp only [Finset.mem_Ioc] at he1 he2
        have hj_eq : (((p₁ / q : ℕ) : ℤ) - (M + 1)).toNat / P =
            (((p₂ / q : ℕ) : ℤ) - (M + 1)).toNat / P := congrArg Prod.fst heq
        have hmod_eq : p₁ % P = p₂ % P := congrArg Prod.snd heq
        have hcong : q * (p₁ / q) + a₀ ≡ q * (p₂ / q) + a₀ [MOD P] := by
          change (q * (p₁ / q) + a₀) % P = (q * (p₂ / q) + a₀) % P
          rw [← he1.1, ← he2.1]; exact hmod_eq
        have hcong2 : q * (p₁ / q) ≡ q * (p₂ / q) [MOD P] := Nat.ModEq.add_right_cancel' a₀ hcong
        have hcong3 : p₁ / q ≡ p₂ / q [MOD P] := Nat.ModEq.cancel_left_of_coprime hP_cop_q hcong2
        set k₁ := (((p₁ / q : ℕ) : ℤ) - (M + 1)).toNat
        set k₂ := (((p₂ / q : ℕ) : ℤ) - (M + 1)).toNat
        have hk_mod : k₁ % P = k₂ % P := by
          have h1 : (p₁ / q : ℤ) = (M + 1) + (k₁ : ℤ) := by omega
          have h2 : (p₂ / q : ℤ) = (M + 1) + (k₂ : ℤ) := by omega
          have hdiv : (P : ℤ) ∣ ((p₁ / q : ℤ) - (p₂ / q : ℤ)) :=
            Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hcong3.symm)
          have hdiv' : (P : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) := by convert hdiv using 1; linarith
          exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdiv')).symm
        have hk_eq : k₁ = k₂ := by
          rw [← Nat.div_add_mod k₁ P, ← Nat.div_add_mod k₂ P, hj_eq, hk_mod]
        have hq_eq : p₁ / q = p₂ / q := by omega
        rw [he1.1, he2.1, hq_eq]
      calc #Qcop ≤ #R :=
        Finset.card_le_card_of_injOn f (fun p hp ↦ Finset.mem_coe.mpr (hf_mem p hp)) hf_inj
        _ = B * P.totient := by simp [R, Nat.totient]
    have hB_le : (B : ℝ) ≤ (y / (q : ℝ) + 1) / (P : ℝ) + 1 := by
      have h1 : ((N / P : ℕ) : ℝ) ≤ (N : ℝ) / (P : ℝ) :=
        (le_div_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast Nat.div_mul_le_self N P)
      have hN : (N : ℝ) ≤ y / (q : ℝ) + 1 := by
        dsimp [N]; push_cast; linarith [Nat.floor_le (div_nonneg hy.le hq_pos.le)]
      have h2 : (N : ℝ) / (P : ℝ) ≤ (y / (q : ℝ) + 1) / (P : ℝ) :=
        div_le_div_of_nonneg_right hN (Nat.cast_nonneg P)
      dsimp [B]; push_cast; linarith
    have hcop_r : (#Qcop : ℝ) ≤ (y / (q : ℝ)) * ((P.totient : ℝ) / (P : ℝ)) +
        (P.totient : ℝ) / (P : ℝ) + (P.totient : ℝ) := by
      have h1 : (#Qcop : ℝ) ≤ (B : ℝ) * (P.totient : ℝ) := by exact_mod_cast hcop_card
      have h2 := mul_le_mul_of_nonneg_right hB_le (Nat.cast_nonneg P.totient)
      have hrew : ((y / (q : ℝ) + 1) / (P : ℝ) + 1) * (P.totient : ℝ) =
          (y / (q : ℝ)) * ((P.totient : ℝ) / (P : ℝ)) + (P.totient : ℝ) / (P : ℝ) +
            (P.totient : ℝ) := by ring
      linarith
    have hsmall_r : (#Qsmall : ℝ) ≤ (S.length : ℝ) := Nat.cast_le.mpr hsmall_le
    have hsplit_r : (#Qset : ℝ) = (#Qsmall : ℝ) + (#Qcop : ℝ) := by exact_mod_cast hsplit_card
    have hterm1 : (y / (q : ℝ)) * ((P.totient : ℝ) / (P : ℝ)) ≤
        ((q : ℝ) / (q.totient : ℝ)) * ((y / (q : ℝ)) / M_S) := by
      calc (y / (q : ℝ)) * ((P.totient : ℝ) / (P : ℝ))
          ≤ (y / (q : ℝ)) * (((q : ℝ) / (q.totient : ℝ)) / M_S) :=
            mul_le_mul_of_nonneg_left hP_ratio_le (div_nonneg hy.le hq_pos.le)
        _ = ((q : ℝ) / (q.totient : ℝ)) * ((y / (q : ℝ)) / M_S) := by ring
    have hterm2 : (P.totient : ℝ) + (#Qsmall : ℝ) ≤
        ((q : ℝ) / (q.totient : ℝ)) * ((P_phi : ℝ) + (S.length : ℝ)) :=
      (add_le_add hP_tot_le_phi hsmall_r).trans
        (le_mul_of_one_le_left (by positivity) hq_ratio_ge1)
    linarith


private lemma ls_sum_def_R1 {N Q : ℕ} {c : ℝ} (hN : 1 ≤ N) (hQ44 : 44 ≤ Q) (hQ500 : Q ≤ 500)
    (hc : 0 < c) (hcQ2 : c * (Q : ℝ) * (Q : ℝ) ≤ (N : ℝ)) :
    let r : ℝ := c * (Q : ℝ) / (N : ℝ)
    let w : ℕ → ℝ := fun m ↦ ((N : ℝ) + c * (Q : ℝ) * (m : ℝ))⁻¹
    (128 / 100 - (28 / 100 + 313 / 100) * r + Real.log (Q : ℝ) - Real.log 2 -
        (r / 2) * (Real.log (Q : ℝ) + 108 / 100)) / (N : ℝ) ≤
      w Q * sieveHarmonicSum 1 Q + ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m +
        1)) * sieveHarmonicSum 1 m := by
  intro r w
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbase := sieveHarmonicSum_abel_log_lower_bound hN hQ44 (show 0 < c * (Q : ℝ) by positivity)
    (show (1 : ℝ) ≤ 128 / 100 by norm_num) hcQ2
  have hdw_le : ∀ m ∈ Finset.Icc 1 (Q - 1), w m - w (m + 1) ≤ r / (N : ℝ) := fun m _ ↦ by
    dsimp [w, r]
    have h1 : ((N : ℝ) + c * (Q : ℝ) * (m : ℝ))⁻¹ -
        ((N : ℝ) + c * (Q : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹ =
        c * (Q : ℝ) / (((N : ℝ) + c * (Q : ℝ) * (m : ℝ)) *
          ((N : ℝ) + c * (Q : ℝ) * ((m + 1 : ℕ) : ℝ))) := by
      push_cast; field_simp [(show (N : ℝ) + c * (Q : ℝ) * (m : ℝ) ≠ 0 by positivity),
        (show (N : ℝ) + c * (Q : ℝ) * ((m : ℝ) + 1) ≠ 0 by positivity)]; ring
    rw [h1, div_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hm1 : 0 ≤ c * (Q : ℝ) * (m : ℝ) := by positivity
    have hm2 : 0 ≤ c * (Q : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hdef : ∀ m ∈ Finset.Icc 1 (Q - 1),
      (Real.log (m : ℝ) + 128 / 100) - (if m < 6 then 29 / 100 else if m < 10 then 12 / 100
        else if m < 30 then 6 / 100 else 0) ≤ sieveHarmonicSum 1 m := fun m hm ↦ by
    simp only [Finset.mem_Icc] at hm
    have hsm := sieveHarmonicSum_one_small_bounds hm.1 (by omega)
    split_ifs with h1 h2 h3
    · linarith [hsm.1]
    · linarith [hsm.2.1 (by omega)]
    · linarith [hsm.2.2.1 (by omega)]
    · linarith [hsm.2.2.2 (by omega)]
  have hQ_sm := (sieveHarmonicSum_one_small_bounds (by omega : 1 ≤ Q) hQ500).2.2.2 (by omega)
  have hval29 : ∑ m ∈ Finset.Icc 1 29,
      (if m < 6 then (29 / 100 : ℝ) else if m < 10 then 12 / 100
        else if m < 30 then 6 / 100 else 0) = 313 / 100 := by
    have hsp1 : Finset.Icc 1 29 = Finset.Icc 1 5 ∪ Finset.Icc 6 29 := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hsp2 : Finset.Icc 6 29 = Finset.Icc 6 9 ∪ Finset.Icc 10 29 := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [hsp1, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega),
      hsp2, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega)]
    have h1 : ∑ m ∈ Finset.Icc 1 5, (if m < 6 then (29 / 100 : ℝ) else if m < 10 then 12 / 100
        else if m < 30 then 6 / 100 else 0) = ∑ _m ∈ Finset.Icc 1 5, (29 / 100 : ℝ) :=
      Finset.sum_congr rfl fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm; split_ifs <;> first | rfl | omega
    have h2 : ∑ m ∈ Finset.Icc 6 9, (if m < 6 then (29 / 100 : ℝ) else if m < 10 then 12 / 100
        else if m < 30 then 6 / 100 else 0) = ∑ _m ∈ Finset.Icc 6 9, (12 / 100 : ℝ) :=
      Finset.sum_congr rfl fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm; split_ifs <;> first | rfl | omega
    have h3 : ∑ m ∈ Finset.Icc 10 29, (if m < 6 then (29 / 100 : ℝ) else if m < 10 then 12 / 100
        else if m < 30 then 6 / 100 else 0) = ∑ _m ∈ Finset.Icc 10 29, (6 / 100 : ℝ) :=
      Finset.sum_congr rfl fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm; split_ifs <;> first | rfl | omega
    rw [h1, h2, h3]; simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; norm_num
  have hsum_def : ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) *
        (if m < 6 then (29 / 100 : ℝ) else if m < 10 then 12 / 100
          else if m < 30 then 6 / 100 else 0) ≤ (313 / 100) * (r / (N : ℝ)) := by
    calc ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) * _
        ≤ ∑ m ∈ Finset.Icc 1 (Q - 1), (r / (N : ℝ)) *
            (if m < 6 then (29 / 100 : ℝ) else if m < 10 then 12 / 100
              else if m < 30 then 6 / 100 else 0) :=
          Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right (hdw_le m hm)
            (by split_ifs <;> norm_num)
      _ = (r / (N : ℝ)) * ∑ m ∈ Finset.Icc 1 29,
            (if m < 6 then (29 / 100 : ℝ) else if m < 10 then 12 / 100
              else if m < 30 then 6 / 100 else 0) := by
          rw [← Finset.mul_sum]; congr 1
          symm; refine Finset.sum_subset (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
            fun m hm1 hm ↦ by
              simp only [Finset.mem_Icc] at hm1 hm; split_ifs <;> first | rfl | omega
      _ = (313 / 100) * (r / (N : ℝ)) := by rw [hval29]; ring
  have hstep : w Q * (Real.log (Q : ℝ) + 128 / 100) +
        ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) * (Real.log (m : ℝ) + 128 / 100) -
        (313 / 100) * (r / (N : ℝ)) ≤
      w Q * sieveHarmonicSum 1 Q + ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m +
        1)) * sieveHarmonicSum 1 m := by
    have h1 : w Q * (Real.log (Q : ℝ) + 128 / 100) ≤ w Q * sieveHarmonicSum 1 Q :=
      mul_le_mul_of_nonneg_left hQ_sm (by dsimp [w]; positivity)
    have h2 : ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) *
          ((Real.log (m : ℝ) + 128 / 100) -
            (if m < 6 then 29 / 100 else if m < 10 then 12 / 100
              else if m < 30 then 6 / 100 else 0)) ≤
        ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) * sieveHarmonicSum 1 m :=
      Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hdef m hm) (by
        dsimp [w]; rw [sub_nonneg]; exact inv_anti₀ (by positivity) (by push_cast; nlinarith))
    simp_rw [mul_sub] at h2; rw [Finset.sum_sub_distrib] at h2; linarith
  have hrew2 : c * (Q : ℝ) / (2 * (N : ℝ)) = r / 2 := by dsimp [r]; ring
  have hrew3 : (128 / 100 - (28 / 100 + 313 / 100) * r + Real.log (Q : ℝ) - Real.log 2 -
        (r / 2) * (Real.log (Q : ℝ) + 108 / 100)) / (N : ℝ) =
      (128 / 100 - (128 / 100 - 1) * (c * (Q : ℝ) / (N : ℝ)) + Real.log (Q : ℝ) - Real.log 2 -
        (c * (Q : ℝ) / (2 * (N : ℝ))) * (Real.log (Q : ℝ) + 108 / 100)) / (N : ℝ) -
        (313 / 100) * (r / (N : ℝ)) := by dsimp [r]; ring
  linarith

private lemma ls_sum_def_R2 {N Q : ℕ} {c : ℝ} (hN : 1 ≤ N) (hQ500 : 500 < Q)
    (hc : 0 < c) (hcQ2 : c * (Q : ℝ) * (Q : ℝ) ≤ (N : ℝ)) :
    let r : ℝ := c * (Q : ℝ) / (N : ℝ)
    let w : ℕ → ℝ := fun m ↦ ((N : ℝ) + c * (Q : ℝ) * (m : ℝ))⁻¹
    (1075 / 1000 - (75 / 1000 + 425 / 1000) * r + Real.log (Q : ℝ) - Real.log 2 -
        (r / 2) * (Real.log (Q : ℝ) + 108 / 100)) / (N : ℝ) ≤
      w Q * sieveHarmonicSum 1 Q + ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m +
        1)) * sieveHarmonicSum 1 m := by
  intro r w
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbase := sieveHarmonicSum_abel_log_lower_bound hN (by omega : 44 ≤
    Q) (show 0 < c * (Q : ℝ) by positivity)
    (show (1 : ℝ) ≤ 1075 / 1000 by norm_num) hcQ2
  have hdw_le : ∀ m ∈ Finset.Icc 1 (Q - 1), w m - w (m + 1) ≤ r / (N : ℝ) := fun m _ ↦ by
    dsimp [w, r]
    have h1 : ((N : ℝ) + c * (Q : ℝ) * (m : ℝ))⁻¹ -
        ((N : ℝ) + c * (Q : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹ =
        c * (Q : ℝ) / (((N : ℝ) + c * (Q : ℝ) * (m : ℝ)) *
          ((N : ℝ) + c * (Q : ℝ) * ((m + 1 : ℕ) : ℝ))) := by
      push_cast; field_simp [(show (N : ℝ) + c * (Q : ℝ) * (m : ℝ) ≠ 0 by positivity),
        (show (N : ℝ) + c * (Q : ℝ) * ((m : ℝ) + 1) ≠ 0 by positivity)]; ring
    rw [h1, div_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hm1 : 0 ≤ c * (Q : ℝ) * (m : ℝ) := by positivity
    have hm2 : 0 ≤ c * (Q : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hdef : ∀ m ∈ Finset.Icc 1 (Q - 1),
      (Real.log (m : ℝ) + 1075 / 1000) - (if m < 6 then 85 / 1000 else 0) ≤ sieveHarmonicSum 1 m :=
        fun m hm ↦ by
    simp only [Finset.mem_Icc] at hm
    by_cases h500 : m ≤ 500
    · have hsm := sieveHarmonicSum_one_small_bounds hm.1 h500
      split_ifs with h1
      · linarith [hsm.1]
      · linarith [hsm.2.1 (by omega)]
    · push Not at h500
      have hlg := sieveHarmonicSum_one_large_bound (by omega : 500 ≤ m)
      split_ifs with h1
      · omega
      · linarith
  have hQ_lg := sieveHarmonicSum_one_large_bound (by omega : 500 ≤ Q)
  have hval5 : ∑ m ∈ Finset.Icc 1 5, (if m < 6 then (85 / 1000 : ℝ) else 0) = 425 / 1000 := by
    have h1 : ∑ m ∈ Finset.Icc 1 5, (if m < 6 then (85 / 1000 : ℝ) else 0) =
        ∑ _m ∈ Finset.Icc 1 5, (85 / 1000 : ℝ) :=
      Finset.sum_congr rfl fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm; split_ifs <;> first | rfl | omega
    rw [h1]; simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; norm_num
  have hsum_def : ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) *
        (if m < 6 then (85 / 1000 : ℝ) else 0) ≤ (425 / 1000) * (r / (N : ℝ)) := by
    calc ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) * _
        ≤ ∑ m ∈ Finset.Icc 1 (Q - 1), (r / (N : ℝ)) * (if m < 6 then (85 / 1000 : ℝ) else 0) :=
          Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right (hdw_le m hm)
            (by split_ifs <;> norm_num)
      _ = (r / (N : ℝ)) * ∑ m ∈ Finset.Icc 1 5, (if m < 6 then (85 / 1000 : ℝ) else 0) := by
          rw [← Finset.mul_sum]; congr 1
          symm; refine Finset.sum_subset (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
            fun m hm1 hm ↦ by
              simp only [Finset.mem_Icc] at hm1 hm; split_ifs <;> first | rfl | omega
      _ = (425 / 1000) * (r / (N : ℝ)) := by rw [hval5]; ring
  have hstep : w Q * (Real.log (Q : ℝ) + 1075 / 1000) +
        ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) * (Real.log (m : ℝ) + 1075 / 1000) -
        (425 / 1000) * (r / (N : ℝ)) ≤
      w Q * sieveHarmonicSum 1 Q + ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m +
        1)) * sieveHarmonicSum 1 m := by
    have h1 : w Q * (Real.log (Q : ℝ) + 1075 / 1000) ≤ w Q * sieveHarmonicSum 1 Q :=
      mul_le_mul_of_nonneg_left hQ_lg (by dsimp [w]; positivity)
    have h2 : ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) *
          ((Real.log (m : ℝ) + 1075 / 1000) - (if m < 6 then 85 / 1000 else 0)) ≤
        ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) * sieveHarmonicSum 1 m :=
      Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hdef m hm) (by
        dsimp [w]; rw [sub_nonneg]; exact inv_anti₀ (by positivity) (by push_cast; nlinarith))
    simp_rw [mul_sub] at h2; rw [Finset.sum_sub_distrib] at h2; linarith
  have hrew3 : (1075 / 1000 - (75 / 1000 + 425 / 1000) * r + Real.log (Q : ℝ) - Real.log 2 -
        (r / 2) * (Real.log (Q : ℝ) + 108 / 100)) / (N : ℝ) =
      (1075 / 1000 - (1075 / 1000 - 1) * (c * (Q : ℝ) / (N : ℝ)) + Real.log (Q : ℝ) - Real.log 2 -
        (c * (Q : ℝ) / (2 * (N : ℝ))) * (Real.log (Q : ℝ) + 108 / 100)) / (N : ℝ) -
        (425 / 1000) * (r / (N : ℝ)) := by dsimp [r]; ring
  linarith

private lemma ls_quarter_power_bounds {u : ℝ} (hu : (491961 : ℝ) ≤ u) :
    Real.log u / Real.sqrt u ≤ (1311 / 100 : ℝ) / 701 ∧
      (Real.log u) ^ 2 / Real.sqrt u ≤ (1311 / 100 : ℝ) ^ 2 / 701 ∧
      Real.log u / u ≤ (1311 / 100 : ℝ) / 491961 ∧
      (Real.log u) ^ 2 / u ≤ (1311 / 100 : ℝ) ^ 2 / 491961 := by
  set u0 : ℝ := 491961
  set t : ℝ := Real.sqrt (Real.sqrt (u / u0))
  have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have ht_ge1 : 1 ≤ t := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr
    ((one_le_div (by dsimp [u0]; norm_num)).mpr hu))
  have ht4 : t ^ 4 = u / u0 := by
    have h1 : t ^ 2 = Real.sqrt (u / u0) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (u / u0)) ^ 2 := by rw [h1]
      _ = u / u0 := Real.sq_sqrt (by dsimp [u0]; positivity)
  have hu_eq : u = u0 * t ^ 4 := by rw [ht4]; field_simp [show u0 ≠ 0 by dsimp [u0]; norm_num]
  have hlogu0 : Real.log u0 ≤ 1311 / 100 := by
    have := log_le_pow_two_bound (show (0 : ℝ) < u0 by dsimp [u0]; norm_num) 19
    dsimp [u0] at this ⊢; norm_num at this; linarith
  have hlogu_t : Real.log u ≤ (1311 / 100 : ℝ) * t := by
    conv_lhs => rw [hu_eq]
    rw [Real.log_mul (by dsimp [u0]; norm_num) (by positivity), Real.log_pow]
    have hlt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
    push_cast; linarith
  have hsqu0 : (701 : ℝ) ≤ Real.sqrt u0 := by
    rw [Real.le_sqrt (by norm_num) (by dsimp [u0]; norm_num)]; dsimp [u0]; norm_num
  have hsqu_eq : Real.sqrt u = Real.sqrt u0 * t ^ 2 := by
    have h1 : u = u0 * (t ^ 2) ^ 2 := by rw [show (t ^ 2) ^ 2 = t ^ 4 by ring]; exact hu_eq
    rw [h1, Real.sqrt_mul (by dsimp [u0]; norm_num), Real.sqrt_sq (by positivity)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsqu_eq]
    calc Real.log u / (Real.sqrt u0 * t ^ 2)
        ≤ ((1311 / 100 : ℝ) * t) / (701 * t ^ 2) :=
          div_le_div₀ (by positivity) hlogu_t (by positivity) (by nlinarith)
      _ = ((1311 / 100 : ℝ) / 701) / t := by field_simp [show t ≠ 0 by linarith]
      _ ≤ (1311 / 100 : ℝ) / 701 := div_le_self (by norm_num) ht_ge1
  · rw [hsqu_eq]
    calc (Real.log u) ^ 2 / (Real.sqrt u0 * t ^ 2)
        ≤ ((1311 / 100 : ℝ) * t) ^ 2 / (701 * t ^ 2) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ hlogu_pos.le hlogu_t 2) (by positivity)
            (by nlinarith)
      _ = (1311 / 100 : ℝ) ^ 2 / 701 := by field_simp [show t ≠ 0 by linarith]
  · conv_lhs => arg 2; rw [hu_eq]
    calc Real.log u / (u0 * t ^ 4) ≤ ((1311 / 100 : ℝ) * t) / (u0 * t ^ 4) :=
          div_le_div_of_nonneg_right hlogu_t (by dsimp [u0]; positivity)
      _ = ((1311 / 100 : ℝ) / u0) / t ^ 3 := by field_simp [show t ≠ 0 by linarith]
      _ ≤ (1311 / 100 : ℝ) / u0 := div_le_self (by dsimp [u0]; positivity) (one_le_pow₀ ht_ge1)
  · conv_lhs => arg 2; rw [hu_eq]
    calc (Real.log u) ^ 2 / (u0 * t ^ 4) ≤ ((1311 / 100 : ℝ) * t) ^ 2 / (u0 * t ^ 4) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hlogu_pos.le hlogu_t 2)
            (by dsimp [u0]; positivity)
      _ = ((1311 / 100 : ℝ) ^ 2 / u0) / t ^ 2 := by field_simp [show t ≠ 0 by linarith]
      _ ≤ (1311 / 100 : ℝ) ^ 2 / u0 := div_le_self (by dsimp [u0]; positivity) (one_le_pow₀ ht_ge1)

private lemma primes_le_52_card_le :
    #((Finset.Icc 1 52).filter Nat.Prime) ≤ 15 := by
  decide

private lemma ls_R1_branch {u r : ℝ} {N Q : ℕ} (hN : 1 ≤ N) (hQ44 : 44 ≤ Q) (hQ500 : Q ≤ 500)
    (hu : 3800 ≤ u) (hQ_le : (Q : ℝ) ≤ Real.sqrt (u / (49 / 25)))
    (hQ_gt : Real.sqrt (u / (49 / 25)) - 1 < (Q : ℝ))
    (hr_le : r ≤ Real.sqrt ((49 / 25) / u)) (hr_def : r = (49 / 25) * (Q : ℝ) / (N : ℝ))
    (hcQ2 : (49 / 25 : ℝ) * (Q : ℝ) * (Q : ℝ) ≤ (N : ℝ))
    (hlogQ_lb : (1 / 2 : ℝ) * Real.log u - 71 / 210 - 1 / (Real.sqrt (u / (49 / 25)) - 1) ≤
      Real.log (Q : ℝ))
    (hlogQ_ub : Real.log (Q : ℝ) ≤ (1 / 2 : ℝ) * Real.log u)
    {Psmall_r Pset_r A_r q_ratio : ℝ}
    (hq_ratio_ge1 : 1 ≤ q_ratio)
    (hPs_gen : Psmall_r ≤ q_ratio * (Real.sqrt (u / (49 / 25)) / 3 + 4))
    (hPs_52 : Q ≤ 52 → Psmall_r ≤ q_ratio * 15)
    (hconclude : ∀ (exc S_b : ℝ), 0 < exc → 0 ≤ S_b →
      ((1 / 2 : ℝ) * Real.log u + exc) / (N : ℝ) ≤
        ((N : ℝ) + (49 / 25 : ℝ) * (Q : ℝ) * (Q : ℝ))⁻¹ * sieveHarmonicSum 1 Q +
          ∑ m ∈ Finset.Icc 1 (Q - 1),
            (((N : ℝ) + (49 / 25 : ℝ) * (Q : ℝ) * (m : ℝ))⁻¹ -
              ((N : ℝ) + (49 / 25 : ℝ) * (Q : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹) * sieveHarmonicSum 1 m →
      Psmall_r ≤ q_ratio * S_b →
      Real.log u / u + (S_b / u) * ((1 / 2 : ℝ) * (Real.log u) ^ 2 + exc * Real.log u) ≤ 2 * exc →
      Pset_r ≤ A_r) : Pset_r ≤ A_r := by
  set c : ℝ := 49 / 25
  have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have hQ501 : Real.sqrt (u / c) < 501 := by
    have : (Q : ℝ) ≤ 500 := Nat.cast_le.mpr hQ500; linarith
  have hu_lt : u < 492000 := by
    have hsq_lt : u / c < 501 ^ 2 := by
      rw [← Real.sq_sqrt (by dsimp [c]; positivity : 0 ≤ u / c)]
      exact pow_lt_pow_left₀ hQ501 (Real.sqrt_nonneg _) (by omega)
    dsimp [c] at hsq_lt; linarith
  have hNS1_R1 := ls_sum_def_R1 hN hQ44 hQ500 (by dsimp [c]; norm_num : 0 < c) hcQ2
  have hR1_sub : ∀ (u_lo u_hi sq_lo r_hi lhi exc S_b : ℝ),
      0 < u_lo → u_lo ≤ u → u ≤ u_hi → 1 < sq_lo → sq_lo ≤ Real.sqrt (u / c) →
      Real.sqrt (c / u) ≤ r_hi → Real.log u ≤ lhi → 0 < exc → 0 ≤ S_b →
      exc ≤ 128 / 100 - 6931471808 / 10000000000 - 71 / 210 - 1 / (sq_lo - 1) -
        (341 / 100) * r_hi - (r_hi / 2) * ((1 / 2) * lhi + 108 / 100) →
      Psmall_r ≤ q_ratio * S_b →
      lhi / u_lo + (S_b / u_lo) * ((1 / 2) * lhi ^ 2 + exc * lhi) ≤ 2 * exc →
      Pset_r ≤ A_r :=
    fun u_lo u_hi sq_lo r_hi lhi exc S_b hu_lo_pos hulo _huhi hsq1 hsqle hrhi hlhi hexc hSb
      hexc_le hPs hchk ↦ by
      have h1 : 1 / (Real.sqrt (u / c) - 1) ≤ 1 / (sq_lo - 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have h2 : r ≤ r_hi := hr_le.trans hrhi
      have h3 : (1 / 2 : ℝ) * Real.log u + exc ≤
          128 / 100 - (28 / 100 + 313 / 100) * r + Real.log (Q : ℝ) - Real.log 2 -
            (r / 2) * (Real.log (Q : ℝ) + 108 / 100) := by
        have hr_nn : 0 ≤ r := by rw [hr_def]; positivity
        have h4 : (r / 2) * (Real.log (Q : ℝ) + 108 / 100) ≤
          (r_hi / 2) * ((1 / 2) * lhi + 108 / 100) :=
          mul_le_mul (by linarith) (by linarith)
            (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ Q by exact_mod_cast (by omega : 1 ≤
              Q))]) (by linarith)
        linarith [Real.log_two_lt_d9]
      have hNS1' : (128 / 100 - (28 / 100 + 313 / 100) * r + Real.log (Q : ℝ) - Real.log 2 -
          (r / 2) * (Real.log (Q : ℝ) + 108 / 100)) / (N : ℝ) ≤
          ((N : ℝ) + c * (Q : ℝ) * (Q : ℝ))⁻¹ * sieveHarmonicSum 1 Q +
            ∑ m ∈ Finset.Icc 1 (Q - 1),
              (((N : ℝ) + c * (Q : ℝ) * (m : ℝ))⁻¹ -
                ((N : ℝ) + c * (Q : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹) * sieveHarmonicSum 1 m := by
        rw [hr_def]; exact hNS1_R1
      have hNS := (div_le_div_of_nonneg_right h3 (Nat.cast_nonneg N)).trans hNS1'
      have hineq : Real.log u / u + (S_b / u) * ((1 / 2 : ℝ) * (Real.log u) ^ 2 +
        exc * Real.log u) ≤
          2 * exc := by
        have ha : Real.log u / u ≤ lhi / u_lo := div_le_div₀ (by linarith) hlhi hu_lo_pos hulo
        have hb : S_b / u ≤ S_b / u_lo := div_le_div_of_nonneg_left hSb hu_lo_pos hulo
        have hc : (1 / 2 : ℝ) * (Real.log u) ^ 2 + exc * Real.log u ≤
            (1 / 2 : ℝ) * lhi ^ 2 + exc * lhi :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogu_pos.le hlhi 2)
            (by norm_num))
            (mul_le_mul_of_nonneg_left hlhi hexc.le)
        have hd := mul_le_mul hb hc (by positivity) (by positivity)
        linarith
      exact hconclude exc S_b hexc hSb hNS hPs hineq
  have hPs_of_sq : ∀ K : ℝ, Real.sqrt (u / c) ≤ K → Psmall_r ≤ q_ratio * (K / 3 + 4) := fun K hK ↦
    hPs_gen.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  by_cases h5200 : u ≤ 5200
  · have hQ52 : Q ≤ 52 := by
      have hsq52 : Real.sqrt (u / c) ≤ 52 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by dsimp [c]; linarith⟩
      exact_mod_cast hQ_le.trans hsq52
    exact hR1_sub 3800 5200 44 (57 / 2500) (859 / 100)
      (21 / 250) 15 (by norm_num) hu h5200 (by norm_num)
      (by rw [Real.le_sqrt (by norm_num) (by dsimp [c]; positivity)]; dsimp [c]; linarith)
      (by rw [Real.sqrt_le_iff]; exact ⟨by norm_num,
        by rw [div_le_iff₀ (by linarith)]; dsimp [c]; linarith⟩)
      (by
        have := (Real.log_le_log (by linarith) h5200).trans
          (log_le_pow_two_bound (by norm_num : (0 : ℝ) < 5200) 12)
        norm_num at this; linarith)
      (by norm_num) (by norm_num) (by norm_num) (hPs_52 hQ52) (by norm_num)
  · push Not at h5200
    by_cases h7000 : u ≤ 7000
    · exact hR1_sub 5200 7000 51 (39 / 2000) (887 / 100) (107 / 1000) (60 / 3 +
      4) (by norm_num) h5200.le h7000
        (by norm_num)
          (by rw [Real.le_sqrt (by norm_num) (by dsimp [c]; positivity)]; dsimp [c]; linarith)
        (by rw [Real.sqrt_le_iff]; exact ⟨by norm_num,
          by rw [div_le_iff₀ (by linarith)]; dsimp [c]; linarith⟩)
        (by
          have := (Real.log_le_log (by linarith) h7000).trans
            (log_le_pow_two_bound (by norm_num : (0 : ℝ) < 7000) 13)
          norm_num at this; linarith)
        (by norm_num) (by norm_num) (by norm_num)
        (hPs_of_sq 60 (by rw [Real.sqrt_le_iff]; exact ⟨by norm_num,
          by dsimp [c]; linarith⟩)) (by norm_num)
    · push Not at h7000
      by_cases h14000 : u ≤ 14000
      · exact hR1_sub 7000 14000 59 (21 / 1250) (239 / 25) (124 / 1000) (85 / 3 +
        4) (by norm_num) h7000.le h14000
          (by norm_num)
            (by rw [Real.le_sqrt (by norm_num) (by dsimp [c]; positivity)]; dsimp [c]; linarith)
          (by rw [Real.sqrt_le_iff]; exact ⟨by norm_num,
            by rw [div_le_iff₀ (by linarith)]; dsimp [c]; linarith⟩)
          (by
            have := (Real.log_le_log (by linarith) h14000).trans
              (log_le_pow_two_bound (by norm_num : (0 : ℝ) < 14000) 14)
            norm_num at this; linarith)
          (by norm_num) (by norm_num) (by norm_num)
          (hPs_of_sq 85 (by rw [Real.sqrt_le_iff]; exact ⟨by norm_num,
            by dsimp [c]; linarith⟩)) (by norm_num)
      · push Not at h14000
        by_cases h40000 : u ≤ 40000
        · exact hR1_sub 14000 40000 84 (119 / 10000) (531 / 50) (31 / 200) (143 / 3 +
          4) (by norm_num) h14000.le h40000
            (by norm_num)
              (by rw [Real.le_sqrt (by norm_num) (by dsimp [c]; positivity)]; dsimp [c]; linarith)
            (by rw [Real.sqrt_le_iff]; exact ⟨by norm_num,
              by rw [div_le_iff₀ (by linarith)]; dsimp [c]; linarith⟩)
            (by
              have := (Real.log_le_log (by linarith) h40000).trans
                (log_le_pow_two_bound (by norm_num : (0 : ℝ) < 40000) 15)
              norm_num at this; linarith)
            (by norm_num) (by norm_num) (by norm_num)
            (hPs_of_sq 143 (by rw [Real.sqrt_le_iff]; exact ⟨by norm_num,
              by dsimp [c]; linarith⟩)) (by norm_num)
        · push Not at h40000
          by_cases h150000 : u ≤ 150000
          · exact hR1_sub 40000 150000 142 (7 / 1000) (1193 / 100) (19 / 100) (277 / 3 +
            4) (by norm_num) h40000.le h150000
              (by norm_num)
                (by rw [Real.le_sqrt (by norm_num) (by dsimp [c]; positivity)]; dsimp [c]; linarith)
              (by rw [Real.sqrt_le_iff]; exact ⟨by norm_num,
                by rw [div_le_iff₀ (by linarith)]; dsimp [c]; linarith⟩)
              (by
                have := (Real.log_le_log (by linarith) h150000).trans
                  (log_le_pow_two_bound (by norm_num : (0 : ℝ) < 150000) 17)
                norm_num at this; linarith)
              (by norm_num) (by norm_num) (by norm_num)
              (hPs_of_sq 277 (by rw [Real.sqrt_le_iff]; exact ⟨by norm_num,
                by dsimp [c]; linarith⟩)) (by norm_num)
          · push Not at h150000
            exact hR1_sub 150000 492000 276 (37 / 10000) (1311 / 100) (21 / 100) (501 / 3 +
              4) (by norm_num) h150000.le hu_lt.le
              (by norm_num)
                (by rw [Real.le_sqrt (by norm_num) (by dsimp [c]; positivity)]; dsimp [c]; linarith)
              (by rw [Real.sqrt_le_iff]; exact ⟨by norm_num,
                by rw [div_le_iff₀ (by linarith)]; dsimp [c]; linarith⟩)
              (by
                have := (Real.log_le_log (by linarith) hu_lt.le).trans
                  (log_le_pow_two_bound (by norm_num : (0 : ℝ) < 492000) 19)
                norm_num at this; linarith)
              (by norm_num) (by norm_num) (by norm_num)
              (hPs_of_sq 501 hQ501.le) (by norm_num)

private lemma ls_R2_branch {u r : ℝ} {N Q : ℕ} (hN : 1 ≤ N) (hQ500 : 500 < Q)
    (hu : 3800 ≤ u) (hQ_le : (Q : ℝ) ≤ Real.sqrt (u / (49 / 25)))
    (hr_le : r ≤ Real.sqrt ((49 / 25) / u)) (hr_def : r = (49 / 25) * (Q : ℝ) / (N : ℝ))
    (hcQ2 : (49 / 25 : ℝ) * (Q : ℝ) * (Q : ℝ) ≤ (N : ℝ))
    (hlogQ_lb : (1 / 2 : ℝ) * Real.log u - 71 / 210 - 1 / (Real.sqrt (u / (49 / 25)) - 1) ≤
      Real.log (Q : ℝ))
    (hlogQ_ub : Real.log (Q : ℝ) ≤ (1 / 2 : ℝ) * Real.log u)
    {Psmall_r Pset_r A_r q_ratio : ℝ}
    (hPs_gen : Psmall_r ≤ q_ratio * (Real.sqrt (u / (49 / 25)) / 3 + 4))
    (hconclude : ∀ (exc S_b : ℝ), 0 < exc → 0 ≤ S_b →
      ((1 / 2 : ℝ) * Real.log u + exc) / (N : ℝ) ≤
        ((N : ℝ) + (49 / 25 : ℝ) * (Q : ℝ) * (Q : ℝ))⁻¹ * sieveHarmonicSum 1 Q +
          ∑ m ∈ Finset.Icc 1 (Q - 1),
            (((N : ℝ) + (49 / 25 : ℝ) * (Q : ℝ) * (m : ℝ))⁻¹ -
              ((N : ℝ) + (49 / 25 : ℝ) * (Q : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹) * sieveHarmonicSum 1 m →
      Psmall_r ≤ q_ratio * S_b →
      Real.log u / u + (S_b / u) * ((1 / 2 : ℝ) * (Real.log u) ^ 2 + exc * Real.log u) ≤ 2 * exc →
      Pset_r ≤ A_r) : Pset_r ≤ A_r := by
  set c : ℝ := 49 / 25
  have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have hu_ge : (491961 : ℝ) ≤ u := by
    have h501 : (501 : ℝ) ≤ Real.sqrt (u / c) := (Nat.cast_le.mpr hQ500).trans hQ_le
    have hsq : (501 : ℝ) ^ 2 ≤ u / c := by
      rw [← Real.sq_sqrt (by dsimp [c]; positivity : 0 ≤ u / c)]
      exact pow_le_pow_left₀ (by norm_num) h501 2
    dsimp [c] at hsq; linarith
  obtain ⟨hlog_div_squ, hlog2_div_squ, hlog_div_u, hlog2_div_u⟩ := ls_quarter_power_bounds hu_ge
  have hNS1_R2 := ls_sum_def_R2 hN hQ500 (by dsimp [c]; norm_num : 0 < c) hcQ2
  have hr_squ : r ≤ (7 / 5 : ℝ) / Real.sqrt u := by
    calc r ≤ Real.sqrt (c / u) := hr_le
      _ = (7 / 5 : ℝ) / Real.sqrt u := by
          rw [Real.sqrt_div (by dsimp [c]; norm_num),
            show c = (7 / 5 : ℝ) ^ (2 : ℕ) by dsimp [c]; norm_num, Real.sqrt_sq (by norm_num)]
  have hr_ub : r ≤ (7 / 5 : ℝ) / 701 := by
    have hsqu : (701 : ℝ) ≤ Real.sqrt u := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    exact hr_squ.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqu)
  have hr_logu : r * Real.log u ≤ (7 / 5 : ℝ) * ((1311 / 100 : ℝ) / 701) := by
    calc r * Real.log u ≤ ((7 / 5 : ℝ) / Real.sqrt u) * Real.log u :=
          mul_le_mul_of_nonneg_right hr_squ hlogu_pos.le
      _ = (7 / 5 : ℝ) * (Real.log u / Real.sqrt u) := by ring
      _ ≤ (7 / 5 : ℝ) * ((1311 / 100 : ℝ) / 701) :=
        mul_le_mul_of_nonneg_left hlog_div_squ (by norm_num)
  have hsq_500 : 1 / (Real.sqrt (u / c) - 1) ≤ 1 / 500 := by
    have h501 : (501 : ℝ) ≤ Real.sqrt (u / c) := (Nat.cast_le.mpr hQ500).trans hQ_le
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hNS_R2 : ((1 / 2 : ℝ) * Real.log u + 3 / 100) / (N : ℝ) ≤
      ((N : ℝ) + c * (Q : ℝ) * (Q : ℝ))⁻¹ * sieveHarmonicSum 1 Q +
        ∑ m ∈ Finset.Icc 1 (Q - 1),
          (((N : ℝ) + c * (Q : ℝ) * (m : ℝ))⁻¹ -
            ((N : ℝ) + c * (Q : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹) * sieveHarmonicSum 1 m := by
    refine (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)).trans
      (by simpa [hr_def] using hNS1_R2)
    rw [← hr_def]
    have hr_nn : 0 ≤ r := by rw [hr_def]; positivity
    have h1 : (r / 2) * Real.log (Q : ℝ) ≤ (r / 2) * ((1 / 2 : ℝ) * Real.log u) :=
      mul_le_mul_of_nonneg_left hlogQ_ub (by linarith)
    linarith [Real.log_two_lt_d9]
  have hPs_R2 : Psmall_r ≤ q_ratio * (Real.sqrt u / (21 / 5) + 4) := by
    have h2 : Real.sqrt (u / c) = Real.sqrt u / (7 / 5 : ℝ) := by
      rw [Real.sqrt_div (by linarith), show c = (7 / 5 : ℝ) ^ (2 : ℕ) by dsimp [c]; norm_num,
        Real.sqrt_sq (by norm_num)]
    have h3 : Real.sqrt (u / c) / 3 + 4 = Real.sqrt u / (21 / 5) + 4 := by rw [h2]; ring
    rwa [← h3]
  have hineq_R2 : Real.log u / u +
      ((Real.sqrt u / (21 / 5) + 4) / u) * ((1 / 2 : ℝ) * (Real.log u) ^ 2 +
        (3 / 100) * Real.log u) ≤
      2 * (3 / 100) := by
    have hrew : ((Real.sqrt u / (21 / 5) + 4) / u) *
          ((1 / 2 : ℝ) * (Real.log u) ^ 2 + (3 / 100) * Real.log u) =
        (5 / 42 : ℝ) * ((Real.log u) ^ 2 / Real.sqrt u) +
          (5 / 700 : ℝ) * (Real.log u / Real.sqrt u) +
          2 * ((Real.log u) ^ 2 / u) + (12 / 100 : ℝ) * (Real.log u / u) := by
      have hsqu0' : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have hu0' : u ≠ 0 := by linarith
      have h1 : Real.sqrt u / u = 1 / Real.sqrt u := by
        rw [div_eq_div_iff hu0' hsqu0', one_mul, Real.mul_self_sqrt (by linarith)]
      calc ((Real.sqrt u / (21 / 5) + 4) / u) *
            ((1 / 2 : ℝ) * (Real.log u) ^ 2 + (3 / 100) * Real.log u)
          = ((Real.sqrt u / u) / (21 / 5) + 4 / u) *
              ((1 / 2 : ℝ) * (Real.log u) ^ 2 + (3 / 100) * Real.log u) := by ring
        _ = ((1 / Real.sqrt u) / (21 / 5) + 4 / u) *
              ((1 / 2 : ℝ) * (Real.log u) ^ 2 + (3 / 100) * Real.log u) := by rw [h1]
        _ = _ := by ring
    rw [hrew]; linarith
  exact hconclude (3 / 100) (Real.sqrt u / (21 / 5) + 4) (by norm_num) (by positivity)
    hNS_R2 hPs_R2 hineq_R2

private lemma large_sieve_primeCountMod_bound {q : ℕ} (hq : 1 ≤ q) {a : ZMod q}
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hu : (3800 : ℝ) ≤ y / (q : ℝ)) :
    (LargeSieve.primeCountMod q a (x + y) : ℝ) - (LargeSieve.primeCountMod q a x : ℝ) ≤
      2 * y / ((q.totient : ℝ) * Real.log (y / (q : ℝ))) := by
  classical
  have : NeZero q := ⟨by omega⟩
  set u : ℝ := y / (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hφq_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hq_ratio_ge1 : (1 : ℝ) ≤ (q : ℝ) / (q.totient : ℝ) :=
    (one_le_div hφq_pos).mpr (Nat.cast_le.mpr (Nat.totient_le q))
  have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
  set c : ℝ := 49 / 25
  set Q : ℕ := ⌊Real.sqrt (u / c)⌋₊
  set N : ℕ := ⌊u⌋₊ + 1
  have hsq_ge : (44 : ℝ) < Real.sqrt (u / c) := by
    rw [Real.lt_sqrt (by norm_num)]; dsimp [c]; linarith
  have hQ_ge44 : 44 ≤ Q := Nat.le_floor hsq_ge.le
  have hQ_le_sq : (Q : ℝ) ≤ Real.sqrt (u / c) := Nat.floor_le (Real.sqrt_nonneg _)
  have hQ_gt_sq : Real.sqrt (u / c) - 1 < (Q : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.sqrt (u / c))]
  have hN_gt_u : u < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one u
  have hN_le_u1 : (N : ℝ) ≤ u + 1 := by
    dsimp [N]; push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ u)]
  have hN_ge1 : 1 ≤ N := by omega
  have hcQ2_le_N : c * (Q : ℝ) * (Q : ℝ) ≤ (N : ℝ) := by
    have h1 : (Q : ℝ) ^ 2 ≤ u / c := by
      calc (Q : ℝ) ^ 2 ≤ (Real.sqrt (u / c)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le_sq 2
        _ = u / c := Real.sq_sqrt (by dsimp [c]; positivity)
    have h2 : c * ((Q : ℝ) ^ 2) ≤ u := by
      have := mul_le_mul_of_nonneg_left h1 (by dsimp [c]; norm_num : (0 : ℝ) ≤ c)
      rwa [mul_div_cancel₀ _ (by dsimp [c]; norm_num : c ≠ 0)] at this
    linarith [show c * (Q : ℝ) * (Q : ℝ) = c * (Q : ℝ) ^ 2 by ring]
  rw [primeCountMod_diff_eq_card hx hy]
  let Pset := (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun p ↦ Nat.Prime p ∧ (p : ZMod q) = a)
  let Psmall := Pset.filter (fun p ↦ p ≤ Q)
  let Pbig := Pset.filter (fun p ↦ Q < p)
  have hPsplit : #Pset = #Psmall + #Pbig := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · intro hp; by_cases h : p ≤ Q
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  let a₀ : ℕ := a.val
  let M : ℤ := ⌊(x - (a₀ : ℝ)) / (q : ℝ)⌋
  let A : Finset ℤ := Pbig.image (fun p ↦ ((p / q : ℕ) : ℤ))
  have hA_card : #A = #Pbig := Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ by
    simp only [Finset.mem_coe, Pbig, Pset, Finset.mem_filter] at hp₁ hp₂
    have h1 := (interval_ap_embed hq a hx hy p₁ (Finset.mem_filter.mpr ⟨hp₁.1.1, hp₁.1.2.2⟩)).1
    have h2 := (interval_ap_embed hq a hx hy p₂ (Finset.mem_filter.mpr ⟨hp₂.1.1, hp₂.1.2.2⟩)).1
    have hd : p₁ / q = p₂ / q := Int.ofNat.inj heq
    rw [h1, h2, hd]
  have hA_sub : A ⊆ Finset.Ioc M (M + (N : ℤ)) := fun n hn ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    simp only [Pbig, Pset, Finset.mem_filter] at hp
    exact (interval_ap_embed hq a hx hy p (Finset.mem_filter.mpr ⟨hp.1.1, hp.1.2.2⟩)).2
  let S_q := (Finset.Icc 1 Q).filter (fun r ↦ Squarefree r ∧ Nat.Coprime r q)
  let w : ℕ → ℝ := fun m ↦ ((N : ℝ) + c * (Q : ℝ) * (m : ℝ))⁻¹
  have hA_wls : (#A : ℝ) * (∑ r ∈ S_q, ((r.totient : ℝ)⁻¹) * w r) ≤ 1 := by
    let coeff : ℤ → ℂ := fun n ↦ if n ∈ A then 1 else 0
    have hls := weightedFareyLargeSieve_sharp coeff M hN_ge1 (by omega : 1 ≤ Q)
    have hrhs : ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ‖coeff n‖ ^ 2 = (#A : ℝ) := by
      calc ∑ n ∈ Finset.Ioc M (M + (N : ℤ)), ‖coeff n‖ ^ 2
          = ∑ n ∈ A, ‖coeff n‖ ^ 2 :=
            (Finset.sum_subset hA_sub fun n _ hn ↦ by simp [coeff, hn]).symm
        _ = ∑ _n ∈ A, (1 : ℝ) := Finset.sum_congr rfl fun n hn ↦ by simp [coeff, hn]
        _ = (#A : ℝ) := by simp
    have hterm : ∀ r ∈ S_q, ((#A : ℝ) ^ 2) * (((r.totient : ℝ)⁻¹) * w r) ≤
        ((N : ℝ) + (49 / 25 : ℝ) * (r : ℝ) * (Q : ℝ))⁻¹ *
          ∑ b ∈ (Finset.Icc 1 r).filter (Nat.Coprime · r),
            ‖CircleMethod.trigPoly coeff M N ((b : ℝ) / (r : ℝ))‖ ^ 2 := fun r hr ↦ by
      simp only [S_q, Finset.mem_filter, Finset.mem_Icc] at hr
      have hram := ramanujan_sum_lower_bound hr.1.1 hr.2.1 hr.2.2 hA_sub (a₀ :=
        a₀) (fun n hn p hp ↦ by
        obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hn
        simp only [Pbig, Pset, Finset.mem_filter] at hp0
        have heq := (interval_ap_embed hq a hx hy p0 (Finset.mem_filter.mpr ⟨hp0.1.1, hp0.1.2.2⟩)).1
        have hpeq_z : (q : ℤ) * ((p0 / q : ℕ) : ℤ) + (a₀ : ℤ) = (p0 : ℤ) := by
          exact_mod_cast heq.symm
        rw [hpeq_z]; intro hdvd
        have hdvd_n : p ∣ p0 := Int.natCast_dvd_natCast.mp hdvd
        have hp_le_Q : p ≤ Q :=
          (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hr.1.2
        have hpr := Nat.prime_of_mem_primeFactors hp
        rcases hp0.1.2.1.eq_one_or_self_of_dvd p hdvd_n with h1 | h2
        · exact hpr.ne_one h1
        · omega)
      have hw_eq : w r = ((N : ℝ) + (49 / 25 : ℝ) * (r : ℝ) * (Q : ℝ))⁻¹ := by dsimp [w, c]; ring
      rw [hw_eq, show (#A : ℝ) ^ 2 * ((r.totient : ℝ)⁻¹ * ((N : ℝ) +
        (49 / 25 : ℝ) * (r : ℝ) * (Q : ℝ))⁻¹) =
        ((N : ℝ) + (49 / 25 : ℝ) * (r : ℝ) * (Q : ℝ))⁻¹ * ((#A : ℝ) ^ 2 / (r.totient : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hram (by positivity)
    have hsum1 : (#A : ℝ) ^ 2 * (∑ r ∈ S_q, ((r.totient : ℝ)⁻¹) * w r) ≤ (#A : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ r ∈ S_q, (#A : ℝ) ^ 2 * ((r.totient : ℝ)⁻¹ * w r)
          ≤ ∑ r ∈ S_q, ((N : ℝ) + (49 / 25 : ℝ) * (r : ℝ) * (Q : ℝ))⁻¹ *
              ∑ b ∈ (Finset.Icc 1 r).filter (Nat.Coprime · r),
                ‖CircleMethod.trigPoly coeff M N ((b : ℝ) / (r : ℝ))‖ ^ 2 := Finset.sum_le_sum hterm
        _ ≤ ∑ r ∈ Finset.Icc 1 Q, ((N : ℝ) + (49 / 25 : ℝ) * (r : ℝ) * (Q : ℝ))⁻¹ *
              ∑ b ∈ (Finset.Icc 1 r).filter (Nat.Coprime · r),
                ‖CircleMethod.trigPoly coeff M N ((b : ℝ) / (r : ℝ))‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ ≤ (#A : ℝ) := hrhs ▸ hls
    rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) #A) with hA0 | hApos
    · rw [← hA0, zero_mul]; norm_num
    · exact le_of_mul_le_mul_left (by simpa [sq, mul_assoc] using hsum1) hApos
  have hS_abel : ((q.totient : ℝ) / (q : ℝ)) *
      (w Q * sieveHarmonicSum 1 Q + ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m +
        1)) * sieveHarmonicSum 1 m) ≤
      ∑ r ∈ S_q, ((r.totient : ℝ)⁻¹) * w r := by
    let f : ℕ → ℝ := fun r ↦ if Squarefree r ∧ Nat.Coprime r q then (r.totient : ℝ)⁻¹ else 0
    have hL : ∀ m : ℕ, ∑ r ∈ Finset.Icc 1 m, f r = sieveHarmonicSum q m := fun m ↦ by
      dsimp only [f]; rw [sieveHarmonicSum_def, Finset.sum_filter]
    have hSw : ∑ r ∈ S_q, ((r.totient : ℝ)⁻¹) * w r = ∑ r ∈ Finset.Icc 1 Q, f r * w r := by
      dsimp only [S_q, f]; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
    rw [hSw, sieveHarmonicSum_abel_sum_weights (by omega : 1 ≤ Q) f w, hL Q]
    have hsum_L : ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) * (∑ r ∈ Finset.Icc 1 m, f r) =
        ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) * sieveHarmonicSum q m :=
      Finset.sum_congr rfl fun m _ ↦ by rw [hL m]
    rw [hsum_L, mul_add, Finset.mul_sum]
    have hw_pos : 0 ≤ w Q := by dsimp [w, c]; positivity
    have hdw_nn : ∀ m ∈ Finset.Icc 1 (Q - 1), 0 ≤ w m - w (m + 1) := fun m _ ↦ by
      dsimp [w, c]; rw [sub_nonneg]
      have hcQ : 0 ≤ c * (Q : ℝ) := by dsimp [c]; positivity
      exact inv_anti₀ (by positivity) (by push_cast; linarith)
    refine add_le_add ?_ (Finset.sum_le_sum fun m hm ↦ ?_)
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (sieveHarmonicSum_ge_totient_ratio hq) hw_pos
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (sieveHarmonicSum_ge_totient_ratio hq) (hdw_nn m hm)
  have hconclude : ∀ (exc S_b : ℝ), 0 < exc → 0 ≤ S_b →
      ((1 / 2 : ℝ) * Real.log u + exc) / (N : ℝ) ≤
        w Q * sieveHarmonicSum 1 Q + ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m +
          1)) * sieveHarmonicSum 1 m →
      (#Psmall : ℝ) ≤ ((q : ℝ) / (q.totient : ℝ)) * S_b →
      Real.log u / u + (S_b / u) * ((1 / 2 : ℝ) * (Real.log u) ^ 2 + exc * Real.log u) ≤ 2 * exc →
      (#Pset : ℝ) ≤ 2 * y / ((q.totient : ℝ) * Real.log u) :=
        fun exc S_b hexc hSb hNS hPs hineq ↦ by
    have hD_pos : 0 < (1 / 2 : ℝ) * Real.log u + exc := by linarith
    have hS_pos : 0 < ((q.totient : ℝ) / (q : ℝ)) * (((1 / 2 : ℝ) * Real.log u + exc) / (N : ℝ)) :=
      mul_pos (div_pos hφq_pos hq_pos) (div_pos hD_pos (Nat.cast_pos.mpr hN_ge1))
    have hS_ge : ((q.totient : ℝ) / (q : ℝ)) * (((1 / 2 : ℝ) * Real.log u + exc) / (N : ℝ)) ≤
        ∑ r ∈ S_q, ((r.totient : ℝ)⁻¹) * w r :=
      (mul_le_mul_of_nonneg_left hNS (div_nonneg hφq_pos.le hq_pos.le)).trans hS_abel
    have hA_le : (#A : ℝ) ≤
      ((q : ℝ) / (q.totient : ℝ)) * ((N : ℝ) / ((1 / 2 : ℝ) * Real.log u + exc)) := by
      have h1 : (#A : ℝ) * (((q.totient : ℝ) / (q : ℝ)) *
          (((1 / 2 : ℝ) * Real.log u + exc) / (N : ℝ))) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hS_ge (Nat.cast_nonneg #A)).trans hA_wls
      have h2 := (le_div_iff₀ hS_pos).mpr h1
      have hrew : 1 / (((q.totient : ℝ) / (q : ℝ)) * (((1 / 2 : ℝ) * Real.log u + exc) / (N : ℝ))) =
          ((q : ℝ) / (q.totient : ℝ)) * ((N : ℝ) / ((1 / 2 : ℝ) * Real.log u + exc)) := by
        field_simp [hq_pos.ne', hφq_pos.ne', hD_pos.ne', (Nat.cast_pos.mpr hN_ge1).ne']
      rwa [hrew] at h2
    have htot_le : (#Pset : ℝ) ≤ ((q : ℝ) / (q.totient : ℝ)) *
        ((N : ℝ) / ((1 / 2 : ℝ) * Real.log u + exc) + S_b) := by
      have hsp : (#Pset : ℝ) = (#Psmall : ℝ) + (#A : ℝ) := by rw [hA_card]; exact_mod_cast hPsplit
      linarith
    have hcore : (N : ℝ) / ((1 / 2 : ℝ) * Real.log u + exc) + S_b ≤ 2 * u / Real.log u := by
      have hu_pos : 0 < u := by linarith
      have h1 : (N : ℝ) * Real.log u + S_b * ((1 / 2 : ℝ) * Real.log u + exc) * Real.log u ≤
          2 * u * ((1 / 2 : ℝ) * Real.log u + exc) := by
        have hmul := mul_le_mul_of_nonneg_left hineq hu_pos.le
        have hrew : u * (Real.log u / u + (S_b / u) * ((1 / 2 : ℝ) * (Real.log u) ^ 2 +
          exc * Real.log u)) =
            Real.log u + S_b * ((1 / 2 : ℝ) * Real.log u + exc) * Real.log u := by
          field_simp [hu_pos.ne']
        rw [hrew] at hmul
        have hNu : (N : ℝ) * Real.log u ≤ (u + 1) * Real.log u :=
          mul_le_mul_of_nonneg_right hN_le_u1 hlogu_pos.le
        linarith
      rw [div_add' _ _ _ hD_pos.ne', div_le_div_iff₀ hD_pos hlogu_pos]; linarith
    have hfinal := mul_le_mul_of_nonneg_left hcore (div_nonneg hq_pos.le hφq_pos.le)
    have hrhs_eq : ((q : ℝ) / (q.totient : ℝ)) * (2 * u / Real.log u) =
        2 * y / ((q.totient : ℝ) * Real.log u) := by
      dsimp [u]; field_simp [hq_pos.ne', hφq_pos.ne', hlogu_pos.ne']
    linarith
  have hlog75 : Real.log (7 / 5 : ℝ) ≤ 71 / 210 := by
    have h1 := log_one_add_lt_trap (show (0 : ℝ) < 1 / 6 by norm_num)
    have h2 := log_one_add_lt_trap (show (0 : ℝ) < 1 / 5 by norm_num)
    norm_num at h1 h2
    have hrew : Real.log (7 / 5 : ℝ) = Real.log (7 / 6 : ℝ) + Real.log (6 / 5 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  have hlogQ_lb : (1 / 2 : ℝ) * Real.log u - 71 / 210 - 1 / (Real.sqrt (u / c) - 1) ≤
      Real.log (Q : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (u / c) := by linarith
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_sq : Real.log (Real.sqrt (u / c)) =
      (1 / 2 : ℝ) * Real.log u - Real.log (7 / 5 : ℝ) := by
      rw [Real.log_sqrt (by dsimp [c]; positivity),
        Real.log_div (by linarith) (by dsimp [c]; norm_num),
        show c = (7 / 5 : ℝ) ^ (2 : ℕ) by dsimp [c]; norm_num, Real.log_pow]
      push_cast; ring
    have hdiff : Real.log (Real.sqrt (u / c)) - Real.log (Q : ℝ) ≤ 1 / (Real.sqrt (u / c) - 1) := by
      rw [← Real.log_div hsq_pos.ne' hQ_pos.ne']
      calc Real.log (Real.sqrt (u / c) / (Q : ℝ))
          ≤ Real.sqrt (u / c) / (Q : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos hsq_pos hQ_pos)
        _ = (Real.sqrt (u / c) - (Q : ℝ)) / (Q : ℝ) := by rw [div_sub_one hQ_pos.ne']
        _ ≤ 1 / (Real.sqrt (u / c) - 1) :=
          div_le_div₀ (by norm_num) (by linarith) (by linarith) (by linarith)
    linarith
  set r : ℝ := c * (Q : ℝ) / (N : ℝ)
  have hr_le : r ≤ Real.sqrt (c / u) := by
    have h1 : c * (Q : ℝ) ≤ Real.sqrt (c * u) := by
      calc c * (Q : ℝ) ≤ c * Real.sqrt (u / c) :=
        mul_le_mul_of_nonneg_left hQ_le_sq (by dsimp [c]; norm_num)
        _ = Real.sqrt (c ^ 2) * Real.sqrt (u / c) := by rw [Real.sqrt_sq (by dsimp [c]; norm_num)]
        _ = Real.sqrt (c ^ 2 * (u / c)) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (c * u) := by congr 1; field_simp [show c ≠ 0 by dsimp [c]; norm_num]
    have h2 : Real.sqrt (c * u) / u = Real.sqrt (c / u) := by
      rw [Real.sqrt_div (by dsimp [c]; positivity), Real.sqrt_mul (by dsimp [c]; positivity)]
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt (by linarith)
      have hsqu0 : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr (by linarith : 0 < u)).ne'
      field_simp [hsqu0, (show u ≠ 0 by linarith)]; rw [hsq]
    calc r = c * (Q : ℝ) / (N : ℝ) := rfl
      _ ≤ Real.sqrt (c * u) / u := div_le_div₀ (Real.sqrt_nonneg _) h1 (by linarith) hN_gt_u.le
      _ = Real.sqrt (c / u) := h2
  have hlogQ_ub : Real.log (Q : ℝ) ≤ (1 / 2 : ℝ) * Real.log u := by
    have hQ_le_u : (Q : ℝ) ≤ Real.sqrt u := hQ_le_sq.trans (Real.sqrt_le_sqrt
      (div_le_self (by linarith) (by dsimp [c]; norm_num)))
    calc Real.log (Q : ℝ) ≤ Real.log (Real.sqrt u) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) hQ_le_u
      _ = (1 / 2 : ℝ) * Real.log u := by rw [Real.log_sqrt (by linarith)]; ring
  have hPs_gen : (#Psmall : ℝ) ≤ ((q : ℝ) / (q.totient : ℝ)) * (Real.sqrt (u / c) / 3 + 4) := by
    have hsub : Psmall ⊆ (Finset.Icc 1 Q).filter Nat.Prime := fun p hp ↦ by
      simp only [Psmall, Pset, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1.2.1.pos, hp.2⟩, hp.1.2.1⟩
    have h1 : (#Psmall : ℝ) ≤ Real.sqrt (u / c) / 3 + 4 :=
      ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (primes_le_Q_card_le Q)).trans
        (by linarith)
    exact h1.trans (le_mul_of_one_le_left (by positivity) hq_ratio_ge1)
  have hPs_52 : Q ≤ 52 → (#Psmall : ℝ) ≤ ((q : ℝ) / (q.totient : ℝ)) * 15 := fun hQ52 ↦ by
    have hsub : Psmall ⊆ (Finset.Icc 1 52).filter Nat.Prime := fun p hp ↦ by
      simp only [Psmall, Pset, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1.2.1.pos, hp.2.trans hQ52⟩, hp.1.2.1⟩
    have hle : (#Psmall : ℝ) ≤ 15 := by
      exact_mod_cast (Finset.card_le_card hsub).trans primes_le_52_card_le
    exact hle.trans (le_mul_of_one_le_left (by norm_num) hq_ratio_ge1)
  by_cases hQ500 : Q ≤ 500
  · exact ls_R1_branch hN_ge1 hQ_ge44 hQ500 hu hQ_le_sq hQ_gt_sq hr_le rfl hcQ2_le_N
      hlogQ_lb hlogQ_ub hq_ratio_ge1 hPs_gen hPs_52 hconclude
  · exact ls_R2_branch hN_ge1 (by omega) hu hQ_le_sq hr_le rfl hcQ2_le_N
      hlogQ_lb hlogQ_ub hPs_gen hconclude

/-- Sharp Montgomery–Vaughan Brun–Titchmarsh theorem for a coprime residue class `a` modulo `q`. -/
theorem montgomeryVaughan_brunTitchmarsh_isUnit {q : ℕ} (hq : 1 ≤ q) {a : ZMod q}
    (_ha : IsUnit a) {x y : ℝ} (hx : 0 ≤ x) (hyq : (q : ℝ) < y) :
    (LargeSieve.primeCountMod q a (x + y) : ℝ) - (LargeSieve.primeCountMod q a x : ℝ) ≤
      2 * y / ((q.totient : ℝ) * Real.log (y / (q : ℝ))) := by
  set u : ℝ := y / (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_pos : 0 < y := lt_trans hq_pos hyq
  have hu_gt1 : 1 < u := (one_lt_div hq_pos).mpr hyq
  have hφq_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu_gt1
  have hq_ratio_ge1 : (1 : ℝ) ≤ (q : ℝ) / (q.totient : ℝ) :=
    (one_le_div hφq_pos).mpr (Nat.cast_le.mpr (Nat.totient_le q))
  have hfrom_lin : ∀ (M C : ℝ),
      (LargeSieve.primeCountMod q a (x + y) : ℝ) - (LargeSieve.primeCountMod q a x : ℝ) ≤
        ((q : ℝ) / (q.totient : ℝ)) * (u / M + C) →
      (u / M + C) * Real.log u ≤ 2 * u →
      (LargeSieve.primeCountMod q a (x + y) : ℝ) - (LargeSieve.primeCountMod q a x : ℝ) ≤
        2 * y / ((q.totient : ℝ) * Real.log u) := fun M C hcnt hlin ↦ by
    have h1 : u / M + C ≤ 2 * u / Real.log u := (le_div_iff₀ hlogu_pos).mpr hlin
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hq_pos.le hφq_pos.le)
    have hrhs : ((q : ℝ) / (q.totient : ℝ)) * (2 * u / Real.log u) =
        2 * y / ((q.totient : ℝ) * Real.log u) := by
      dsimp [u]; field_simp [hq_pos.ne', hφq_pos.ne', hlogu_pos.ne']
    linarith
  by_cases h5 : u ≤ 5
  · refine hfrom_lin 1 1 ?_ (concave_two_sub_lin_log (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hu_gt1.le h5 (by simp) ?_)
    · have htriv := primeCountMod_diff_le_u_add_one hq a hx hy_pos
      have h1 : u / 1 + 1 = y / (q : ℝ) + 1 := by dsimp [u]; ring
      rw [h1]
      exact htriv.trans (le_mul_of_one_le_left (by positivity) hq_ratio_ge1)
    · have := log_le_pow_two_bound (by norm_num : (0 : ℝ) < 5) 2; norm_num at this; linarith
  · push Not at h5
    by_cases h15 : u ≤ 15
    · refine hfrom_lin 2 (5 / 2) ?_ (concave_two_sub_lin_log (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) h5.le h15 ?_ ?_)
      · have hblk := block_sieve_primeCountMod hq (a := a) hx hy_pos [2] (by simp) (by simp)
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              subst hp; decide)
        have hS : ([2] : List ℕ).toFinset = {2} := by ext x; simp
        have hM : ∏ p ∈ ([2] : List ℕ).toFinset, ((p : ℝ) / ((p : ℝ) - 1)) = 2 := by
          rw [hS]; norm_num
        have hP : ∏ p ∈ ([2] : List ℕ).toFinset, (p - 1) = 1 := by rw [hS]; simp
        rw [hM, hP] at hblk; simp only [List.length_cons, List.length_nil] at hblk
        exact hblk.trans (mul_le_mul_of_nonneg_left (by dsimp [u]; linarith)
          (div_nonneg hq_pos.le hφq_pos.le))
      · have := log_le_pow_two_bound (by norm_num : (0 : ℝ) < 5) 2; norm_num at this; linarith
      · have := log_le_pow_two_bound (by norm_num : (0 : ℝ) < 15) 4; norm_num at this; linarith
    · push Not at h15
      by_cases h280 : u ≤ 280
      · refine hfrom_lin 3 5 ?_ (concave_two_sub_lin_log (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) h15.le h280 ?_ ?_)
        · have hblk := block_sieve_primeCountMod hq (a := a) hx hy_pos [2, 3] (by simp) (by simp)
            (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl <;> decide)
          have hS : ([2, 3] : List ℕ).toFinset = {2, 3} := by ext x; simp
          have hM : ∏ p ∈ ([2, 3] : List ℕ).toFinset, ((p : ℝ) / ((p : ℝ) - 1)) = 3 := by
            rw [hS, Finset.prod_pair (by omega)]; norm_num
          have hP : ∏ p ∈ ([2, 3] : List ℕ).toFinset, (p - 1) = 2 := by
            rw [hS, Finset.prod_pair (by omega)]; rfl
          rw [hM, hP] at hblk; simp only [List.length_cons, List.length_nil] at hblk
          exact hblk.trans (mul_le_mul_of_nonneg_left (by dsimp [u]; linarith)
            (div_nonneg hq_pos.le hφq_pos.le))
        · have := log_le_pow_two_bound (by norm_num : (0 : ℝ) < 15) 4; norm_num at this; linarith
        · have := log_le_pow_two_bound (by norm_num : (0 : ℝ) < 280) 8; norm_num at this; linarith
      · push Not at h280
        by_cases h1250 : u ≤ 1250
        · refine hfrom_lin (15 / 4) 12 ?_ (concave_two_sub_lin_log (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) h280.le h1250 ?_ ?_)
          · have hblk := block_sieve_primeCountMod hq (a :=
            a) hx hy_pos [2, 3, 5] (by simp) (by simp)
              (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl | rfl <;> decide)
            have hS : ([2, 3, 5] : List ℕ).toFinset = {2, 3, 5} := by ext x; simp
            have hM : ∏ p ∈ ([2, 3, 5] : List ℕ).toFinset, ((p : ℝ) / ((p : ℝ) - 1)) = 15 / 4 := by
              rw [hS, Finset.prod_insert (by simp), Finset.prod_pair (by omega)]; norm_num
            have hP : ∏ p ∈ ([2, 3, 5] : List ℕ).toFinset, (p - 1) = 8 := by
              rw [hS, Finset.prod_insert (by simp), Finset.prod_pair (by omega)]; rfl
            rw [hM, hP] at hblk; simp only [List.length_cons, List.length_nil] at hblk
            exact hblk.trans (mul_le_mul_of_nonneg_left (by dsimp [u]; linarith)
              (div_nonneg hq_pos.le hφq_pos.le))
          · have := log_le_pow_two_bound (by norm_num : (0 : ℝ) < 280) 8; norm_num at this; linarith
          · have := log_le_pow_two_bound (by norm_num : (0 : ℝ) < 1250) 10
            norm_num at this; linarith
        · push Not at h1250
          by_cases h3800 : u ≤ 3800
          · refine hfrom_lin (35 / 8) 53 ?_ (concave_two_sub_lin_log (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) h1250.le h3800 ?_ ?_)
            · have hblk := block_sieve_primeCountMod hq (a := a) hx hy_pos [2, 3, 5, 7] (by simp)
                (by simp)
                (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with rfl | rfl | rfl | rfl <;> decide)
              have hS : ([2, 3, 5, 7] : List ℕ).toFinset = {2, 3, 5, 7} := by ext x; simp
              have hM : ∏ p ∈ ([2, 3, 5, 7] : List ℕ).toFinset, ((p : ℝ) / ((p : ℝ) - 1)) =
                35 / 8 := by
                rw [hS, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
                  Finset.prod_pair (by omega)]; norm_num
              have hP : ∏ p ∈ ([2, 3, 5, 7] : List ℕ).toFinset, (p - 1) = 48 := by
                rw [hS, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
                  Finset.prod_pair (by omega)]; rfl
              rw [hM, hP] at hblk; simp only [List.length_cons, List.length_nil] at hblk
              exact hblk.trans (mul_le_mul_of_nonneg_left (by dsimp [u]; linarith)
                (div_nonneg hq_pos.le hφq_pos.le))
            · have := log_le_pow_two_bound (by norm_num : (0 : ℝ) < 1250) 10
              norm_num at this; linarith
            · have := log_le_pow_two_bound (by norm_num : (0 : ℝ) < 3800) 12
              norm_num at this; linarith
          · push Not at h3800
            exact large_sieve_primeCountMod_bound hq hx hy_pos h3800.le

/-- Sharp Montgomery–Vaughan Brun–Titchmarsh theorem for every residue class `a : ZMod q`
and all real intervals `(x, x + y]` with `0 ≤ x` and `q < y`. -/
theorem montgomeryVaughan_brunTitchmarsh_twoOverPhi {q : ℕ} (hq : 1 ≤ q) (a : ZMod q)
    {x y : ℝ} (hx : 0 ≤ x) (hyq : (q : ℝ) < y) :
    (LargeSieve.primeCountMod q a (x + y) : ℝ) - (LargeSieve.primeCountMod q a x : ℝ) ≤
      2 * y / ((q.totient : ℝ) * Real.log (y / (q : ℝ))) := by
  by_cases ha : IsUnit a
  · exact montgomeryVaughan_brunTitchmarsh_isUnit hq ha hx hyq
  · have : NeZero q := ⟨by omega⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hy_pos : 0 < y := lt_trans hq_pos hyq
    have hφq_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    set u : ℝ := y / (q : ℝ)
    have hu_gt1 : 1 < u := (one_lt_div hq_pos).mpr hyq
    have hlogu_pos : 0 < Real.log u := Real.log_pos hu_gt1
    have hle1 : (LargeSieve.primeCountMod q a (x + y) : ℝ) - (LargeSieve.primeCountMod q a x : ℝ) ≤
      1 := by
      rw [primeCountMod_diff_eq_card hx hy_pos]
      have hcard : #((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (fun p ↦ Nat.Prime p ∧
        (p : ZMod q) = a)) ≤ 1 := by
        rw [Finset.card_le_one]
        intro p₁ hp₁ p₂ hp₂
        simp only [Finset.mem_filter] at hp₁ hp₂
        have hnot_cop : ¬ Nat.Coprime a.val q := fun hc ↦
          ha (by simpa using (ZMod.isUnit_iff_coprime a.val q).mpr hc)
        have hgcd_gt1 : 1 < Nat.gcd a.val q := by
          have hpos : 0 < Nat.gcd a.val q := Nat.gcd_pos_of_pos_right a.val (by omega)
          have hne : Nat.gcd a.val q ≠ 1 := hnot_cop
          omega
        have hdvd : ∀ p : ℕ, Nat.Prime p → (p : ZMod q) = a → p = Nat.gcd a.val q :=
          fun p hpr hpa ↦ by
          have hmod : p % q = a.val := by
            have h1 : (p : ZMod q) = (a.val : ZMod q) := by simpa using hpa
            have h2 := (ZMod.natCast_eq_natCast_iff' p a.val q).mp h1
            rwa [Nat.mod_eq_of_lt (ZMod.val_lt a)] at h2
          have hg_dvd_p : Nat.gcd a.val q ∣ p := by
            have h2 : Nat.gcd a.val q ∣ q * (p / q) + p % q :=
              dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a.val q) _)
                (hmod ▸ Nat.gcd_dvd_left a.val q)
            rwa [Nat.div_add_mod] at h2
          exact ((hpr.eq_one_or_self_of_dvd _ hg_dvd_p).resolve_left (by omega)).symm
        rw [hdvd p₁ hp₁.2.1 hp₁.2.2, hdvd p₂ hp₂.2.1 hp₂.2.2]
      exact_mod_cast hcard
    have hrhs_ge1 : (1 : ℝ) ≤ 2 * y / ((q.totient : ℝ) * Real.log u) := by
      have hlog_lt : Real.log u < u := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < u)]
      have hq_ge_φ : (q.totient : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.totient_le q)
      rw [le_div_iff₀ (mul_pos hφq_pos hlogu_pos)]
      have hu_y : (q : ℝ) * u = y := mul_div_cancel₀ y hq_pos.ne'
      have hprod : (q.totient : ℝ) * Real.log u ≤ (q : ℝ) * u :=
        mul_le_mul hq_ge_φ hlog_lt.le hlogu_pos.le hq_pos.le
      linarith
    linarith


/-- Non-vacuity witness for `montgomeryVaughan_brunTitchmarsh_twoOverPhi` at
`q = 3, a = 1, x = 0, y = 10`
(where `7` is the unique prime in `(0, 10]` congruent to `1 (mod 3)`). -/
theorem montgomeryVaughan_brunTitchmarsh_small_wit :
    (LargeSieve.primeCountMod 3 (1 : ZMod 3) (0 + 10) : ℝ) -
        (LargeSieve.primeCountMod 3 (1 : ZMod 3) 0 : ℝ) = 1 ∧
      (LargeSieve.primeCountMod 3 (1 : ZMod 3) (0 + 10) : ℝ) -
        (LargeSieve.primeCountMod 3 (1 : ZMod 3) 0 : ℝ) ≤
          2 * (10 : ℝ) / (((3 : ℕ).totient : ℝ) * Real.log ((10 : ℝ) / (3 : ℝ))) := by
  refine ⟨?_, montgomeryVaughan_brunTitchmarsh_twoOverPhi (q :=
    3) (by omega) 1 (by norm_num) (by norm_num)⟩
  rw [primeCountMod_diff_eq_card (by norm_num) (by norm_num)]
  have hfl0 : ⌊(0 : ℝ)⌋₊ = 0 := by norm_num
  have hfl10 : ⌊(0 : ℝ) + 10⌋₊ = 10 := by norm_num
  rw [hfl0, hfl10]
  have hset : (Finset.Ioc 0 10).filter (fun p ↦ Nat.Prime p ∧ (p : ZMod 3) = 1) = {7} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h0, h10⟩, hpr, hmod⟩
      have hmod3 : p % 3 = 1 := by
        have h1 : (p : ZMod 3) = ((1 : ℕ) : ZMod 3) := by simpa using hmod
        exact (ZMod.natCast_eq_natCast_iff' p 1 3).mp h1
      have hcases : p = 1 ∨ p = 4 ∨ p = 7 ∨ p = 10 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exfalso; exact Nat.not_prime_one hpr
      · exfalso; exact (by decide : ¬ Nat.Prime 4) hpr
      · rfl
      · exfalso; exact (by decide : ¬ Nat.Prime 10) hpr
    · rintro rfl; refine ⟨⟨by omega, by omega⟩, by decide, ?_⟩
      change ((7 : ℕ) : ZMod 3) = ((1 : ℕ) : ZMod 3)
      exact (ZMod.natCast_eq_natCast_iff' 7 1 3).mpr (by omega)
  rw [hset]; simp

end PaperLib.NumberTheory.LargeSieveSelbergPiltz

end
