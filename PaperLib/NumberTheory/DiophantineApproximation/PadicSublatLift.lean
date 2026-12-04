module

public import PaperLib.NumberTheory.DiophantineApproximation.LaurentLattice
public import PaperLib.NumberTheory.DiophantineApproximation.PadicHankelVal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.NumberTheory.DiophantineApproximation.LaurentAnalyticBound
import PaperLib.NumberTheory.DiophantineApproximation.PadicLogReduce
import PaperLib.NumberTheory.DiophantineApproximation.PadicSublatBase
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.NumberTheory.Padics.PadicValRat

/-!
# Two-Bucket Vanishing, Lifted-Triangle Moments, and Coset-Parallelogram Polynomial-Cap Bounds

Prime-to-$p$ Hensel root extraction in $1 + p^{\nu_p} \mathbb{Z}_{(p)}$, two-bucket grouped
polynomial determinant vanishing over $\mathbb{Q}$, exact lifted-triangle $L^2$ and Jensen-Stirling
factorial bounds, and the sublattice coset-parallelogram top-$N$ polynomial-cap $L^2$ moment bound.

## Main declarations

- `exists_prime_coprime_root_mod`: prime-to-$p$ $c$-th root modulo $p^K$ in $1 + p^{\nu_p}
  \mathbb{Z}_{(p)}$.
- `det_vanish_rat_two_bucket`: grouped row-degree vanishing of polynomial-perturbation determinants
  for $c_{\mathrm{ord}} \ge 1 / 3$.
- `sum_liftedTriSet_l2_eq`, `sum_liftedTriSet_l2_eq_ground`, `jensen_stirling_liftedTriSet`:
  lifted-triangle $L^2$ moment identity and Jensen-Stirling log-factorial bound.
- `sum_max_cap_latticeDiamond_le`, `sublattice_l2_moment_le_shift`: lattice-diamond polynomial-cap
  sum $\le \frac{1432}{9375} \frac{R^4}{a_1 a_2}$ and sublattice top-$N$ $L^2$ moment bound.
-/

@[expose] public section

open Polynomial Finset
open scoped Matrix

namespace NumberTheory.DiophantineApproximation.PadicSublatLift

/-! ### 1. Prime-to-$p$ Root Extraction and Two-Bucket Determinant Vanishing -/

private theorem ne_zero_of_padicCongr_one_local {p ν : ℕ} (hp : p.Prime) (hν : 1 ≤ ν) {z : ℚ}
    (hz1 : PadicHankelVal.PadicCongr p ν z 1) : z ≠ 0 := fun h0 ↦ by
  have : Fact p.Prime := ⟨hp⟩
  rcases ((PadicHankelVal.padicCongr_def p ν z 1).mp hz1).2 with heq | hval
  · norm_num [h0] at heq
  · rw [h0, zero_sub, padicValRat.neg, padicValRat.one] at hval
    omega

/-- **Prime-to-$p$ Principal-Unit Root Modulo $p^K$**: for $\gcd(p, c) = 1$, $K \ge 1$, and
$z \in 1 + p^{\nu_p}\mathbb{Z}_{(p)}$, there exists $\theta \in 1 + p^{\nu_p}\mathbb{Z}_{(p)}$
satisfying $\theta^c \equiv z \pmod{p^K}$. -/
theorem exists_prime_coprime_root_mod {p c K : ℕ} (hp : p.Prime) (hK : 1 ≤ K)
    (hcop : Nat.Coprime p c) {z : ℚ} (hz : PadicHankelVal.IsPadicInt p z)
    (hz1 : PadicHankelVal.PadicCongr p (if p = 2 then 2 else 1) z 1) :
    ∃ θ : ℚ, PadicHankelVal.IsPadicInt p θ ∧
      PadicHankelVal.PadicCongr p (if p = 2 then 2 else 1) θ 1 ∧
      PadicHankelVal.PadicCongr p K (θ ^ c) z := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne z 1 with rfl | hz_ne1
  · exact ⟨1, PadicHankelVal.isPadicInt_one hp,
      PadicHankelVal.padicCongr_refl hp _ 1, by simpa using PadicHankelVal.padicCongr_refl hp K 1⟩
  · set ν : ℕ := if p = 2 then 2 else 1
    have hν : 1 ≤ ν := by
      dsimp only [ν]
      split_ifs
      · omega
      · omega
    have hz_ne := ne_zero_of_padicCongr_one_local hp hν hz1
    have hv_z1 : (ν : ℤ) ≤ padicValRat p (z - 1) :=
      ((PadicHankelVal.padicCongr_def p ν z 1).mp hz1).2.resolve_left hz_ne1
    have hv_z : padicValRat p z = 0 :=
      padicValRat.eq_zero_of_add_eq_one_of_pos (sub_add_cancel 1 z) (by
        rw [show 1 - z = -(z - 1) by ring, padicValRat.neg]
        omega)
    have hord_z : (if p = 2 then (2 : ℤ) else 1) ≤ padicValRat p (z - 1) := by
      have hcast : ((ν : ℕ) : ℤ) = if p = 2 then (2 : ℤ) else 1 := by
        dsimp only [ν]
        split_ifs
        · simp
        · simp
      rwa [← hcast]
    have hlte := (PadicLogReduce.padicValRat_pow_prime_pow_sub_one (k := K) (d₀ := 1) hp le_rfl
      hp.not_dvd_one hz_ne hv_z hz_ne1 hord_z).2
    rw [mul_one] at hlte
    have hzpK_int := hz.pow hp (p ^ K)
    have hzpK_1 : PadicHankelVal.PadicCongr p K (z ^ (p ^ K)) 1 :=
      (PadicHankelVal.padicCongr_def p K _ 1).mpr
        ⟨hzpK_int.sub hp (PadicHankelVal.isPadicInt_one hp), Or.inr (by omega)⟩
    let e : ℤ := Nat.gcdA c (p ^ K)
    let q_e : ℤ := -Nat.gcdB c (p ^ K)
    have hbez : (c : ℤ) * e = 1 + ((p ^ K : ℕ) : ℤ) * q_e := by
      have h := Nat.gcd_eq_gcd_ab c (p ^ K)
      rw [(hcop.symm.pow_right K).gcd_eq_one, Nat.cast_one] at h
      dsimp only [e, q_e]
      linarith
    let θ : ℚ := z ^ e
    have hθc_eq : θ ^ c = z * (z ^ (p ^ K)) ^ q_e := by
      dsimp only [θ]
      rw [← zpow_natCast (z ^ e) c, ← zpow_mul, mul_comm e (c : ℤ), hbez, zpow_add₀ hz_ne,
        zpow_one, ← zpow_natCast z (p ^ K), ← zpow_mul]
    have hrem1 := PadicHankelVal.padicCongr_zpow_one hp hK hzpK_int hzpK_1 q_e
    have hrem_int := PadicHankelVal.isPadicInt_zpow_of_padicCongr_one hp hK hzpK_int hzpK_1 q_e
    refine ⟨θ, PadicHankelVal.isPadicInt_zpow_of_padicCongr_one hp hν hz hz1 e,
      PadicHankelVal.padicCongr_zpow_one hp hν hz hz1 e, ?_⟩
    rw [hθc_eq]
    simpa only [mul_one] using (PadicHankelVal.padicCongr_refl hp K z).mul hp hz hrem_int hrem1

/-- **Two-Bucket Polynomial-Perturbation Determinant Vanishing**: if $\deg P_i \le d_i$,
$c_{\mathrm{ord}} \ge 1 / 3$, and $\sum_i d_i + c_{\mathrm{ord}} N \sum_i t_i <
\frac{1 + 2 c_{\mathrm{ord}} - c_{\mathrm{ord}}^2}{4} N^2 - \frac{N}{2}$, then
$\det_{i, j}(P_i(x_j) \delta_j^{t_i}) = 0$ in $\mathbb{Q}$. -/
theorem det_vanish_rat_two_bucket {N : ℕ} {P : Fin N → ℚ[X]} {d_row : Fin N → ℕ}
    (hd : ∀ i, (P i).natDegree ≤ d_row i) (x δ : Fin N → ℚ) (t_vec : Fin N → ℕ) {c_ord : ℝ}
    (hc : 1 / 3 ≤ c_ord)
    (hord : (∑ i : Fin N, (d_row i : ℝ)) + c_ord * (N : ℝ) * (∑ i : Fin N, (t_vec i : ℝ)) <
      (1 + 2 * c_ord - c_ord ^ 2) / 4 * (N : ℝ) ^ 2 - (N : ℝ) / 2) :
    (Matrix.of fun i j : Fin N ↦ (P i).eval (x j) * (δ j) ^ (t_vec i)).det = 0 := by
  classical
  let φ : ℚ →+* ℂ := algebraMap ℚ ℂ
  let PC : Fin N → ℂ[X] := fun i ↦ (P i).map φ
  let MC : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i j : Fin N ↦ (PC i).eval (φ (x j)) * (φ (δ j)) ^ (t_vec i)
  suffices hC : MC.det = 0 by
    apply φ.injective
    rw [map_zero, RingHom.map_det]
    refine (congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)).trans hC
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, MC, PC]
    congr 1
    rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map]
  by_contra hdet
  have hli_rows : LinearIndependent ℂ (fun i : Fin N ↦ MC i) :=
    Fintype.linearIndependent_iff.mpr fun v hv ↦ fun i ↦ congr_fun (by
      by_contra hne
      exact hdet (Matrix.exists_vecMul_eq_zero_iff.mp ⟨v, hne,
        funext fun j ↦ by simpa [Matrix.vecMul, dotProduct] using congr_fun hv j⟩)) i
  have hgroup : ∀ t ∈ Finset.univ.image t_vec,
      (Finset.univ.filter fun i : Fin N ↦ t_vec i = t).card *
        ((Finset.univ.filter fun i : Fin N ↦ t_vec i = t).card - 1) ≤
      2 * ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ t_vec i = t, d_row i := fun t _ ↦ by
    set G : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ t_vec i = t
    let eG : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
    let pG : Fin G.card → ℂ[X] := fun u ↦ PC (eG u).1
    have hpG_li : LinearIndependent ℂ pG := Fintype.linearIndependent_iff.mpr fun coeff hcoeff ↦ by
      let v : Fin N → ℂ := fun i ↦ if h : i ∈ G then coeff (eG.symm ⟨i, h⟩) else 0
      have hv_sum : ∑ i : Fin N, v i • MC i = 0 := funext fun j ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, MC, Matrix.of_apply]
        have hfilt : ∑ i : Fin N, v i * ((PC i).eval (φ (x j)) * (φ (δ j)) ^ (t_vec i)) =
            ∑ i ∈ G, v i * ((PC i).eval (φ (x j)) * (φ (δ j)) ^ t) := by
          rw [← Finset.sum_subset (Finset.subset_univ G)]
          · exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
          · exact fun i _ hi ↦ by simp [v, hi]
        have hstep : ∑ i ∈ G, v i * ((PC i).eval (φ (x j)) * (φ (δ j)) ^ t) =
            (φ (δ j)) ^ t * ∑ u : Fin G.card, coeff u * (pG u).eval (φ (x j)) := by
          rw [Finset.mul_sum, ← Finset.sum_coe_sort G, ← Equiv.sum_comp eG]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hvu : v (eG u).1 = coeff u := by
            simp only [v, (eG u).2, ↓reduceDIte, Subtype.eta, Equiv.symm_apply_apply]
          rw [hvu]
          dsimp only [pG]
          ring
        have heval0 : ∑ u : Fin G.card, coeff u * (pG u).eval (φ (x j)) = 0 := by
          have h := congr_arg (Polynomial.evalRingHom (φ (x j))) hcoeff
          rw [map_sum, map_zero] at h
          simpa only [Polynomial.smul_eq_C_mul, map_mul, Polynomial.coe_evalRingHom,
            Polynomial.eval_C] using h
        rw [hfilt, hstep, heval0, mul_zero]
      have hv0 := Fintype.linearIndependent_iff.mp hli_rows v hv_sum
      intro u
      have hu := hv0 (eG u).1
      simpa only [v, (eG u).2, ↓reduceDIte, Subtype.eta, Equiv.symm_apply_apply] using hu
    refine (LaurentAnalytic.sum_natDegree_ge_choose_two_of_linearIndependent hpG_li).trans
      (Nat.mul_le_mul_left 2 ((Finset.sum_le_sum fun u _ ↦ ?_).trans_eq
        ((Equiv.sum_comp eG (fun i : ↥G ↦ d_row i.1)).trans (Finset.sum_coe_sort G d_row))))
    dsimp only [pG, PC]
    rw [Polynomial.natDegree_map_eq_of_injective φ.injective]
    exact hd (eG u).1
  have hsum_groups : ∑ t ∈ Finset.univ.image t_vec,
      ((Finset.univ.filter fun i : Fin N ↦ t_vec i = t).card : ℝ) *
        (((Finset.univ.filter fun i : Fin N ↦ t_vec i = t).card : ℝ) - 1) / 2 ≤
      ∑ i : Fin N, (d_row i : ℝ) := by
    have hle : ∑ t ∈ Finset.univ.image t_vec,
        ((Finset.univ.filter fun i : Fin N ↦ t_vec i = t).card : ℝ) *
          (((Finset.univ.filter fun i : Fin N ↦ t_vec i = t).card : ℝ) - 1) / 2 ≤
        ∑ t ∈ Finset.univ.image t_vec,
          ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ t_vec i = t, (d_row i : ℝ) :=
      Finset.sum_le_sum fun t ht ↦ by
        have hnat := hgroup t ht
        rcases Nat.eq_zero_or_pos (Finset.univ.filter fun i : Fin N ↦ t_vec i = t).card with
          h0 | hp_c
        · rw [h0, Nat.cast_zero, zero_mul, zero_div]
          exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        · have hcast : (((Finset.univ.filter fun i : Fin N ↦ t_vec i = t).card : ℝ) *
              (((Finset.univ.filter fun i : Fin N ↦ t_vec i = t).card - 1 : ℕ) : ℝ)) ≤
              2 * ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ t_vec i = t, (d_row i : ℝ) := by
            exact_mod_cast hnat
          rw [Nat.cast_sub hp_c, Nat.cast_one] at hcast
          linarith
    rwa [Finset.sum_fiberwise_of_maps_to
      (fun i _ ↦ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)] at hle
  linarith [LaurentAnalytic.sum_choose_two_add_mul_ge t_vec hc]

/-! ### 2. Lifted-Triangle $L^2$ and Jensen-Stirling Moment Identities -/

/-- Exact closed form for the centered $L^2$ row moment $\sum_{(k, l) \in \mathcal{I}(M, q, c_0)}
(l - M)^2$. -/
theorem sum_liftedTriSet_l2_eq (M q c₀ : ℕ) :
    ∑ u ∈ LaurentZero.liftedTriSet M q c₀, ((u.2 : ℝ) - (M : ℝ)) ^ 2 =
      (q : ℝ) * (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1) / 6 +
        ((c₀ + 1 : ℕ) : ℝ) * (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 3 := by
  have hsums : (∑ n ∈ Finset.range M, (n : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2) ∧
      (∑ n ∈ Finset.range M, (n : ℝ) ^ 2 =
        (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6) ∧
      (∑ n ∈ Finset.range M, (n : ℝ) ^ 3 = (M : ℝ) ^ 2 * ((M : ℝ) - 1) ^ 2 / 4) := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih.1, ih.2.1, ih.2.2]
      push_cast
      exact ⟨by ring, by ring, by ring⟩
  have hbi : LaurentZero.liftedTriSet M q c₀ =
      (Finset.range (2 * M + 1)).biUnion fun l ↦
        (Finset.range (LaurentZero.liftedTriDeg M q c₀ l + 1)).image (fun k ↦ (k, l)) := by
    ext ⟨k, l⟩
    rw [LaurentZero.mem_liftedTriSet]
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hl, hk⟩
      exact ⟨l, by omega, k, by omega, rfl, rfl⟩
    · rintro ⟨_, hl, _, hk, rfl, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [hbi, Finset.sum_biUnion]
  · have hinner : ∀ l ∈ Finset.range (2 * M + 1),
        ∑ u ∈ (Finset.range (LaurentZero.liftedTriDeg M q c₀ l + 1)).image (fun k ↦ (k, l)),
          ((u.2 : ℝ) - (M : ℝ)) ^ 2 =
        ((q : ℝ) * ((min l (2 * M - l) : ℕ) : ℝ) + ((c₀ + 1 : ℕ) : ℝ)) *
          ((l : ℝ) - (M : ℝ)) ^ 2 := fun l _ ↦ by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, LaurentZero.liftedTriDeg_def]
      push_cast
      ring
    rw [Finset.sum_congr rfl hinner]
    let g : ℕ → ℝ := fun l ↦
      ((q : ℝ) * ((min l (2 * M - l) : ℕ) : ℝ) + ((c₀ + 1 : ℕ) : ℝ)) * ((l : ℝ) - (M : ℝ)) ^ 2
    change ∑ l ∈ Finset.range (2 * M + 1), g l = _
    rw [← Finset.sum_range_add_sum_Ico g (by omega : M ≤ 2 * M + 1),
      ← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩),
      show g M = 0 by simp [g], zero_add]
    have hbij : ∑ l ∈ (Finset.Ico M (2 * M + 1)).erase M, g l = ∑ j ∈ Finset.range M, g j :=
      Finset.sum_nbij' (fun l ↦ 2 * M - l) (fun j ↦ 2 * M - j)
        (fun l hl ↦ by
          simp only [Finset.mem_erase, Finset.mem_Ico] at hl
          exact Finset.mem_range.mpr (by omega))
        (fun j hj ↦ by
          rw [Finset.mem_range] at hj
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩)
        (fun l hl ↦ by
          simp only [Finset.mem_erase, Finset.mem_Ico] at hl
          omega)
        (fun j hj ↦ by
          rw [Finset.mem_range] at hj
          omega)
        (fun l hl ↦ by
          simp only [Finset.mem_erase, Finset.mem_Ico] at hl
          dsimp only [g]
          rw [show min (2 * M - l) (2 * M - (2 * M - l)) = min l (2 * M - l) by omega,
            Nat.cast_sub (by omega : l ≤ 2 * M), Nat.cast_mul, Nat.cast_two]
          ring)
    rw [hbij, ← two_mul]
    have hlow : ∀ l ∈ Finset.range M, g l =
        ((c₀ + 1 : ℕ) : ℝ) * (M : ℝ) ^ 2 +
          (((q : ℝ) * (M : ℝ) ^ 2 - 2 * ((c₀ + 1 : ℕ) : ℝ) * (M : ℝ)) * (l : ℝ) +
            ((((c₀ + 1 : ℕ) : ℝ) - 2 * (q : ℝ) * (M : ℝ)) * (l : ℝ) ^ 2 +
              (q : ℝ) * (l : ℝ) ^ 3)) := fun l hl ↦ by
      rw [Finset.mem_range] at hl
      dsimp only [g]
      rw [show min l (2 * M - l) = l by omega]
      ring
    rw [Finset.sum_congr rfl hlow, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsums.1, hsums.2.1, hsums.2.2]
    ring
  · intro l₁ _ l₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro p ⟨_, _, rfl⟩ ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).2.symm

/-- Ground evaluation of `sum_liftedTriSet_l2_eq` at $(M, q, c_0) = (1, 3, 1)$, giving $4$. -/
theorem sum_liftedTriSet_l2_eq_ground :
    ∑ u ∈ LaurentZero.liftedTriSet 1 3 1, ((u.2 : ℝ) - 1) ^ 2 = 4 := by
  have h := sum_liftedTriSet_l2_eq 1 3 1
  norm_num at h ⊢
  exact h

/-- **Jensen-Stirling Log-Factorial Lower Bound on $\mathcal{I}(M, q, c_0)$**: tangent-line
convexity of $x \mapsto x \log x - x$ at $B = S_k / S_{d_l}$ bounds $\sum_{(k, l) \in
\mathcal{I}(M, q, c_0)} \log(k!) \ge S_k (\log(S_k / S_{d_l}) - 1)$. -/
theorem jensen_stirling_liftedTriSet (M q : ℕ) {c₀ : ℕ} (hc₀ : 1 ≤ c₀) :
    let sum_dl : ℕ := ∑ l ∈ Finset.range (2 * M + 1), LaurentZero.liftedTriDeg M q c₀ l
    let sum_k : ℝ := ∑ u ∈ LaurentZero.liftedTriSet M q c₀, (u.1 : ℝ)
    sum_k * (Real.log (sum_k / (sum_dl : ℝ)) - 1) ≤
      ∑ u ∈ LaurentZero.liftedTriSet M q c₀, Real.log (u.1.factorial : ℝ) := by
  classical
  intro sum_dl sum_k
  have hstirling : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) ≤
      Real.log (k.factorial : ℝ) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => simp
    | succ m ih =>
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm2_pos hm1_pos)
      rw [Real.log_div hm2_pos.ne' hm1_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hm1_pos.le
      rw [show ((m + 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1) = 1 by
        field_simp [hm1_pos.ne']
        push_cast
        ring] at hmul
      rw [show m + 1 + 1 = m + 2 from rfl, Nat.factorial_succ (m + 1), Nat.cast_mul,
        Real.log_mul hm2_pos.ne' (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
      have hih := ih (by omega)
      push_cast at hih hmul ⊢
      linarith
  let S_pos := (LaurentZero.liftedTriSet M q c₀).filter fun u ↦ 1 ≤ u.1
  let S_zero := (LaurentZero.liftedTriSet M q c₀).filter fun u ↦ u.1 = 0
  have hpart : S_pos ∪ S_zero = LaurentZero.liftedTriSet M q c₀ := Finset.ext fun u ↦ by
    simp only [S_pos, S_zero, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hu ↦
      (Nat.eq_zero_or_pos u.1).elim (fun h0 ↦ Or.inr ⟨hu, h0⟩) (fun hp ↦ Or.inl ⟨hu, hp⟩)⟩
  have hdisj : Disjoint S_pos S_zero := Finset.disjoint_left.mpr fun u hp hz ↦ by
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hz).2
    omega
  have hzero_eq : S_zero = (Finset.range (2 * M + 1)).image (fun l ↦ (0, l)) := by
    ext ⟨k, l⟩
    simp only [S_zero, Finset.mem_filter, LaurentZero.mem_liftedTriSet, Finset.mem_image,
      Finset.mem_range, Prod.mk.injEq]
    exact ⟨fun ⟨⟨hl, _⟩, hk0⟩ ↦ ⟨l, by omega, hk0.symm, rfl⟩,
      fun ⟨_, hl, hk0, hl0⟩ ↦ ⟨⟨hl0 ▸ by omega, hk0 ▸ by omega⟩, hk0.symm⟩⟩
  have hcard_pos : S_pos.card = sum_dl := by
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hpart, hzero_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_range, LaurentZero.card_liftedTriSet] at htot
    have hlin : S_pos.card + (2 * M + 1) = sum_dl + (2 * M + 1) := by
      dsimp only [sum_dl]
      rw [LaurentZero.sum_liftedTriDeg]
      linarith [htot]
    exact Nat.add_right_cancel hlin
  have hsum_dl_pos : 0 < sum_dl := by
    dsimp only [sum_dl]
    rw [LaurentZero.sum_liftedTriDeg]
    nlinarith
  have hz0 : ∑ u ∈ S_zero, (u.1 : ℝ) = 0 := Finset.sum_eq_zero fun u hu ↦ by
    rw [(Finset.mem_filter.mp hu).2, Nat.cast_zero]
  have hsum_k_eq : ∑ u ∈ S_pos, (u.1 : ℝ) = sum_k := by
    dsimp only [sum_k]
    rw [← hpart, Finset.sum_union hdisj, hz0, add_zero]
  have h10_mem : (1, 0) ∈ S_pos := Finset.mem_filter.mpr
    ⟨LaurentZero.mem_liftedTriSet.mpr ⟨Nat.zero_le _, by
      rw [LaurentZero.liftedTriDeg_def]
      omega⟩, le_rfl⟩
  have hsum_k_pos : 0 < sum_k := by
    have h1 := Finset.single_le_sum (f := fun u : ℕ × ℕ ↦ (u.1 : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) h10_mem
    dsimp only at h1
    norm_num at h1
    linarith [hsum_k_eq, h1]
  let B : ℝ := sum_k / (sum_dl : ℝ)
  have hB_pos : 0 < B := div_pos hsum_k_pos (Nat.cast_pos.mpr hsum_dl_pos)
  have hsum_le := Finset.sum_le_sum fun u (hu : u ∈ S_pos) ↦
    show (u.1 : ℝ) * Real.log B - B ≤ Real.log (u.1.factorial : ℝ) by
      have hu1 : 1 ≤ u.1 := (Finset.mem_filter.mp hu).2
      have hu_pos : (0 : ℝ) < (u.1 : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hB_pos hu_pos)
      rw [Real.log_div hB_pos.ne' hu_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
      rw [show (u.1 : ℝ) * (B / (u.1 : ℝ) - 1) = B - (u.1 : ℝ) by field_simp [hu_pos.ne']] at hmul
      linarith [hstirling u.1 hu1]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_k_eq, Finset.sum_const, hcard_pos,
    nsmul_eq_mul, show sum_k * Real.log B - (sum_dl : ℝ) * B = sum_k * (Real.log B - 1) by
      dsimp only [B]
      field_simp [(Nat.cast_ne_zero.mpr hsum_dl_pos.ne' : (sum_dl : ℝ) ≠ 0)]] at hsum_le
  have hz_fac : ∑ u ∈ S_zero, Real.log (u.1.factorial : ℝ) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ by
      rw [(Finset.mem_filter.mp hu).2, Nat.factorial_zero, Nat.cast_one, Real.log_one]
  rw [← hpart, Finset.sum_union hdisj, hz_fac, add_zero]
  exact hsum_le

/-! ### 3. Polynomial-Cap Lattice-Diamond Sum and Coset-Parallelogram $L^2$ Moment Bound -/

private noncomputable def potCapLoS (R z : ℝ) : ℝ :=
  443 / 3750 * R ^ 4 * z - 8 / 25 * R ^ 3 * z ^ 2 + 619 / 1350 * R ^ 2 * z ^ 3 -
    1 / 3 * R * z ^ 4 + 10 / 81 * z ^ 5

private noncomputable def potCapHiS (R z : ℝ) : ℝ :=
  R * (161 / 3125 * R ^ 4 - 2 / 75 * R ^ 3 * z - 8 / 25 * R ^ 2 * z ^ 2 +
    2 / 3 * R * z ^ 3 - 1 / 3 * z ^ 4)

private noncomputable def potCapS (R z : ℝ) : ℝ :=
  if z ≤ 3 / 5 * R then potCapLoS R z else potCapHiS R z

private noncomputable def capLoS (R u w : ℝ) : ℝ :=
  R * (w ^ 3 - 3 * w * (9 / 25 * R ^ 2 - u ^ 2)) / 3 +
    50 / 81 * (9 / 25 * R ^ 2 - u ^ 2) * (9 / 25 * R ^ 2 - u ^ 2 + (27 / 50 * R) ^ 2)

private noncomputable def capHiS (R u w : ℝ) : ℝ :=
  R * ((u ^ 2 - 9 / 25 * R ^ 2) * w + w ^ 3 / 3)

private noncomputable def capInnerS (R u w : ℝ) : ℝ :=
  if u < 3 / 5 * R then capLoS R u w else capHiS R u w

private theorem potCapS_bounds {R z : ℝ} (hz : 0 ≤ z) (hzR : z ≤ R) :
    0 ≤ potCapS R z ∧ potCapS R z ≤ 358 / 9375 * R ^ 5 := by
  dsimp only [potCapS]
  split_ifs with hlo
  · let b : ℝ := 3 / 5 * R - z
    have hb : 0 ≤ b := by
      dsimp only [b]
      linarith
    have hR : R = 5 / 3 * (z + b) := by
      dsimp only [b]
      ring
    have hid1 : potCapLoS R z =
        (443 / 486) * z * b ^ 4 + (526 / 243) * z ^ 2 * b ^ 3 + (1117 / 486) * z ^ 3 * b ^ 2 +
          (290 / 243) * z ^ 4 * b + (22 / 81) * z ^ 5 := by
      dsimp only [potCapLoS]
      rw [hR]
      ring
    have hid2 : 358 / 9375 * R ^ 5 - potCapLoS R z =
        (358 / 729) * b ^ 5 + (2251 / 1458) * z * b ^ 4 + (2002 / 729) * z ^ 2 * b ^ 3 +
          (3809 / 1458) * z ^ 3 * b ^ 2 + (920 / 729) * z ^ 4 * b + (160 / 729) * z ^ 5 := by
      dsimp only [potCapLoS]
      rw [hR]
      ring
    refine ⟨hid1 ▸ by positivity, ?_⟩
    have hnn : 0 ≤ 358 / 9375 * R ^ 5 - potCapLoS R z := by
      rw [hid2]
      positivity
    linarith
  · let a : ℝ := z - 3 / 5 * R
    let b : ℝ := R - z
    have ha : 0 ≤ a := by
      dsimp only [a]
      linarith
    have hb : 0 ≤ b := by
      dsimp only [b]
      linarith
    have hR : R = 5 / 2 * (a + b) := by
      dsimp only [a, b]
      ring
    have hz_eq : z = 5 / 2 * a + 3 / 2 * b := by
      dsimp only [a, b]
      ring
    have hid1 : potCapHiS R z = (5 / 2 * (a + b)) *
        ((33 / 40) * b ^ 4 + (109 / 30) * a * b ^ 3 + (139 / 20) * a ^ 2 * b ^ 2 +
          (179 / 30) * a ^ 3 * b + (179 / 120) * a ^ 4) := by
      dsimp only [potCapHiS]
      rw [hR, hz_eq]
      ring
    have hid2 : 358 / 9375 * R ^ 5 - potCapHiS R z =
        (5 / 2 * (a + b)) * ((2 / 3) * b ^ 4 + (7 / 3) * a * b ^ 3 + 2 * a ^ 2 * b ^ 2) := by
      dsimp only [potCapHiS]
      rw [hR, hz_eq]
      ring
    refine ⟨hid1 ▸ by positivity, ?_⟩
    have hnn : 0 ≤ 358 / 9375 * R ^ 5 - potCapHiS R z := by
      rw [hid2]
      positivity
    linarith

private theorem potCapS_step_zero {R h : ℝ} (hR : 0 < R) (hh : 0 ≤ h) (hh_le : h ≤ 2 / 5 * R) :
    h * capInnerS R 0 (R - h) ≤ potCapS R h := by
  have hlo_h : h ≤ 3 / 5 * R := by linarith
  have h0_lt : (0 : ℝ) < 3 / 5 * R := by positivity
  simp only [potCapS, hlo_h, ↓reduceIte, capInnerS, h0_lt]
  let b : ℝ := 2 / 5 * R - h
  have hb : 0 ≤ b := by
    dsimp only [b]
    linarith
  have hid : potCapLoS R h - h * capLoS R 0 (R - h) =
      5 * h ^ 2 * b ^ 3 + (2509 / 216) * h ^ 3 * b ^ 2 + (889 / 108) * h ^ 4 * b +
        (1127 / 648) * h ^ 5 := by
    dsimp only [potCapLoS, capLoS]
    rw [show R = 5 / 2 * (h + b) by
      dsimp only [b]
      ring]
    ring
  have hnn : 0 ≤ potCapLoS R h - h * capLoS R 0 (R - h) := by
    rw [hid]
    positivity
  linarith

private theorem potCapS_step_pos {R u h : ℝ} (hh : 0 ≤ h) (hu : h ≤ u) (hw : 0 ≤ R - h - u) :
    2 * h * capInnerS R u (R - h - u) ≤ potCapS R (u + h) - potCapS R (u - h) := by
  by_cases h1 : u + h ≤ 3 / 5 * R
  · have h_umh : u - h ≤ 3 / 5 * R := by linarith
    rcases eq_or_lt_of_le hh with rfl | hh_pos
    · simp
    · have hu_lt : u < 3 / 5 * R := by linarith
      simp only [potCapS, h1, h_umh, ↓reduceIte, capInnerS, hu_lt]
      let t : ℝ := u - h
      let m : ℝ := 3 / 5 * R - (u + h)
      have ht : 0 ≤ t := by
        dsimp only [t]
        linarith
      have hm : 0 ≤ m := by
        dsimp only [m]
        linarith
      have hid : potCapLoS R (u + h) - potCapLoS R (u - h) - 2 * h * capLoS R u (R - h - u) =
          (160 / 27) * h ^ 2 * m ^ 3 + (5209 / 243) * h ^ 3 * m ^ 2 + (5176 / 243) * h ^ 4 * m +
            (1696 / 243) * h ^ 5 + (20 / 3) * t * h ^ 2 * m ^ 2 + (2588 / 243) * t * h ^ 3 * m +
            (1516 / 243) * t * h ^ 4 + (20 / 9) * t ^ 2 * h ^ 2 * m + (1219 / 243) * t ^ 2 * h ^ 3 +
            (40 / 27) * t ^ 3 * h ^ 2 := by
        dsimp only [potCapLoS, capLoS]
        rw [show R = 5 / 3 * (t + 2 * h + m) by
            dsimp only [t, m]
            ring,
          show u = t + h by
            dsimp only [t]
            ring]
        ring
      have hnn : 0 ≤ potCapLoS R (u + h) - potCapLoS R (u - h) - 2 * h * capLoS R u (R - h - u) :=
        by
          rw [hid]
          positivity
      linarith
  · push Not at h1
    have h_uph : ¬ (u + h ≤ 3 / 5 * R) := by linarith
    by_cases h2 : 3 / 5 * R < u - h
    · have h_umh : ¬ (u - h ≤ 3 / 5 * R) := by linarith
      have hu_nlt : ¬ (u < 3 / 5 * R) := by linarith
      simp only [potCapS, h_uph, h_umh, ↓reduceIte, capInnerS, hu_nlt]
      let a : ℝ := (u - h) - 3 / 5 * R
      let w : ℝ := R - (u + h)
      have ha : 0 ≤ a := by
        dsimp only [a]
        linarith
      have hw_nn : 0 ≤ w := by
        dsimp only [w]
        linarith
      have hid : potCapHiS R (u + h) - potCapHiS R (u - h) - 2 * h * capHiS R u (R - h - u) =
          (5 / 2 * (a + 2 * h + w)) *
            (2 * h ^ 2 * w ^ 2 + (22 / 3) * h ^ 3 * w + (32 / 3) * h ^ 4 + 6 * a * h ^ 2 * w +
              (56 / 3) * a * h ^ 3 + 8 * a ^ 2 * h ^ 2) := by
        dsimp only [potCapHiS, capHiS]
        rw [show R - h - u = w by
            dsimp only [w]
            ring,
          show R = 5 / 2 * (a + 2 * h + w) by
            dsimp only [a, w]
            ring,
          show u = 3 / 5 * (5 / 2 * (a + 2 * h + w)) + a + h by
            dsimp only [a, w]
            ring]
        ring
      have hnn : 0 ≤ potCapHiS R (u + h) - potCapHiS R (u - h) - 2 * h * capHiS R u (R - h - u) :=
        by
          rw [hid]
          positivity
      linarith
    · push Not at h2
      by_cases h3 : 3 / 5 * R ≤ u
      · have hu_nlt : ¬ (u < 3 / 5 * R) := not_lt.mpr h3
        simp only [potCapS, h_uph, h2, ↓reduceIte, capInnerS, hu_nlt]
        let p_v : ℝ := 3 / 5 * R - (u - h)
        let q_v : ℝ := u - 3 / 5 * R
        let w_v : ℝ := R - (u + h)
        have hp_nn : 0 ≤ p_v := by
          dsimp only [p_v]
          linarith
        have hq_nn : 0 ≤ q_v := by
          dsimp only [q_v]
          linarith
        have hw_nn : 0 ≤ w_v := by
          dsimp only [w_v]
          linarith
        have hid : potCapHiS R (u + h) - potCapLoS R (u - h) - 2 * h * capHiS R u (R - h - u) =
            5 * q_v ^ 2 * w_v ^ 3 + (85 / 3) * q_v ^ 3 * w_v ^ 2 + (190 / 3) * q_v ^ 4 * w_v +
              (160 / 3) * q_v ^ 5 + 10 * p_v * q_v * w_v ^ 3 + 65 * p_v * q_v ^ 2 * w_v ^ 2 +
              (475 / 3) * p_v * q_v ^ 3 * w_v + (440 / 3) * p_v * q_v ^ 4 +
              (107 / 16) * p_v ^ 2 * w_v ^ 3 + (441 / 8) * p_v ^ 2 * q_v * w_v ^ 2 +
              (601 / 4) * p_v ^ 2 * q_v ^ 2 * w_v + (307 / 2) * p_v ^ 2 * q_v ^ 3 +
              (6425 / 432) * p_v ^ 3 * w_v ^ 2 + (6965 / 108) * p_v ^ 3 * q_v * w_v +
              (8585 / 108) * p_v ^ 3 * q_v ^ 2 + (1501 / 144) * p_v ^ 4 * w_v +
              (1501 / 72) * p_v ^ 4 * q_v + (3061 / 1296) * p_v ^ 5 := by
          dsimp only [potCapHiS, potCapLoS, capHiS]
          rw [show R = 5 / 2 * (p_v + 2 * q_v + w_v) by
              dsimp only [p_v, q_v, w_v]
              ring,
            show h = p_v + q_v by
              dsimp only [p_v, q_v]
              ring,
            show u = 3 / 5 * (5 / 2 * (p_v + 2 * q_v + w_v)) + q_v by
              dsimp only [p_v, q_v, w_v]
              ring]
          ring
        have hnn : 0 ≤ potCapHiS R (u + h) - potCapLoS R (u - h) -
            2 * h * capHiS R u (R - h - u) := by
          rw [hid]
          positivity
        linarith
      · push Not at h3
        simp only [potCapS, h_uph, h2, ↓reduceIte, capInnerS, h3]
        let p_v : ℝ := u + h - 3 / 5 * R
        let q_v : ℝ := 3 / 5 * R - u
        let t_v : ℝ := u - h
        let w_v : ℝ := R - h - u
        have hp_nn : 0 ≤ p_v := by
          dsimp only [p_v]
          linarith
        have hq_nn : 0 ≤ q_v := by
          dsimp only [q_v]
          linarith
        have ht_nn : 0 ≤ t_v := by
          dsimp only [t_v]
          linarith
        have hw_nn : 0 ≤ w_v := hw
        rcases le_or_gt (3 * w_v) (4 * q_v) with hcone | hcone
        · let d_v : ℝ := 4 * q_v - 3 * w_v
          have hd_nn : 0 ≤ d_v := by
            dsimp only [d_v]
            linarith
          have hid : potCapHiS R (u + h) - potCapLoS R (u - h) - 2 * h * capLoS R u (R - h - u) =
              (5527 / 5184) * d_v ^ 5 + (7819 / 1728) * w_v * d_v ^ 4 +
                (5657 / 576) * w_v ^ 2 * d_v ^ 3 + (2267 / 192) * w_v ^ 3 * d_v ^ 2 +
                (113 / 16) * w_v ^ 4 * d_v + (53 / 32) * w_v ^ 5 +
                (68845 / 5184) * t_v * d_v ^ 4 + (17063 / 432) * t_v * w_v * d_v ^ 3 +
                (15227 / 288) * t_v * w_v ^ 2 * d_v ^ 2 + (593 / 16) * t_v * w_v ^ 3 * d_v +
                (677 / 64) * t_v * w_v ^ 4 + (112235 / 1728) * t_v ^ 2 * d_v ^ 3 +
                (78589 / 576) * t_v ^ 2 * w_v * d_v ^ 2 + (20057 / 192) * t_v ^ 2 * w_v ^ 2 * d_v +
                (1991 / 64) * t_v ^ 2 * w_v ^ 3 + (33029 / 216) * t_v ^ 3 * d_v ^ 2 +
                (22691 / 108) * t_v ^ 3 * w_v * d_v + (15761 / 216) * t_v ^ 3 * w_v ^ 2 +
                (4672 / 27) * t_v ^ 4 * d_v + (3214 / 27) * t_v ^ 4 * w_v +
                (6122 / 81) * t_v ^ 5 := by
            dsimp only [potCapHiS, potCapLoS, capLoS]
            rw [show R = (t_v + ((2 * t_v + d_v) + (3 * w_v + d_v) / 4)) +
                  ((2 * t_v + d_v) + (3 * w_v + d_v) / 4) + w_v by
                dsimp only [d_v, q_v, t_v, w_v]
                ring,
              show u = t_v + ((2 * t_v + d_v) + (3 * w_v + d_v) / 4) by
                dsimp only [d_v, q_v, t_v, w_v]
                ring,
              show h = (2 * t_v + d_v) + (3 * w_v + d_v) / 4 by
                dsimp only [d_v, q_v, t_v, w_v]
                ring]
            ring
          have hnn : 0 ≤ potCapHiS R (u + h) - potCapLoS R (u - h) -
              2 * h * capLoS R u (R - h - u) := by
            rw [hid]
            positivity
          linarith
        · let d_v : ℝ := 3 * w_v - 4 * q_v
          have hd_nn : 0 ≤ d_v := by
            dsimp only [d_v]
            linarith
          have hid : potCapHiS R (u + h) - potCapLoS R (u - h) - 2 * h * capLoS R u (R - h - u) =
              (5 / 27) * q_v ^ 2 * d_v ^ 3 + (1219 / 972) * q_v ^ 3 * d_v ^ 2 +
                (758 / 243) * q_v ^ 4 * d_v + (1696 / 243) * q_v ^ 5 +
                (10 / 27) * p_v * q_v * d_v ^ 3 + (1219 / 324) * p_v * q_v ^ 2 * d_v ^ 2 +
                (1565 / 162) * p_v * q_v ^ 3 * d_v + (1354 / 81) * p_v * q_v ^ 4 +
                (107 / 432) * p_v ^ 2 * d_v ^ 3 + (731 / 162) * p_v ^ 2 * q_v * d_v ^ 2 +
                (2599 / 162) * p_v ^ 2 * q_v ^ 2 * d_v + (1991 / 108) * p_v ^ 2 * q_v ^ 3 +
                (6425 / 3888) * p_v ^ 3 * d_v ^ 2 + (3103 / 243) * p_v ^ 3 * q_v * d_v +
                (15761 / 972) * p_v ^ 3 * q_v ^ 2 + (1501 / 432) * p_v ^ 4 * d_v +
                (1607 / 162) * p_v ^ 4 * q_v + (3061 / 1296) * p_v ^ 5 := by
            dsimp only [potCapHiS, potCapLoS, capLoS]
            rw [show R = ((p_v + d_v) / 2 + (p_v + q_v)) + (p_v + q_v) + (4 * q_v + d_v) / 3 by
                dsimp only [p_v, q_v, d_v, w_v]
                ring,
              show u = (p_v + d_v) / 2 + (p_v + q_v) by
                dsimp only [p_v, q_v, d_v, w_v]
                ring,
              show h = p_v + q_v by
                dsimp only [p_v, q_v]
                ring]
            ring
          have hnn : 0 ≤ potCapHiS R (u + h) - potCapLoS R (u - h) -
              2 * h * capLoS R u (R - h - u) := by
            rw [hid]
            positivity
          linarith

private theorem sum_Icc_telescope_local (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (f k - f (k - 1)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := Finset.ext fun k ↦ by
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
    ring

private theorem sum_Icc_neg_nat_split (f : ℕ → ℝ) (n : ℕ) :
    ∑ z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f z.natAbs = f 0 + 2 * ∑ k ∈ Finset.Icc 1 n, f k := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) :=
      Finset.ext fun z ↦ by
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
    have h2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := Finset.ext fun k ↦ by
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hm1 : (-((m + 1 : ℕ) : ℤ)) ∉ insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ)) :=
      by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
    have hm2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [h1, Finset.sum_insert hm1, Finset.sum_insert hm2, ih, h2, Finset.sum_insert (by simp)]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    ring

private theorem row_cap_sum_le {a₂ R T u w : ℝ} (ha₂ : 0 < a₂) (hR : 0 < R) (hu_nn : 0 ≤ u)
    (hu_T : u ≤ T) (hw_eq : w = T - u + a₂ / 2) :
    a₂ * R * (∑ s ∈ Finset.Icc (-(⌊(T - u) / a₂⌋₊ : ℤ)) (⌊(T - u) / a₂⌋₊ : ℤ),
      max (u ^ 2 + (a₂ * (s : ℝ)) ^ 2 - 9 / 25 * R ^ 2) 0) ≤
      2 * capInnerS R u w := by
  let S : ℕ := ⌊(T - u) / a₂⌋₊
  change a₂ * R * (∑ s ∈ Finset.Icc (-(S : ℤ)) (S : ℤ),
    max (u ^ 2 + (a₂ * (s : ℝ)) ^ 2 - 9 / 25 * R ^ 2) 0) ≤ 2 * capInnerS R u w
  have hS_le : a₂ * (S : ℝ) + a₂ / 2 ≤ w := by
    have hfl : (S : ℝ) * a₂ ≤ T - u :=
      (le_div_iff₀ ha₂).mp (Nat.floor_le (div_nonneg (by linarith) ha₂.le))
    rw [mul_comm] at hfl
    linarith
  have hsq_sum : ∑ s ∈ Finset.Icc 1 S, (s : ℝ) ^ 2 ≤ ((S : ℝ) + 1 / 2) ^ 3 / 3 := by
    have hsum_st := Finset.sum_le_sum fun s (hs : s ∈ Finset.Icc 1 S) ↦
      show (s : ℝ) ^ 2 ≤
          (((s : ℝ) + 1 / 2) ^ 3 / 3) - ((((s - 1 : ℕ) : ℝ) + 1 / 2) ^ 3 / 3) by
        rw [Nat.cast_sub (Finset.mem_Icc.mp hs).1, Nat.cast_one]
        nlinarith
    rw [sum_Icc_telescope_local (fun m ↦ ((m : ℝ) + 1 / 2) ^ 3 / 3) S, Nat.cast_zero] at hsum_st
    linarith
  have hnatAbs_abs : ∀ z : ℤ, (z.natAbs : ℝ) = |(z : ℝ)| := fun z ↦ by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have heven : (∑ s ∈ Finset.Icc (-(S : ℤ)) (S : ℤ),
      max (u ^ 2 + (a₂ * (s : ℝ)) ^ 2 - 9 / 25 * R ^ 2) 0) =
      max (u ^ 2 - 9 / 25 * R ^ 2) 0 +
        2 * ∑ m ∈ Finset.Icc 1 S, max (u ^ 2 + (a₂ * (m : ℝ)) ^ 2 - 9 / 25 * R ^ 2) 0 := by
    have hrew : ∀ s : ℤ, max (u ^ 2 + (a₂ * (s : ℝ)) ^ 2 - 9 / 25 * R ^ 2) 0 =
        max (u ^ 2 + (a₂ * (s.natAbs : ℝ)) ^ 2 - 9 / 25 * R ^ 2) 0 := fun s ↦ by
      rw [mul_pow, mul_pow, ← sq_abs (s : ℝ), ← hnatAbs_abs]
    simp_rw [hrew]
    have hsp := sum_Icc_neg_nat_split
      (fun m ↦ max (u ^ 2 + (a₂ * (m : ℝ)) ^ 2 - 9 / 25 * R ^ 2) 0) S
    rw [Nat.cast_zero, mul_zero, zero_pow two_ne_zero, add_zero] at hsp
    exact hsp
  rw [heven]
  by_cases hu_lt : u < 3 / 5 * R
  · simp only [capInnerS, hu_lt, ↓reduceIte, capLoS]
    have hy0_sq_pos : 0 < 9 / 25 * R ^ 2 - u ^ 2 := by nlinarith
    rw [max_eq_right (by linarith : u ^ 2 - 9 / 25 * R ^ 2 ≤ 0), zero_add]
    let y₀ : ℝ := Real.sqrt (9 / 25 * R ^ 2 - u ^ 2)
    have hy0_pos : 0 < y₀ := Real.sqrt_pos.mpr hy0_sq_pos
    have hy0_sq : y₀ ^ 2 = 9 / 25 * R ^ 2 - u ^ 2 := Real.sq_sqrt hy0_sq_pos.le
    have hamgm : R * (2 * y₀ ^ 3) / 3 ≤
        50 / 81 * (9 / 25 * R ^ 2 - u ^ 2) * (9 / 25 * R ^ 2 - u ^ 2 + (27 / 50 * R) ^ 2) := by
      rw [← hy0_sq]
      nlinarith [sq_nonneg (y₀ - 27 / 50 * R),
        mul_nonneg (sq_nonneg y₀) (sq_nonneg (y₀ - 27 / 50 * R))]
    rcases le_or_gt w y₀ with hw_le | hy0_lt_w
    · rw [Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        have ha2m_le : a₂ * (m : ℝ) ≤ y₀ := by
          nlinarith [show (m : ℝ) ≤ (S : ℝ) by exact_mod_cast hm.2]
        exact max_eq_right (by linarith [pow_le_pow_left₀ (by positivity) ha2m_le 2]),
        mul_zero, mul_zero]
      have hw_pos : 0 < w := by linarith
      have hpsi_min : 0 ≤ R * (w ^ 3 - 3 * w * y₀ ^ 2 + 2 * y₀ ^ 3) / 3 := by
        rw [show w ^ 3 - 3 * w * y₀ ^ 2 + 2 * y₀ ^ 3 = (w - y₀) ^ 2 * (w + 2 * y₀) by ring]
        positivity
      rw [← hy0_sq] at hamgm ⊢
      linarith
    · let ψ : ℝ → ℝ := fun t ↦ t ^ 3 / 3 - y₀ ^ 2 * t
      let τ : ℕ → ℝ := fun m ↦ max y₀ (a₂ * (m : ℝ) + a₂ / 2)
      have hψ_mono : ∀ {a b : ℝ}, y₀ ≤ a → a ≤ b → ψ a ≤ ψ b := fun {a b} ha hab ↦ by
        rw [← sub_nonneg, show ψ b - ψ a = (b - a) * ((b ^ 2 + b * a + a ^ 2) - 3 * y₀ ^ 2) / 3
          by
            dsimp only [ψ]
            ring]
        exact div_nonneg (mul_nonneg (by linarith)
          (by nlinarith [pow_le_pow_left₀ hy0_pos.le ha 2,
            pow_le_pow_left₀ hy0_pos.le (ha.trans hab) 2])) (by norm_num)
      have hψ_min : ∀ t : ℝ, 0 ≤ t → ψ y₀ ≤ ψ t := fun t ht ↦ by
        rw [← sub_nonneg, show ψ t - ψ y₀ = (t - y₀) ^ 2 * (t + 2 * y₀) / 3 by
          dsimp only [ψ]
          ring]
        positivity
      have htel := Finset.sum_le_sum fun m (hm : m ∈ Finset.Icc 1 S) ↦
        show a₂ * max (u ^ 2 + (a₂ * (m : ℝ)) ^ 2 - 9 / 25 * R ^ 2) 0 ≤
            ψ (τ m) - ψ (τ (m - 1)) by
          rw [Finset.mem_Icc] at hm
          have hm1_eq : a₂ * ((m - 1 : ℕ) : ℝ) + a₂ / 2 = a₂ * (m : ℝ) - a₂ / 2 := by
            rw [Nat.cast_sub hm.1, Nat.cast_one]
            ring
          rcases le_or_gt (a₂ * (m : ℝ)) y₀ with hle_y | hgt_y
          · rw [max_eq_right (by linarith [pow_le_pow_left₀ (by positivity) hle_y 2] :
              u ^ 2 + (a₂ * (m : ℝ)) ^ 2 - 9 / 25 * R ^ 2 ≤ 0), mul_zero]
            exact sub_nonneg.mpr
              (hψ_mono (le_max_left _ _) (max_le_max le_rfl (by linarith [hm1_eq])))
          · rw [max_eq_left (by
                linarith [pow_lt_pow_left₀ hgt_y hy0_pos.le (by norm_num : 2 ≠ 0)]),
              show u ^ 2 + (a₂ * (m : ℝ)) ^ 2 - 9 / 25 * R ^ 2 =
                (a₂ * (m : ℝ)) ^ 2 - y₀ ^ 2 by
                rw [hy0_sq]
                ring,
              show τ m = a₂ * (m : ℝ) + a₂ / 2 from max_eq_right (by linarith)]
            have hτm1_le : ψ (τ (m - 1)) ≤ ψ (a₂ * (m : ℝ) - a₂ / 2) := by
              dsimp only [τ]
              rw [hm1_eq]
              rcases le_total y₀ (a₂ * (m : ℝ) - a₂ / 2) with h1 | h1
              · rw [max_eq_right h1]
              · rw [max_eq_left h1]
                exact hψ_min _ (by nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm.1])
            have hmid_diff : ψ (a₂ * (m : ℝ) + a₂ / 2) - ψ (a₂ * (m : ℝ) - a₂ / 2) =
                a₂ * ((a₂ * (m : ℝ)) ^ 2 - y₀ ^ 2) + a₂ ^ 3 / 12 := by
              dsimp only [ψ]
              ring
            linarith [pow_pos ha₂ 3]
      rw [← Finset.mul_sum, sum_Icc_telescope_local (fun m ↦ ψ (τ m)) S] at htel
      have hψS : ψ (τ S) ≤ ψ w := hψ_mono (le_max_left _ _) (max_le hy0_lt_w.le hS_le)
      have hψ0 : ψ y₀ ≤ ψ (τ 0) := hψ_min (τ 0) (hy0_pos.le.trans (le_max_left _ _))
      have hψ_diff : R * (ψ w - ψ y₀) =
          R * (w ^ 3 - 3 * w * y₀ ^ 2) / 3 + R * (2 * y₀ ^ 3) / 3 := by
        dsimp only [ψ]
        ring
      rw [hy0_sq] at hψ_diff
      have hmulR := mul_le_mul_of_nonneg_left
        (htel.trans (by linarith : ψ (τ S) - ψ (τ 0) ≤ ψ w - ψ y₀)) hR.le
      nlinarith
  · simp only [capInnerS, hu_lt, ↓reduceIte, capHiS]
    push Not at hu_lt
    have hu_sq : 0 ≤ u ^ 2 - 9 / 25 * R ^ 2 := by
      linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 3 / 5 * R) hu_lt 2]
    rw [max_eq_left hu_sq, Finset.sum_congr rfl fun m (_ : m ∈ Finset.Icc 1 S) ↦
      show max (u ^ 2 + (a₂ * (m : ℝ)) ^ 2 - 9 / 25 * R ^ 2) 0 =
          (u ^ 2 - 9 / 25 * R ^ 2) + a₂ ^ 2 * (m : ℝ) ^ 2 by
        rw [max_eq_left (by nlinarith [sq_nonneg (a₂ * (m : ℝ))])]
        ring,
      Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, ← Finset.mul_sum]
    have h2S : a₂ * (2 * (S : ℝ) + 1) ≤ 2 * w := by linarith
    have hS_mul : a₂ * ((S : ℝ) + 1 / 2) ≤ w := by linarith
    have hcube : a₂ ^ 3 * ((S : ℝ) + 1 / 2) ^ 3 ≤ w ^ 3 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hS_mul 3
    have h1 := mul_le_mul_of_nonneg_left h2S hu_sq
    have h2 := mul_le_mul_of_nonneg_left hsq_sum (pow_pos ha₂ 3).le
    nlinarith

/-- **Polynomial-Cap Lattice-Diamond Sum Bound**: for $R = T + (a_1 + a_2)/2$, summing
$\max((a_1 q_1)^2 + (a_2 q_2)^2 - \frac{9}{25} R^2, 0)$ over $\Omega_T(a_1, a_2)$ never exceeds
$\frac{1432}{9375} \frac{R^4}{a_1 a_2}$. -/
theorem sum_max_cap_latticeDiamond_le {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hT : 0 ≤ T) :
    let R : ℝ := T + (a₁ + a₂) / 2
    ∑ q ∈ LaurentZero.latticeDiamond a₁ a₂ T,
      max ((a₁ * (q.1 : ℝ)) ^ 2 + (a₂ * (q.2 : ℝ)) ^ 2 - 9 / 25 * R ^ 2) 0 ≤
      1432 / 9375 * R ^ 4 / (a₁ * a₂) := by
  intro R
  have hR_pos : 0 < R := by
    dsimp only [R]
    linarith
  have hnatAbs_abs : ∀ z : ℤ, (z.natAbs : ℝ) = |(z : ℝ)| := fun z ↦ by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  let Rr : ℕ := ⌊T / a₁⌋₊
  set g_cap : ℤ × ℤ → ℝ := fun q ↦
    max ((a₁ * (q.1 : ℝ)) ^ 2 + (a₂ * (q.2 : ℝ)) ^ 2 - 9 / 25 * R ^ 2) 0
  let F_row : ℕ → ℝ := fun k ↦
    ∑ s ∈ Finset.Icc (-(⌊(T - a₁ * (k : ℝ)) / a₂⌋₊ : ℤ)) (⌊(T - a₁ * (k : ℝ)) / a₂⌋₊ : ℤ),
      max ((a₁ * (k : ℝ)) ^ 2 + (a₂ * (s : ℝ)) ^ 2 - 9 / 25 * R ^ 2) 0
  have hsub_diam : LaurentZero.latticeDiamond a₁ a₂ T ⊆
      (Finset.Icc (-(Rr : ℤ)) (Rr : ℤ)).biUnion fun r ↦
        (Finset.Icc (-((⌊(T - a₁ * |(r : ℝ)|) / a₂⌋₊ : ℕ) : ℤ))
          (⌊(T - a₁ * |(r : ℝ)|) / a₂⌋₊ : ℕ)).image fun s ↦ (r, s) := fun ⟨r, s⟩ hm ↦ by
    rw [LaurentZero.mem_latticeDiamond ha₁ ha₂] at hm
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Prod.mk.injEq, Rr]
    have hr_nat : r.natAbs ≤ ⌊T / a₁⌋₊ := (Nat.le_floor_iff (div_nonneg hT ha₁.le)).mpr
      ((hnatAbs_abs r).trans_le ((le_div_iff₀ ha₁).mpr
        (by linarith [mul_nonneg ha₂.le (abs_nonneg (s : ℝ))])))
    have hs_nat : s.natAbs ≤ ⌊(T - a₁ * |(r : ℝ)|) / a₂⌋₊ :=
      (Nat.le_floor_iff (div_nonneg
        (by linarith [mul_nonneg ha₂.le (abs_nonneg (s : ℝ))]) ha₂.le)).mpr
        ((hnatAbs_abs s).trans_le ((le_div_iff₀ ha₂).mpr (by linarith)))
    exact ⟨r, ⟨by omega, by omega⟩, s, ⟨by omega, by omega⟩, rfl, rfl⟩
  have hle_rows : ∑ q ∈ LaurentZero.latticeDiamond a₁ a₂ T, g_cap q ≤
      F_row 0 + 2 * ∑ k ∈ Finset.Icc 1 Rr, F_row k := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_diam fun _ _ _ ↦ le_max_right _ 0).trans ?_
    rw [Finset.sum_biUnion]
    · have hrow_eq : ∀ r ∈ Finset.Icc (-(Rr : ℤ)) (Rr : ℤ),
          ∑ q ∈ (Finset.Icc (-((⌊(T - a₁ * |(r : ℝ)|) / a₂⌋₊ : ℕ) : ℤ))
              (⌊(T - a₁ * |(r : ℝ)|) / a₂⌋₊ : ℕ)).image (fun s ↦ (r, s)), g_cap q =
            F_row r.natAbs := fun r _ ↦ by
        dsimp only [F_row]
        rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2), ← hnatAbs_abs r]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [g_cap]
        rw [mul_pow, mul_pow, mul_pow, ← sq_abs (r : ℝ), ← hnatAbs_abs]
      rw [Finset.sum_congr rfl hrow_eq, sum_Icc_neg_nat_split F_row Rr]
    · intro r₁ _ r₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
      rintro p ⟨_, _, rfl⟩ ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have h0_bound : (a₁ * a₂ * R) * F_row 0 ≤ 4 * potCapS R (a₁ / 2) := by
    rcases le_or_gt (a₁ / 2) (2 / 5 * R) with hh_lo | hh_hi
    · have hw0 : R - a₁ / 2 = T - 0 + a₂ / 2 := by
        dsimp only [R]
        ring
      have hb0 := mul_le_mul_of_nonneg_left
        (row_cap_sum_le ha₂ hR_pos le_rfl hT hw0) ha₁.le
      have h0_eq : F_row 0 = ∑ s ∈ Finset.Icc (-(⌊(T - 0) / a₂⌋₊ : ℤ)) (⌊(T - 0) / a₂⌋₊ : ℤ),
          max (0 ^ 2 + (a₂ * (s : ℝ)) ^ 2 - 9 / 25 * R ^ 2) 0 := by
        dsimp only [F_row]
        simp only [Nat.cast_zero, mul_zero]
      rw [← h0_eq] at hb0
      have hst := potCapS_step_zero hR_pos (by positivity) hh_lo
      linarith
    · rw [show F_row 0 = 0 from Finset.sum_eq_zero fun s hs ↦ by
        rw [Finset.mem_Icc] at hs
        have hfl0 : ((⌊(T - a₁ * (0 : ℝ)) / a₂⌋₊ : ℕ) : ℝ) ≤ T / a₂ := by
          simpa using Nat.floor_le (div_nonneg hT ha₂.le)
        have hs_abs : |(s : ℝ)| ≤ ((⌊(T - a₁ * (0 : ℝ)) / a₂⌋₊ : ℕ) : ℝ) :=
          abs_le.mpr ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
        have ha2s_le : a₂ * |(s : ℝ)| ≤ 3 / 5 * R := by
          have h1 := (le_div_iff₀ ha₂).mp (hs_abs.trans hfl0)
          dsimp only [R] at hh_hi ⊢
          linarith
        have hsq : (a₂ * (s : ℝ)) ^ 2 ≤ (3 / 5 * R) ^ 2 := by
          rw [← sq_abs (a₂ * (s : ℝ)), abs_mul, abs_of_pos ha₂]
          exact pow_le_pow_left₀ (by positivity) ha2s_le 2
        exact max_eq_right (by nlinarith), mul_zero]
      exact mul_nonneg (by positivity) (potCapS_bounds (by positivity) (by
        dsimp only [R]
        linarith)).1
  have hsum_k := Finset.sum_le_sum fun k (hk : k ∈ Finset.Icc 1 Rr) ↦
    show (a₁ * a₂ * R) * (2 * F_row k) ≤
        4 * (potCapS R (a₁ * (k : ℝ) + a₁ / 2) - potCapS R (a₁ * ((k - 1 : ℕ) : ℝ) + a₁ / 2)) by
      rw [Finset.mem_Icc] at hk
      have ha1k_le : a₁ * (k : ℝ) ≤ T := by
        linarith [(le_div_iff₀ ha₁).mp
          ((Nat.cast_le.mpr hk.2).trans (Nat.floor_le (div_nonneg hT ha₁.le)))]
      have hwk : R - a₁ / 2 - a₁ * (k : ℝ) = T - a₁ * (k : ℝ) + a₂ / 2 := by
        dsimp only [R]
        ring
      have hb := mul_le_mul_of_nonneg_left
        (row_cap_sum_le ha₂ hR_pos (by positivity) ha1k_le hwk)
        (by positivity : 0 ≤ 2 * a₁)
      change (2 * a₁) * (a₂ * R * F_row k) ≤
        (2 * a₁) * (2 * capInnerS R (a₁ * (k : ℝ)) (R - a₁ / 2 - a₁ * (k : ℝ))) at hb
      rw [Nat.cast_sub hk.1, Nat.cast_one, show a₁ * ((k : ℝ) - 1) + a₁ / 2 =
        a₁ * (k : ℝ) - a₁ / 2 by ring]
      have hstep := potCapS_step_pos (R := R) (u := a₁ * (k : ℝ)) (h := a₁ / 2) (by positivity)
        (by nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk.1])
        (by
          dsimp only [R]
          linarith)
      linarith
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_Icc_telescope_local (fun k ↦ potCapS R (a₁ * (k : ℝ) + a₁ / 2)) Rr] at hsum_k
  simp only [Nat.cast_zero, mul_zero, zero_add] at hsum_k
  have htop_le : a₁ * (Rr : ℝ) + a₁ / 2 ≤ R := by
    dsimp only [R]
    linarith [(le_div_iff₀ ha₁).mp (Nat.floor_le (div_nonneg hT ha₁.le))]
  have hpot_top := (potCapS_bounds (by positivity) htop_le).2
  have hmul_tot : (a₁ * a₂ * R) * ∑ q ∈ LaurentZero.latticeDiamond a₁ a₂ T, g_cap q ≤
      4 * (358 / 9375 * R ^ 5) := by
    have hm := mul_le_mul_of_nonneg_left hle_rows (by positivity : 0 ≤ a₁ * a₂ * R)
    linarith [Finset.mul_sum (Finset.Icc 1 Rr) F_row (2 : ℝ)]
  rw [le_div_iff₀ (mul_pos ha₁ ha₂)]
  nlinarith

/-- **Sublattice Coset-Parallelogram Top-$N$ $L^2$ Moment Bound**: for $N$ distinct points of an
index-$d$ sublattice $L \le \mathbb{Z}^2$ inside $\Omega_T(a_1, a_2)$, their weighted squared
Euclidean sum is bounded by $\frac{9}{25} N R^2 + \frac{1432}{9375} \frac{R^4}{d a_1 a_2}$ with
$R = T + (a_1 + a_2)/2 + \mathrm{ch}$. -/
theorem sublattice_l2_moment_le_shift {N d : ℕ} (hd : 1 ≤ d) (L : AddSubgroup (ℤ × ℤ))
    (hcard : Nat.card ((ℤ × ℤ) ⧸ L) = d) {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hT : 0 ≤ T) {pts : Fin N → ℤ × ℤ} (hpts_inj : Function.Injective pts)
    (hpts_mem : ∀ j, pts j ∈ LaurentZero.latticeDiamond a₁ a₂ T) (hpts_L : ∀ j, pts j ∈ L) :
    let ch : ℝ := if d = 1 then 0 else (d : ℝ) * max a₁ a₂ / 2
    let R : ℝ := T + (a₁ + a₂) / 2 + ch
    ∑ j : Fin N, ((a₁ * ((pts j).1 : ℝ)) ^ 2 + (a₂ * ((pts j).2 : ℝ)) ^ 2) ≤
      9 / 25 * (N : ℝ) * R ^ 2 + 1432 / 9375 * R ^ 4 / ((d : ℝ) * a₁ * a₂) := by
  classical
  intro ch R
  obtain ⟨R_cos, e_cos, hR_card, hR_norm, he_mk⟩ :=
    PadicSublatBase.exists_centered_coset_finset_shift L hd hcard ha₁ ha₂
  have hR_sep : ∀ c₁ ∈ R_cos, ∀ c₂ ∈ R_cos, c₁ - c₂ ∈ L → c₁ = c₂ := fun c₁ hc₁ c₂ hc₂ hdiff ↦ by
    have hq : (QuotientAddGroup.mk c₁ : (ℤ × ℤ) ⧸ L) = QuotientAddGroup.mk c₂ := by
      rw [QuotientAddGroup.eq]
      have hneg := AddSubgroup.neg_mem L hdiff
      rwa [neg_sub, sub_eq_add_neg, add_comm] at hneg
    have h1 := he_mk (e_cos.symm ⟨c₁, hc₁⟩)
    have h2 := he_mk (e_cos.symm ⟨c₂, hc₂⟩)
    rw [Equiv.apply_symm_apply] at h1 h2
    have hsymm : e_cos.symm ⟨c₁, hc₁⟩ = e_cos.symm ⟨c₂, hc₂⟩ := h1.symm.trans (hq.trans h2)
    exact congrArg Subtype.val (e_cos.symm.injective hsymm)
  set f : ℤ × ℤ → ℝ := fun p ↦ (a₁ * (p.1 : ℝ)) ^ 2 + (a₂ * (p.2 : ℝ)) ^ 2 with hf_def
  let α_cap : ℝ := 9 / 25 * R ^ 2
  let Ω' : Finset (ℤ × ℤ) := LaurentZero.latticeDiamond a₁ a₂ (T + ch)
  let dom : Finset (Fin N × (ℤ × ℤ)) := Finset.univ ×ˢ R_cos
  have hmaps_pm : ∀ (sgn : ℤ), sgn ^ 2 = 1 →
      Set.MapsTo (fun jc : Fin N × (ℤ × ℤ) ↦ pts jc.1 + sgn • jc.2)
        (dom : Set (Fin N × (ℤ × ℤ))) (Ω' : Set (ℤ × ℤ)) ∧
      Set.InjOn (fun jc : Fin N × (ℤ × ℤ) ↦ pts jc.1 + sgn • jc.2)
        (dom : Set (Fin N × (ℤ × ℤ))) := fun sgn hsgn ↦ by
    have hsgn_abs : |(sgn : ℝ)| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
      (sq_abs (sgn : ℝ) ▸ by exact_mod_cast hsgn)
    refine ⟨fun jc hjc ↦ ?_, fun jc₁ hj₁ jc₂ hj₂ heq ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_product] at hjc
      rw [Finset.mem_coe, LaurentZero.mem_latticeDiamond ha₁ ha₂]
      have hp := (LaurentZero.mem_latticeDiamond ha₁ ha₂).mp (hpts_mem jc.1)
      have hc := hR_norm jc.2 hjc.2
      have ht1 : |((pts jc.1 + sgn • jc.2).1 : ℝ)| ≤ |((pts jc.1).1 : ℝ)| + |(jc.2.1 : ℝ)| := by
        simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Int.cast_add, Int.cast_mul, abs_mul,
          hsgn_abs, one_mul] using abs_add_le ((pts jc.1).1 : ℝ) ((sgn : ℝ) * (jc.2.1 : ℝ))
      have ht2 : |((pts jc.1 + sgn • jc.2).2 : ℝ)| ≤ |((pts jc.1).2 : ℝ)| + |(jc.2.2 : ℝ)| := by
        simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Int.cast_add, Int.cast_mul, abs_mul,
          hsgn_abs, one_mul] using abs_add_le ((pts jc.1).2 : ℝ) ((sgn : ℝ) * (jc.2.2 : ℝ))
      dsimp only [ch] at hc ⊢
      nlinarith
    · rw [Finset.mem_coe, Finset.mem_product] at hj₁ hj₂
      dsimp only at heq
      have hdiff_c : jc₁.2 - jc₂.2 = sgn • (pts jc₂.1 - pts jc₁.1) := Prod.ext
        (by
          have h1 := (Prod.mk.inj heq).1
          simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at h1 ⊢
          linear_combination sgn * h1 - (jc₁.2.1 - jc₂.2.1) * hsgn)
        (by
          have h2 := (Prod.mk.inj heq).2
          simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at h2 ⊢
          linear_combination sgn * h2 - (jc₁.2.2 - jc₂.2.2) * hsgn)
      have hc_eq : jc₁.2 = jc₂.2 := hR_sep jc₁.2 hj₁.2 jc₂.2 hj₂.2
        (hdiff_c ▸ AddSubgroup.zsmul_mem L (AddSubgroup.sub_mem L (hpts_L jc₂.1) (hpts_L jc₁.1)) _)
      rw [hc_eq] at heq
      exact Prod.ext (hpts_inj (add_right_cancel heq)) hc_eq
  have hsum_img : ∀ (g : Fin N × (ℤ × ℤ) → ℤ × ℤ),
      Set.MapsTo g (dom : Set (Fin N × (ℤ × ℤ))) (Ω' : Set (ℤ × ℤ)) →
      Set.InjOn g (dom : Set (Fin N × (ℤ × ℤ))) →
      ∑ jc ∈ dom, f (g jc) ≤ (d : ℝ) * (N : ℝ) * α_cap + ∑ q ∈ Ω', max (f q - α_cap) 0 :=
    fun g hmaps hinj ↦ by
      have h1 : ∑ jc ∈ dom, f (g jc) ≤ ∑ jc ∈ dom, (α_cap + max (f (g jc) - α_cap) 0) :=
        Finset.sum_le_sum fun jc _ ↦ by linarith [le_max_left (f (g jc) - α_cap) 0]
      have hrhs_split : ∑ jc ∈ dom, (α_cap + max (f (g jc) - α_cap) 0) =
          (d : ℝ) * (N : ℝ) * α_cap + ∑ q ∈ dom.image g, max (f q - α_cap) 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_product, Finset.card_univ,
          Fintype.card_fin, hR_card, nsmul_eq_mul, Nat.cast_mul, mul_comm (N : ℝ) (d : ℝ),
          Finset.sum_image (f := fun q ↦ max (f q - α_cap) 0) hinj]
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg
        (show dom.image g ⊆ Ω' from fun q hq ↦ by
          rcases Finset.mem_image.mp hq with ⟨jc, hjc, rfl⟩
          exact hmaps hjc)
        (f := fun q ↦ max (f q - α_cap) 0) fun _ _ _ ↦ le_max_right _ 0
      linarith
  have hpara : 2 * (d : ℝ) * ∑ j : Fin N, f (pts j) =
      (∑ jc ∈ dom, f (pts jc.1 + (1 : ℤ) • jc.2) + ∑ jc ∈ dom, f (pts jc.1 + (-1 : ℤ) • jc.2)) -
        2 * (N : ℝ) * ∑ c ∈ R_cos, f c := by
    have hid : ∀ jc : Fin N × (ℤ × ℤ),
        f (pts jc.1 + (1 : ℤ) • jc.2) + f (pts jc.1 + (-1 : ℤ) • jc.2) =
          2 * f (pts jc.1) + 2 * f jc.2 := fun jc ↦ by
      simp only [hf_def, one_smul, neg_smul, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
        Prod.snd_neg, Int.cast_add, Int.cast_neg]
      ring
    have hsum_2 : (∑ jc ∈ dom, f (pts jc.1 + (1 : ℤ) • jc.2) +
        ∑ jc ∈ dom, f (pts jc.1 + (-1 : ℤ) • jc.2)) =
        2 * (d : ℝ) * ∑ j : Fin N, f (pts j) + 2 * (N : ℝ) * ∑ c ∈ R_cos, f c := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun jc _ ↦ hid jc]
      dsimp only [dom]
      rw [Finset.sum_product]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hR_card, nsmul_eq_mul]
      rw [Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
      ring
    linarith
  have hcos_nn : 0 ≤ 2 * (N : ℝ) * ∑ c ∈ R_cos, f c :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ ↦ by
      rw [hf_def]
      positivity)
  obtain ⟨hm1, hi1⟩ := hmaps_pm 1 (by norm_num)
  obtain ⟨hm2, hi2⟩ := hmaps_pm (-1) (by norm_num)
  have hp := hsum_img _ hm1 hi1
  have hm := hsum_img _ hm2 hi2
  have hsum_both : 2 * (d : ℝ) * ∑ j : Fin N, f (pts j) ≤
      2 * (d : ℝ) * (N : ℝ) * α_cap + 2 * ∑ q ∈ Ω', max (f q - α_cap) 0 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_nn : 0 ≤ ch := by
    dsimp only [ch]
    split_ifs
    · exact le_rfl
    · have hmax : 0 ≤ max a₁ a₂ := ha₁.le.trans (le_max_left a₁ a₂)
      positivity
  have hcap_bd := sum_max_cap_latticeDiamond_le ha₁ ha₂ (add_nonneg hT hch_nn)
  have hR_eq : (T + ch) + (a₁ + a₂) / 2 = R := by
    dsimp only [R]
    ring
  rw [hR_eq] at hcap_bd
  change ∑ q ∈ Ω', max (f q - α_cap) 0 ≤ 1432 / 9375 * R ^ 4 / (a₁ * a₂) at hcap_bd
  change ∑ j : Fin N, f (pts j) ≤
    9 / 25 * (N : ℝ) * R ^ 2 + 1432 / 9375 * R ^ 4 / ((d : ℝ) * a₁ * a₂)
  have hdiv_d : 1432 / 9375 * R ^ 4 / ((d : ℝ) * a₁ * a₂) =
      (1 / (d : ℝ)) * (1432 / 9375 * R ^ 4 / (a₁ * a₂)) := by
    field_simp [hd_pos.ne', ha₁.ne', ha₂.ne']
  have hmul := mul_le_mul_of_nonneg_left hsum_both (by positivity : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)))
  have hlhs : (1 / (2 * (d : ℝ))) * (2 * (d : ℝ) * ∑ j : Fin N, f (pts j)) =
      ∑ j : Fin N, f (pts j) := by field_simp [hd_pos.ne']
  have hrhs : (1 / (2 * (d : ℝ))) *
      (2 * (d : ℝ) * (N : ℝ) * α_cap + 2 * ∑ q ∈ Ω', max (f q - α_cap) 0) =
      9 / 25 * (N : ℝ) * R ^ 2 + (1 / (d : ℝ)) * ∑ q ∈ Ω', max (f q - α_cap) 0 := by
    dsimp only [α_cap]
    field_simp [hd_pos.ne']
  have h2 := mul_le_mul_of_nonneg_left hcap_bd (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
  linarith

end NumberTheory.DiophantineApproximation.PadicSublatLift
