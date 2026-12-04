module

public import PaperLib.GroupTheory.ArithmeticHypergeometric.SymplecticElementary

import PaperLib.Topology.SurfaceMappingClass.SymplecticGeneration
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Transfer
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.ChevalleyRelations

/-!
# Symplectic Congruence Subgroups, Tits–Mennicke Finite Index, and Rational Conjugation Transfer

This module proves the Tits (1976) / Mennicke (1965) finite-index theorem for elementary
symplectic root subgroups in $\mathrm{Sp}_{2m}(\mathbb{Z})$ (`TauCeti.GLSymplecticFin m ℤ`) for
all ranks $m \ge 2$ and levels $N \ge 1$, together with the opposite Heisenberg parabolic radical
finite-index criterion and rational symplectic conjugation transfer to relative form-arithmeticity
`Matrix.GeneralLinearGroup.IsFormArithmetic`.

## Main declarations

- `TauCeti.GLSymplecticFin.finiteIndex_transvectionPowerSubgroup`,
  `TauCeti.GLSymplecticFin.finiteIndex_elementarySymplecticSubgroup`,
  `TauCeti.GLSymplecticFin.not_finiteIndex_elementarySymplecticSubgroup_zero`:
  finite index of $T_{2m}(M)$ and $E_{2m}(N)$ ($m \ge 2$, $M, N \ge 1$) and sharpness at $N = 0$.
- `TauCeti.GLSymplecticFin.posHeisenbergPowerSubgroup`,
  `TauCeti.GLSymplecticFin.negHeisenbergPowerSubgroup`,
  `TauCeti.GLSymplecticFin.elementarySymplecticSubgroup_le_sup_heisenbergPowerSubgroup`,
  `TauCeti.GLSymplecticFin.finiteIndex_sup_heisenbergPowerSubgroup`:
  opposite Heisenberg parabolic radical subgroups at level $N$ and finite index of their join.
- `Matrix.GeneralLinearGroup.isFormArithmetic_of_rat_conj_finiteIndex`:
  rational symplectic conjugation transfer of finite index to `IsFormArithmetic Q Γ`.
-/

public section

open Matrix Finset
open scoped commutatorElement Pointwise

namespace TauCeti.GLSymplecticFin

private lemma commutatorElement_mem {G : Type*} [Group G] {H : Subgroup G} {x y : G}
    (hx : x ∈ H) (hy : y ∈ H) : ⁅x, y⁆ ∈ H := by
  rw [commutatorElement_def]; exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)

private lemma mat_ext_single {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ y, A *ᵥ Pi.single y 1 = B *ᵥ Pi.single y 1) : A = B := by
  ext x y; simpa [mulVec_single_one] using congrFun (h y) x

private lemma exists_coprime_linear_comb {n M : ℕ} (hM : 2 ≤ M) {a b : ℤ} {c : Fin n → ℤ}
    (ha_mod : (M : ℤ) ∣ (a - 1))
    (hunim : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → (p : ℤ) ∣ b → ∃ k : Fin n, ¬ ((p : ℤ) ∣ c k)) :
    ∃ x : Fin n → ℤ, IsCoprime a (b + (M : ℤ) * ∑ k : Fin n, x k * c k) := by
  classical
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := Nat.le_of_dvd Nat.one_pos (Int.natCast_dvd_natCast.mp (by simpa using ha_mod)); omega
  set P : Finset ℕ := a.natAbs.primeFactors
  let Q : ℕ → ℤ := fun p ↦ ∏ q ∈ P.erase p, (q : ℤ)
  have hQ_ndvd : ∀ p ∈ P, ¬ ((p : ℤ) ∣ Q p) := fun p hp hdiv ↦ by
    have hpP := Nat.prime_of_mem_primeFactors hp
    have : ∀ s : Finset ℕ, p ∉ s → (∀ q ∈ s, q.Prime) → ¬ (p ∣ ∏ q ∈ s, q) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro _ _; simpa using hpP.not_dvd_one
      | insert q s hqs ih =>
        intro hps hqP hdvd; rw [Finset.prod_insert hqs] at hdvd
        rcases hpP.dvd_mul.mp hdvd with hpq | hps'
        · exact hps (((hqP q (Finset.mem_insert_self q s)).dvd_iff_eq hpP.ne_one).mp hpq ▸
            Finset.mem_insert_self q s)
        · exact ih (fun h ↦ hps (Finset.mem_insert_of_mem h))
            (fun r hr ↦ hqP r (Finset.mem_insert_of_mem hr)) hps'
    exact this (P.erase p) (Finset.notMem_erase p P)
      (fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2)
      (Int.natCast_dvd_natCast.mp (by simpa [Q] using hdiv))
  have hM_ndvd : ∀ p ∈ P, ¬ ((p : ℤ) ∣ (M : ℤ)) := fun p hp hdiv ↦
    (Nat.prime_of_mem_primeFactors hp).not_dvd_one (Int.natCast_dvd_natCast.mp (by
      simpa using dvd_sub (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
        (hdiv.trans ha_mod)))
  let choice : ℕ → Fin n → ℤ := fun p ↦
    if h : p ∈ P ∧ (p : ℤ) ∣ b then
      Pi.single (hunim p (Nat.prime_of_mem_primeFactors h.1)
        (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors h.1)) h.2).choose 1 else 0
  refine ⟨fun k ↦ ∑ p ∈ P, choice p k * Q p, ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  set y : ℤ := b + (M : ℤ) * ∑ k : Fin n, (∑ p ∈ P, choice p k * Q p) * c k
  by_contra hne
  set p : ℕ := (Int.gcd a y).minFac
  have hp_prime : p.Prime := Nat.minFac_prime hne
  have hpa : (p : ℤ) ∣ a :=
    (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_left a y)
  have hpy : (p : ℤ) ∣ y :=
    (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)).trans (Int.gcd_dvd_right a y)
  have hpP : p ∈ P :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, Int.natCast_dvd.mp hpa, Int.natAbs_ne_zero.mpr ha0⟩
  have hsum_eq : ∑ k : Fin n, (∑ q ∈ P, choice q k * Q q) * c k =
      ∑ q ∈ P, Q q * ∑ k : Fin n, choice q k * c k := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrest_dvd : (p : ℤ) ∣ ∑ q ∈ P.erase p, Q q * ∑ k : Fin n, choice q k * c k :=
    Finset.dvd_sum fun q hq ↦ dvd_mul_of_dvd_left
      (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1.symm, hpP⟩)) _
  have hp_main : (p : ℤ) ∣ b + (M : ℤ) * (Q p * ∑ k : Fin n, choice p k * c k) := by
    have hy_eq : y = b + (M : ℤ) * (Q p * ∑ k : Fin n, choice p k * c k) +
        (M : ℤ) * ∑ q ∈ P.erase p, Q q * ∑ k : Fin n, choice q k * c k := by
      dsimp [y]; rw [hsum_eq, ← Finset.add_sum_erase _ _ hpP, mul_add, add_assoc]
    rw [hy_eq] at hpy; exact (dvd_add_left (dvd_mul_of_dvd_right hrest_dvd _)).mp hpy
  by_cases hpb : (p : ℤ) ∣ b
  · set k₀ := (hunim p hp_prime hpa hpb).choose
    have hsum_ch : ∑ k : Fin n, choice p k * c k = c k₀ := by
      rw [show choice p = Pi.single k₀ 1 by simp [choice, hpP, hpb, k₀],
        Finset.sum_eq_single k₀] <;> simp +contextual [Pi.single_eq_of_ne]
    rw [hsum_ch] at hp_main
    have hpZ := Nat.prime_iff_prime_int.mp hp_prime
    rcases hpZ.dvd_or_dvd ((dvd_add_right hpb).mp hp_main) with h1 | h2
    · exact hM_ndvd p hpP h1
    · rcases hpZ.dvd_or_dvd h2 with h3 | h4
      · exact hQ_ndvd p hpP h3
      · exact (hunim p hp_prime hpa hpb).choose_spec h4
  · rw [show choice p = 0 by simp [choice, hpb]] at hp_main
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at hp_main
    exact hpb hp_main

private lemma diffShort_mulVec_inl {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℤ)
    (v : Fin (m + m) → ℤ) (k : Fin m) :
    (toMat (differenceShortRootUnit hij c) *ᵥ v) (inlIdx m k) =
      v (inlIdx m k) + if k = i then c * v (inlIdx m j) else 0 := by
  rw [differenceShortRootUnit_eq_symplecticTransvection]
  change (toMat (pairTransv (eVec m i) (fVec m j) c) *ᵥ v) (inlIdx m k) = _
  rw [pairTransv_mulVec (sympForm_eVec_fVec_of_ne hij), sympForm_fVec, sympForm_eVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVec_inl, fVec_inl, mul_zero, add_zero]
  split_ifs <;> ring

private lemma diffShort_mulVec_inr {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℤ)
    (v : Fin (m + m) → ℤ) (k : Fin m) :
    (toMat (differenceShortRootUnit hij c) *ᵥ v) (inrIdx m k) =
      v (inrIdx m k) - if k = j then c * v (inrIdx m i) else 0 := by
  rw [differenceShortRootUnit_eq_symplecticTransvection]
  change (toMat (pairTransv (eVec m i) (fVec m j) c) *ᵥ v) (inrIdx m k) = _
  rw [pairTransv_mulVec (sympForm_eVec_fVec_of_ne hij), sympForm_fVec, sympForm_eVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVec_inr, fVec_inr, mul_zero, add_zero]
  split_ifs <;> ring

private lemma negSumShort_mulVec_inl {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℤ)
    (v : Fin (m + m) → ℤ) (k : Fin m) :
    (toMat (negativeSumShortRootUnit hij c) *ᵥ v) (inlIdx m k) = v (inlIdx m k) := by
  rw [negativeSumShortRootUnit_eq_symplecticTransvection]
  change (toMat (pairTransv (fVec m i) (fVec m j) c) *ᵥ v) (inlIdx m k) = _
  rw [pairTransv_mulVec (sympForm_fVec_fVec i j)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fVec_inl, mul_zero, add_zero]

private lemma negSumShort_mulVec_inr {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℤ)
    (v : Fin (m + m) → ℤ) (k : Fin m) :
    (toMat (negativeSumShortRootUnit hij c) *ᵥ v) (inrIdx m k) =
      v (inrIdx m k) + (if k = i then c * v (inlIdx m j) else 0) +
        (if k = j then c * v (inlIdx m i) else 0) := by
  rw [negativeSumShortRootUnit_eq_symplecticTransvection]
  change (toMat (pairTransv (fVec m i) (fVec m j) c) *ᵥ v) (inrIdx m k) = _
  rw [pairTransv_mulVec (sympForm_fVec_fVec i j), sympForm_fVec, sympForm_fVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fVec_inr]
  split_ifs <;> ring

private lemma exists_elem_coprime_last {m M : ℕ} (hM : 2 ≤ M) {A : GLSymplecticFin (m + 1) ℤ}
    (hA : A ∈ symplecticCongruenceSubgroup (m + 1) M) :
    ∃ g ∈ elementarySymplecticSubgroup (m + 1) M,
      IsCoprime ((toMat (g * A) *ᵥ eVec (m + 1) (Fin.last m)) (inlIdx (m + 1) (Fin.last m)))
        ((toMat (g * A) *ᵥ eVec (m + 1) (Fin.last m)) (inrIdx (m + 1) (Fin.last m))) := by
  set L : Fin (m + 1) := Fin.last m
  set v : Fin ((m + 1) + (m + 1)) → ℤ := toMat A *ᵥ eVec (m + 1) L
  have ha_mod : (M : ℤ) ∣ (v (inlIdx (m + 1) L) - 1) := by
    have h := (mem_symplecticCongruenceSubgroup_iff_dvd.mp hA) (inlIdx (m + 1) L) (inlIdx (m + 1) L)
    rw [Matrix.one_apply_eq] at h; simpa [v, mulVec_single_one] using h
  have hunim_dot : (toMat A⁻¹) (inlIdx (m + 1) L) ⬝ᵥ v = 1 := by
    have hinv : toMat A⁻¹ *ᵥ v = eVec (m + 1) L := by
      rw [mulVec_mulVec, ← toMat_mul, inv_mul_cancel, toMat_one, one_mulVec]
    have h := congrFun hinv (inlIdx (m + 1) L)
    rwa [mulVec, eVec_inl, ite_eq_left rfl] at h
  let c : Fin (m + m) → ℤ := fun k ↦ match finSumFinEquiv.symm k with
    | Sum.inl i => v (inlIdx (m + 1) i.castSucc) | Sum.inr i => -v (inrIdx (m + 1) i.castSucc)
  have hc_inl : ∀ i : Fin m, c (inlIdx m i) = v (inlIdx (m + 1) i.castSucc) := fun i ↦ by
    dsimp only [c]; rw [finSumFinEquiv_symm_inlIdx]
  have hc_inr : ∀ i : Fin m, c (inrIdx m i) = -v (inrIdx (m + 1) i.castSucc) := fun i ↦ by
    dsimp only [c]; rw [finSumFinEquiv_symm_inrIdx]
  have hunim : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ v (inlIdx (m + 1) L) →
      (p : ℤ) ∣ v (inrIdx (m + 1) L) → ∃ k : Fin (m + m), ¬ ((p : ℤ) ∣ c k) := by
    intro p hp hpa hpb; by_contra! hall
    have hv_dvd : ∀ x, (p : ℤ) ∣ v x := fun x ↦ by
      obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective x <;>
        induction j using Fin.lastCases with
        | last => first | exact hpa | exact hpb
        | cast i => first
          | (have h := hall (inlIdx m i); rwa [hc_inl] at h)
          | (have h := hall (inrIdx m i); rw [hc_inr] at h; exact dvd_neg.mp h)
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by
      rw [Nat.cast_one, ← hunim_dot, dotProduct]
      exact Finset.dvd_sum fun x _ ↦ dvd_mul_of_dvd_right (hv_dvd x) _))
  obtain ⟨x, hx_cop⟩ := exists_coprime_linear_comb hM ha_mod hunim
  let s : Fin m → ℤ := fun i ↦ x (inlIdx m i); let t : Fin m → ℤ := fun i ↦ x (inrIdx m i)
  have hsum_x : ∑ k : Fin (m + m), x k * c k =
      ∑ i : Fin m, (s i * v (inlIdx (m + 1) i.castSucc) - t i * v (inrIdx (m + 1) i.castSucc)) := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, Finset.sum_sub_distrib]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by
        change x (inlIdx m i) * c (inlIdx m i) = _; rw [hc_inl]
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change x (inrIdx m i) * c (inrIdx m i) = _; rw [hc_inr]; ring
  have hstep1 : ∀ S : Finset (Fin m), ∃ h₁ ∈ elementarySymplecticSubgroup (m + 1) M,
      (toMat h₁ *ᵥ v) (inlIdx (m + 1) L) = v (inlIdx (m + 1) L) ∧
      (∀ i : Fin m, (toMat h₁ *ᵥ v) (inrIdx (m + 1) i.castSucc) = v (inrIdx (m + 1) i.castSucc)) ∧
      (∀ i : Fin m, (toMat h₁ *ᵥ v) (inlIdx (m + 1) i.castSucc) =
        v (inlIdx (m + 1) i.castSucc) + if i ∈ S then (M : ℤ) * t i * v (inlIdx (m + 1) L) else 0) ∧
      (toMat h₁ *ᵥ v) (inrIdx (m + 1) L) =
        v (inrIdx (m + 1) L) - (M : ℤ) * ∑ i ∈ S, t i * v (inrIdx (m + 1) i.castSucc) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp, fun _ ↦ by simp,
        fun _ ↦ by simp, by simp⟩
    | insert a S haS ih =>
      obtain ⟨h₁, hh₁_mem, hh₁_aL, hh₁_bi, hh₁_ai, hh₁_bL⟩ := ih
      let g := differenceShortRootUnit (Fin.castSucc_ne_last a) ((M : ℤ) * t a)
      have hact : toMat (g * h₁) *ᵥ v = toMat g *ᵥ (toMat h₁ *ᵥ v) := by
        rw [toMat_mul, ← mulVec_mulVec]
      refine ⟨g * h₁,
        mul_mem (differenceShortRootUnit_mem_elementarySymplecticSubgroup _ _) hh₁_mem,
        by rw [hact, diffShort_mulVec_inl, ite_eq_right (Fin.castSucc_ne_last a).symm,
             add_zero, hh₁_aL],
        fun i ↦ by rw [hact, diffShort_mulVec_inr, ite_eq_right (Fin.castSucc_ne_last i),
             sub_zero, hh₁_bi],
        fun i ↦ ?_,
        by rw [hact, diffShort_mulVec_inr, ite_eq_left rfl, hh₁_bL, hh₁_bi a,
             Finset.sum_insert haS]; ring⟩
      rw [hact, diffShort_mulVec_inl, hh₁_ai i, hh₁_aL]
      by_cases hia : i = a
      · subst hia
        rw [ite_eq_left rfl, ite_eq_right haS, ite_eq_left (Finset.mem_insert_self i S)]; ring
      · rw [ite_eq_right ((Fin.castSucc_injective m).ne hia), add_zero]
        simp only [Finset.mem_insert, hia, false_or]
  obtain ⟨h₁, hh₁_mem, hh₁_aL, _, hh₁_ai, hh₁_bL⟩ := hstep1 Finset.univ
  set w := toMat h₁ *ᵥ v
  have hstep2 : ∀ S : Finset (Fin m), ∃ h₂ ∈ elementarySymplecticSubgroup (m + 1) M,
      (toMat h₂ *ᵥ w) (inlIdx (m + 1) L) = w (inlIdx (m + 1) L) ∧
      (∀ i : Fin m, (toMat h₂ *ᵥ w) (inlIdx (m + 1) i.castSucc) = w (inlIdx (m + 1) i.castSucc)) ∧
      (toMat h₂ *ᵥ w) (inrIdx (m + 1) L) =
        w (inrIdx (m + 1) L) + (M : ℤ) * ∑ i ∈ S, s i * w (inlIdx (m + 1) i.castSucc) := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp, fun _ ↦ by simp,
        by simp⟩
    | insert a S haS ih =>
      obtain ⟨h₂, hh₂_mem, hh₂_aL, hh₂_ai, hh₂_bL⟩ := ih
      let g := negativeSumShortRootUnit (Fin.castSucc_ne_last a) ((M : ℤ) * s a)
      have hact : toMat (g * h₂) *ᵥ w = toMat g *ᵥ (toMat h₂ *ᵥ w) := by
        rw [toMat_mul, ← mulVec_mulVec]
      exact ⟨g * h₂,
        mul_mem (negativeSumShortRootUnit_mem_elementarySymplecticSubgroup _ _) hh₂_mem,
        by rw [hact, negSumShort_mulVec_inl, hh₂_aL],
        fun i ↦ by rw [hact, negSumShort_mulVec_inl, hh₂_ai],
        by rw [hact, negSumShort_mulVec_inr, ite_eq_right (Fin.castSucc_ne_last a).symm,
             ite_eq_left rfl, hh₂_bL, hh₂_ai a, Finset.sum_insert haS]; ring⟩
  obtain ⟨h₂, hh₂_mem, hh₂_aL, _, hh₂_bL⟩ := hstep2 Finset.univ
  refine ⟨h₂ * h₁, mul_mem hh₂_mem hh₁_mem, ?_⟩
  rw [show toMat (h₂ * h₁ * A) *ᵥ eVec (m + 1) L = toMat h₂ *ᵥ w by
    rw [toMat_mul, toMat_mul, ← mulVec_mulVec, ← mulVec_mulVec], hh₂_aL, hh₁_aL, hh₂_bL, hh₁_bL]
  have hsum_w : ∑ i : Fin m, s i * w (inlIdx (m + 1) i.castSucc) =
      ∑ i : Fin m, s i * v (inlIdx (m + 1) i.castSucc) +
        v (inlIdx (m + 1) L) * ∑ i : Fin m, s i * ((M : ℤ) * t i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show w (inlIdx (m + 1) i.castSucc) =
          v (inlIdx (m + 1) i.castSucc) + (M : ℤ) * t i * v (inlIdx (m + 1) L) by
        simpa using hh₁_ai i]; ring
  rw [hsum_w, show v (inrIdx (m + 1) L) -
      (M : ℤ) * ∑ i : Fin m, t i * v (inrIdx (m + 1) i.castSucc) +
      (M : ℤ) * (∑ i : Fin m, s i * v (inlIdx (m + 1) i.castSucc) +
        v (inlIdx (m + 1) L) * ∑ i : Fin m, s i * ((M : ℤ) * t i)) =
      (v (inrIdx (m + 1) L) + (M : ℤ) * ∑ k : Fin (m + m), x k * c k) +
        v (inlIdx (m + 1) L) * ((M : ℤ) * ∑ i : Fin m, s i * ((M : ℤ) * t i)) by
    rw [hsum_x, Finset.sum_sub_distrib]; ring]
  exact hx_cop.add_mul_left_right _

private lemma clear_coords_outside_last {m M : ℕ} (a₀ b₀ : ℤ)
    (v : Fin ((m + 1) + (m + 1)) → ℤ)
    (huv : sympForm (a₀ • eVec (m + 1) (Fin.last m) + b₀ • fVec (m + 1) (Fin.last m)) v = 1)
    (hdvd : ∀ i : Fin m, (M : ℤ) ∣ v (inlIdx (m + 1) i.castSucc) ∧
      (M : ℤ) ∣ v (inrIdx (m + 1) i.castSucc)) :
    ∃ h ∈ elementarySymplecticSubgroup (m + 1) M,
      toMat h *ᵥ (a₀ • eVec (m + 1) (Fin.last m) + b₀ • fVec (m + 1) (Fin.last m)) =
        a₀ • eVec (m + 1) (Fin.last m) + b₀ • fVec (m + 1) (Fin.last m) ∧
      ∀ i : Fin m, (toMat h *ᵥ v) (inlIdx (m + 1) i.castSucc) = 0 ∧
        (toMat h *ᵥ v) (inrIdx (m + 1) i.castSucc) = 0 := by
  set L : Fin (m + 1) := Fin.last m
  set u := a₀ • eVec (m + 1) L + b₀ • fVec (m + 1) L
  have hu_coord : ∀ i : Fin m, u (inlIdx (m + 1) i.castSucc) = 0 ∧
      u (inrIdx (m + 1) i.castSucc) = 0 := fun i ↦
    ⟨by simp only [u, L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVec_inl, fVec_inl,
          Fin.castSucc_ne_last, ↓reduceIte]; ring,
     by simp only [u, L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVec_inr, fVec_inr,
          Fin.castSucc_ne_last, ↓reduceIte]; ring⟩
  suffices ∀ S : Finset (Fin m), ∃ h ∈ elementarySymplecticSubgroup (m + 1) M, toMat h *ᵥ u = u ∧
      (∀ i ∈ S, (toMat h *ᵥ v) (inlIdx (m + 1) i.castSucc) = 0 ∧
        (toMat h *ᵥ v) (inrIdx (m + 1) i.castSucc) = 0) ∧
      (∀ i ∉ S, (toMat h *ᵥ v) (inlIdx (m + 1) i.castSucc) = v (inlIdx (m + 1) i.castSucc) ∧
        (toMat h *ᵥ v) (inrIdx (m + 1) i.castSucc) = v (inrIdx (m + 1) i.castSucc)) by
    obtain ⟨h, hm, hu, hin, _⟩ := this Finset.univ
    exact ⟨h, hm, hu, fun i ↦ hin i (Finset.mem_univ i)⟩
  intro S; classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp, fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ _ ↦ by simp⟩
  | insert a S haS ih =>
    obtain ⟨h, hh_mem, hh_u, hh_in, hh_out⟩ := ih
    set w := toMat h *ᵥ v
    obtain ⟨qa, hqa⟩ := (hh_out a haS).1.symm ▸ (hdvd a).1
    obtain ⟨qb, hqb⟩ := (hh_out a haS).2.symm ▸ (hdvd a).2
    have hu_ea : sympForm u (eVec (m + 1) a.castSucc) = 0 := by
      rw [sympForm_add_left, sympForm_smul_left, sympForm_smul_left, sympForm_eVec_eVec,
        sympForm_fVec_eVec_of_ne (Fin.castSucc_ne_last a).symm]; ring
    have hu_fa : sympForm u (fVec (m + 1) a.castSucc) = 0 := by
      rw [sympForm_add_left, sympForm_smul_left, sympForm_smul_left, sympForm_fVec_fVec,
        sympForm_eVec_fVec_of_ne (Fin.castSucc_ne_last a).symm]; ring
    let t1 := pairTransv u (eVec (m + 1) a.castSucc) ((M : ℤ) * (-qa))
    let t2 := pairTransv u (fVec (m + 1) a.castSucc) ((M : ℤ) * (-qb))
    have ht1_u : toMat t1 *ᵥ u = u := by
      rw [pairTransv_mulVec hu_ea, sympForm_symm_zero hu_ea, sympForm_self]; simp
    have ht2_u : toMat t2 *ᵥ u = u := by
      rw [pairTransv_mulVec hu_fa, sympForm_symm_zero hu_fa, sympForm_self]; simp
    have hu_w : sympForm u w = 1 := by rw [← hh_u, sympForm_toMat_mulVec, huv]
    have hu_w1 : sympForm u (toMat t1 *ᵥ w) = 1 := by rw [← ht1_u, sympForm_toMat_mulVec, hu_w]
    have heval : ∀ i : Fin m,
        (toMat (t2 * t1 * h) *ᵥ v) (inlIdx (m + 1) i.castSucc) =
          w (inlIdx (m + 1) i.castSucc) + (if i = a then (M : ℤ) * (-qa) else 0) ∧
        (toMat (t2 * t1 * h) *ᵥ v) (inrIdx (m + 1) i.castSucc) =
          w (inrIdx (m + 1) i.castSucc) + (if i = a then (M : ℤ) * (-qb) else 0) := fun i ↦ by
      rw [toMat_mul, toMat_mul, ← mulVec_mulVec, ← mulVec_mulVec, pairTransv_mulVec hu_fa, hu_w1,
        pairTransv_mulVec hu_ea, hu_w]
      refine ⟨?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hu_coord i).1, fVec_inl, eVec_inl,
          (Fin.castSucc_injective m).eq_iff]; split_ifs <;> ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hu_coord i).2, eVec_inr, fVec_inr,
          (Fin.castSucc_injective m).eq_iff]; split_ifs <;> ring
    refine ⟨t2 * t1 * h,
      mul_mem (mul_mem (pairTransv_plane_fVec_mem (Fin.castSucc_ne_last a).symm a₀ b₀ (-qb))
        (pairTransv_plane_eVec_mem (Fin.castSucc_ne_last a).symm a₀ b₀ (-qa))) hh_mem,
      by rw [toMat_mul, toMat_mul, ← mulVec_mulVec, ← mulVec_mulVec, hh_u, ht1_u, ht2_u], ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · rw [(heval i).1, (heval i).2, ite_eq_left rfl, ite_eq_left rfl, hqa, hqb]
        exact ⟨by ring, by ring⟩
      · have hia : i ≠ a := fun h ↦ haS (h ▸ hiS)
        rw [(heval i).1, (heval i).2, ite_eq_right hia, ite_eq_right hia, add_zero, add_zero]
        exact hh_in i hiS
    · intro i hi
      have hia : i ≠ a := fun h ↦ hi (h ▸ Finset.mem_insert_self a S)
      rw [(heval i).1, (heval i).2, ite_eq_right hia, ite_eq_right hia, add_zero, add_zero]
      exact hh_out i fun h ↦ hi (Finset.mem_insert_of_mem h)

private def ofSympMat {r : ℕ} (M : Matrix (Fin (r + r)) (Fin (r + r)) ℤ)
    (hM : Mᵀ * JFin r ℤ * M = JFin r ℤ) : GLSymplecticFin r ℤ :=
  have hleft : (-JFin r ℤ * Mᵀ * JFin r ℤ) * M = 1 := by
    calc (-JFin r ℤ * Mᵀ * JFin r ℤ) * M = (-JFin r ℤ) * (Mᵀ * JFin r ℤ * M) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hM, Matrix.neg_mul, JFin_mul_self, neg_neg]
  ⟨⟨M, -JFin r ℤ * Mᵀ * JFin r ℤ, mul_eq_one_comm.mp hleft, hleft⟩, mem_iff'.mpr hM⟩

private lemma block_decomp_of_preserve_last {m M : ℕ} {B : GLSymplecticFin (m + 1) ℤ}
    (hB : B ∈ symplecticCongruenceSubgroup (m + 1) M)
    (he : ∀ i : Fin m,
      (toMat B *ᵥ eVec (m + 1) (Fin.last m)) (inlIdx (m + 1) i.castSucc) = 0 ∧
      (toMat B *ᵥ eVec (m + 1) (Fin.last m)) (inrIdx (m + 1) i.castSucc) = 0)
    (hf : ∀ i : Fin m,
      (toMat B *ᵥ fVec (m + 1) (Fin.last m)) (inlIdx (m + 1) i.castSucc) = 0 ∧
      (toMat B *ᵥ fVec (m + 1) (Fin.last m)) (inrIdx (m + 1) i.castSucc) = 0) :
    ∃ (B₁ : GLSymplecticFin 1 ℤ) (B₀ : GLSymplecticFin m ℤ),
      B₁ ∈ symplecticCongruenceSubgroup 1 M ∧ B₀ ∈ symplecticCongruenceSubgroup m M ∧
      B = embedH (m + 1) (Fin.last m) B₁ * embedFin Fin.castSuccEmb B₀ := by
  let fL : Fin 1 ↪ Fin (m + 1) := ⟨fun _ ↦ Fin.last m, fun a b _ ↦ Subsingleton.elim a b⟩
  let fC : Fin m ↪ Fin (m + 1) := Fin.castSuccEmb
  have hBL_zero : ∀ (a : Fin (m + m)) (b : Fin (1 + 1)),
      toMat B (sumEmb fC a) (sumEmb fL b) = 0 := fun a b ↦ by
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective a <;>
      obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective b
    · rw [sumEmb_inl, sumEmb_inl, show fC i = i.castSucc from rfl, show fL j = Fin.last m from rfl]
      simpa only [mulVec_single_one, Matrix.col_apply] using (he i).1
    · rw [sumEmb_inl, sumEmb_inr, show fC i = i.castSucc from rfl, show fL j = Fin.last m from rfl]
      simpa only [mulVec_single_one, Matrix.col_apply] using (hf i).1
    · rw [sumEmb_inr, sumEmb_inl, show fC i = i.castSucc from rfl, show fL j = Fin.last m from rfl]
      simpa only [mulVec_single_one, Matrix.col_apply] using (he i).2
    · rw [sumEmb_inr, sumEmb_inr, show fC i = i.castSucc from rfl, show fL j = Fin.last m from rfl]
      simpa only [mulVec_single_one, Matrix.col_apply] using (hf i).2
  have hpart : ∀ x : Fin ((m + 1) + (m + 1)),
      x ∈ Set.range (sumEmb fC) ∨ x ∈ Set.range (sumEmb fL) := fun x ↦ by
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective x <;>
      induction j using Fin.lastCases with
      | last =>
        first | exact Or.inr ⟨inlIdx 1 0, sumEmb_inl fL 0⟩
              | exact Or.inr ⟨inrIdx 1 0, sumEmb_inr fL 0⟩
      | cast i =>
        first | exact Or.inl ⟨inlIdx m i, sumEmb_inl fC i⟩
              | exact Or.inl ⟨inrIdx m i, sumEmb_inr fC i⟩
  have hdisjS := range_sumEmb_disjoint (show Disjoint (Set.range fC) (Set.range fL) by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨_, h⟩; exact Fin.castSucc_ne_last i h.symm)
  let M₁ := (toMat B).submatrix (sumEmb fL) (sumEmb fL)
  have hB_liftL : ∀ b : Fin (1 + 1),
      toMat B *ᵥ Pi.single (sumEmb fL b) 1 = liftVec fL (M₁ *ᵥ Pi.single b 1) := fun b ↦ by
    ext x; rw [mulVec_single_one, Matrix.col_apply]
    rcases hpart x with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [hBL_zero a b, liftVec_notMem fL _ (Set.disjoint_left.mp hdisjS ⟨a, rfl⟩)]
    · rw [liftVec_emb, mulVec_single_one]; rfl
  have hM₁_symp : M₁ᵀ * JFin 1 ℤ * M₁ = JFin 1 ℤ := by
    ext a b; rw [← sympForm_eq_entry, ← sympForm_liftVec_liftVec fL, ← hB_liftL, ← hB_liftL,
      sympForm_toMat_mulVec, sympForm_single_single, JFin_sumEmb_sumEmb]
  let B₁ : GLSymplecticFin 1 ℤ := ofSympMat M₁ hM₁_symp
  have hsub_cong : ∀ {r} (f : Fin r ↪ Fin (m + 1)) (X : GLSymplecticFin (m + 1) ℤ),
      X ∈ symplecticCongruenceSubgroup (m + 1) M →
      ∀ (hS : ((toMat X).submatrix (sumEmb f) (sumEmb f))ᵀ * JFin r ℤ *
        ((toMat X).submatrix (sumEmb f) (sumEmb f)) = JFin r ℤ),
      ofSympMat ((toMat X).submatrix (sumEmb f) (sumEmb f)) hS ∈
        symplecticCongruenceSubgroup r M := fun f X hX hS ↦ by
    rw [mem_symplecticCongruenceSubgroup_iff_dvd]; intro a b
    simpa [ofSympMat, Matrix.one_apply, (sumEmb f).injective.eq_iff] using
      (mem_symplecticCongruenceSubgroup_iff_dvd.mp hX) (sumEmb f a) (sumEmb f b)
  have hB₁_cong : B₁ ∈ symplecticCongruenceSubgroup 1 M := hsub_cong fL B hB hM₁_symp
  let B' : GLSymplecticFin (m + 1) ℤ := (embedH (m + 1) (Fin.last m) B₁)⁻¹ * B
  have hB'_fixL : ∀ b : Fin (1 + 1),
      toMat B' *ᵥ Pi.single (sumEmb fL b) 1 = Pi.single (sumEmb fL b) 1 := fun b ↦ by
    have h1 : toMat B' *ᵥ Pi.single (sumEmb fL b) 1 =
        embedMat fL (toMat B₁⁻¹) *ᵥ (toMat B *ᵥ Pi.single (sumEmb fL b) 1) := by
      rw [toMat_mul, ← mulVec_mulVec,
        show (embedH (m + 1) (Fin.last m) B₁)⁻¹ = embedFin fL B₁⁻¹ from (map_inv _ _).symm,
        toMat_embedFin]
    rw [h1, hB_liftL, embedMat_mulVec_liftVec, mulVec_mulVec,
      show toMat B₁⁻¹ * M₁ = 1 from B₁.1.inv_mul, one_mulVec, liftVec_single]
  have hB'_presC : ∀ (a : Fin (m + m)) (b : Fin (1 + 1)),
      toMat B' (sumEmb fL b) (sumEmb fC a) = 0 := fun a b ↦ by
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective b <;> rw [Fin.eq_zero j]
    · have h := sympForm_toMat_mulVec B' (fVec (m + 1) (Fin.last m)) (Pi.single (sumEmb fC a) 1)
      have hfix : toMat B' *ᵥ fVec (m + 1) (Fin.last m) = fVec (m + 1) (Fin.last m) := by
        have h0 := hB'_fixL (inrIdx 1 0); rwa [sumEmb_inr] at h0
      have hne : inlIdx (m + 1) (Fin.last m) ≠ sumEmb fC a := fun h' ↦
        Set.disjoint_left.mp hdisjS ⟨a, h'.symm⟩ ⟨inlIdx 1 0, sumEmb_inl fL 0⟩
      rw [hfix, sympForm_fVec, sympForm_fVec, mulVec_single_one, Matrix.col_apply,
        Pi.single_eq_of_ne hne 1] at h
      rw [sumEmb_inl]; exact h
    · have h := sympForm_toMat_mulVec B' (eVec (m + 1) (Fin.last m)) (Pi.single (sumEmb fC a) 1)
      have hfix : toMat B' *ᵥ eVec (m + 1) (Fin.last m) = eVec (m + 1) (Fin.last m) := by
        have h0 := hB'_fixL (inlIdx 1 0); rwa [sumEmb_inl] at h0
      have hne : inrIdx (m + 1) (Fin.last m) ≠ sumEmb fC a := fun h' ↦
        Set.disjoint_left.mp hdisjS ⟨a, h'.symm⟩ ⟨inrIdx 1 0, sumEmb_inr fL 0⟩
      rw [hfix, sympForm_eVec, sympForm_eVec, mulVec_single_one, Matrix.col_apply,
        Pi.single_eq_of_ne hne 1, neg_zero, neg_eq_zero] at h
      rw [sumEmb_inr]; exact h
  let M₀ := (toMat B').submatrix (sumEmb fC) (sumEmb fC)
  have hB'_eq_embed : toMat B' = embedMat fC M₀ := mat_ext_single fun y ↦ by
    rcases hpart y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [← liftVec_single, embedMat_mulVec_liftVec, liftVec_single]
      ext x; rcases hpart x with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · rw [liftVec_emb, mulVec_single_one, mulVec_single_one]; rfl
      · rw [liftVec_notMem fC _ (Set.disjoint_right.mp hdisjS ⟨a, rfl⟩), mulVec_single_one,
          Matrix.col_apply, hB'_presC b a]
    · rw [embedMat_mulVec_single_notMem fC M₀ (Set.disjoint_right.mp hdisjS ⟨b, rfl⟩), hB'_fixL b]
  have hM₀_symp : M₀ᵀ * JFin m ℤ * M₀ = JFin m ℤ := by
    ext a b
    have h := sympForm_toMat_mulVec B' (Pi.single (sumEmb fC a) 1) (Pi.single (sumEmb fC b) 1)
    rwa [hB'_eq_embed, ← liftVec_single, ← liftVec_single, embedMat_mulVec_liftVec,
      embedMat_mulVec_liftVec, sympForm_liftVec_liftVec, sympForm_eq_entry,
      liftVec_single, liftVec_single, sympForm_single_single, JFin_sumEmb_sumEmb] at h
  let B₀ : GLSymplecticFin m ℤ := ofSympMat M₀ hM₀_symp
  have hB'_eq : B' = embedFin fC B₀ :=
    Subtype.ext (Units.ext (hB'_eq_embed.trans (toMat_embedFin fC B₀).symm))
  exact ⟨B₁, B₀, hB₁_cong,
    hsub_cong fC B' (mul_mem (inv_mem (embedFin_mem_congruence fL hB₁_cong)) hB) hM₀_symp,
    by rw [← hB'_eq]; simp [B']⟩

private lemma bass_congruence_decomp {m M : ℕ} (hM : 1 ≤ M) {A : GLSymplecticFin m ℤ}
    (hA : A ∈ symplecticCongruenceSubgroup m M) :
    ∃ g ∈ transvectionPowerSubgroup m M, ∃ B : Fin m → GLSymplecticFin 1 ℤ,
      (∀ k, B k ∈ symplecticCongruenceSubgroup 1 M) ∧
      A = g * ((List.finRange m).map fun k ↦ embedH m k (B k)).prod := by
  by_cases hM1 : M = 1
  · subst hM1; exact ⟨A, by simp, fun _ ↦ 1, fun _ ↦ one_mem _, by simp⟩
  have hM2 : 2 ≤ M := by omega
  induction m with
  | zero => exact ⟨1, one_mem _, Fin.elim0, fun k ↦ Fin.elim0 k,
      Subtype.ext (Units.ext (by ext i; exact Fin.elim0 i))⟩
  | succ m ih =>
    obtain ⟨g₁, hg₁_mem, r, s, hrs⟩ := exists_elem_coprime_last hM2 hA
    have hg₁A_cong : g₁ * A ∈ symplecticCongruenceSubgroup (m + 1) M :=
      mul_mem (transvectionPowerSubgroup_le_symplecticCongruenceSubgroup _ _
        (elementarySymplecticSubgroup_le_transvectionPowerSubgroup _ _ hg₁_mem)) hA
    set L : Fin (m + 1) := Fin.last m
    set v₁ := toMat (g₁ * A) *ᵥ eVec (m + 1) L
    have hu₀_v₁ : sympForm ((-s) • eVec (m + 1) L + r • fVec (m + 1) L) v₁ = 1 := by
      rw [sympForm_add_left, sympForm_smul_left, sympForm_smul_left, sympForm_eVec, sympForm_fVec]
      linarith
    have hv₁_dvd : ∀ i : Fin m, (M : ℤ) ∣ v₁ (inlIdx (m + 1) i.castSucc) ∧
        (M : ℤ) ∣ v₁ (inrIdx (m + 1) i.castSucc) := fun i ↦
      ⟨by have h := (mem_symplecticCongruenceSubgroup_iff_dvd.mp hg₁A_cong)
            (inlIdx (m + 1) i.castSucc) (inlIdx (m + 1) L)
          rw [Matrix.one_apply_ne (differenceShortRoot_first_indices_ne (Fin.castSucc_ne_last i)),
            sub_zero] at h; simpa only [v₁, mulVec_single_one, Matrix.col_apply] using h,
       by have h := (mem_symplecticCongruenceSubgroup_iff_dvd.mp hg₁A_cong)
            (inrIdx (m + 1) i.castSucc) (inlIdx (m + 1) L)
          rw [Matrix.one_apply_ne (finSumFinEquiv_inr_ne_inl _ _), sub_zero] at h
          simpa only [v₁, mulVec_single_one, Matrix.col_apply] using h⟩
    obtain ⟨g₂, hg₂_mem, _, hg₂_zero⟩ := clear_coords_outside_last (-s) r v₁ hu₀_v₁ hv₁_dvd
    have hg₂A_cong : g₂ * (g₁ * A) ∈ symplecticCongruenceSubgroup (m + 1) M :=
      mul_mem (transvectionPowerSubgroup_le_symplecticCongruenceSubgroup _ _
        (elementarySymplecticSubgroup_le_transvectionPowerSubgroup _ _ hg₂_mem)) hg₁A_cong
    set e' := toMat (g₂ * (g₁ * A)) *ᵥ eVec (m + 1) L
    set f' := toMat (g₂ * (g₁ * A)) *ᵥ fVec (m + 1) L
    have he'_zero : ∀ i : Fin m, e' (inlIdx (m + 1) i.castSucc) = 0 ∧
        e' (inrIdx (m + 1) i.castSucc) = 0 := fun i ↦ by
      simpa only [e', v₁, toMat_mul, mulVec_mulVec] using hg₂_zero i
    have he'_eq : (-e' (inlIdx (m + 1) L)) • eVec (m + 1) L +
        (-e' (inrIdx (m + 1) L)) • fVec (m + 1) L = -e' := by
      have hp : e' = planeProj e' L := by
        conv_lhs => rw [← sum_planeProj_eq e']
        rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ ↦ by
          rw [planeProj_def, (he'_zero i).1, (he'_zero i).2, zero_smul, zero_smul, add_zero],
          zero_add]
      conv_rhs => rw [hp, planeProj_def]
      ext x; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hne'_f' : sympForm ((-e' (inlIdx (m + 1) L)) • eVec (m + 1) L +
        (-e' (inrIdx (m + 1) L)) • fVec (m + 1) L) f' = 1 := by
      rw [he'_eq, show -e' = (-1 : ℤ) • e' by simp, sympForm_smul_left,
        sympForm_toMat_mulVec, sympForm_eVec_fVec_self]; ring
    have hf'_dvd : ∀ i : Fin m, (M : ℤ) ∣ f' (inlIdx (m + 1) i.castSucc) ∧
        (M : ℤ) ∣ f' (inrIdx (m + 1) i.castSucc) := fun i ↦
      ⟨by have h := (mem_symplecticCongruenceSubgroup_iff_dvd.mp hg₂A_cong)
            (inlIdx (m + 1) i.castSucc) (inrIdx (m + 1) L)
          rw [Matrix.one_apply_ne (finSumFinEquiv_inl_ne_inr _ _), sub_zero] at h
          simpa only [f', mulVec_single_one, Matrix.col_apply] using h,
       by have h := (mem_symplecticCongruenceSubgroup_iff_dvd.mp hg₂A_cong)
            (inrIdx (m + 1) i.castSucc) (inrIdx (m + 1) L)
          rw [Matrix.one_apply_ne
              (differenceShortRoot_second_indices_ne (Fin.castSucc_ne_last i).symm),
            sub_zero] at h; simpa only [f', mulVec_single_one, Matrix.col_apply] using h⟩
    obtain ⟨g₃, hg₃_mem, hg₃_ne', hg₃_f'⟩ :=
      clear_coords_outside_last (-e' (inlIdx (m + 1) L)) (-e' (inrIdx (m + 1) L)) f' hne'_f' hf'_dvd
    have hg₃_e' : toMat g₃ *ᵥ e' = e' := by
      rw [he'_eq, mulVec_neg, neg_inj] at hg₃_ne'; exact hg₃_ne'
    set gE := g₃ * g₂ * g₁
    have hgE_mem : gE ∈ transvectionPowerSubgroup (m + 1) M :=
      elementarySymplecticSubgroup_le_transvectionPowerSubgroup _ _
        (mul_mem (mul_mem hg₃_mem hg₂_mem) hg₁_mem)
    obtain ⟨B₁, B₀, hB₁_cong, hB₀_cong, hdecomp⟩ := block_decomp_of_preserve_last
      (mul_mem (transvectionPowerSubgroup_le_symplecticCongruenceSubgroup _ _ hgE_mem) hA)
      (fun i ↦ by
        rw [show toMat (gE * A) *ᵥ eVec (m + 1) L = e' by
          simpa only [gE, e', toMat_mul, mulVec_mulVec, Matrix.mul_assoc] using hg₃_e']
        exact he'_zero i)
      (fun i ↦ by simpa only [gE, f', toMat_mul, mulVec_mulVec, Matrix.mul_assoc] using hg₃_f' i)
    obtain ⟨g₀, hg₀_mem, Bs, hBs_cong, hB₀_eq⟩ := ih hB₀_cong
    let B : Fin (m + 1) → GLSymplecticFin 1 ℤ := Fin.snoc Bs B₁
    let fL : Fin 1 ↪ Fin (m + 1) := ⟨fun _ ↦ L, fun a b _ ↦ Subsingleton.elim a b⟩
    have hdisj : Disjoint (Set.range fL) (Set.range (Fin.castSuccEmb (n := m))) := by
      rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨i, h⟩; exact Fin.castSucc_ne_last i h
    have hcomm : Commute (embedH (m + 1) L B₁) (embedFin Fin.castSuccEmb g₀) :=
      embedFin_commute_of_disjoint hdisj B₁ g₀
    have hprod_map : embedFin Fin.castSuccEmb
        ((List.finRange m).map fun k ↦ embedH m k (Bs k)).prod =
        ((List.finRange m).map fun k ↦ embedH (m + 1) k.castSucc (Bs k)).prod := by
      rw [map_list_prod, List.map_map]; congr 1; refine List.map_congr_left fun k _ ↦ ?_
      change ((embedFin Fin.castSuccEmb).comp (embedH m k)) (Bs k) = _
      rw [embedH_def, ← embedFin_comp]; rfl
    have hprod_succ : ((List.finRange (m + 1)).map fun k ↦ embedH (m + 1) k (B k)).prod =
        ((List.finRange m).map fun k ↦ embedH (m + 1) k.castSucc (Bs k)).prod *
          embedH (m + 1) L B₁ := by
      rw [List.finRange_succ_last, List.map_append, List.prod_append, List.map_map,
        List.map_singleton, List.prod_singleton]
      congr 1
      · congr 1; exact List.map_congr_left fun k _ ↦ by simp [B, Fin.snoc_castSucc]
      · simp [B, L, Fin.snoc_last]
    have hcomm_prod : Commute (embedH (m + 1) L B₁)
        ((List.finRange m).map fun k ↦ embedH (m + 1) k.castSucc (Bs k)).prod := by
      rw [← hprod_map]; exact embedFin_commute_of_disjoint hdisj B₁ _
    refine ⟨gE⁻¹ * embedFin Fin.castSuccEmb g₀,
      mul_mem (inv_mem hgE_mem) (embedFin_mem_transvectionPowerSubgroup Fin.castSuccEmb hg₀_mem),
      B, fun k ↦ by induction k using Fin.lastCases with
        | last => simpa [B, Fin.snoc_last] using hB₁_cong
        | cast i => simpa [B, Fin.snoc_castSucc] using hBs_cong i, ?_⟩
    have hA_eq : A = gE⁻¹ * (gE * A) := by group
    rw [hA_eq, hdecomp, hB₀_eq, map_mul, hprod_map, hprod_succ]
    change gE⁻¹ * (embedH (m + 1) L B₁ * _) = _
    rw [← mul_assoc (embedH (m + 1) L B₁), hcomm.eq, mul_assoc (embedFin Fin.castSuccEmb g₀),
      ← hcomm_prod.eq, mul_assoc]

/-! ### 5. Centrality of `embedH 2 0 (Γ_2(M))` modulo `transvectionPowerSubgroup 2 M` -/

private lemma embedH_mulVec_basis {m : ℕ} (k : Fin m) (g : GLSymplecticFin 1 ℤ) (b : Fin (1 + 1)) :
    toMat (embedH m k g) *ᵥ Pi.single (sumEmb ⟨fun _ ↦ k, fun _ _ _ ↦ Subsingleton.elim _ _⟩ b) 1 =
      toMat g (inlIdx 1 0) b • eVec m k + toMat g (inrIdx 1 0) b • fVec m k := by
  let fk : Fin 1 ↪ Fin m := ⟨fun _ ↦ k, fun a b _ ↦ Subsingleton.elim a b⟩
  rw [show embedH m k g = embedFin fk g from rfl, toMat_embedFin]
  rw [← liftVec_single, embedMat_mulVec_liftVec]; ext x
  by_cases hx : x ∈ Set.range (sumEmb fk)
  · rcases hx with ⟨a, rfl⟩
    rw [liftVec_emb, mulVec_single_one, Matrix.col_apply, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective a <;> rw [Fin.eq_zero i]
    · change toMat g (inlIdx 1 0) b = toMat g (inlIdx 1 0) b * eVec m k (sumEmb fk (inlIdx 1 0)) +
        toMat g (inrIdx 1 0) b * fVec m k (sumEmb fk (inlIdx 1 0))
      rw [sumEmb_inl, show fk 0 = k from rfl, eVec_inl, fVec_inl, ite_eq_left rfl]; ring
    · change toMat g (inrIdx 1 0) b = toMat g (inlIdx 1 0) b * eVec m k (sumEmb fk (inrIdx 1 0)) +
        toMat g (inrIdx 1 0) b * fVec m k (sumEmb fk (inrIdx 1 0))
      rw [sumEmb_inr, show fk 0 = k from rfl, eVec_inr, fVec_inr, ite_eq_left rfl]; ring
  · rw [liftVec_notMem fk _ hx, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul,
      show eVec m k x = 0 from Pi.single_eq_of_ne
        (fun h ↦ hx ⟨inlIdx 1 0, (sumEmb_inl fk 0).trans h.symm⟩) 1,
      show fVec m k x = 0 from Pi.single_eq_of_ne
        (fun h ↦ hx ⟨inrIdx 1 0, (sumEmb_inr fk 0).trans h.symm⟩) 1]; ring

private lemma embedH_mulVec_eVec {m : ℕ} (k : Fin m) (g : GLSymplecticFin 1 ℤ) :
    toMat (embedH m k g) *ᵥ eVec m k =
      toMat g (inlIdx 1 0) (inlIdx 1 0) • eVec m k +
        toMat g (inrIdx 1 0) (inlIdx 1 0) • fVec m k := by
  have h := embedH_mulVec_basis k g (inlIdx 1 0); rwa [sumEmb_inl] at h

private lemma embedH_mulVec_fVec {m : ℕ} (k : Fin m) (g : GLSymplecticFin 1 ℤ) :
    toMat (embedH m k g) *ᵥ fVec m k =
      toMat g (inlIdx 1 0) (inrIdx 1 0) • eVec m k +
        toMat g (inrIdx 1 0) (inrIdx 1 0) • fVec m k := by
  have h := embedH_mulVec_basis k g (inrIdx 1 0); rwa [sumEmb_inr] at h

private lemma embedH_mulVec_of_ne {m : ℕ} {k j : Fin m} (hkj : k ≠ j) (g : GLSymplecticFin 1 ℤ) :
    toMat (embedH m k g) *ᵥ eVec m j = eVec m j ∧ toMat (embedH m k g) *ᵥ fVec m j = fVec m j := by
  let fk : Fin 1 ↪ Fin m := ⟨fun _ ↦ k, fun a b _ ↦ Subsingleton.elim a b⟩
  rw [show embedH m k g = embedFin fk g from rfl, toMat_embedFin]
  refine ⟨embedMat_mulVec_single_notMem fk _ fun ⟨a, ha⟩ ↦ ?_,
          embedMat_mulVec_single_notMem fk _ fun ⟨a, ha⟩ ↦ ?_⟩ <;>
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective a
  · rw [sumEmb_inl] at ha; exact differenceShortRoot_first_indices_ne hkj ha
  · rw [sumEmb_inr] at ha; exact finSumFinEquiv_inr_ne_inl k j ha
  · rw [sumEmb_inl] at ha; exact finSumFinEquiv_inl_ne_inr k j ha
  · rw [sumEmb_inr] at ha; exact differenceShortRoot_second_indices_ne hkj.symm ha

private lemma commutator_embedH_zero_mem_transvectionPowerSubgroup {M : ℕ}
    (U : GLSymplecticFin 1 ℤ) {g : GLSymplecticFin 1 ℤ}
    (hg : g ∈ symplecticCongruenceSubgroup 1 M) :
    embedH 2 0 ⁅U, g⁆ ∈ transvectionPowerSubgroup 2 M := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let d10 : GLSymplecticFin 2 ℤ := differenceShortRootUnit h10 1
  let d01 : GLSymplecticFin 2 ℤ := differenceShortRootUnit h01 1
  let G₀ := embedH 2 0 g; let G₁ := embedH 2 1 g
  have hcomm_pair : ∀ {u z q : Fin (2 + 2) → ℤ},
      sympForm u z = 0 → sympForm q z = 0 → toMat G₀ *ᵥ z = z →
      toMat G₀ *ᵥ u = u + (-(M : ℤ)) • q →
      pairTransv q z ((M : ℤ) * 1) ∈ transvectionPowerSubgroup 2 M →
      ⁅pairTransv u z 1, G₀⁆ ∈ transvectionPowerSubgroup 2 M := by
    intro u z q huz hqz hGz hGu hpair
    have hGu_orth : sympForm (u + (-(M : ℤ)) • q) z = 0 := by
      rw [sympForm_add_left, sympForm_smul_left, huz, hqz]; ring
    have hinv : (pairTransv u z 1)⁻¹ = pairTransv u z (-1) := by
      rw [← _root_.zpow_neg_one, pairTransv_zpow huz]; simp
    have hprod := pairTransv_mul_pairTransv_same_right huz hGu_orth 1 (-1) 1
    simp only [mul_neg, one_pow, mul_one, one_smul, neg_one_smul] at hprod
    have heq : ⁅pairTransv u z 1, G₀⁆ = pairTransv q z ((M : ℤ) * 1) *
        symplecticTransvection z ((M : ℤ) * sympForm u q) := by
      rw [commutatorElement_def, mul_assoc (pairTransv u z 1), mul_assoc (pairTransv u z 1), hinv,
        mul_pairTransv_mul_inv, hGu, hGz, hprod,
        show u + -(u + (-(M : ℤ)) • q) = (M : ℤ) • q by module, pairTransv_smul_left hqz,
        sympForm_add_right, sympForm_smul_right, sympForm_self]; congr 2; ring
    rw [heq]; exact mul_mem hpair (symplecticTransvection_mem_transvectionPowerSubgroup z _)
  have hd10_eq : d10 = pairTransv (fVec 2 0) (eVec 2 1) 1 := by
    dsimp only [d10]; rw [differenceShortRootUnit_eq_symplecticTransvection]
    exact pairTransv_comm (sympForm_eVec_fVec_of_ne h10) 1
  have hd01_eq : d01 = pairTransv (eVec 2 0) (fVec 2 1) 1 :=
    differenceShortRootUnit_eq_symplecticTransvection h01 1
  have hcomm_d10 : ⁅d10, G₀⁆ ∈ transvectionPowerSubgroup 2 M := by
    obtain ⟨qc, hqc⟩ : (M : ℤ) ∣ (-toMat g (inlIdx 1 0) (inrIdx 1 0)) := dvd_neg.mpr <| by
      simpa [Matrix.one_apply_ne (finSumFinEquiv_inl_ne_inr 0 0)] using
        (mem_symplecticCongruenceSubgroup_iff_dvd.mp hg) (inlIdx 1 0) (inrIdx 1 0)
    obtain ⟨qd, hqd⟩ : (M : ℤ) ∣ (1 - toMat g (inrIdx 1 0) (inrIdx 1 0)) := by
      have h := dvd_neg.mpr ((mem_symplecticCongruenceSubgroup_iff_dvd.mp hg)
        (inrIdx 1 0) (inrIdx 1 0))
      rwa [Matrix.one_apply_eq, neg_sub] at h
    rw [hd10_eq]
    refine hcomm_pair (sympForm_fVec_eVec_of_ne h01)
      (by rw [sympForm_add_left, sympForm_smul_left, sympForm_smul_left, sympForm_eVec_eVec,
            sympForm_fVec_eVec_of_ne h01]; ring)
      (embedH_mulVec_of_ne h01 g).1
      (by rw [embedH_mulVec_fVec]; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination -hqc * eVec 2 0 x - hqd * fVec 2 0 x)
      (elementarySymplecticSubgroup_le_transvectionPowerSubgroup 2 M
        (pairTransv_plane_eVec_mem h01 qc qd 1))
  have hcomm_d01 : ⁅d01, G₀⁆ ∈ transvectionPowerSubgroup 2 M := by
    obtain ⟨qa, hqa⟩ : (M : ℤ) ∣ (1 - toMat g (inlIdx 1 0) (inlIdx 1 0)) := by
      have h := dvd_neg.mpr ((mem_symplecticCongruenceSubgroup_iff_dvd.mp hg)
        (inlIdx 1 0) (inlIdx 1 0))
      rwa [Matrix.one_apply_eq, neg_sub] at h
    obtain ⟨qb, hqb⟩ : (M : ℤ) ∣ (-toMat g (inrIdx 1 0) (inlIdx 1 0)) := dvd_neg.mpr <| by
      simpa [Matrix.one_apply_ne (finSumFinEquiv_inr_ne_inl 0 0)] using
        (mem_symplecticCongruenceSubgroup_iff_dvd.mp hg) (inrIdx 1 0) (inlIdx 1 0)
    rw [hd01_eq]
    refine hcomm_pair (sympForm_eVec_fVec_of_ne h01)
      (by rw [sympForm_add_left, sympForm_smul_left, sympForm_smul_left,
            sympForm_eVec_fVec_of_ne h01, sympForm_fVec_fVec]; ring)
      (embedH_mulVec_of_ne h01 g).2
      (by rw [embedH_mulVec_eVec]; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination -hqa * eVec 2 0 x - hqb * fVec 2 0 x)
      (elementarySymplecticSubgroup_le_transvectionPowerSubgroup 2 M
        (pairTransv_plane_fVec_mem h01 qa qb 1))
  let w01 : GLSymplecticFin 2 ℤ := d01 * d10⁻¹ * d01
  have hw01_act : toMat w01 *ᵥ eVec 2 0 = -eVec 2 1 ∧ toMat w01 *ᵥ fVec 2 0 = -fVec 2 1 ∧
      toMat w01 *ᵥ eVec 2 1 = eVec 2 0 ∧ toMat w01 *ᵥ fVec 2 1 = fVec 2 0 := by
    have hd10i : d10⁻¹ = pairTransv (fVec 2 0) (eVec 2 1) (-1) := by
      rw [hd10_eq, ← _root_.zpow_neg_one, pairTransv_zpow (sympForm_fVec_eVec_of_ne h01)]; simp
    have hmul : ∀ v, toMat w01 *ᵥ v = toMat d01 *ᵥ (toMat d10⁻¹ *ᵥ (toMat d01 *ᵥ v)) := fun v ↦ by
      dsimp only [w01]; rw [toMat_mul, toMat_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    have h01_act : ∀ v, toMat d01 *ᵥ v =
        v + sympForm (fVec 2 1) v • eVec 2 0 + sympForm (eVec 2 0) v • fVec 2 1 := fun v ↦ by
      rw [hd01_eq, pairTransv_mulVec (sympForm_eVec_fVec_of_ne h01)]; simp
    have h10i_act : ∀ v, toMat d10⁻¹ *ᵥ v =
        v + (-sympForm (eVec 2 1) v) • fVec 2 0 + (-sympForm (fVec 2 0) v) • eVec 2 1 := fun v ↦ by
      rw [hd10i, pairTransv_mulVec (sympForm_fVec_eVec_of_ne h01)]; simp
    have hsf : ∀ i : Fin 2, sympForm (fVec 2 i) (eVec 2 i) = 1 := fun i ↦ by
      rw [sympForm_antisymm, sympForm_eVec_fVec_self]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [hmul, h01_act, h10i_act, sympForm_add_right, sympForm_smul_right,
        sympForm_eVec_eVec, sympForm_fVec_fVec, sympForm_eVec_fVec_of_ne h01,
        sympForm_eVec_fVec_of_ne h10, sympForm_fVec_eVec_of_ne h01, sympForm_fVec_eVec_of_ne h10,
        sympForm_eVec_fVec_self, hsf] <;> module
  have hw01_conj : w01 * G₀ * w01⁻¹ = G₁ := by
    rw [mul_inv_eq_iff_eq_mul]
    refine Subtype.ext <| Units.ext <| mat_ext_single fun y ↦ ?_
    change toMat (w01 * G₀) *ᵥ Pi.single y 1 = toMat (G₁ * w01) *ᵥ Pi.single y 1
    rw [toMat_mul w01 G₀, toMat_mul G₁ w01, ← mulVec_mulVec, ← mulVec_mulVec]
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective y <;> fin_cases j
    · change toMat w01 *ᵥ (toMat G₀ *ᵥ eVec 2 0) = toMat G₁ *ᵥ (toMat w01 *ᵥ eVec 2 0)
      rw [embedH_mulVec_eVec, mulVec_add, mulVec_smul, mulVec_smul, hw01_act.1, hw01_act.2.1,
        mulVec_neg, embedH_mulVec_eVec]; module
    · change toMat w01 *ᵥ (toMat G₀ *ᵥ eVec 2 1) = toMat G₁ *ᵥ (toMat w01 *ᵥ eVec 2 1)
      rw [(embedH_mulVec_of_ne h01 g).1, hw01_act.2.2.1, (embedH_mulVec_of_ne h10 g).1]
    · change toMat w01 *ᵥ (toMat G₀ *ᵥ fVec 2 0) = toMat G₁ *ᵥ (toMat w01 *ᵥ fVec 2 0)
      rw [embedH_mulVec_fVec, mulVec_add, mulVec_smul, mulVec_smul, hw01_act.1, hw01_act.2.1,
        mulVec_neg, embedH_mulVec_fVec]; module
    · change toMat w01 *ᵥ (toMat G₀ *ᵥ fVec 2 1) = toMat G₁ *ᵥ (toMat w01 *ᵥ fVec 2 1)
      rw [(embedH_mulVec_of_ne h01 g).2, hw01_act.2.2.2, (embedH_mulVec_of_ne h10 g).2]
  let q := QuotientGroup.mk' (transvectionPowerSubgroup 2 M)
  have hq_comm : ∀ x, ⁅x, G₀⁆ ∈ transvectionPowerSubgroup 2 M → Commute (q x) (q G₀) := fun x h ↦ by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff ⁅x, G₀⁆).mpr h
  have hq_w01 : Commute (q w01) (q G₀) := by
    dsimp only [w01]; rw [map_mul, map_mul, map_inv]
    exact ((hq_comm d01 hcomm_d01).mul_left (hq_comm d10 hcomm_d10).inv_left).mul_left
      (hq_comm d01 hcomm_d01)
  have hq_eq : q G₀ = q G₁ := by
    rw [← hw01_conj, map_mul, map_mul, map_inv, hq_w01.eq, mul_inv_cancel_right]
  have hcomm_U : Commute (embedH 2 0 U) G₁ :=
    embedFin_commute_of_disjoint (by
      rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; exact h10 h) U g
  rw [← QuotientGroup.eq_one_iff]; change q (embedH 2 0 ⁅U, g⁆) = 1
  rw [map_commutatorElement, map_commutatorElement, hq_eq, ← map_commutatorElement,
    commutatorElement_eq_one_iff_commute.mpr hcomm_U, map_one]

/-! ### 6. Schur transfer, Schreier finiteness, and Tits–Mennicke finite-index theorems -/

private lemma sp2_generated_by_torsion :
    ∃ S U : GLSymplecticFin 1 ℤ, S ^ 4 = 1 ∧ U ^ 6 = 1 ∧ Subgroup.closure ({S, U} : Set _) = ⊤ := by
  let x₁ : GLSymplecticFin 1 ℤ := symplecticTransvection (eVec 1 0) 1
  let x₂ : GLSymplecticFin 1 ℤ := symplecticTransvection (fVec 1 0) 1
  let U := x₁ * x₂; let S := U * x₁
  have hx₁_e : toMat x₁ *ᵥ eVec 1 0 = eVec 1 0 := by
    rw [toMat_symplecticTransvection_mulVec, sympForm_self]; simp
  have hx₁_f : toMat x₁ *ᵥ fVec 1 0 = fVec 1 0 - eVec 1 0 := by
    rw [toMat_symplecticTransvection_mulVec, sympForm_eVec_fVec_self]; simp [sub_eq_add_neg]
  have hx₂_e : toMat x₂ *ᵥ eVec 1 0 = eVec 1 0 + fVec 1 0 := by
    rw [toMat_symplecticTransvection_mulVec, sympForm_antisymm, sympForm_eVec_fVec_self]; simp
  have hx₂_f : toMat x₂ *ᵥ fVec 1 0 = fVec 1 0 := by
    rw [toMat_symplecticTransvection_mulVec, sympForm_self]; simp
  have hU_e : toMat U *ᵥ eVec 1 0 = fVec 1 0 := by
    rw [toMat_mul, ← mulVec_mulVec, hx₂_e, mulVec_add, hx₁_e, hx₁_f]; abel
  have hU_f : toMat U *ᵥ fVec 1 0 = fVec 1 0 - eVec 1 0 := by
    rw [toMat_mul, ← mulVec_mulVec, hx₂_f, hx₁_f]
  have hS_e : toMat S *ᵥ eVec 1 0 = fVec 1 0 := by rw [toMat_mul, ← mulVec_mulVec, hx₁_e, hU_e]
  have hS_f : toMat S *ᵥ fVec 1 0 = -eVec 1 0 := by
    rw [toMat_mul, ← mulVec_mulVec, hx₁_f, mulVec_sub, hU_f, hU_e]; abel
  have hneg : ∀ g : GLSymplecticFin 1 ℤ,
      toMat g *ᵥ eVec 1 0 = -eVec 1 0 → toMat g *ᵥ fVec 1 0 = -fVec 1 0 →
      ∀ y, toMat g *ᵥ Pi.single y 1 = -Pi.single y 1 := fun g he hf y ↦ by
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective y <;> fin_cases j <;> [exact he; exact hf]
  have hS4 : S ^ 4 = 1 := by
    rw [show S ^ 4 = (S * S) * (S * S) by simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
    refine Subtype.ext <| Units.ext <| mat_ext_single fun y ↦ ?_
    change toMat ((S * S) * (S * S)) *ᵥ Pi.single y 1 =
      toMat (1 : GLSymplecticFin 1 ℤ) *ᵥ Pi.single y 1
    have h2 : ∀ v, toMat (S * S) *ᵥ v = toMat S *ᵥ (toMat S *ᵥ v) := fun v ↦ by
      rw [toMat_mul, ← mulVec_mulVec]
    have hneg2 := hneg (S * S) (by rw [h2, hS_e, hS_f]) (by rw [h2, hS_f, mulVec_neg, hS_e])
    rw [toMat_mul (S * S) (S * S), ← mulVec_mulVec, hneg2, mulVec_neg, hneg2, neg_neg, toMat_one,
      one_mulVec]
  have hU6 : U ^ 6 = 1 := by
    rw [show U ^ 6 = (U * U * U) * (U * U * U) by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
    refine Subtype.ext <| Units.ext <| mat_ext_single fun y ↦ ?_
    change toMat ((U * U * U) * (U * U * U)) *ᵥ Pi.single y 1 =
      toMat (1 : GLSymplecticFin 1 ℤ) *ᵥ Pi.single y 1
    have h3 : ∀ v, toMat (U * U * U) *ᵥ v = toMat U *ᵥ (toMat U *ᵥ (toMat U *ᵥ v)) := fun v ↦ by
      rw [toMat_mul, toMat_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    have hneg3 := hneg (U * U * U)
      (by rw [h3, hU_e, hU_f, mulVec_sub, hU_f, hU_e]; abel)
      (by rw [h3, hU_f, mulVec_sub, hU_f, hU_e, mulVec_sub, mulVec_sub, hU_f, hU_e]; abel)
    rw [toMat_mul (U * U * U) (U * U * U), ← mulVec_mulVec, hneg3, mulVec_neg, hneg3, neg_neg,
      toMat_one, one_mulVec]
  refine ⟨S, U, hS4, hU6, ?_⟩
  rw [eq_top_iff, ← closure_elementaryTransvectionSet_eq_top 1, Subgroup.closure_le]
  intro g hg
  have hS_m : S ∈ Subgroup.closure ({S, U} : Set _) := Subgroup.subset_closure (by simp)
  have hU_m : U ∈ Subgroup.closure ({S, U} : Set _) := Subgroup.subset_closure (by simp)
  have hx₁_m : x₁ ∈ Subgroup.closure ({S, U} : Set _) := by
    rw [show x₁ = U⁻¹ * S by simp [S]]; exact mul_mem (inv_mem hU_m) hS_m
  have hx₂_m : x₂ ∈ Subgroup.closure ({S, U} : Set _) := by
    rw [show x₂ = x₁⁻¹ * U by simp [U]]; exact mul_mem (inv_mem hx₁_m) hU_m
  rcases hg with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hij, _⟩
  · fin_cases i; exact hx₁_m
  · fin_cases i; exact hx₂_m
  · exact absurd (Subsingleton.elim i j) hij

private lemma finite_of_fg_comm_exponent {G : Type*} [Group G] (hfg : Group.FG G)
    (hcomm : ∀ a b : G, Commute a b) {d : ℕ} (hd : 0 < d) (hexp : ∀ a : G, a ^ d = 1) :
    Finite G := by
  classical
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp hfg
  suffices hfin : ∀ T : Finset G, (Subgroup.closure (T : Set G) : Set G).Finite by
    have htop := hfin hSfin.toFinset
    rw [Set.Finite.coe_toFinset, hS, Subgroup.coe_top] at htop; exact Set.finite_univ_iff.mp htop
  intro T; induction T using Finset.induction_on with
  | empty => simp
  | insert a T _ ih =>
    have hmod : ∀ n, a ^ (n % d) = a ^ n := fun n ↦ by
      conv_rhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, hexp a, one_pow, one_mul]
    let f : Fin d × (Subgroup.closure (T : Set G)) → G := fun p ↦ a ^ p.1.1 * p.2.1
    have : Finite (Subgroup.closure (T : Set G)) := ih.to_subtype
    refine (Set.finite_range f).subset fun x hx ↦ ?_
    let K : Subgroup G :=
      { carrier := Set.range f
        one_mem' := ⟨(⟨0, hd⟩, 1), by simp [f]⟩
        mul_mem' := fun {x y} ⟨⟨k₁, b₁⟩, hx⟩ ⟨⟨k₂, b₂⟩, hy⟩ ↦
          ⟨(⟨(k₁.1 + k₂.1) % d, Nat.mod_lt _ hd⟩, b₁ * b₂), by
            dsimp only [f] at hx hy ⊢
            rw [hmod, pow_add, ← hx, ← hy, Subgroup.coe_mul, mul_assoc (a ^ k₁.1),
              ← mul_assoc (a ^ k₂.1), (hcomm (a ^ k₂.1) b₁.1).eq, mul_assoc, mul_assoc]⟩
        inv_mem' := fun {x} ⟨⟨k, b⟩, hx⟩ ↦
          ⟨(⟨(d - k.1) % d, Nat.mod_lt _ hd⟩, b⁻¹), by
            have hpow : a ^ ((d - k.1) % d) = (a ^ k.1)⁻¹ := eq_inv_of_mul_eq_one_left <| by
              rw [hmod, ← pow_add, Nat.sub_add_cancel k.2.le, hexp a]
            dsimp only [f] at hx ⊢
            rw [← hx, _root_.mul_inv_rev, hpow, Subgroup.coe_inv, (hcomm (a ^ k.1)⁻¹ b.1⁻¹).eq]⟩ }
    have hle : Subgroup.closure ((insert a T : Finset G) : Set G) ≤ K := by
      rw [Subgroup.closure_le, Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨⟨(⟨1 % d, Nat.mod_lt _ hd⟩, 1), by simp [f, hmod]⟩, fun t ht ↦
        ⟨(⟨0, hd⟩, ⟨t, Subgroup.subset_closure ht⟩), by simp [f]⟩⟩
    exact hle hx

private lemma finiteIndex_comap_embedH_zero (M : ℕ) [NeZero M] :
    ((transvectionPowerSubgroup 2 M).comap (embedH 2 0)).FiniteIndex := by
  classical
  let N : Subgroup (GLSymplecticFin 1 ℤ) := (transvectionPowerSubgroup 2 M).comap (embedH 2 0)
  have : N.Normal := Subgroup.Normal.comap inferInstance _
  let G := GLSymplecticFin 1 ℤ ⧸ N; let π : GLSymplecticFin 1 ℤ →* G := QuotientGroup.mk' N
  let A : Subgroup G := (symplecticCongruenceSubgroup 1 M).map π
  have hA_center : A ≤ Subgroup.center G := by
    rintro _ ⟨g, hg, rfl⟩; rw [Subgroup.mem_center_iff]
    intro x; obtain ⟨U, rfl⟩ := QuotientGroup.mk'_surjective N x
    have h1 : π ⁅U, g⁆ = 1 :=
      (QuotientGroup.eq_one_iff ⁅U, g⁆).mpr
        (commutator_embedH_zero_mem_transvectionPowerSubgroup U hg)
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at h1; exact h1.eq
  have : Finite (G ⧸ A) := Finite.of_surjective
    (fun q : GLSymplecticFin 1 ℤ ⧸ symplecticCongruenceSubgroup 1 M ↦
      Quotient.liftOn' q (fun g ↦ (QuotientGroup.mk (π g) : G ⧸ A)) fun g₁ g₂ h ↦ by
        apply QuotientGroup.eq.mpr; rw [← map_inv, ← map_mul]
        exact Subgroup.mem_map_of_mem π (QuotientGroup.leftRel_apply.mp h))
    fun x ↦ by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y; exact ⟨QuotientGroup.mk g, rfl⟩
  have : A.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (Subgroup.center G).FiniteIndex := Subgroup.finiteIndex_of_le hA_center
  obtain ⟨S, U, hS4, hU6, hSU⟩ := sp2_generated_by_torsion
  have hG_gen : Subgroup.closure ({π S, π U} : Set G) = ⊤ := by
    rw [← MonoidHom.range_eq_top_of_surjective π (QuotientGroup.mk'_surjective N),
      MonoidHom.range_eq_map, ← hSU, MonoidHom.map_closure, Set.image_pair]
  have : Group.FG G := Group.fg_iff.mpr ⟨{π S, π U}, hG_gen, Set.toFinite _⟩
  let τ : G →* Subgroup.center G := MonoidHom.transferCenterPow G
  let φ : G →* Subgroup.center G :=
    { toFun := fun x ↦ (τ x) ^ 12, map_one' := by simp
      map_mul' := fun x y ↦ by
        rw [map_mul]
        exact Commute.mul_pow (Subtype.ext (Subgroup.mem_center_iff.mp (τ y).2 (τ x).1)) 12 }
  have hφ_triv : ∀ x : G, φ x = 1 := fun x ↦ by
    have hker : Subgroup.closure ({π S, π U} : Set G) ≤ φ.ker := by
      rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨by change (τ (π S)) ^ 12 = 1
                rw [show (12 : ℕ) = 4 * 3 by norm_num, pow_mul, ← map_pow τ, ← map_pow π, hS4,
                  map_one, map_one, one_pow],
             by change (τ (π U)) ^ 12 = 1
                rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, ← map_pow τ, ← map_pow π, hU6,
                  map_one, map_one, one_pow]⟩
    rw [hG_gen] at hker; exact hker (Subgroup.mem_top x)
  have hd_pos : 0 < (Subgroup.center G).index * 12 :=
    Nat.mul_pos (Nat.pos_of_ne_zero (Subgroup.center G).index_ne_zero) (by norm_num)
  have hA_exp : ∀ a : A, a ^ ((Subgroup.center G).index * 12) = 1 := fun a ↦ by
    apply Subtype.ext; rw [Subgroup.coe_pow, Subgroup.coe_one, pow_mul]
    rw [← MonoidHom.transferCenterPow_apply a.1, ← Subgroup.coe_pow]
    exact congrArg Subtype.val (hφ_triv a.1)
  have hA_comm : ∀ a b : A, Commute a b := fun a b ↦
    Subtype.ext (Subgroup.mem_center_iff.mp (hA_center b.2) a.1)
  have : Finite A := finite_of_fg_comm_exponent inferInstance hA_comm hd_pos hA_exp
  have : Finite G := Finite.of_equiv ((G ⧸ A) × A) Subgroup.groupEquivQuotientProdSubgroup.symm
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **Tits–Mennicke finite-index theorem for transvection-power subgroups**: for rank $m \ge 2$
and level $M \ge 1$, the normal subgroup `transvectionPowerSubgroup m M` generated by all
level-$M$ integral symplectic transvections has finite index in $\mathrm{Sp}_{2m}(\mathbb{Z})$. -/
theorem finiteIndex_transvectionPowerSubgroup {m M : ℕ} (hm : 2 ≤ m) (hM : 0 < M) :
    (transvectionPowerSubgroup m M).FiniteIndex := by
  have : NeZero M := ⟨hM.ne'⟩
  have hN_fin := finiteIndex_comap_embedH_zero M
  let N := (transvectionPowerSubgroup 2 M).comap (embedH 2 0)
  have hN_le : ∀ k : Fin m, N ≤ (transvectionPowerSubgroup m M).comap (embedH m k) :=
      fun k g hg ↦ by
    obtain ⟨l, hlk⟩ : ∃ l : Fin m, k ≠ l := by
      by_cases hk : k.val = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv : k.val = 1 := congrArg Fin.val h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hk (congrArg Fin.val h)⟩
    let f : Fin 2 ↪ Fin m := ⟨fun i ↦ if i.1 = 0 then k else l, fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [hlk.symm]⟩
    have hcomp : embedH m k = (embedFin f).comp (embedH 2 0) := by
      rw [embedH_def, embedH_def, ← embedFin_comp]; congr 1
    rw [Subgroup.mem_comap, hcomp, MonoidHom.comp_apply]
    exact embedFin_mem_transvectionPowerSubgroup f hg
  let Q := GLSymplecticFin m ℤ ⧸ transvectionPowerSubgroup m M
  let q := QuotientGroup.mk' (transvectionPowerSubgroup m M)
  let ΓM : Subgroup Q := (symplecticCongruenceSubgroup m M).map q
  have : Finite (Q ⧸ ΓM) := Finite.of_surjective
    (fun x : GLSymplecticFin m ℤ ⧸ symplecticCongruenceSubgroup m M ↦
      Quotient.liftOn' x (fun g ↦ (QuotientGroup.mk (q g) : Q ⧸ ΓM)) fun g₁ g₂ h ↦ by
        apply QuotientGroup.eq.mpr; rw [← map_inv, ← map_mul]
        exact Subgroup.mem_map_of_mem q (QuotientGroup.leftRel_apply.mp h))
    fun y ↦ by
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (transvectionPowerSubgroup m M) z
      exact ⟨QuotientGroup.mk g, rfl⟩
  let Φ : (Fin m → (GLSymplecticFin 1 ℤ ⧸ N)) → Q := fun c ↦
    ((List.finRange m).map fun k ↦
      Quotient.liftOn' (c k) (fun g ↦ q (embedH m k g)) fun g₁ g₂ h ↦ by
        apply QuotientGroup.eq.mpr; rw [← map_inv, ← map_mul]
        exact hN_le k (QuotientGroup.leftRel_apply.mp h)).prod
  have hΓM_sub : (ΓM : Set Q) ⊆ Set.range Φ := by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨g, hg, B, _, hA_eq⟩ := bass_congruence_decomp hM hA
    refine ⟨fun k ↦ QuotientGroup.mk (B k), ?_⟩
    have hqg : q g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    rw [hA_eq, map_mul, hqg, one_mul, map_list_prod, List.map_map]; rfl
  have : Finite ΓM := ((Set.finite_range Φ).subset hΓM_sub).to_subtype
  have : Finite Q := Finite.of_equiv ((Q ⧸ ΓM) × ΓM) Subgroup.groupEquivQuotientProdSubgroup.symm
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **Tits (1976) / Mennicke (1965) finite-index theorem**: for every rank $m \ge 2$ and level
$N \ge 1$, the elementary symplectic root-power subgroup `elementarySymplecticSubgroup m N` has
finite index in $\mathrm{Sp}_{2m}(\mathbb{Z})$. -/
theorem finiteIndex_elementarySymplecticSubgroup {m N : ℕ} (hm : 2 ≤ m) (hN : 0 < N) :
    (elementarySymplecticSubgroup m N).FiniteIndex := by
  have : (transvectionPowerSubgroup m (2 * N ^ 2)).FiniteIndex :=
    finiteIndex_transvectionPowerSubgroup hm (by positivity)
  exact Subgroup.finiteIndex_of_le (transvectionPowerSubgroup_le_elementarySymplecticSubgroup hm N)

/-- Sharpness witness for the level positivity hypothesis $N > 0$: at level $N = 0$ and rank
$m \ge 1$, `elementarySymplecticSubgroup m 0 = ⊥`, which does not have finite index in
$\mathrm{Sp}_{2m}(\mathbb{Z})$. -/
theorem not_finiteIndex_elementarySymplecticSubgroup_zero {m : ℕ} (hm : 1 ≤ m) :
    ¬ (elementarySymplecticSubgroup m 0).FiniteIndex := by
  intro hfin; rw [elementarySymplecticSubgroup_zero] at hfin
  have : Finite (GLSymplecticFin m ℤ) :=
    Finite.of_equiv (GLSymplecticFin m ℤ ⧸ (⊥ : Subgroup _)) QuotientGroup.quotientBot.toEquiv
  let i₀ : Fin m := ⟨0, by omega⟩
  have hinj : Function.Injective (positiveLongRootTransvectionUnit (m := m) (R := ℤ) i₀) := by
    intro a b hab
    have hact : ∀ c : ℤ,
        (toMat (positiveLongRootTransvectionUnit i₀ c) *ᵥ fVec m i₀) (inlIdx m i₀) = c := fun c ↦ by
      rw [positiveLongRootTransvectionUnit_eq_symplecticTransvection,
        toMat_symplecticTransvection_mulVec, sympForm_eVec_fVec_self]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fVec_inl, eVec_inl, ↓reduceIte]; ring
    have h := congrFun (congrArg (fun M ↦ M *ᵥ fVec m i₀) (congrArg toMat hab)) (inlIdx m i₀)
    rwa [hact, hact] at h
  have : Finite ℤ := Finite.of_injective _ hinj
  exact not_finite ℤ

/-! ### 7. Opposite Heisenberg parabolic radicals and rational conjugation transfer -/

/-- Level-$N$ positive Heisenberg parabolic radical subgroup
$U^+_m(N) \le \mathrm{Sp}_{2m}(\mathbb{Z})$ associated to the first isotropic line $\mathbb{Z} e_0$,
generated by level-$N$ root elements $x_{2 e_0}(Nt)$, $x_{e_0 - e_j}(Nt)$, and $x_{e_0 + e_j}(Nt)$
($j \ne 0$, $t \in \mathbb{Z}$). -/
def posHeisenbergPowerSubgroup (m N : ℕ) : Subgroup (GLSymplecticFin m ℤ) :=
  Subgroup.closure
    ({g | ∃ (h0 : 0 < m) (t : ℤ),
        g = positiveLongRootTransvectionUnit ⟨0, h0⟩ ((N : ℤ) * t)} ∪
      {g | ∃ (h0 : 0 < m) (j : Fin m) (hj : ⟨0, h0⟩ ≠ j) (t : ℤ),
        g = differenceShortRootUnit hj ((N : ℤ) * t)} ∪
      {g | ∃ (h0 : 0 < m) (j : Fin m) (hj : ⟨0, h0⟩ ≠ j) (t : ℤ),
        g = positiveSumShortRootUnit hj ((N : ℤ) * t)})

/-- Definitional unfolding of `posHeisenbergPowerSubgroup`. -/
theorem posHeisenbergPowerSubgroup_def (m N : ℕ) :
    posHeisenbergPowerSubgroup m N =
      Subgroup.closure
        ({g | ∃ (h0 : 0 < m) (t : ℤ),
            g = positiveLongRootTransvectionUnit ⟨0, h0⟩ ((N : ℤ) * t)} ∪
          {g | ∃ (h0 : 0 < m) (j : Fin m) (hj : ⟨0, h0⟩ ≠ j) (t : ℤ),
            g = differenceShortRootUnit hj ((N : ℤ) * t)} ∪
          {g | ∃ (h0 : 0 < m) (j : Fin m) (hj : ⟨0, h0⟩ ≠ j) (t : ℤ),
            g = positiveSumShortRootUnit hj ((N : ℤ) * t)}) := by rfl

/-- Level-$N$ opposite (negative) Heisenberg parabolic radical subgroup
$U^-_m(N) \le \mathrm{Sp}_{2m}(\mathbb{Z})$ associated to $\mathbb{Z} f_0$, generated by level-$N$
root elements $x_{-2 e_0}(Nt)$, $x_{e_j - e_0}(Nt)$, and $x_{-e_0 - e_j}(Nt)$ ($j \ne 0$,
$t \in \mathbb{Z}$). -/
def negHeisenbergPowerSubgroup (m N : ℕ) : Subgroup (GLSymplecticFin m ℤ) :=
  Subgroup.closure
    ({g | ∃ (h0 : 0 < m) (t : ℤ),
        g = negativeLongRootTransvectionUnit ⟨0, h0⟩ ((N : ℤ) * t)} ∪
      {g | ∃ (h0 : 0 < m) (j : Fin m) (hj : j ≠ ⟨0, h0⟩) (t : ℤ),
        g = differenceShortRootUnit hj ((N : ℤ) * t)} ∪
      {g | ∃ (h0 : 0 < m) (j : Fin m) (hj : ⟨0, h0⟩ ≠ j) (t : ℤ),
        g = negativeSumShortRootUnit hj ((N : ℤ) * t)})

/-- Definitional unfolding of `negHeisenbergPowerSubgroup`. -/
theorem negHeisenbergPowerSubgroup_def (m N : ℕ) :
    negHeisenbergPowerSubgroup m N =
      Subgroup.closure
        ({g | ∃ (h0 : 0 < m) (t : ℤ),
            g = negativeLongRootTransvectionUnit ⟨0, h0⟩ ((N : ℤ) * t)} ∪
          {g | ∃ (h0 : 0 < m) (j : Fin m) (hj : j ≠ ⟨0, h0⟩) (t : ℤ),
            g = differenceShortRootUnit hj ((N : ℤ) * t)} ∪
          {g | ∃ (h0 : 0 < m) (j : Fin m) (hj : ⟨0, h0⟩ ≠ j) (t : ℤ),
            g = negativeSumShortRootUnit hj ((N : ℤ) * t)}) := by rfl

private lemma commutator_pairTransv_orth {m : ℕ} {u x v w : Fin (m + m) → ℤ}
    (hux : sympForm u x = 0) (hvw : sympForm v w = 0) (huv : sympForm u v = 0)
    (huw : sympForm u w = 0) (hxw : sympForm x w = 0) (a b : ℤ) :
    ⁅pairTransv u x a, pairTransv v w b⁆ = pairTransv u w (a * sympForm x v * b) := by
  have hv' : toMat (pairTransv u x a) *ᵥ v = v + (a * sympForm x v) • u := by
    rw [pairTransv_mulVec hux, huv, mul_zero, zero_smul, add_zero]
  have hw' : toMat (pairTransv u x a) *ᵥ w = w := by
    rw [pairTransv_mulVec hux, huw, hxw]; simp
  have hinv : (pairTransv v w b)⁻¹ = pairTransv v w (-b) := by
    rw [← _root_.zpow_neg_one, pairTransv_zpow hvw]; simp
  have h1 : sympForm v ((a * sympForm x v) • u) = 0 := by
    rw [sympForm_smul_right, sympForm_symm_zero huv, mul_zero]
  have h2 : sympForm ((a * sympForm x v) • u) w = 0 := by rw [sympForm_smul_left, huw, mul_zero]
  have hcomm : Commute (pairTransv v w b) (pairTransv ((a * sympForm x v) • u) w b) := by
    rw [commute_iff_eq, ← pairTransv_add_left_of_orth h1 hvw h2, add_comm v,
      pairTransv_add_left_of_orth (sympForm_symm_zero h1) h2 hvw]
  rw [commutatorElement_def, mul_pairTransv_mul_inv, hv', hw',
    pairTransv_add_left_of_orth h1 hvw h2, hcomm.eq, mul_assoc, hinv, ← pairTransv_add hvw,
    add_neg_cancel, pairTransv_zero, mul_one,
    pairTransv_smul_left huw]

/-- The join of the opposite level-$N$ Heisenberg parabolic radical subgroups contains the level
$2 N^2$ elementary symplectic subgroup for every rank $m \ge 2$. -/
theorem elementarySymplecticSubgroup_le_sup_heisenbergPowerSubgroup {m : ℕ} (hm : 2 ≤ m) (N : ℕ) :
    elementarySymplecticSubgroup m (2 * N ^ 2) ≤
      posHeisenbergPowerSubgroup m N ⊔ negHeisenbergPowerSubgroup m N := by
  have h0 : 0 < m := by omega
  let i₀ : Fin m := ⟨0, h0⟩
  let H := posHeisenbergPowerSubgroup m N ⊔ negHeisenbergPowerSubgroup m N
  have h2N : ((2 * N ^ 2 : ℕ) : ℤ) = (N : ℤ) * (2 * (N : ℤ)) := by push_cast; ring
  have hposL : ∀ t, positiveLongRootTransvectionUnit i₀ ((N : ℤ) * t) ∈ H := fun t ↦
    Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inl (Or.inl ⟨h0, t, rfl⟩)))
  have hnegL : ∀ t, negativeLongRootTransvectionUnit i₀ ((N : ℤ) * t) ∈ H := fun t ↦
    Subgroup.mem_sup_right (Subgroup.subset_closure (Or.inl (Or.inl ⟨h0, t, rfl⟩)))
  have hdiff0 : ∀ {j} (hj : i₀ ≠ j) (t : ℤ), differenceShortRootUnit hj ((N : ℤ) * t) ∈ H :=
    fun {j} hj t ↦
      Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inl (Or.inr ⟨h0, j, hj, t, rfl⟩)))
  have hdiff_to0 : ∀ {j} (hj : j ≠ i₀) (t : ℤ), differenceShortRootUnit hj ((N : ℤ) * t) ∈ H :=
    fun {j} hj t ↦
      Subgroup.mem_sup_right (Subgroup.subset_closure (Or.inl (Or.inr ⟨h0, j, hj, t, rfl⟩)))
  have hposS0 : ∀ {j} (hj : i₀ ≠ j) (t : ℤ), positiveSumShortRootUnit hj ((N : ℤ) * t) ∈ H :=
    fun {j} hj t ↦ Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inr ⟨h0, j, hj, t, rfl⟩))
  have hnegS0 : ∀ {j} (hj : i₀ ≠ j) (t : ℤ), negativeSumShortRootUnit hj ((N : ℤ) * t) ∈ H :=
    fun {j} hj t ↦ Subgroup.mem_sup_right (Subgroup.subset_closure (Or.inr ⟨h0, j, hj, t, rfl⟩))
  have hps_swap : ∀ {a b : Fin m} (hab : a ≠ b) (t : ℤ),
      positiveSumShortRootUnit hab t = positiveSumShortRootUnit hab.symm t := fun hab t ↦ by
    simpa using congrArg (fun f ↦ f (Multiplicative.ofAdd t))
      (positiveSumShortRootHom_swap (R := ℤ) hab)
  have hns_swap : ∀ {a b : Fin m} (hab : a ≠ b) (t : ℤ),
      negativeSumShortRootUnit hab t = negativeSumShortRootUnit hab.symm t := fun hab t ↦ by
    simpa using congrArg (fun f ↦ f (Multiplicative.ofAdd t))
      (negativeSumShortRootHom_swap (R := ℤ) hab)
  rw [elementarySymplecticSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨root, rfl⟩; cases root with
  | positiveLong i =>
    rw [RootSubgroupIndex.hom_positiveLong, positiveLongRootTransvectionHom_apply, toAdd_ofAdd]
    by_cases hi : i = i₀
    · subst hi; rw [h2N]; exact hposL _
    · have hc := commutatorElement_differenceShortRootUnit_positiveSumShortRootUnit hi
        ((N : ℤ) * 1) ((N : ℤ) * 1)
      rw [show 2 * ((N : ℤ) * 1) * ((N : ℤ) * 1) = ((2 * N ^ 2 : ℕ) : ℤ) by push_cast; ring] at hc
      rw [← hc, hps_swap hi]; exact commutatorElement_mem (hdiff_to0 hi 1) (hposS0 (Ne.symm hi) 1)
  | negativeLong i =>
    rw [RootSubgroupIndex.hom_negativeLong, negativeLongRootTransvectionHom_apply, toAdd_ofAdd]
    by_cases hi : i = i₀
    · subst hi; rw [h2N]; exact hnegL _
    · have hc := commutatorElement_differenceShortRootUnit_negativeSumShortRootUnit (Ne.symm hi)
        ((N : ℤ) * 1) ((N : ℤ) * (-1))
      rw [show -(2 * ((N : ℤ) * 1) * ((N : ℤ) * (-1))) = ((2 * N ^ 2 : ℕ) : ℤ) by
        push_cast; ring] at hc
      rw [← hc]; exact commutatorElement_mem (hdiff0 (Ne.symm hi) 1) (hnegS0 (Ne.symm hi) (-1))
  | difference i j hij =>
    rw [RootSubgroupIndex.hom_difference, differenceShortRootHom_apply, toAdd_ofAdd]
    by_cases hi : i = i₀
    · subst hi; rw [h2N]; exact hdiff0 hij _
    · by_cases hj : j = i₀
      · subst hj; rw [h2N]; exact hdiff_to0 hij _
      · have hc := commutatorElement_differenceShortRootUnit_differenceShortRootUnit hi (Ne.symm hj)
          hij ((N : ℤ) * 1) ((N : ℤ) * 2)
        rw [show ((N : ℤ) * 1) * ((N : ℤ) * 2) = ((2 * N ^ 2 : ℕ) : ℤ) by push_cast; ring] at hc
        rw [← hc]; exact commutatorElement_mem (hdiff_to0 hi 1) (hdiff0 (Ne.symm hj) 2)
  | positiveSum i j hij =>
    rw [RootSubgroupIndex.hom_positiveSum, positiveSumShortRootHom_apply, toAdd_ofAdd]
    by_cases hi : i = i₀
    · subst hi; rw [h2N]; exact hposS0 hij.ne _
    · by_cases hj : j = i₀
      · subst hj; rw [hps_swap hij.ne, h2N]; exact hposS0 (Ne.symm hij.ne) _
      · have hc : ⁅differenceShortRootUnit hi ((N : ℤ) * 1),
            positiveSumShortRootUnit (Ne.symm hj) ((N : ℤ) * 2)⁆ =
            positiveSumShortRootUnit hij.ne ((2 * N ^ 2 : ℕ) : ℤ) := by
          have hp : ∀ {u v : Fin m} (huv : u ≠ v) (c : ℤ),
              positiveSumShortRootUnit huv c = pairTransv (eVec m u) (eVec m v) (-c) :=
            fun huv c ↦ by
              rw [positiveSumShortRootUnit_eq_symplecticTransvection, pairTransv_def, neg_neg]
          rw [differenceShortRootUnit_eq_symplecticTransvection, hp, hp]
          change ⁅pairTransv (eVec m i) (fVec m i₀) _, pairTransv (eVec m i₀) (eVec m j) _⁆ = _
          rw [commutator_pairTransv_orth (sympForm_eVec_fVec_of_ne hi) (sympForm_eVec_eVec _ _)
            (sympForm_eVec_eVec _ _) (sympForm_eVec_eVec _ _)
            (sympForm_fVec_eVec_of_ne (Ne.symm hj)),
            sympForm_antisymm, sympForm_eVec_fVec_self]; congr 1; push_cast; ring
        rw [← hc]; exact commutatorElement_mem (hdiff_to0 hi 1) (hposS0 (Ne.symm hj) 2)
  | negativeSum i j hij =>
    rw [RootSubgroupIndex.hom_negativeSum, negativeSumShortRootHom_apply, toAdd_ofAdd]
    by_cases hi : i = i₀
    · subst hi; rw [h2N]; exact hnegS0 hij.ne _
    · by_cases hj : j = i₀
      · subst hj; rw [hns_swap hij.ne, h2N]; exact hnegS0 (Ne.symm hij.ne) _
      · have hc : ⁅differenceShortRootUnit (Ne.symm hi) ((N : ℤ) * 1),
            negativeSumShortRootUnit (Ne.symm hj) ((N : ℤ) * (-2))⁆ =
            negativeSumShortRootUnit hij.ne ((2 * N ^ 2 : ℕ) : ℤ) := by
          rw [differenceShortRootUnit_eq_symplecticTransvection,
            negativeSumShortRootUnit_eq_symplecticTransvection,
            negativeSumShortRootUnit_eq_symplecticTransvection]
          change ⁅pairTransv (eVec m i₀) (fVec m i) _, pairTransv (fVec m i₀) (fVec m j) _⁆ = _
          rw [pairTransv_comm (sympForm_eVec_fVec_of_ne (Ne.symm hi)),
            commutator_pairTransv_orth (sympForm_fVec_eVec_of_ne hi) (sympForm_fVec_fVec _ _)
            (sympForm_fVec_fVec _ _) (sympForm_fVec_fVec _ _)
            (sympForm_eVec_fVec_of_ne (Ne.symm hj)),
            sympForm_eVec_fVec_self]; congr 1; push_cast; ring
        rw [← hc]; exact commutatorElement_mem (hdiff0 (Ne.symm hi) 1) (hnegS0 (Ne.symm hj) (-2))

/-- **Opposite Heisenberg parabolic radical finite-index criterion**: for every rank $m \ge 2$ and
level $N \ge 1$, the subgroup generated by the opposite level-$N$ Heisenberg parabolic radicals
`posHeisenbergPowerSubgroup m N ⊔ negHeisenbergPowerSubgroup m N` has finite index in
$\mathrm{Sp}_{2m}(\mathbb{Z})$. -/
theorem finiteIndex_sup_heisenbergPowerSubgroup {m N : ℕ} (hm : 2 ≤ m) (hN : 0 < N) :
    (posHeisenbergPowerSubgroup m N ⊔ negHeisenbergPowerSubgroup m N).FiniteIndex := by
  have : (elementarySymplecticSubgroup m (2 * N ^ 2)).FiniteIndex :=
    finiteIndex_elementarySymplecticSubgroup hm (by positivity)
  exact Subgroup.finiteIndex_of_le
    (elementarySymplecticSubgroup_le_sup_heisenbergPowerSubgroup hm N)

end TauCeti.GLSymplecticFin

namespace Matrix.GeneralLinearGroup

private lemma commensurable_inf_right {G : Type*} [Group G] {A B : Subgroup G}
    (hAB : A.Commensurable B) (H : Subgroup G) : (A ⊓ H).Commensurable (B ⊓ H) := by
  have aux : ∀ {X Y : Subgroup G}, X.IsFiniteRelIndex Y → (X ⊓ H).IsFiniteRelIndex (Y ⊓ H) := by
    intro X Y hXY
    have : (X.subgroupOf Y).FiniteIndex := hXY.to_finiteIndex_subgroupOf
    let f : ↥(Y ⊓ H) ⧸ (X ⊓ H).subgroupOf (Y ⊓ H) → ↥Y ⧸ X.subgroupOf Y := fun q ↦
      Quotient.liftOn' q (fun y ↦ QuotientGroup.mk (⟨y.1, y.2.1⟩ : Y)) fun _ _ h ↦ by
        apply QuotientGroup.eq.mpr
        have h' : _ ∈ (X ⊓ H).subgroupOf (Y ⊓ H) := QuotientGroup.leftRel_apply.mp h
        exact h'.1
    have : Finite (↥(Y ⊓ H) ⧸ (X ⊓ H).subgroupOf (Y ⊓ H)) := Finite.of_injective f fun q₁ q₂ hq ↦ by
      obtain ⟨y₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨y₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      have hq' : (QuotientGroup.mk (⟨y₁.1, y₁.2.1⟩ : Y) : ↥Y ⧸ X.subgroupOf Y) =
          QuotientGroup.mk (⟨y₂.1, y₂.2.1⟩ : Y) := hq
      have hmem : (⟨y₁.1, y₁.2.1⟩ : Y)⁻¹ * ⟨y₂.1, y₂.2.1⟩ ∈ X.subgroupOf Y :=
        QuotientGroup.eq.mp hq'
      exact QuotientGroup.eq.mpr ⟨hmem, H.mul_mem (H.inv_mem y₁.2.2) y₂.2.2⟩
    have hfi : ((X ⊓ H).subgroupOf (Y ⊓ H)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact ⟨by simpa [Subgroup.relIndex] using hfi.index_ne_zero⟩
  exact ⟨aux hAB.1, aux hAB.2⟩

/-- **Rational symplectic conjugation transfer**: if $Q \in M_{2m}(\mathbb{Z})$ is rationally
congruent to the standard symplectic form $J_m$ via $P \in \mathrm{GL}_{2m}(\mathbb{Q})$
($P^\top Q_{\mathbb{Q}} P = J_m$), and $\Gamma \le \mathrm{Isom}_{\mathbb{Z}}(Q)$ has a pullback
under $g \mapsto P g P^{-1}$ of finite index in $\mathrm{Sp}_{2m}(\mathbb{Z})$, then $\Gamma$ is
form-arithmetic relative to $Q$ (`IsFormArithmetic Q Γ`). -/
theorem isFormArithmetic_of_rat_conj_finiteIndex {m : ℕ}
    {Q : Matrix (Fin (m + m)) (Fin (m + m)) ℤ}
    {Γ : Subgroup (GL (Fin (m + m)) ℤ)} (hΓ : Γ ≤ formIsometrySubgroup Q)
    (P : GL (Fin (m + m)) ℚ)
    (hP : (P : Matrix (Fin (m + m)) (Fin (m + m)) ℚ)ᵀ * Q.map (Int.castRingHom ℚ) *
        (P : Matrix (Fin (m + m)) (Fin (m + m)) ℚ) = TauCeti.JFin m ℚ)
    (hfin : ((Γ.map (map (Int.castRingHom ℚ))).comap
      ((MulAut.conj P).toMonoidHom.comp
        ((map (Int.castRingHom ℚ)).comp
          (TauCeti.GLSymplecticFin m ℤ).subtype))).FiniteIndex) :
    IsFormArithmetic Q Γ := by
  let ι : GL (Fin (m + m)) ℤ →* GL (Fin (m + m)) ℚ := map (Int.castRingHom ℚ)
  let Gℚ : Subgroup (GL (Fin (m + m)) ℚ) := formIsometrySubgroup (Q.map (Int.castRingHom ℚ))
  have hcomm_rat : (MulAut.conj P • ι.range).Commensurable ι.range :=
    (Subgroup.Commensurable.commensurator_mem_iff ι.range P).mp
      (by rw [commensurator_range_map_intCast_rat]; trivial)
  have hinf_form : ∀ M : Matrix (Fin (m + m)) (Fin (m + m)) ℤ,
      ι.range ⊓ formIsometrySubgroup (M.map (Int.castRingHom ℚ)) =
        (formIsometrySubgroup M).map ι := fun M ↦ by
    ext x; constructor
    · rintro ⟨⟨g, rfl⟩, hx⟩; refine ⟨g, ?_, rfl⟩
      have hx' := mem_formIsometrySubgroup_iff.mp hx
      have hm : (ι g : Matrix _ _ ℚ) = Matrix.map g.val (Int.castRingHom ℚ) := by ext a b; rfl
      rw [hm, ← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
        ← RingHom.mapMatrix_apply, ← map_mul, ← map_mul] at hx'
      exact mem_formIsometrySubgroup_iff.mpr <| Matrix.ext fun i j ↦
        Int.cast_injective (congrFun (congrFun hx' i) j)
    · rintro ⟨g, hg, rfl⟩; refine ⟨⟨g, rfl⟩, mem_formIsometrySubgroup_iff.mpr ?_⟩
      have hm : (ι g : Matrix _ _ ℚ) = Matrix.map g.val (Int.castRingHom ℚ) := by ext a b; rfl
      rw [hm, ← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
        ← RingHom.mapMatrix_apply, ← map_mul, ← map_mul, mem_formIsometrySubgroup_iff.mp hg]
  have hGQ_conj : Gℚ = MulAut.conj P • formIsometrySubgroup (TauCeti.JFin m ℚ) := by
    have h := formIsometrySubgroup_conj P (Q.map (Int.castRingHom ℚ)); rw [hP] at h; ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, ← map_inv, h,
      Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MulAut.conj_apply,
      show P * (P⁻¹ * x * P⁻¹⁻¹) * P⁻¹ = x by group]
  have hinf_Sp : ι.range ⊓ formIsometrySubgroup (TauCeti.JFin m ℚ) =
      (TauCeti.GLSymplecticFin m ℤ).map ι := by
    have hJ : TauCeti.JFin m ℚ = (TauCeti.JFin m ℤ).map (Int.castRingHom ℚ) := by
      ext a b; rw [Matrix.map_apply, TauCeti.JFin_eq_submatrix, TauCeti.JFin_eq_submatrix,
        Matrix.submatrix_apply, Matrix.submatrix_apply]
      obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective a <;>
        obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective b <;>
        (rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply];
         by_cases hij : i = j <;> simp [Matrix.J, hij])
    rw [← formIsometrySubgroup_JFin_eq_GLSymplecticFin (R := ℤ), hJ]
    exact hinf_form (TauCeti.JFin m ℤ)
  have hcomm_Sp_Q : (MulAut.conj P • (TauCeti.GLSymplecticFin m ℤ).map ι).Commensurable
      ((formIsometrySubgroup Q).map ι) := by
    rw [← hinf_form Q, ← hinf_Sp]
    have hsmul : MulAut.conj P • (ι.range ⊓ formIsometrySubgroup (TauCeti.JFin m ℚ)) =
        (MulAut.conj P • ι.range) ⊓ Gℚ := by
      rw [hGQ_conj]; ext x; simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    rw [hsmul]; exact commensurable_inf_right hcomm_rat Gℚ
  let φ : TauCeti.GLSymplecticFin m ℤ →* GL (Fin (m + m)) ℚ :=
    (MulAut.conj P).toMonoidHom.comp (ι.comp (TauCeti.GLSymplecticFin m ℤ).subtype)
  let H : Subgroup (TauCeti.GLSymplecticFin m ℤ) := (Γ.map ι).comap φ
  have htop_map : (⊤ : Subgroup (TauCeti.GLSymplecticFin m ℤ)).map φ =
      MulAut.conj P • (TauCeti.GLSymplecticFin m ℤ).map ι := by
    ext x; simp only [φ, Subgroup.mem_map, Subgroup.mem_top, true_and, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      MulAut.smul_def, ← map_inv, MulAut.conj_apply]
    exact ⟨fun ⟨⟨g, hg⟩, h⟩ ↦ ⟨g, hg, by rw [← h]; group⟩,
           fun ⟨g, hg, h⟩ ↦ ⟨⟨g, hg⟩, by dsimp; rw [h]; group⟩⟩
  have hH_comm_Q : (H.map φ).Commensurable ((formIsometrySubgroup Q).map ι) :=
    (htop_map ▸ (Subgroup.Commensurable.top_right_iff.mpr hfin).map φ).trans hcomm_Sp_Q
  have hΓ_comm_Q_rat : (Γ.map ι).Commensurable ((formIsometrySubgroup Q).map ι) := by
    have := hH_comm_Q.1
    exact ⟨Subgroup.isFiniteRelIndex_of_le_left _ (Subgroup.map_comap_le φ (Γ.map ι)),
      ⟨by simp [Subgroup.relIndex_eq_one.mpr (Subgroup.map_mono hΓ)]⟩⟩
  rw [isFormArithmetic_iff_commensurable]
  exact ⟨hΓ, (Subgroup.Commensurable.map_injective_iff map_intCast_injective).mp hΓ_comm_Q_rat⟩

end Matrix.GeneralLinearGroup
