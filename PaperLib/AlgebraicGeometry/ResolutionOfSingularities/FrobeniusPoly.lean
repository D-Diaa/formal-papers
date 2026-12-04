/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronPreparation
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Frobenius Polynomial Non-Divisibility and Diagonal Solvability Helpers

This module provides the polynomial/Frobenius engine used in the universal translated `u`-chart
polyhedron theorem (`PolyhedronTranslate.lean`):

1. `dvd_pow_of_eval_mem_span_pow`: divisibility by `q^ν` in `k[X]` from evaluation lying in
   `(v')^ν` in a local domain `D` where `v' = q(w')` generates the maximal ideal.
2. `frobenius_poly_not_mem_span_pow` and `frobenius_poly_not_mem_span_pow_deg_one`: the 5-line
   Frobenius polynomial lemma showing `P(w') - g^{q_pow} ∉ (v')^{q_pow * s}` whenever
   `P ∈ k[X]` is not a `q_pow`-th power and `deg P < q_pow * deg q * s` (or `< ν` when `deg q = 1`).
3. `char_frobenius_decomp`: decomposes any `m ≥ 1` over a field `k` as `m = q_pow * m₀` with
   `m₀ ≠ 0` in `k`, Frobenius additive on `q_pow`-th powers, and `C(m, l) = 0` for
   `m - q_pow < l < m`.
4. `isDiagonalSolvable_of_poly_shift_zero`: converts vanishing of shifted univariate face
   polynomials `Q_k(X)` into `IsDiagonalSolvable`.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial

namespace AlgebraicGeometry

section FrobeniusPolyLemma

/-- In a local domain `D` over a field `k` with `maximalIdeal D = Ideal.span {v'}` and
`v' = (q.map ι).eval w'` for an irreducible `q ∈ k[X]`, if `(h.map ι).eval w' ∈ Ideal.span {v'}^ν`
then `q ^ ν ∣ h` in `k[X]`. -/
theorem dvd_pow_of_eval_mem_span_pow {k : Type*} [Field k] {D : Type*} [CommRing D] [IsDomain D]
    [IsLocalRing D] (ι : k →+* D) {v' w' : D} (hv'_ne : v' ≠ 0)
    (hv'_span : Ideal.span {v'} = maximalIdeal D) {q : Polynomial k} (hq_irr : Irreducible q)
    (hv'_eq : v' = (q.map ι).eval w') (h : Polynomial k) (ν : ℕ)
    (hmem : (h.map ι).eval w' ∈ Ideal.span {v'} ^ ν) :
    q ^ ν ∣ h := by
  induction ν generalizing h with
  | zero => simp
  | succ ν ih =>
    have hmem1 : (h.map ι).eval w' ∈ maximalIdeal D := by
      rw [← hv'_span]
      exact Ideal.pow_le_self (Nat.succ_ne_zero ν) hmem
    let ρ : k →+* ResidueField D := (residue D).comp ι
    have hq_root : (q.map ρ).eval (residue D w') = 0 := by
      have h1 : residue D ((q.map ι).eval w') = 0 := by
        rw [← hv'_eq, residue_eq_zero_iff, ← hv'_span]; exact Ideal.subset_span rfl
      simpa [ρ, Polynomial.eval_map, Polynomial.hom_eval₂] using h1
    have hh_root : (h.map ρ).eval (residue D w') = 0 := by
      have h1 : residue D ((h.map ι).eval w') = 0 := (residue_eq_zero_iff _).mpr hmem1
      simpa [ρ, Polynomial.eval_map, Polynomial.hom_eval₂] using h1
    let kerEv : Ideal (Polynomial k) := RingHom.ker (Polynomial.eval₂RingHom ρ (residue D w'))
    have hq_ker : q ∈ kerEv := by
      rw [RingHom.mem_ker, Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map]; exact hq_root
    have hh_ker : h ∈ kerEv := by
      rw [RingHom.mem_ker, Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map]; exact hh_root
    have hq_max : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq_irr
    have hker_ne : kerEv ≠ ⊤ := fun htop ↦ by
      have h1 : (1 : Polynomial k) ∈ kerEv := htop ▸ trivial
      rw [RingHom.mem_ker, map_one] at h1
      exact one_ne_zero h1
    have hker_eq : Ideal.span {q} = kerEv :=
      hq_max.eq_of_le hker_ne ((Ideal.span_singleton_le_iff_mem kerEv).mpr hq_ker)
    obtain ⟨h₁, rfl⟩ := Ideal.mem_span_singleton.mp (hker_eq ▸ hh_ker)
    have hmul : v' * (h₁.map ι).eval w' ∈ Ideal.span {v'} ^ (ν + 1) := by
      simpa [hv'_eq, Polynomial.map_mul, Polynomial.eval_mul] using hmem
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmul
    obtain ⟨r, hr⟩ := hmul
    have hr' : (h₁.map ι).eval w' = v' ^ ν * r :=
      mul_left_cancel₀ hv'_ne (by rw [hr, pow_succ']; ring)
    have h1_mem : (h₁.map ι).eval w' ∈ Ideal.span {v'} ^ ν := by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact ⟨r, hr'⟩
    obtain ⟨t, ht⟩ := ih h₁ h1_mem
    exact ⟨t, by rw [ht, pow_succ']; ring⟩

/-- Lifting modulo `(v')^s`: if `residue D w'` generates `ResidueField D` over `k` and
`v' = q(w')` generates `maximalIdeal D`, then every `g : D` is approximated mod `(v')^s` by a
polynomial `h ∈ k[X]` of degree `< deg(q) * s` (and `h = 0` when `s = 0`). -/
private lemma exists_poly_approx_of_res_gen {k : Type*} [Field k] {D : Type*} [CommRing D]
    [IsLocalRing D] (ι : k →+* D) {v' w' : D}
    (hv'_span : Ideal.span {v'} = maximalIdeal D) {q : Polynomial k} (hq_monic : q.Monic)
    (hq_irr : Irreducible q) (hv'_eq : v' = (q.map ι).eval w')
    (hres_gen : ∀ y : ResidueField D,
      ∃ h : Polynomial k, (h.map ((residue D).comp ι)).eval (residue D w') = y)
    (s : ℕ) (g : D) :
    ∃ h : Polynomial k, (s = 0 → h = 0) ∧ (0 < s → h.natDegree < q.natDegree * s) ∧
      g - (h.map ι).eval w' ∈ Ideal.span {v'} ^ s := by
  have hq_deg : 1 ≤ q.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have h1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic h0
    exact hq_irr.not_isUnit (h1 ▸ isUnit_one)
  have hq_ne1 : q ≠ 1 := fun h1 ↦ hq_irr.not_isUnit (h1 ▸ isUnit_one)
  induction s generalizing g with
  | zero =>
    exact ⟨0, fun _ ↦ rfl, fun h ↦ absurd h (lt_irrefl 0), by
      rw [pow_zero, Ideal.one_eq_top]; trivial⟩
  | succ s ih =>
    obtain ⟨h_raw, h_raw_ev⟩ := hres_gen (residue D g)
    let h₀ : Polynomial k := h_raw %ₘ q
    have hh₀_deg : h₀.natDegree < q.natDegree :=
      Polynomial.natDegree_modByMonic_lt h_raw hq_monic hq_ne1
    have hsub_m : g - (h₀.map ι).eval w' ∈ maximalIdeal D := by
      rw [← residue_eq_zero_iff, map_sub]
      have hrem : h_raw = h₀ + q * (h_raw /ₘ q) := (Polynomial.modByMonic_add_div h_raw q).symm
      have hres_q : residue D ((q.map ι).eval w') = 0 := by
        rw [← hv'_eq, residue_eq_zero_iff, ← hv'_span]; exact Ideal.subset_span rfl
      have hres_eq : residue D ((h₀.map ι).eval w') = residue D ((h_raw.map ι).eval w') := by
        have := congrArg (fun p : Polynomial k ↦ residue D ((p.map ι).eval w')) hrem
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
          Polynomial.eval_mul, map_add, map_mul, hres_q, zero_mul, add_zero] at this
        exact this.symm
      rw [hres_eq]
      have hraw_r : residue D ((h_raw.map ι).eval w') =
          (h_raw.map ((residue D).comp ι)).eval (residue D w') := by
        simp [Polynomial.eval_map, Polynomial.hom_eval₂]
      rw [hraw_r, h_raw_ev, sub_self]
    rw [← hv'_span, Ideal.mem_span_singleton] at hsub_m
    obtain ⟨g₁, hg₁⟩ := hsub_m
    obtain ⟨h₁, hh₁_0, hh₁_deg, hh₁_mem⟩ := ih g₁
    refine ⟨h₀ + q * h₁, fun h ↦ absurd h (Nat.succ_ne_zero s), fun _ ↦ ?_, ?_⟩
    · by_cases hs0 : s = 0
      · subst hs0; rw [hh₁_0 rfl, mul_zero, add_zero, zero_add, mul_one]; exact hh₀_deg
      · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
        have hqh₁ : (q * h₁).natDegree < q.natDegree * (s + 1) := by
          have h1 := Polynomial.natDegree_mul_le (p := q) (q := h₁)
          have h2 := hh₁_deg hs_pos
          rw [mul_add, mul_one]; omega
        have hh₀_lt : h₀.natDegree < q.natDegree * (s + 1) := by
          have : q.natDegree ≤ q.natDegree * (s + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos s)
          omega
        exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hh₀_lt hqh₁)
    · have hdiff : g - ((h₀ + q * h₁).map ι).eval w' = v' * (g₁ - (h₁.map ι).eval w') := by
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
          ← hv'_eq]
        linear_combination hg₁
      rw [hdiff, pow_succ']
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hh₁_mem

/-- **The 5-Line Frobenius Polynomial Lemma** (all characteristics, arbitrary residue degree `d`):
If `P ∈ k[X]` is NOT a `q_pow`-th power in `k[X]`, and `P.natDegree < q_pow * q.natDegree * s`
(`s ≥ 1`), then for EVERY `g ∈ D`, `P(w') - g ^ q_pow ∉ Ideal.span {v'} ^ (q_pow * s)`. -/
theorem frobenius_poly_not_mem_span_pow {k : Type*} [Field k] {D : Type*} [CommRing D] [IsDomain D]
    [IsLocalRing D] (ι : k →+* D) {v' w' : D} (hv'_ne : v' ≠ 0)
    (hv'_span : Ideal.span {v'} = maximalIdeal D) {q : Polynomial k} (hq_monic : q.Monic)
    (hq_irr : Irreducible q) (hv'_eq : v' = (q.map ι).eval w')
    (hres_gen : ∀ y : ResidueField D,
      ∃ h : Polynomial k, (h.map ((residue D).comp ι)).eval (residue D w') = y)
    {q_pow : ℕ} (hq_pow_pos : 1 ≤ q_pow)
    (hfrob : ∀ x y : D, (x - y) ^ q_pow = x ^ q_pow - y ^ q_pow)
    {P : Polynomial k} (hnot_pow : ∀ h : Polynomial k, P ≠ h ^ q_pow)
    {s : ℕ} (hs : 1 ≤ s) (hdeg : P.natDegree < q_pow * q.natDegree * s) (g : D) :
    (P.map ι).eval w' - g ^ q_pow ∉ Ideal.span {v'} ^ (q_pow * s) := by
  intro hmem
  obtain ⟨h, _, hh_deg, hh_mem⟩ :=
    exists_poly_approx_of_res_gen ι hv'_span hq_monic hq_irr hv'_eq hres_gen s g
  have hpow_mem : g ^ q_pow - ((h ^ q_pow).map ι).eval w' ∈ Ideal.span {v'} ^ (q_pow * s) := by
    rw [Polynomial.map_pow, Polynomial.eval_pow, ← hfrob]
    have h1 := Ideal.pow_mem_pow hh_mem q_pow
    rwa [← pow_mul, mul_comm s q_pow] at h1
  have hdiff_mem : ((P - h ^ q_pow).map ι).eval w' ∈ Ideal.span {v'} ^ (q_pow * s) := by
    rw [Polynomial.map_sub, Polynomial.eval_sub]
    simpa using add_mem hmem hpow_mem
  have hdvd : q ^ (q_pow * s) ∣ P - h ^ q_pow :=
    dvd_pow_of_eval_mem_span_pow ι hv'_ne hv'_span hq_irr hv'_eq (P - h ^ q_pow) (q_pow * s)
      hdiff_mem
  have hne0 : P - h ^ q_pow ≠ 0 := sub_ne_zero.mpr (hnot_pow h)
  have hle : (q ^ (q_pow * s)).natDegree ≤ (P - h ^ q_pow).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hne0
  rw [hq_monic.natDegree_pow] at hle
  have hh_pow_lt : (h ^ q_pow).natDegree < q_pow * q.natDegree * s := by
    have h1 : (h ^ q_pow).natDegree ≤ q_pow * h.natDegree := Polynomial.natDegree_pow_le
    have h2 : h.natDegree < q.natDegree * s := hh_deg (by omega)
    have h3 : q_pow * h.natDegree < q_pow * (q.natDegree * s) :=
      Nat.mul_lt_mul_of_pos_left h2 (by omega)
    nlinarith
  have hsub_lt : (P - h ^ q_pow).natDegree < q_pow * q.natDegree * s :=
    (Polynomial.natDegree_sub_le P (h ^ q_pow)).trans_lt (max_lt hdeg hh_pow_lt)
  nlinarith

/-- Sharp `d = 1` version of the Frobenius Polynomial Lemma: when `q.natDegree = 1`,
`P.natDegree < ν` suffices to give `P(w') - g ^ q_pow ∉ Ideal.span {v'} ^ ν`. -/
theorem frobenius_poly_not_mem_span_pow_deg_one {k : Type*} [Field k] {D : Type*} [CommRing D]
    [IsDomain D] [IsLocalRing D] (ι : k →+* D) {v' w' : D} (hv'_ne : v' ≠ 0)
    (hv'_span : Ideal.span {v'} = maximalIdeal D) {q : Polynomial k} (hq_monic : q.Monic)
    (hq_irr : Irreducible q) (hq_deg1 : q.natDegree = 1) (hv'_eq : v' = (q.map ι).eval w')
    (hres_gen : ∀ y : ResidueField D,
      ∃ h : Polynomial k, (h.map ((residue D).comp ι)).eval (residue D w') = y)
    {q_pow : ℕ} (hq_pow_pos : 1 ≤ q_pow)
    (hfrob : ∀ x y : D, (x - y) ^ q_pow = x ^ q_pow - y ^ q_pow)
    {P : Polynomial k} (hnot_pow : ∀ h : Polynomial k, P ≠ h ^ q_pow)
    {ν : ℕ} (hdeg : P.natDegree < ν) (g : D) :
    (P.map ι).eval w' - g ^ q_pow ∉ Ideal.span {v'} ^ ν := by
  intro hmem
  let s : ℕ := (ν + q_pow - 1) / q_pow
  have hs_pos : 1 ≤ s := by
    have h1 : q_pow ≤ ν + q_pow - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < q_pow)).mpr (by omega)
  have hν_le : ν ≤ q_pow * s := by
    dsimp only [s]
    have hmod := Nat.div_add_mod (ν + q_pow - 1) q_pow
    have hlt := Nat.mod_lt (ν + q_pow - 1) (by omega : 0 < q_pow)
    omega
  have hsm1_lt : q_pow * (s - 1) < ν := by
    have h1 : q_pow * s ≤ ν + q_pow - 1 := Nat.mul_div_le (ν + q_pow - 1) q_pow
    rw [Nat.mul_sub_left_distrib, mul_one]; omega
  obtain ⟨h, _, hh_deg, hh_mem⟩ :=
    exists_poly_approx_of_res_gen ι hv'_span hq_monic hq_irr hv'_eq hres_gen s g
  have hpow_mem : g ^ q_pow - ((h ^ q_pow).map ι).eval w' ∈ Ideal.span {v'} ^ ν := by
    rw [Polynomial.map_pow, Polynomial.eval_pow, ← hfrob]
    have h1 := Ideal.pow_mem_pow hh_mem q_pow
    rw [← pow_mul, mul_comm s q_pow] at h1
    exact Ideal.pow_le_pow_right hν_le h1
  have hdiff_mem : ((P - h ^ q_pow).map ι).eval w' ∈ Ideal.span {v'} ^ ν := by
    rw [Polynomial.map_sub, Polynomial.eval_sub]
    simpa using add_mem hmem hpow_mem
  have hdvd : q ^ ν ∣ P - h ^ q_pow :=
    dvd_pow_of_eval_mem_span_pow ι hv'_ne hv'_span hq_irr hv'_eq (P - h ^ q_pow) ν hdiff_mem
  have hne0 : P - h ^ q_pow ≠ 0 := sub_ne_zero.mpr (hnot_pow h)
  have hle : (q ^ ν).natDegree ≤ (P - h ^ q_pow).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hne0
  rw [hq_monic.natDegree_pow, hq_deg1, mul_one] at hle
  have hh_lt : h.natDegree < s := by simpa [hq_deg1] using hh_deg (by omega)
  have hh_pow_lt : (h ^ q_pow).natDegree < ν := by
    have h1 : (h ^ q_pow).natDegree ≤ q_pow * h.natDegree := Polynomial.natDegree_pow_le
    have h2 : h.natDegree ≤ s - 1 := by omega
    have h3 : q_pow * h.natDegree ≤ q_pow * (s - 1) := Nat.mul_le_mul_left q_pow h2
    omega
  have hsub_lt : (P - h ^ q_pow).natDegree < ν :=
    (Polynomial.natDegree_sub_le P (h ^ q_pow)).trans_lt (max_lt hdeg hh_pow_lt)
  omega

/-- Characteristic decomposition of a positive integer `m ≥ 1` over a field `k`:
there exist `q_pow ≥ 1` and `m₀` such that `m = q_pow * m₀`, `(m₀ : k) ≠ 0`,
`(x - y) ^ q_pow = x ^ q_pow - y ^ q_pow` in every `k`-algebra `D`,
`((m.choose l : ℕ) : k) = 0` for all `m - q_pow < l < m`, and
`((m.choose (m - q_pow) : ℕ) : k) = (m₀ : k)`. -/
theorem char_frobenius_decomp (k : Type*) [Field k] {m : ℕ} (hm : 1 ≤ m) :
    ∃ (q_pow m₀ : ℕ), 1 ≤ q_pow ∧ m = q_pow * m₀ ∧ (m₀ : k) ≠ 0 ∧
      (∀ {D : Type*} [CommRing D], (k →+* D) → ∀ x y : D,
        (x - y) ^ q_pow = x ^ q_pow - y ^ q_pow) ∧
      (∀ l : ℕ, m - q_pow < l → l < m → ((m.choose l : ℕ) : k) = 0) ∧
      ((m.choose (m - q_pow) : ℕ) : k) = (m₀ : k) := by
  by_cases hp0 : ringChar k = 0
  · refine ⟨1, m, le_rfl, (one_mul m).symm, ?_, fun _ x y ↦ by simp,
      fun l h1 h2 ↦ by omega, ?_⟩
    · have _ : CharP k 0 := ⟨by simpa [hp0] using ringChar.spec k⟩
      have _ : CharZero k := CharP.charP_to_charZero k
      exact Nat.cast_ne_zero.mpr (by omega)
    · rw [Nat.choose_symm (by omega), Nat.choose_one_right]
  · set p : ℕ := ringChar k
    have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    have _ : Fact (Nat.Prime p) := ⟨hp_prime⟩
    set e : ℕ := m.factorization p
    set q_pow : ℕ := p ^ e
    have hq_pos : 1 ≤ q_pow := Nat.one_le_pow e p hp_prime.pos
    have hdvd : q_pow ∣ m := Nat.ordProj_dvd m p
    set m₀ : ℕ := m / q_pow
    have hm_eq : m = q_pow * m₀ := (Nat.mul_div_cancel' hdvd).symm
    have hm₀_pos : 1 ≤ m₀ := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hm_eq; omega
    have hndvd : ¬ p ∣ m₀ := by
      intro hp_dvd
      have h1 : p ^ (e + 1) ∣ m := by
        rw [hm_eq, pow_succ]
        exact mul_dvd_mul_left q_pow hp_dvd
      have h2 := (hp_prime.pow_dvd_iff_le_factorization (by omega)).mp h1
      dsimp only [e] at h2; omega
    have hm₀_ne : (m₀ : k) ≠ 0 := fun h0 ↦ hndvd ((CharP.cast_eq_zero_iff k p m₀).mp h0)
    have hpoly_eq : (Polynomial.X + 1 : Polynomial k) ^ m =
        (Polynomial.X ^ q_pow + 1 : Polynomial k) ^ m₀ := by
      rw [hm_eq, pow_mul, add_pow_char_pow (Polynomial.X : Polynomial k) 1 p e, one_pow]
    have hcoeff_eq : ∀ l : ℕ, l ≤ m →
        ((m.choose l : ℕ) : k) = if q_pow ∣ l then ((m₀.choose (l / q_pow) : ℕ) : k) else 0 := by
      intro l hlm
      have hc := congrArg (fun f : Polynomial k ↦ f.coeff l) hpoly_eq
      have hLHS : ((Polynomial.X + 1 : Polynomial k) ^ m).coeff l = ((m.choose l : ℕ) : k) := by
        rw [add_pow, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single l]
        · rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, mul_comm, Polynomial.coeff_C_mul_X_pow]
          simp
        · intro b _ hbl
          rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, mul_comm, Polynomial.coeff_C_mul_X_pow]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hbl
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hlm)) hnot
      have hRHS : ((Polynomial.X ^ q_pow + 1 : Polynomial k) ^ m₀).coeff l =
          if q_pow ∣ l then ((m₀.choose (l / q_pow) : ℕ) : k) else 0 := by
        rw [add_pow, Polynomial.finsetSum_coeff]
        split_ifs with hd
        · have hl_div_le : l / q_pow ≤ m₀ := by
            obtain ⟨r, rfl⟩ := hd
            rw [Nat.mul_div_cancel_left r (by omega)]
            exact Nat.le_of_mul_le_mul_left (by omega : q_pow * r ≤ q_pow * m₀) (by omega)
          rw [Finset.sum_eq_single (l / q_pow)]
          · rw [← pow_mul, Nat.mul_div_cancel' hd, one_pow, mul_one, ← Polynomial.C_eq_natCast,
              mul_comm, Polynomial.coeff_C_mul_X_pow]
            simp
          · intro b _ hbl
            rw [← pow_mul, one_pow, mul_one, ← Polynomial.C_eq_natCast, mul_comm,
              Polynomial.coeff_C_mul_X_pow]
            refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hbl
            have : q_pow * b / q_pow = l / q_pow := congrArg (· / q_pow) h.symm
            rwa [Nat.mul_div_cancel_left b (by omega)] at this
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hl_div_le)) hnot
        · refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [← pow_mul, one_pow, mul_one, ← Polynomial.C_eq_natCast, mul_comm,
            Polynomial.coeff_C_mul_X_pow]
          exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨b, h⟩ hd
      rw [hLHS, hRHS] at hc; exact hc
    refine ⟨q_pow, m₀, hq_pos, hm_eq, hm₀_ne, ?_, ?_, ?_⟩
    · intro D _ ι x y
      by_cases hsub : Subsingleton D
      · exact Subsingleton.elim _ _
      · have _ : Nontrivial D := not_subsingleton_iff_nontrivial.mp hsub
        have _ : CharP D p := by
          refine ⟨fun n ↦ ?_⟩
          constructor
          · intro hn
            by_contra hndiv
            have hne : (n : k) ≠ 0 := fun h0 ↦ hndiv ((CharP.cast_eq_zero_iff k p n).mp h0)
            have h1 : (1 : D) = 0 := by
              calc (1 : D) = ι ((n : k) * (n : k)⁻¹) := by rw [mul_inv_cancel₀ hne, map_one]
                _ = (n : D) * ι (n : k)⁻¹ := by rw [map_mul, map_natCast]
                _ = 0 := by rw [hn, zero_mul]
            exact one_ne_zero h1
          · intro hdiv; rw [← map_natCast ι, (CharP.cast_eq_zero_iff k p n).mpr hdiv, map_zero]
        have hadd := add_pow_char_pow (x - y) y p e
        rw [sub_add_cancel] at hadd
        exact eq_sub_of_add_eq hadd.symm
    · intro l h1 h2
      have hc := hcoeff_eq l h2.le
      have hnd : ¬ q_pow ∣ l := fun ⟨r, hr⟩ ↦ by
        rw [hm_eq, hr] at h1 h2
        have hlt1 : r < m₀ := Nat.lt_of_mul_lt_mul_left h2
        have hle1 : r ≤ m₀ - 1 := by omega
        have h2' : q_pow * r ≤ q_pow * (m₀ - 1) := Nat.mul_le_mul_left q_pow hle1
        rw [Nat.mul_sub_left_distrib, mul_one] at h2'; omega
      rw [hc, ite_eq_right_iff.mpr (fun h ↦ absurd h hnd)]
    · have hle : m - q_pow ≤ m := Nat.sub_le m q_pow
      have hc := hcoeff_eq (m - q_pow) hle
      have hsub_eq : m - q_pow = q_pow * (m₀ - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← hm_eq]
      have hd : q_pow ∣ m - q_pow := ⟨m₀ - 1, hsub_eq⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h), hsub_eq,
        Nat.mul_div_cancel_left (m₀ - 1) (by omega),
        Nat.choose_symm (by omega), Nat.choose_one_right] at hc
      rwa [hsub_eq]

/-- If the diagonal face polynomials `P_k(X)` at integer `δ = n + 1` vanish identically for all
`k < m` after shifting `Z ↦ Z + h(X)` (with `deg h ≤ n + 1`), then `f` is diagonally solvable at
`(u, v, z)` (contradicting `IsPrepared`). -/
theorem isDiagonalSolvable_of_poly_shift_zero {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z f : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {m n : ℕ} (hn : 1 ≤ n)
    (hδ : deltaInv hdim hspan f m = (((n + 1 : ℕ) : ℚ) : WithTop ℚ))
    (P : ℕ → Polynomial (ResidueField S))
    (hP_coeff : ∀ k ≤ m, ∀ j : ℕ, (P k).coeff j =
      if j ≤ (n + 1) * (m - k) then
        taylorCoeff hdim hspan f
          (Finsupp.single 0 ((n + 1) * (m - k) - j) + Finsupp.single 1 j + Finsupp.single 2 k)
      else 0)
    (h : Polynomial (ResidueField S)) (hh_deg : h.natDegree ≤ n + 1)
    (c : ResidueField S)
    (hpoly_eq : ∀ k ≤ m,
      ∑ l ∈ Finset.Icc k m,
        ((l.choose k : ℕ) : Polynomial (ResidueField S)) * P l * h ^ (l - k) =
      if k = m then Polynomial.C c else 0) :
    IsDiagonalSolvable hdim hspan f m := by
  classical
  have hd_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hinv : (0 : ℚ) < (((n + 1 : ℕ) : ℚ))⁻¹ := inv_pos.mpr hd_pos
  have hf_w : f ∈ weightedIdeal u v z (((n + 1 : ℕ) : ℚ)⁻¹) (((n + 1 : ℕ) : ℚ)⁻¹) m :=
    (le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hd_pos).mp (le_of_eq hδ.symm)
  let H : MvPolynomial (Fin 2) (ResidueField S) :=
    ∑ j ∈ Finset.range (n + 2), MvPolynomial.C (h.coeff j) * X 0 ^ (n + 1 - j) * X 1 ^ j
  have hH_hom : H.IsHomogeneous (n + 1) := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
    have hj_le : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 := (MvPolynomial.isHomogeneous_C (Fin 2) (h.coeff j)).mul
      ((MvPolynomial.isHomogeneous_X (ResidueField S) (0 : Fin 2)).pow (n + 1 - j))
    have h2 := h1.mul ((MvPolynomial.isHomogeneous_X (ResidueField S) (1 : Fin 2)).pow j)
    simpa [Nat.sub_add_cancel hj_le] using h2
  refine ⟨n + 1, by omega, hδ, -H, c, hH_hom.neg, ?_⟩
  let LHS := weightedInitialForm hdim hspan hinv hinv m hf_w
  let RHS : MvPolynomial (Fin 3) (ResidueField S) :=
    MvPolynomial.C c * (X 2 + rename Fin.castSucc (-H)) ^ m
  change LHS = RHS
  let ev : MvPolynomial (Fin 3) (ResidueField S) →ₐ[ResidueField S]
      Polynomial (Polynomial (ResidueField S)) :=
    MvPolynomial.aeval ![1, Polynomial.C Polynomial.X, Polynomial.X]
  have halg (r : ResidueField S) :
      algebraMap (ResidueField S) (Polynomial (Polynomial (ResidueField S))) r =
      Polynomial.C (Polynomial.C r) := rfl
  have hmon_ev (s : Fin 3 →₀ ℕ) (a : ResidueField S) (k j : ℕ) :
      ((ev (monomial s a)).coeff k).coeff j = if s 2 = k ∧ s 1 = j then a else 0 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
      map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
    dsimp only [ev]
    rw [aeval_C, halg, aeval_X, aeval_X, aeval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, one_mul,
      ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases hk2 : s 2 = k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk2.symm h), Polynomial.coeff_C_mul_X_pow]
      by_cases hj1 : s 1 = j
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj1.symm h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hk2, hj1⟩ h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hj1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hj1)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk2), Polynomial.coeff_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hk2)]
  have hH_ev : ev (rename Fin.castSucc H) = Polynomial.C h := by
    dsimp only [H]; rw [map_sum, map_sum]
    have hsum : ∑ j ∈ Finset.range (n + 2),
        ev (rename Fin.castSucc (MvPolynomial.C (h.coeff j) * X 0 ^ (n + 1 - j) * X 1 ^ j)) =
        Polynomial.C (∑ j ∈ Finset.range (n + 2), Polynomial.C (h.coeff j) * Polynomial.X ^ j) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [ev, map_mul, map_pow, halg]
    rw [hsum]; congr 1; ext j; rw [Polynomial.finsetSum_coeff]
    by_cases hj : j < n + 2
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [Polynomial.coeff_C_mul_X_pow]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij
      · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact Finset.sum_eq_zero fun i hi ↦ by
        have := Finset.mem_range.mp hi
        rw [Polynomial.coeff_C_mul_X_pow]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hRHS_ev : ev RHS = Polynomial.C (Polynomial.C c) * (Polynomial.X - Polynomial.C h) ^ m := by
    dsimp only [RHS]; rw [map_mul, map_pow, map_add, map_neg, map_neg, hH_ev]
    dsimp only [ev]; rw [aeval_C, halg, aeval_X]
    simp [sub_eq_add_neg]
  have hLHS_ev : ev LHS = ∑ l ∈ Finset.range (m + 1), Polynomial.C (P l) * Polynomial.X ^ l := by
    ext k j
    have hrhs_c : (∑ l ∈ Finset.range (m + 1), Polynomial.C (P l) * Polynomial.X ^ l).coeff k =
        if k ≤ m then P k else 0 := by
      rw [Polynomial.finsetSum_coeff]
      split_ifs with hkm
      · rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk
          rw [Polynomial.coeff_C_mul_X_pow]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hlk
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)) hnot
      · exact Finset.sum_eq_zero fun l hl ↦ by
          have := Finset.mem_range.mp hl
          rw [Polynomial.coeff_C_mul_X_pow]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hrhs_c]
    conv_lhs => rw [LHS.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
      Finset.sum_congr rfl fun s _ ↦ hmon_ev s (LHS.coeff s) k j]
    have hwt_s (s : Fin 3 →₀ ℕ) (hs : s ∈ LHS.support) :
        s 2 ≤ m ∧ s 0 + s 1 = (n + 1) * (m - s 2) := by
      have hw := weightedInitialForm_isWeightedHomogeneous hdim hspan hinv hinv m hf_w s hs
      rw [monomialWeight_def] at hw
      have hs2_le : s 2 ≤ m := Nat.cast_le.mp (show (s 2 : ℚ) ≤ (m : ℚ) by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) (s 0)) hinv.le,
          mul_nonneg (Nat.cast_nonneg (α := ℚ) (s 1)) hinv.le])
      have hsum : ((s 0 + s 1 : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) * ((m - s 2 : ℕ) : ℚ) := by
        push_cast; rw [Nat.cast_sub hs2_le]
        have h1 : ((s 0 : ℚ) + (s 1 : ℚ)) * (((n + 1 : ℕ) : ℚ)⁻¹) = (m : ℚ) - (s 2 : ℚ) := by
          linarith
        have h2 := congrArg (· * ((n + 1 : ℕ) : ℚ)) h1
        rw [mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one] at h2
        push_cast at h2 ⊢; linarith
      exact ⟨hs2_le, Nat.cast_injective (by exact_mod_cast hsum)⟩
    split_ifs with hkm
    · rw [hP_coeff k hkm j]
      split_ifs with hjle
      · let s0 : Fin 3 →₀ ℕ :=
          Finsupp.single 0 ((n + 1) * (m - k) - j) + Finsupp.single 1 j + Finsupp.single 2 k
        have hs0_wt : monomialWeight (((n + 1 : ℕ) : ℚ)⁻¹) (((n + 1 : ℕ) : ℚ)⁻¹) s0 = (m : ℚ) := by
          rw [monomialWeight_def]
          have h0 : s0 0 = (n + 1) * (m - k) - j := by simp [s0]
          have h1 : s0 1 = j := by simp [s0]
          have h2 : s0 2 = k := by simp [s0]
          rw [h0, h1, h2, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hjle, Nat.cast_mul,
            mul_right_comm, mul_inv_cancel₀ hd_pos.ne', one_mul, Nat.cast_sub hkm]; ring
        have hs0_c : LHS.coeff s0 = taylorCoeff hdim hspan f s0 := by
          dsimp only [LHS]
          rw [coeff_weightedInitialForm, ite_eq_left_iff.mpr (fun h ↦ absurd hs0_wt h)]
        by_cases hmem : s0 ∈ LHS.support
        · rw [Finset.sum_eq_single s0]
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [s0]) h)]; exact hs0_c
          · intro s hs hsne; refine ite_eq_right_iff.mpr fun ⟨h2, h1⟩ ↦ absurd ?_ hsne
            have hsum := (hwt_s s hs).2
            rw [h2, h1] at hsum
            ext i; fin_cases i
            · simp [s0]; omega
            · simp [s0, h1]
            · simp [s0, h2]
          · intro hnot; exact absurd hmem hnot
        · rw [Finset.sum_eq_zero fun s hs ↦ ite_eq_right_iff.mpr (fun ⟨h2, h1⟩ ↦ absurd (by
            have hsum := (hwt_s s hs).2
            rw [h2, h1] at hsum
            have heq : s = s0 := by ext i; fin_cases i <;> simp [s0] <;> omega
            rwa [← heq]) hmem), ← hs0_c, notMem_support_iff.mp hmem]
      · exact Finset.sum_eq_zero fun s hs ↦ ite_eq_right_iff.mpr fun ⟨h2, h1⟩ ↦ by
          have hsum := (hwt_s s hs).2; rw [h2, h1] at hsum; omega
    · simp only [Polynomial.coeff_zero]
      exact Finset.sum_eq_zero fun s hs ↦ ite_eq_right_iff.mpr fun ⟨h2, _⟩ ↦ by
        have hle := (hwt_s s hs).1; omega
  have hev_eq : ev LHS = ev RHS := by
    rw [hLHS_ev, hRHS_ev]
    have hcomp_eq : (∑ l ∈ Finset.range (m + 1), Polynomial.C (P l) * Polynomial.X ^ l).comp
        (Polynomial.X + Polynomial.C h) = Polynomial.C (Polynomial.C c) * Polynomial.X ^ m := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_); rw [Polynomial.sum_comp]
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      have hterm (l : ℕ) :
          (Polynomial.C (P l) * (Polynomial.X + Polynomial.C h) ^ l).coeff k =
            if k ≤ l then ((l.choose k : ℕ) : Polynomial (ResidueField S)) * P l * h ^ (l - k)
            else 0 := by
        rw [add_pow, Finset.mul_sum, Polynomial.finsetSum_coeff]
        split_ifs with hkl
        · rw [Finset.sum_eq_single k]
          · rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
              show Polynomial.C (P l) * (Polynomial.X ^ k * Polynomial.C (h ^ (l - k)) *
                Polynomial.C ((l.choose k : ℕ) : Polynomial (ResidueField S))) =
                Polynomial.C (((l.choose k : ℕ) : Polynomial (ResidueField S)) * P l *
                  h ^ (l - k)) * Polynomial.X ^ k by simp only [Polynomial.C_mul]; ring,
              Polynomial.coeff_C_mul_X_pow]; simp
          · intro b _ hbk
            rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
              show Polynomial.C (P l) * (Polynomial.X ^ b * Polynomial.C (h ^ (l - b)) *
                Polynomial.C ((l.choose b : ℕ) : Polynomial (ResidueField S))) =
                Polynomial.C (((l.choose b : ℕ) : Polynomial (ResidueField S)) * P l *
                  h ^ (l - b)) * Polynomial.X ^ b by simp only [Polynomial.C_mul]; ring,
              Polynomial.coeff_C_mul_X_pow]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hbk
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkl)) hnot
        · exact Finset.sum_eq_zero fun b hb ↦ by
            have hbl := Finset.mem_range.mp hb
            rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
              show Polynomial.C (P l) * (Polynomial.X ^ b * Polynomial.C (h ^ (l - b)) *
                Polynomial.C ((l.choose b : ℕ) : Polynomial (ResidueField S))) =
                Polynomial.C (((l.choose b : ℕ) : Polynomial (ResidueField S)) * P l *
                  h ^ (l - b)) * Polynomial.X ^ b by simp only [Polynomial.C_mul]; ring,
              Polynomial.coeff_C_mul_X_pow]
            exact ite_eq_right_iff.mpr fun h ↦ by omega
      simp_rw [hterm]
      by_cases hkm : k ≤ m
      · rw [← Finset.sum_filter]
        have hfilt : (Finset.range (m + 1)).filter (fun l ↦ k ≤ l) = Finset.Icc k m := by
          ext l; simp [Finset.mem_Icc, Finset.mem_range]; omega
        rw [hfilt, hpoly_eq k hkm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
        exact Finset.sum_eq_zero fun l hl ↦ by
          have := Finset.mem_range.mp hl; exact ite_eq_right_iff.mpr (fun h ↦ by omega)
    have hcomp2 := congrArg (fun p ↦ p.comp (Polynomial.X - Polynomial.C h)) hcomp_eq
    rw [Polynomial.comp_assoc] at hcomp2
    have hid : (Polynomial.X + Polynomial.C h).comp (Polynomial.X - Polynomial.C h) =
        Polynomial.X := by simp
    rw [hid, Polynomial.comp_X] at hcomp2
    simpa [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      using hcomp2
  have hRHS_hom :
      IsWeightedHomogeneous3 (((n + 1 : ℕ) : ℚ)⁻¹) (((n + 1 : ℕ) : ℚ)⁻¹) (m : ℚ) RHS := by
    have hbase : IsWeightedHomogeneous3 (((n + 1 : ℕ) : ℚ)⁻¹) (((n + 1 : ℕ) : ℚ)⁻¹) 1
        (X 2 + rename Fin.castSucc (-H)) := by
      intro s hs
      rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h1 | h2
      · have hs2 : s = Finsupp.single 2 1 := by
          by_contra hne
          exact mem_support_iff.mp h1 (by
            rw [coeff_X]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
        subst hs2; simp [monomialWeight_def]
      · have h2' : s ∈ (rename Fin.castSucc H).support := by
          rwa [map_neg, support_neg] at h2
        rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 2)] at h2'
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2'
        have ht_deg := hH_hom (mem_support_iff.mp ht)
        have hsum : t 0 + t 1 = n + 1 := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using ht_deg
        rw [monomialWeight_def]
        have h0 : Finsupp.mapDomain Fin.castSucc t 0 = t 0 := by
          simpa using Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 2) t 0
        have h1' : Finsupp.mapDomain Fin.castSucc t 1 = t 1 := by
          simpa using Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 2) t 1
        have h2'' : Finsupp.mapDomain Fin.castSucc t 2 = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨i, hi⟩; fin_cases i <;> simp at hi
        rw [h0, h1', h2'', Nat.cast_zero, add_zero, ← add_mul, ← Nat.cast_add, hsum,
          mul_inv_cancel₀ hd_pos.ne']
    have hpow : ∀ r : ℕ, IsWeightedHomogeneous3 (((n + 1 : ℕ) : ℚ)⁻¹) (((n + 1 : ℕ) : ℚ)⁻¹)
        (r : ℚ) ((X 2 + rename Fin.castSucc (-H)) ^ r) := fun r ↦ by
      induction r with
      | zero =>
        intro s hs; rw [pow_zero] at hs
        have : s = 0 := by
          by_contra hne
          exact mem_support_iff.mp hs (by
            rw [coeff_one]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
        subst this; simp [monomialWeight_def]
      | succ r ih =>
        rw [pow_succ]; intro s hs
        obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
        rw [monomialWeight_add, ih t₁ ht₁, hbase t₂ ht₂, Nat.cast_succ]
    intro s hs
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
    have ht1 : t₁ = 0 := by
      by_contra hne
      exact mem_support_iff.mp ht₁ (by
        rw [coeff_C]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
    subst ht1; simpa using hpow m t₂ ht₂
  have hLHS_hom := weightedInitialForm_isWeightedHomogeneous hdim hspan hinv hinv m hf_w
  ext s
  have hwt_eq_c (P0 : MvPolynomial (Fin 3) (ResidueField S))
      (hP0 : IsWeightedHomogeneous3 (((n + 1 : ℕ) : ℚ)⁻¹) (((n + 1 : ℕ) : ℚ)⁻¹) (m : ℚ) P0)
      (hw : monomialWeight (((n + 1 : ℕ) : ℚ)⁻¹) (((n + 1 : ℕ) : ℚ)⁻¹) s = (m : ℚ)) :
      ((ev P0).coeff (s 2)).coeff (s 1) = P0.coeff s := by
    conv_lhs => rw [P0.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
      Finset.sum_congr rfl fun t _ ↦ hmon_ev t (P0.coeff t) (s 2) (s 1)]
    have huniq : ∀ t ∈ P0.support, t 2 = s 2 ∧ t 1 = s 1 → t = s := fun t ht ⟨h2, h1⟩ ↦ by
      have hwt := hP0 t ht; rw [monomialWeight_def] at hwt hw
      have h0q : (t 0 : ℚ) = (s 0 : ℚ) := by
        have : ((t 0 : ℚ) - (s 0 : ℚ)) * (((n + 1 : ℕ) : ℚ)⁻¹) = 0 := by
          rw [h1, h2] at hwt; linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hinv.ne')
      ext i; fin_cases i
      · exact Nat.cast_injective h0q
      · exact h1
      · exact h2
    by_cases hs_mem : s ∈ P0.support
    · rw [Finset.sum_eq_single s]
      · simp
      · intro t ht hne; exact ite_eq_right_iff.mpr fun h' ↦ absurd (huniq t ht h') hne
      · intro h'; exact absurd hs_mem h'
    · rw [Finset.sum_eq_zero fun t ht ↦ ite_eq_right_iff.mpr fun h' ↦
        absurd (huniq t ht h' ▸ ht) hs_mem, notMem_support_iff.mp hs_mem]
  by_cases hw : monomialWeight (((n + 1 : ℕ) : ℚ)⁻¹) (((n + 1 : ℕ) : ℚ)⁻¹) s = (m : ℚ)
  · rw [← hwt_eq_c LHS hLHS_hom hw, ← hwt_eq_c RHS hRHS_hom hw, hev_eq]
  · have h1 : LHS.coeff s = 0 := by
      by_contra hne; exact hw (hLHS_hom s (mem_support_iff.mpr hne))
    have h2 : RHS.coeff s = 0 := by
      by_contra hne; exact hw (hRHS_hom s (mem_support_iff.mpr hne))
    rw [h1, h2]

end FrobeniusPolyLemma

end AlgebraicGeometry
