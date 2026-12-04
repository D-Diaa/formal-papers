/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.HyperplaneRoth
public import PaperLib.NumberTheory.DiophantineApproximation.NumberFieldSiegel
public import PaperLib.NumberTheory.DiophantineApproximation.PlaceExtension
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.BlockSubst

import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Subspace

/-!
# Auxiliary Polynomial Construction via Siegel's Lemma

We establish the combinatorial simplex large-deviation estimate on `MvPolynomial.multiMons`,
local `normAbs` bounds for matrices, `blockSubst`, and `hasseDeriv`, and the Bombieri–Vaaler
Siegel construction (`NumberField.exists_aux_poly`) of a multihomogeneous auxiliary polynomial
vanishing below the simplex threshold in `s' + 1` coordinate systems.

## Main declarations

- `NumberField.card_multiMons_filter_lt_le`: Chebyshev/Markov simplex large-deviation bound on
  `MvPolynomial.multiMons`.
- `NumberField.prod_iSup_normAbs_inv_le`: product bound on inverse-matrix local sup-norms.
- `NumberField.exists_aux_poly`: Bombieri–Vaaler Siegel construction of a nonzero multihomogeneous
  auxiliary polynomial vanishing in all `s' + 1` coordinate systems below the simplex threshold.
-/

public noncomputable section

open Finset Function Matrix Module MvPolynomial Submodule TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators NumberField

namespace NumberField

/-! ### Section 1: Simplex large-deviation bound on `multiMons` -/

theorem card_multiMons_le_two_pow {m n : ℕ} (hn : 1 ≤ n) (d : Fin m → ℕ) :
    (#(multiMons (Fin n) d) : ℝ) ≤ (2 : ℝ) ^ (n * ∑ h : Fin m, d h) := by
  rw [card_multiMons, Fintype.card_fin]
  have hnat : ∏ h : Fin m, (n + d h - 1).choose (d h) ≤ 2 ^ (n * ∑ h : Fin m, d h) := by
    rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun h _ ↦ ?_
    rcases Nat.eq_zero_or_pos (d h) with h0 | hpos
    · simp [h0]
    · have hle : n + d h - 1 ≤ n * d h := by
        have : n + d h ≤ n * d h + 1 := by nlinarith
        omega
      calc (n + d h - 1).choose (d h)
          ≤ 2 ^ (n + d h - 1) := Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ (n * d h) := Nat.pow_le_pow_right (by norm_num) hle
  exact_mod_cast hnat

private theorem sum_finsuppAntidiag_coord {n d : ℕ} (hn : 0 < n) (i : Fin n) :
    ∑ k ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag d, (k i : ℝ) =
      ((#((Finset.univ : Finset (Fin n)).finsuppAntidiag d) : ℝ) * d) / n := by
  classical
  set Δ := (Finset.univ : Finset (Fin n)).finsuppAntidiag d
  have hsym (j : Fin n) : ∑ k ∈ Δ, (k j : ℝ) = ∑ k ∈ Δ, (k i : ℝ) := by
    let σ : Equiv.Perm (Fin n) := Equiv.swap i j
    refine Finset.sum_bij (fun k _ ↦ k.equivMapDomain σ) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_finsuppAntidiag] at hk ⊢
      refine ⟨?_, Finset.subset_univ _⟩
      calc ∑ l : Fin n, (k.equivMapDomain σ) l
          = ∑ l : Fin n, k (σ.symm l) :=
              Finset.sum_congr rfl fun l _ ↦ Finsupp.equivMapDomain_apply σ k l
        _ = ∑ l : Fin n, k l := Equiv.sum_comp σ.symm (fun l ↦ k l)
        _ = d := hk.1
    · intro k₁ _ k₂ _ heq
      ext l
      have h := congrArg (fun f : Fin n →₀ ℕ ↦ f (σ l)) heq
      simpa [Finsupp.equivMapDomain_apply] using h
    · intro k hk
      refine ⟨k.equivMapDomain σ.symm, ?_, ?_⟩
      · rw [Finset.mem_finsuppAntidiag] at hk ⊢
        refine ⟨?_, Finset.subset_univ _⟩
        calc ∑ l : Fin n, (k.equivMapDomain σ.symm) l
            = ∑ l : Fin n, k (σ l) :=
                Finset.sum_congr rfl fun l _ ↦ Finsupp.equivMapDomain_apply σ.symm k l
          _ = ∑ l : Fin n, k l := Equiv.sum_comp σ (fun l ↦ k l)
          _ = d := hk.1
      · ext l
        simp [Finsupp.equivMapDomain_apply]
    · intro k _
      have h1 : (k.equivMapDomain σ) i = k (σ.symm i) := Finsupp.equivMapDomain_apply σ k i
      rw [h1]
      simp [σ]
  have htot : ∑ j : Fin n, ∑ k ∈ Δ, (k j : ℝ) = (#Δ : ℝ) * d := by
    rw [Finset.sum_comm]
    calc ∑ k ∈ Δ, ∑ j : Fin n, (k j : ℝ)
        = ∑ _k ∈ Δ, (d : ℝ) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            exact_mod_cast (Finset.mem_finsuppAntidiag.mp hk).1
      _ = (#Δ : ℝ) * d := by simp
  have hconst : ∑ j : Fin n, ∑ k ∈ Δ, (k j : ℝ) = (n : ℝ) * ∑ k ∈ Δ, (k i : ℝ) := by
    calc ∑ j : Fin n, ∑ k ∈ Δ, (k j : ℝ)
        = ∑ _j : Fin n, ∑ k ∈ Δ, (k i : ℝ) := Finset.sum_congr rfl fun j _ ↦ hsym j
      _ = (n : ℝ) * ∑ k ∈ Δ, (k i : ℝ) := by simp
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eq_div_iff hn0, mul_comm, ← hconst, htot]

/-- Chebyshev/Markov simplex large-deviation bound on `multiMons (Fin n) d`:
for any coordinate `i : Fin n` and `δ > 0`, the number of multidegree-`d` exponents with
`∑ h, N (h, i) / d h < m * (1 / n - δ)` is at most `(1 / (m * δ ^ 2)) * #multiMons`. -/
theorem card_multiMons_filter_lt_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {d : Fin m → ℕ} (hd : ∀ h, 0 < d h) (i : Fin n) {δ : ℝ} (hδ : 0 < δ) :
    (#((multiMons (Fin n) d).filter fun N ↦
        ∑ h : Fin m, (N (h, i) : ℝ) / d h < (m : ℝ) * (1 / (n : ℝ) - δ)) : ℝ) ≤
      (1 / ((m : ℝ) * δ ^ 2)) * (#(multiMons (Fin n) d) : ℝ) := by
  classical
  let Δ : Fin m → Finset (Fin n →₀ ℕ) :=
    fun h ↦ (Finset.univ : Finset (Fin n)).finsuppAntidiag (d h)
  let PiΔ := Fintype.piFinset Δ
  let X : Fin m → (Fin n →₀ ℕ) → ℝ := fun h k ↦ (k i : ℝ) / (d h : ℝ) - 1 / (n : ℝ)
  have hmean (h : Fin m) : ∑ k ∈ Δ h, X h k = 0 := by
    have hdh : (d h : ℝ) ≠ 0 := by exact_mod_cast (hd h).ne'
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [X, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
    dsimp only [Δ]
    rw [sum_finsuppAntidiag_coord hn i]
    field_simp
    ring
  have hsq_le (h : Fin m) (k : Fin n →₀ ℕ) (hk : k ∈ Δ h) : (X h k) ^ 2 ≤ 1 := by
    have hk_le : k i ≤ d h := by
      have hsum := (Finset.mem_finsuppAntidiag.mp hk).1
      exact hsum ▸ Finset.single_le_sum (f := fun j ↦ k j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    have hdh : (0 : ℝ) < d h := by exact_mod_cast hd h
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : 0 ≤ (k i : ℝ) / d h := div_nonneg (Nat.cast_nonneg _) hdh.le
    have h1 : (k i : ℝ) / d h ≤ 1 := (div_le_one hdh).mpr (by exact_mod_cast hk_le)
    have hinv0 : 0 ≤ 1 / (n : ℝ) := by positivity
    have hinv1 : 1 / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hn1
    have habs : |X h k| ≤ 1 := abs_le.mpr ⟨by dsimp [X]; linarith, by dsimp [X]; linarith⟩
    nlinarith [sq_abs (X h k)]
  have hcross (h₁ h₂ : Fin m) (hne : h₁ ≠ h₂) :
      ∑ f ∈ PiΔ, X h₁ (f h₁) * X h₂ (f h₂) = 0 := by
    let g : Fin m → (Fin n →₀ ℕ) → ℝ := fun h k ↦
      if h = h₁ then X h₁ k else if h = h₂ then X h₂ k else 1
    have hprod_eq (f : Fin m → (Fin n →₀ ℕ)) :
        X h₁ (f h₁) * X h₂ (f h₂) = ∏ h : Fin m, g h (f h) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ h₁),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ h₂⟩)]
      have hrest : ∏ h ∈ (Finset.univ.erase h₁).erase h₂, g h (f h) = 1 := by
        refine Finset.prod_eq_one fun h hh ↦ ?_
        have h2 := (Finset.mem_erase.mp hh).1
        have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).1
        simp [g, h1, h2]
      rw [hrest, mul_one]
      simp [g, hne.symm]
    calc ∑ f ∈ PiΔ, X h₁ (f h₁) * X h₂ (f h₂)
        = ∑ f ∈ PiΔ, ∏ h : Fin m, g h (f h) := Finset.sum_congr rfl fun f _ ↦ hprod_eq f
      _ = ∏ h : Fin m, ∑ k ∈ Δ h, g h k := (Finset.prod_univ_sum Δ g).symm
      _ = 0 := Finset.prod_eq_zero (Finset.mem_univ h₁) (by simpa [g] using hmean h₁)
  have hmom2 : ∑ f ∈ PiΔ, (∑ h : Fin m, X h (f h)) ^ 2 ≤ (m : ℝ) * (#PiΔ : ℝ) := by
    have hexp (f : Fin m → (Fin n →₀ ℕ)) :
        (∑ h : Fin m, X h (f h)) ^ 2 =
          ∑ h₁ : Fin m, ∑ h₂ : Fin m, X h₁ (f h₁) * X h₂ (f h₂) := by
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc ∑ h₁ : Fin m, ∑ f ∈ PiΔ, ∑ h₂ : Fin m, X h₁ (f h₁) * X h₂ (f h₂)
        = ∑ h₁ : Fin m, ∑ h₂ : Fin m, ∑ f ∈ PiΔ, X h₁ (f h₁) * X h₂ (f h₂) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ h₁ : Fin m, ∑ f ∈ PiΔ, X h₁ (f h₁) * X h₁ (f h₁) := by
            refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
            rw [Finset.sum_eq_single h₁]
            · intro h₂ _ hne; exact hcross h₁ h₂ hne.symm
            · intro h; exact absurd (Finset.mem_univ h₁) h
      _ ≤ ∑ _h₁ : Fin m, ∑ _f ∈ PiΔ, (1 : ℝ) := by
            refine Finset.sum_le_sum fun h₁ _ ↦ Finset.sum_le_sum fun f hf ↦ ?_
            rw [← sq]
            exact hsq_le h₁ (f h₁) ((Fintype.mem_piFinset.mp hf) h₁)
      _ = (m : ℝ) * (#PiΔ : ℝ) := by simp
  let e : (Fin m → (Fin n →₀ ℕ)) ↪ (Fin m × Fin n →₀ ℕ) :=
    (Finsupp.equivFunOnFinite.symm.trans Finsupp.curryEquiv.symm).toEmbedding
  have he_apply (f : Fin m → (Fin n →₀ ℕ)) (h : Fin m) (j : Fin n) : e f (h, j) = f h j := by
    change (Finsupp.curryEquiv.symm (Finsupp.equivFunOnFinite.symm f)) (h, j) = f h j
    simp [Finsupp.uncurry_apply]
  have hmap_all : multiMons (Fin n) d = PiΔ.map e := by
    ext N
    simp only [mem_multiMons, Finset.mem_map, PiΔ, Fintype.mem_piFinset, Δ,
      Finset.mem_finsuppAntidiag]
    constructor
    · intro hN
      refine ⟨fun h ↦ Finsupp.curryEquiv N h, ?_, ?_⟩
      · intro h
        refine ⟨?_, Finset.subset_univ _⟩
        rw [← hN h]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Finsupp.curry_apply]
      · ext ⟨h, j⟩
        simp [he_apply, Finsupp.curry_apply]
    · rintro ⟨f, hf, rfl⟩ h
      simpa [he_apply] using (hf h).1
  have hcard_eq : #(multiMons (Fin n) d) = #PiΔ := by
    rw [hmap_all, Finset.card_map]
  let Sbad := PiΔ.filter fun f ↦
    ∑ h : Fin m, (f h i : ℝ) / d h < (m : ℝ) * (1 / (n : ℝ) - δ)
  have hbad_eq :
      #((multiMons (Fin n) d).filter fun N ↦
        ∑ h : Fin m, (N (h, i) : ℝ) / d h < (m : ℝ) * (1 / (n : ℝ) - δ)) = #Sbad := by
    have hmap :
        (multiMons (Fin n) d).filter
          (fun N ↦ ∑ h : Fin m, (N (h, i) : ℝ) / d h < (m : ℝ) * (1 / (n : ℝ) - δ)) =
          Sbad.map e := by
      rw [hmap_all]
      ext N
      simp only [Sbad, Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨⟨f, hf, rfl⟩, hlt⟩
        refine ⟨f, ⟨hf, ?_⟩, rfl⟩
        simpa [he_apply] using hlt
      · rintro ⟨f, ⟨hf, hlt⟩, rfl⟩
        refine ⟨⟨f, hf, rfl⟩, ?_⟩
        simpa [he_apply] using hlt
    rw [hmap, Finset.card_map]
  have hmarkov : ((m : ℝ) * δ) ^ 2 * (#Sbad : ℝ) ≤ (m : ℝ) * (#PiΔ : ℝ) := by
    calc ((m : ℝ) * δ) ^ 2 * (#Sbad : ℝ)
        = ∑ _f ∈ Sbad, ((m : ℝ) * δ) ^ 2 := by simp [mul_comm]
      _ ≤ ∑ f ∈ Sbad, (∑ h : Fin m, X h (f h)) ^ 2 := by
            refine Finset.sum_le_sum fun f hf ↦ ?_
            have hlt := (Finset.mem_filter.mp hf).2
            have hsumX : ∑ h : Fin m, X h (f h) < -((m : ℝ) * δ) := by
              simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              linarith
            have hmδ_pos : 0 < (m : ℝ) * δ := mul_pos (by exact_mod_cast hm) hδ
            nlinarith
      _ ≤ ∑ f ∈ PiΔ, (∑ h : Fin m, X h (f h)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
      _ ≤ (m : ℝ) * (#PiΔ : ℝ) := hmom2
  rw [hbad_eq, hcard_eq]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hden_pos : 0 < (m : ℝ) * δ ^ 2 := by positivity
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hden_pos]
  nlinarith

/-! ### Section 2: Local `normAbs` bounds for matrices, `blockSubst`, and `hasseDeriv` -/

theorem placeArchFactor_one {K : Type*} [Field K] [NumberField K] (v : Place K) :
    placeArchFactor (1 : ℝ) v = 1 := by
  cases v with
  | inl p => simp [placeArchFactor_inl]
  | inr w => simp [placeArchFactor_inr]

theorem placeArchFactor_mul {K : Type*} [Field K] [NumberField K]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (v : Place K) :
    placeArchFactor (a * b) v = placeArchFactor a v * placeArchFactor b v := by
  cases v with
  | inl p => simp [placeArchFactor_inl]
  | inr w => simp [placeArchFactor_inr, Real.mul_rpow ha hb]

theorem placeArchFactor_pow {K : Type*} [Field K] [NumberField K]
    {a : ℝ} (ha : 0 ≤ a) (k : ℕ) (v : Place K) :
    placeArchFactor (a ^ k) v = placeArchFactor a v ^ k := by
  cases v with
  | inl p => simp [placeArchFactor_inl]
  | inr w =>
    simp only [placeArchFactor_inr]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_comm, Real.rpow_mul ha, Real.rpow_natCast]

theorem placeArchFactor_prod {K ι : Type*} [Field K] [NumberField K]
    (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (v : Place K) :
    placeArchFactor (∏ i ∈ s, f i) v = ∏ i ∈ s, placeArchFactor (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [placeArchFactor_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      placeArchFactor_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem placeArchFactor_mono {K : Type*} [Field K] [NumberField K]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (v : Place K) :
    placeArchFactor a v ≤ placeArchFactor b v := by
  cases v with
  | inl p => simp [placeArchFactor_inl]
  | inr w =>
    simp only [placeArchFactor_inr]
    exact Real.rpow_le_rpow ha hab (by positivity)

theorem normAbs_sum_le_of_le {K ι : Type*} [Field K] [NumberField K]
    (v : Place K) (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, normAbs v (f i) ≤ B) :
    normAbs v (∑ i ∈ s, f i) ≤ placeArchFactor (max 1 s.card : ℝ) v * B := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty, map_zero]
    exact mul_nonneg (placeArchFactor_nonneg (by positivity) v) hB
  · have : Nonempty s := hne.to_subtype
    refine (normAbs_sum_le v s f).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (placeArchFactor_nonneg (by positivity) v)
    exact ciSup_le fun i ↦ hf i.1 i.2

theorem normAbs_intCast_le {K : Type*} [Field K] [NumberField K]
    (v : Place K) (k : ℤ) :
    normAbs v (k : K) ≤ placeArchFactor (max 1 (k.natAbs : ℝ)) v := by
  cases v with
  | inl p =>
    rw [placeArchFactor_inl, normAbs_inl]
    have hle : HeightOneSpectrum.adicAbv K p (k : K) ≤ 1 := by
      have heq : (k : K) = algebraMap (𝓞 K) K (k : 𝓞 K) := by simp
      rw [heq]
      simpa [normalizedAbsValue_inl] using normalizedAbsValue_inl_algebraMap_le_one p (k : 𝓞 K)
    exact Real.rpow_le_one ((HeightOneSpectrum.adicAbv K p).nonneg _) hle (by positivity)
  | inr w =>
    rw [placeArchFactor_inr, normAbs_inr]
    have hw : w (k : K) = (k.natAbs : ℝ) := by
      rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast, ← Int.cast_abs,
        Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hw]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (le_max_right 1 _) (by positivity)

theorem normAbs_natCast_le {K : Type*} [Field K] [NumberField K]
    (v : Place K) (k : ℕ) :
    normAbs v (k : K) ≤ placeArchFactor (max 1 (k : ℝ)) v := by
  simpa using normAbs_intCast_le (K := K) v (k : ℤ)

private theorem normAbs_det_le {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (v : Place K) (A : Matrix (Fin n) (Fin n) K) :
    normAbs v A.det ≤
      placeArchFactor (n.factorial : ℝ) v * ∏ r : Fin n, ⨆ k : Fin n, normAbs v (A r k) := by
  rw [Matrix.det_apply]
  have hcard : (max 1 ((Finset.univ : Finset (Equiv.Perm (Fin n))).card : ℝ)) =
      (n.factorial : ℝ) := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact max_eq_right (by exact_mod_cast Nat.factorial_pos n)
  rw [← hcard]
  refine normAbs_sum_le_of_le v Finset.univ _
    (Finset.prod_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _) fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul, map_prod]
  have hsign : normAbs v ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul]
  calc ∏ r : Fin n, normAbs v (A (σ r) r)
      ≤ ∏ r : Fin n, ⨆ k : Fin n, normAbs v (A (σ r) k) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ normAbs_nonneg _ _) fun r _ ↦
            le_ciSup (f := fun k : Fin n ↦ normAbs v (A (σ r) k))
              (Set.finite_range _).bddAbove r
    _ = ∏ r : Fin n, ⨆ k : Fin n, normAbs v (A r k) :=
          Equiv.prod_comp σ fun r ↦ ⨆ k : Fin n, normAbs v (A r k)

private theorem normAbs_adjugate_le {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (v : Place K) (A : Matrix (Fin n) (Fin n) K)
    (hA_one : ∀ r : Fin n, ∃ k : Fin n, A r k = 1) (i j : Fin n) :
    normAbs v (A.adjugate i j) ≤
      placeArchFactor (n.factorial : ℝ) v * ∏ r : Fin n, ⨆ k : Fin n, normAbs v (A r k) := by
  have : Nonempty (Fin n) := ⟨i⟩
  rw [Matrix.adjugate_apply]
  refine (normAbs_det_le v (A.updateRow j (Pi.single i 1))).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _) fun r _ ↦ ?_)
    (placeArchFactor_nonneg (by positivity) v)
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    refine ciSup_le fun k ↦ ?_
    have hle1 : normAbs v ((Pi.single i (1 : K) : Fin n → K) k) ≤ 1 := by
      by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    exact hle1.trans (one_le_iSup_normAbs_of_exists_eq_one (hA_one r) v)
  · simp [Matrix.updateRow_ne hr]

theorem finprod_iSup_normAbs_eq_absMulHeight {K ι : Type*} [Field K] [NumberField K]
    [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, ⨆ i : ι, normAbs v (x i) =
      Height.mulHeight x ^ ((1 : ℝ) / Module.finrank ℚ K) := by
  have hD : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  rw [mulHeight_eq_finprod_iSup_normalizedAbsValue hx]
  simp_rw [← iSup_normAbs_pow_finrank]
  rw [← finprod_pow (hasFiniteMulSupport_iSup_normAbs hx), one_div,
    Real.pow_rpow_inv_natCast
      (finprod_nonneg fun v ↦ Real.iSup_nonneg fun i ↦ normAbs_nonneg v (x i)) hD]

theorem det_ne_zero_of_linearIndependent_rows {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA_li : LinearIndependent K (fun r ↦ A r)) :
    A.det ≠ 0 := by
  have hinj : Function.Injective A.vecMulLinear := Matrix.vecMul_injective_iff.mpr hA_li
  have hsurj : Function.Surjective A.vecMulLinear := LinearMap.injective_iff_surjective.mp hinj
  choose B hB using fun i : Fin n ↦ hsurj (Pi.single i (1 : K))
  have hmul : Matrix.of B * A = 1 := by
    ext i j
    have := congrFun (hB i) j
    simpa [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
      Matrix.one_apply, Pi.single_apply, eq_comm] using this
  intro h0
  have h1 : (Matrix.of B * A).det = 1 := by rw [hmul, Matrix.det_one]
  rw [Matrix.det_mul, h0, mul_zero] at h1
  exact zero_ne_one h1

private theorem hasFiniteMulSupport_finset_prod {α ι : Type*} {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, HasFiniteMulSupport (f i)) :
    HasFiniteMulSupport (fun a ↦ ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasFiniteMulSupport]
  | insert i s hi ih =>
    have hprod : (fun a ↦ ∏ j ∈ insert i s, f j a) = fun a ↦ f i a * ∏ j ∈ s, f j a := by
      ext a; exact Finset.prod_insert hi
    rw [hprod]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem finprod_iSup_normAbs_inv_le {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) K}
    (hA_li : LinearIndependent K (fun r ↦ A r))
    (hA_one : ∀ r : Fin n, ∃ k : Fin n, A r k = 1)
    {M : ℝ} (hA_ht : ∀ r : Fin n, Height.mulHeight (A r) ^ ((1 : ℝ) / Module.finrank ℚ K) ≤ M) :
    ∏ᶠ v : Place K, ⨆ p : Fin n × Fin n, normAbs v (A⁻¹ p.1 p.2) ≤
      (n.factorial : ℝ) * M ^ n := by
  classical
  have hdet0 : A.det ≠ 0 := det_ne_zero_of_linearIndependent_rows hA_li
  have hAinv_ne : (fun p : Fin n × Fin n ↦ A⁻¹ p.1 p.2) ≠ 0 := by
    intro h0
    have hinv0 : A⁻¹ = 0 := by ext i j; exact congrFun h0 (i, j)
    have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet0)
    rw [hinv0, Matrix.mul_zero] at hmul
    exact zero_ne_one (congrFun (congrFun hmul ⟨0, hn⟩) ⟨0, hn⟩)
  have hadj_ne : (fun p : Fin n × Fin n ↦ A.adjugate p.1 p.2) ≠ 0 := by
    intro h0
    apply hAinv_ne
    ext ⟨i, j⟩
    have h0' : A.adjugate i j = 0 := by simpa using congrFun h0 (i, j)
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, h0', mul_zero, Pi.zero_apply]
  have hinv_eq (v : Place K) :
      ⨆ p : Fin n × Fin n, normAbs v (A⁻¹ p.1 p.2) =
        normAbs v A.det⁻¹ * ⨆ p : Fin n × Fin n, normAbs v (A.adjugate p.1 p.2) := by
    rw [Real.mul_iSup_of_nonneg (normAbs_nonneg v _)]
    congr 1 with p
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul]
  simp_rw [hinv_eq]
  rw [finprod_mul_distrib (hasFiniteMulSupport_normAbs (inv_ne_zero hdet0))
      (hasFiniteMulSupport_iSup_normAbs hadj_ne),
    finprod_normAbs_eq_one (inv_ne_zero hdet0), one_mul]
  have hrow_ne (r : Fin n) : A r ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := hA_one r
    exact one_ne_zero (hk.symm.trans (congrFun h0 k))
  have hfin_prod : HasFiniteMulSupport (fun v : Place K ↦
      ∏ r : Fin n, ⨆ k : Fin n, normAbs v (A r k)) :=
    hasFiniteMulSupport_finset_prod fun r _ ↦ hasFiniteMulSupport_iSup_normAbs (hrow_ne r)
  have hfin_rhs : HasFiniteMulSupport (fun v : Place K ↦
      placeArchFactor (n.factorial : ℝ) v * ∏ r : Fin n, ⨆ k : Fin n, normAbs v (A r k)) :=
    (hasFiniteMulSupport_placeArchFactor _).mul hfin_prod
  have hle_finprod :
      ∏ᶠ v : Place K, (⨆ p : Fin n × Fin n, normAbs v (A.adjugate p.1 p.2)) ≤
        ∏ᶠ v : Place K,
          (placeArchFactor (n.factorial : ℝ) v * ∏ r : Fin n, ⨆ k : Fin n, normAbs v (A r k)) := by
    have hfinL := hasFiniteMulSupport_iSup_normAbs hadj_ne
    let T := hfinL.toFinset ∪ hfin_rhs.toFinset
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := T)
          (fun v hv ↦ Finset.mem_union_left _ (hfinL.mem_toFinset.mpr hv)),
      finprod_eq_prod_of_mulSupport_subset _ (s := T)
          (fun v hv ↦ Finset.mem_union_right _ (hfin_rhs.mem_toFinset.mpr hv))]
    refine Finset.prod_le_prod₀
      (fun v _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _) fun v _ ↦ ?_
    have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    exact ciSup_le fun p ↦ normAbs_adjugate_le v A hA_one p.1 p.2
  refine hle_finprod.trans ?_
  rw [finprod_mul_distrib (hasFiniteMulSupport_placeArchFactor _) hfin_prod,
    finprod_placeArchFactor_eq (by exact_mod_cast Nat.factorial_pos n),
    ← prod_finprod_comm Finset.univ (fun r v ↦ ⨆ k : Fin n, normAbs v (A r k))
      (fun r _ ↦ hasFiniteMulSupport_iSup_normAbs (hrow_ne r))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∏ r : Fin n, ∏ᶠ v : Place K, ⨆ k : Fin n, normAbs v (A r k)
      = ∏ r : Fin n, Height.mulHeight (A r) ^ ((1 : ℝ) / Module.finrank ℚ K) :=
          Finset.prod_congr rfl fun r _ ↦ finprod_iSup_normAbs_eq_absMulHeight (hrow_ne r)
    _ ≤ ∏ _r : Fin n, M := Finset.prod_le_prod₀
          (fun r _ ↦ Real.rpow_nonneg (Height.mulHeight_pos _).le _) fun r _ ↦ hA_ht r
    _ = M ^ n := by simp

theorem prod_iSup_normAbs_inv_le {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) (T : Finset (Place K)) {A : Matrix (Fin n) (Fin n) K}
    (hA_li : LinearIndependent K (fun r ↦ A r))
    (hA_one : ∀ r : Fin n, ∃ k : Fin n, A r k = 1)
    {M : ℝ} (hA_ht : ∀ r : Fin n, Height.mulHeight (A r) ^ ((1 : ℝ) / Module.finrank ℚ K) ≤ M) :
    ∏ v ∈ T, ⨆ p : Fin n × Fin n, normAbs v (A⁻¹ p.1 p.2) ≤
      ((n.factorial : ℝ) * M ^ n) ^ 2 := by
  classical
  have hdet0 : A.det ≠ 0 := det_ne_zero_of_linearIndependent_rows hA_li
  have hrow_ne (r : Fin n) : A r ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := hA_one r
    exact one_ne_zero (hk.symm.trans (congrFun h0 k))
  let B : Place K → ℝ := fun v ↦
    placeArchFactor (n.factorial : ℝ) v * ∏ r : Fin n, ⨆ k : Fin n, normAbs v (A r k)
  have hB_ge_one (v : Place K) : 1 ≤ B v :=
    one_le_mul_of_one_le_of_one_le
      (one_le_placeArchFactor (by exact_mod_cast Nat.factorial_pos n) v)
      (Finset.one_le_prod₀ fun r _ ↦ one_le_iSup_normAbs_of_exists_eq_one (hA_one r) v)
  have hfin_prod : HasFiniteMulSupport (fun v : Place K ↦
      ∏ r : Fin n, ⨆ k : Fin n, normAbs v (A r k)) :=
    hasFiniteMulSupport_finset_prod fun r _ ↦ hasFiniteMulSupport_iSup_normAbs (hrow_ne r)
  have hB_fin : HasFiniteMulSupport B :=
    (hasFiniteMulSupport_placeArchFactor _).mul hfin_prod
  have hB_prod : ∏ᶠ v : Place K, B v ≤ (n.factorial : ℝ) * M ^ n := by
    rw [finprod_mul_distrib (hasFiniteMulSupport_placeArchFactor _) hfin_prod,
      finprod_placeArchFactor_eq (by exact_mod_cast Nat.factorial_pos n),
      ← prod_finprod_comm Finset.univ (fun r v ↦ ⨆ k : Fin n, normAbs v (A r k))
        (fun r _ ↦ hasFiniteMulSupport_iSup_normAbs (hrow_ne r))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∏ r : Fin n, ∏ᶠ v : Place K, ⨆ k : Fin n, normAbs v (A r k)
        = ∏ r : Fin n, Height.mulHeight (A r) ^ ((1 : ℝ) / Module.finrank ℚ K) :=
            Finset.prod_congr rfl fun r _ ↦ finprod_iSup_normAbs_eq_absMulHeight (hrow_ne r)
      _ ≤ ∏ _r : Fin n, M := Finset.prod_le_prod₀
            (fun r _ ↦ Real.rpow_nonneg (Height.mulHeight_pos _).le _) fun r _ ↦ hA_ht r
      _ = M ^ n := by simp
  have hsub_prod (U : Finset (Place K)) : ∏ v ∈ U, B v ≤ ∏ᶠ v : Place K, B v := by
    let W := U ∪ hB_fin.toFinset
    rw [finprod_eq_prod_of_mulSupport_subset B (s := W)
      (fun v hv ↦ Finset.mem_union_right _ (hB_fin.mem_toFinset.mpr hv))]
    rw [← Finset.prod_sdiff (Finset.subset_union_left (s₁ := U) (s₂ := hB_fin.toFinset))]
    exact le_mul_of_one_le_left
      (Finset.prod_nonneg fun v _ ↦ zero_le_one.trans (hB_ge_one v))
      (Finset.one_le_prod₀ fun v _ ↦ hB_ge_one v)
  have hinv_eq (v : Place K) :
      ⨆ p : Fin n × Fin n, normAbs v (A⁻¹ p.1 p.2) =
        normAbs v A.det⁻¹ * ⨆ p : Fin n × Fin n, normAbs v (A.adjugate p.1 p.2) := by
    rw [Real.mul_iSup_of_nonneg (normAbs_nonneg v _)]
    congr 1 with p
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul]
  simp_rw [hinv_eq]
  rw [Finset.prod_mul_distrib]
  have hdet_fin := hasFiniteMulSupport_normAbs hdet0
  let W := T ∪ hdet_fin.toFinset
  have hdet_one : ∏ v ∈ W, normAbs v A.det = 1 := by
    rw [← finprod_eq_prod_of_mulSupport_subset _ (s := W)
      (fun v hv ↦ Finset.mem_union_right _ (hdet_fin.mem_toFinset.mpr hv))]
    exact finprod_normAbs_eq_one hdet0
  have hfac1 : ∏ v ∈ T, normAbs v A.det⁻¹ ≤ ∏ᶠ v : Place K, B v := by
    have hsplit : (∏ v ∈ W \ T, normAbs v A.det) * (∏ v ∈ T, normAbs v A.det) = 1 := by
      rw [Finset.prod_sdiff Finset.subset_union_left, hdet_one]
    have heq : ∏ v ∈ T, normAbs v A.det⁻¹ = ∏ v ∈ W \ T, normAbs v A.det := by
      simp_rw [map_inv₀, Finset.prod_inv_distrib]
      exact (eq_inv_of_mul_eq_one_left hsplit).symm
    rw [heq]
    calc ∏ v ∈ W \ T, normAbs v A.det
        ≤ ∏ v ∈ W \ T, B v := Finset.prod_le_prod₀ (fun _ _ ↦ normAbs_nonneg _ _)
            fun v _ ↦ normAbs_det_le v A
      _ ≤ ∏ᶠ v : Place K, B v := hsub_prod (W \ T)
  have hfac2 : ∏ v ∈ T, (⨆ p : Fin n × Fin n, normAbs v (A.adjugate p.1 p.2)) ≤
      ∏ᶠ v : Place K, B v := by
    have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    calc ∏ v ∈ T, (⨆ p : Fin n × Fin n, normAbs v (A.adjugate p.1 p.2))
        ≤ ∏ v ∈ T, B v := Finset.prod_le_prod₀
            (fun _ _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
            fun v _ ↦ ciSup_le fun p ↦ normAbs_adjugate_le v A hA_one p.1 p.2
      _ ≤ ∏ᶠ v : Place K, B v := hsub_prod T
  rw [sq]
  exact mul_le_mul (hfac1.trans hB_prod) (hfac2.trans hB_prod)
    (Finset.prod_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
    (by have := (hsub_prod ∅).trans hB_prod; simp at this; linarith)

theorem normAbs_coeff_blockSubst_monomial_le {K : Type*} [Field K] [NumberField K]
    {m n : ℕ} (hn : 1 ≤ n) (v : Place K) (B : Matrix (Fin n) (Fin n) K)
    (μ N : Fin m × Fin n →₀ ℕ) :
    normAbs v ((blockSubst B (monomial μ (1 : K))).coeff N) ≤
      placeArchFactor ((n : ℝ) ^ μ.degree) v *
        (⨆ p : Fin n × Fin n, normAbs v (B p.1 p.2)) ^ μ.degree := by
  classical
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  set M_B := ⨆ p : Fin n × Fin n, normAbs v (B p.1 p.2)
  have hMB0 : 0 ≤ M_B := Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _
  have hB_le (i j : Fin n) : normAbs v (B i j) ≤ M_B :=
    le_ciSup (f := fun p : Fin n × Fin n ↦ normAbs v (B p.1 p.2))
      (Set.finite_range _).bddAbove (i, j)
  suffices h : ∀ k : ℕ, ∀ μ N : Fin m × Fin n →₀ ℕ, μ.degree = k →
      normAbs v ((blockSubst B (monomial μ (1 : K))).coeff N) ≤
        placeArchFactor ((n : ℝ) ^ k) v * M_B ^ k from h μ.degree μ N rfl
  intro k
  induction k with
  | zero =>
    intro μ N hdeg
    have hμ0 : μ = 0 := by
      ext p
      have hle : μ p ≤ μ.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
      rw [hdeg] at hle
      simpa using Nat.eq_zero_of_le_zero hle
    subst hμ0
    simp only [monomial_zero', map_one, coeff_one, pow_zero, mul_one, placeArchFactor_one]
    split_ifs <;> simp
  | succ k ih =>
    intro μ N hdeg
    have hsupp_ne : μ.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hμ0 : μ = 0 := Finsupp.support_eq_empty.mp hempty
      simp [hμ0] at hdeg
    obtain ⟨⟨h, i⟩, hhi⟩ := hsupp_ne
    have hpos : 0 < μ (h, i) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hhi)
    let μ' : Fin m × Fin n →₀ ℕ := μ - Finsupp.single (h, i) 1
    have hμ_eq : μ = μ' + Finsupp.single (h, i) 1 := by
      ext q
      simp only [μ', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      by_cases hq : (h, i) = q
      · subst hq; simp; omega
      · simp [hq]
    have hdeg' : μ'.degree = k := by
      have hadd : μ.degree = μ'.degree + 1 := by
        rw [hμ_eq, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
        simp [Finset.sum_add_distrib, Finsupp.single_apply]
      omega
    have hmon : monomial μ (1 : K) = monomial μ' (1 : K) * X (h, i) := by
      rw [hμ_eq, X, monomial_mul_monomial, mul_one]
    rw [hmon, map_mul, blockSubst_X, Finset.mul_sum, coeff_sum]
    have hcard_n : (max 1 ((Finset.univ : Finset (Fin n)).card : ℝ)) = (n : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact max_eq_right (by exact_mod_cast hn)
    have hstep :
        normAbs v (∑ j : Fin n,
          (blockSubst B (monomial μ' 1) * (C (B i j) * X (h, j))).coeff N) ≤
        placeArchFactor (max 1 ((Finset.univ : Finset (Fin n)).card : ℝ)) v *
          (M_B * (placeArchFactor ((n : ℝ) ^ k) v * M_B ^ k)) := by
      refine normAbs_sum_le_of_le v Finset.univ _
        (mul_nonneg hMB0 (mul_nonneg (placeArchFactor_nonneg (by positivity) v)
          (pow_nonneg hMB0 k))) fun j _ ↦ ?_
      rw [← mul_assoc, mul_comm (blockSubst B _) (C (B i j)), mul_assoc, coeff_C_mul,
        coeff_mul_X', map_mul]
      refine mul_le_mul (hB_le i j) ?_ (normAbs_nonneg _ _) hMB0
      split_ifs
      · exact ih μ' _ hdeg'
      · rw [map_zero]
        exact mul_nonneg (placeArchFactor_nonneg (by positivity) v) (pow_nonneg hMB0 k)
    refine hstep.trans_eq ?_
    rw [hcard_n, pow_succ, pow_succ, placeArchFactor_mul (by positivity) (by positivity)]
    ring

theorem normAbs_coeff_hasseDeriv_le {K : Type*} [Field K] [NumberField K]
    {m n : ℕ} {d : Fin m → ℕ} {P : MvPolynomial (Fin m × Fin n) K}
    (hP_hom : P.IsMultiHomogeneous d) (J μ : Fin m × Fin n →₀ ℕ) (v : Place K) :
    normAbs v ((hasseDeriv J P).coeff μ) ≤
      placeArchFactor ((2 : ℝ) ^ (∑ h : Fin m, d h)) v *
        ⨆ ν : multiMons (Fin n) d, normAbs v (P.coeff ν.1) := by
  rw [hasseDeriv_coeff, map_mul]
  by_cases hmem : μ + J ∈ multiMons (Fin n) d
  · have hsum_deg : ∑ p : Fin m × Fin n, (μ + J) p = ∑ h : Fin m, d h := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ ↦ (mem_multiMons.mp hmem) h
    have hprod_eq :
        J.prod (fun j k ↦ (μ j + k).choose k) = ∏ p : Fin m × Fin n, ((μ + J) p).choose (J p) := by
      rw [Finsupp.prod_fintype J _ (fun _ ↦ by simp)]
      exact Finset.prod_congr rfl fun p _ ↦ by simp
    have hbin_le : (∏ p : Fin m × Fin n, ((μ + J) p).choose (J p) : ℕ) ≤
        2 ^ (∑ h : Fin m, d h) := by
      rw [← hsum_deg, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun p _ ↦ Nat.choose_le_two_pow _ _
    have h1 : normAbs v (((J.prod fun j k ↦ (μ j + k).choose k : ℕ) : K)) ≤
        placeArchFactor ((2 : ℝ) ^ (∑ h : Fin m, d h)) v := by
      rw [hprod_eq]
      refine (normAbs_natCast_le v _).trans (placeArchFactor_mono (by positivity) ?_ v)
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (∑ h : Fin m, d h) := one_le_pow₀ (by norm_num)
      exact max_le hge1 (by exact_mod_cast hbin_le)
    have h2 : normAbs v (P.coeff (μ + J)) ≤
        ⨆ ν : multiMons (Fin n) d, normAbs v (P.coeff ν.1) :=
      le_ciSup (f := fun ν : multiMons (Fin n) d ↦ normAbs v (P.coeff ν.1))
        (Set.finite_range _).bddAbove ⟨μ + J, hmem⟩
    exact mul_le_mul h1 h2 (normAbs_nonneg _ _) (placeArchFactor_nonneg (by positivity) v)
  · have hc0 : P.coeff (μ + J) = 0 := by
      by_contra hc
      exact hmem (isMultiHomogeneous_iff_support_subset.mp hP_hom (mem_support_iff.mpr hc))
    rw [hc0, map_zero, mul_zero]
    exact mul_nonneg (placeArchFactor_nonneg (by positivity) v)
      (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)

/-! ### Section 3: Auxiliary polynomial construction via `NumberFieldSiegel` -/

/-- **Auxiliary polynomial construction**: given `s' ≤ s` invertible normalized matrices `A u`
of absolute row height `≤ M`, `m ≥ 1`, `n ≥ 2`, positive multidegrees `d`, and `δ_s > 0` with
`2 * (s + 1) * n < m * δ_s ^ 2`, Bombieri–Vaaler Siegel's lemma yields a nonzero multihomogeneous
polynomial `P` of multidegree `d` whose transformed coefficients `(blockSubst B⁻¹ P).coeff N`
vanish for `B = 1` and every `B = A u` whenever `∑ h, N (h, i) / d h < m * (1 / n - δ_s)`, with
controlled logarithmic height. -/
theorem exists_aux_poly {K : Type*} [Field K] [NumberField K]
    {m n s s' : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (hs' : s' ≤ s)
    {d : Fin m → ℕ} (hd : ∀ h, 0 < d h)
    {A : Fin s' → Fin n → Fin n → K}
    (hA_li : ∀ u, LinearIndependent K (A u))
    (hA_one : ∀ u i, ∃ j, A u i j = 1)
    {M : ℝ} (hM : 1 ≤ M)
    (hA_ht : ∀ u i, Height.mulHeight (A u i) ^ ((1 : ℝ) / Module.finrank ℚ K) ≤ M)
    {δ_s : ℝ} (hδs : 0 < δ_s) (hm_large : 2 * ((s : ℝ) + 1) * n < (m : ℝ) * δ_s ^ 2) :
    ∃ P : MvPolynomial (Fin m × Fin n) K,
      P ≠ 0 ∧ P.IsMultiHomogeneous d ∧
      (∀ (i : Fin n) (N : Fin m × Fin n →₀ ℕ),
        ∑ h : Fin m, (N (h, i) : ℝ) / d h < (m : ℝ) * (1 / (n : ℝ) - δ_s) →
          P.coeff N = 0 ∧
          ∀ u : Fin s', (blockSubst (Matrix.of (A u))⁻¹ P).coeff N = 0) ∧
      P.logHeight / Module.finrank ℚ K ≤
        Real.log (siegelConst K) +
          (∑ h : Fin m, (d h : ℝ)) *
            ((n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ) +
              (n : ℝ) * Real.log M) := by
  classical
  let B : Option (Fin s') → Matrix (Fin n) (Fin n) K :=
    fun u ↦ match u with
      | none => (1 : Matrix (Fin n) (Fin n) K)
      | some u => Matrix.of (A u)
  have hB_li (u : Option (Fin s')) : LinearIndependent K (fun r ↦ B u r) := by
    cases u with
    | none =>
      have h1 : (fun r : Fin n ↦ (1 : Matrix (Fin n) (Fin n) K) r) =
          ⇑(Pi.basisFun K (Fin n)) := by
        ext r j; simp [Matrix.one_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm]
      rw [h1]
      exact (Pi.basisFun K (Fin n)).linearIndependent
    | some u => exact hA_li u
  have hB_one (u : Option (Fin s')) (r : Fin n) : ∃ k : Fin n, B u r k = 1 := by
    cases u with
    | none => exact ⟨r, by simp [B]⟩
    | some u => exact hA_one u r
  have hB_ht (u : Option (Fin s')) (r : Fin n) :
      Height.mulHeight (B u r) ^ ((1 : ℝ) / Module.finrank ℚ K) ≤ M := by
    cases u with
    | none =>
      have hsingle : (1 : Matrix (Fin n) (Fin n) K) r = Pi.single r (1 : K) := by
        ext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [show B none r = Pi.single r (1 : K) from hsingle]
      have hht1 : Height.mulHeight (Pi.single r (1 : K) : Fin n → K) = 1 := by
        have hne : (Pi.single r (1 : K) : Fin n → K) ≠ 0 := by
          intro h0; exact (one_ne_zero (α := K)) (by simpa using congrFun h0 r)
        rw [mulHeight_eq_finprod_iSup_normalizedAbsValue hne]
        refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
        have : Nonempty (Fin n) := ⟨r⟩
        refine le_antisymm (ciSup_le fun j ↦ ?_) ?_
        · by_cases hj : j = r
          · subst hj; simp
          · simp [Pi.single_eq_of_ne hj]
        · exact (by simp : (1 : ℝ) ≤ normalizedAbsValue v ((Pi.single r (1 : K) : Fin n → K) r))
            |>.trans (le_ciSup
              (f := fun j : Fin n ↦ normalizedAbsValue v ((Pi.single r (1 : K) : Fin n → K) j))
              (Set.finite_range _).bddAbove r)
      rw [hht1, Real.one_rpow]
      exact hM
    | some u => exact hA_ht u r
  -- Index the vanishing equations and unknowns.
  let badSet (i : Fin n) : Finset (Fin m × Fin n →₀ ℕ) :=
    (multiMons (Fin n) d).filter fun N ↦
      ∑ h : Fin m, (N (h, i) : ℝ) / d h < (m : ℝ) * (1 / (n : ℝ) - δ_s)
  let RowIdx := Option (Fin s') × Sigma fun i : Fin n ↦ badSet i
  let ColIdx := multiMons (Fin n) d
  have hNvar_pos : 0 < Fintype.card ColIdx := by
    rw [Fintype.card_coe, card_multiMons, Fintype.card_fin]
    exact Finset.prod_pos fun h _ ↦ Nat.choose_pos (by omega)
  have hcard_row : (Fintype.card RowIdx : ℝ) < (Fintype.card ColIdx : ℝ) / 2 := by
    have hrow_eq : Fintype.card RowIdx = (s' + 1) * ∑ i : Fin n, #(badSet i) := by
      simp [RowIdx, Fintype.card_prod, Fintype.card_option, Fintype.card_sigma, Fintype.card_coe]
    rw [hrow_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sum, Fintype.card_coe]
    have hsum_le : ∑ i : Fin n, (#(badSet i) : ℝ) ≤
        (n : ℝ) * ((1 / ((m : ℝ) * δ_s ^ 2)) * (#(multiMons (Fin n) d) : ℝ)) := by
      calc ∑ i : Fin n, (#(badSet i) : ℝ)
          ≤ ∑ _i : Fin n, (1 / ((m : ℝ) * δ_s ^ 2)) * (#(multiMons (Fin n) d) : ℝ) :=
              Finset.sum_le_sum fun i _ ↦
                card_multiMons_filter_lt_le (by omega) (by omega) hd i hδs
        _ = (n : ℝ) * ((1 / ((m : ℝ) * δ_s ^ 2)) * (#(multiMons (Fin n) d) : ℝ)) := by simp
    have hs'_le : ((s' : ℝ) + 1) ≤ (s : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hs' 1
    have hmδ_pos : 0 < (m : ℝ) * δ_s ^ 2 := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    have hfrac_lt : ((s : ℝ) + 1) * n * (1 / ((m : ℝ) * δ_s ^ 2)) < 1 / 2 := by
      rw [mul_one_div, div_lt_div_iff₀ hmδ_pos (by norm_num)]
      linarith
    have hcol_pos : (0 : ℝ) < #(multiMons (Fin n) d) := by
      exact_mod_cast (by simpa [Fintype.card_coe] using hNvar_pos : 0 < #(multiMons (Fin n) d))
    calc ((s' : ℝ) + 1) * ∑ i : Fin n, (#(badSet i) : ℝ)
        ≤ ((s : ℝ) + 1) * ((n : ℝ) *
            ((1 / ((m : ℝ) * δ_s ^ 2)) * (#(multiMons (Fin n) d) : ℝ))) :=
            mul_le_mul hs'_le hsum_le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
              (by positivity)
      _ = (((s : ℝ) + 1) * n * (1 / ((m : ℝ) * δ_s ^ 2))) * (#(multiMons (Fin n) d) : ℝ) := by ring
      _ < (1 / 2) * (#(multiMons (Fin n) d) : ℝ) :=
            mul_lt_mul_of_pos_right hfrac_lt hcol_pos
      _ = (#(multiMons (Fin n) d) : ℝ) / 2 := by ring
  have hlt_card : Fintype.card RowIdx < Fintype.card ColIdx := by
    have h1 : (Fintype.card RowIdx : ℝ) < Fintype.card ColIdx := by
      have hpos : (0 : ℝ) < Fintype.card ColIdx := by exact_mod_cast hNvar_pos
      linarith
    exact_mod_cast h1
  let Mat : Matrix RowIdx ColIdx K :=
    fun r μ ↦ (blockSubst (B r.1)⁻¹ (monomial μ.1 (1 : K))).coeff r.2.2.1
  obtain ⟨c, hc0, hMatc, _, hc_ht⟩ := exists_ne_zero_mulVec_eq_zero_logHeight_le Mat hlt_card
  -- Assemble the auxiliary polynomial `P`.
  let P : MvPolynomial (Fin m × Fin n) K := ∑ μ : ColIdx, monomial μ.1 (c μ)
  have hP_coeff (N : Fin m × Fin n →₀ ℕ) :
      P.coeff N = if hN : N ∈ multiMons (Fin n) d then c ⟨N, hN⟩ else 0 := by
    simp only [P, coeff_sum, coeff_monomial]
    split_ifs with hN
    · rw [Finset.sum_eq_single ⟨N, hN⟩]
      · simp
      · intro μ _ hne
        have : μ.1 ≠ N := fun h ↦ hne (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun μ _ ↦ ?_
      have : μ.1 ≠ N := fun h ↦ hN (h ▸ μ.2)
      simp [this]
  have hP_supp : P.support ⊆ multiMons (Fin n) d := by
    intro N hN
    by_contra hnot
    have h := hP_coeff N
    simp only [hnot, ↓reduceDIte] at h
    exact (mem_support_iff.mp hN) h
  have hP_hom : P.IsMultiHomogeneous d := isMultiHomogeneous_iff_support_subset.mpr hP_supp
  have hP_ne : P ≠ 0 := by
    obtain ⟨μ, hμ⟩ := Function.ne_iff.mp hc0
    intro h0
    have h : 0 = c μ := by simpa [h0, μ.2] using hP_coeff μ.1
    exact hμ h.symm
  have hP_logH : P.logHeight = Height.logHeight c := by
    rw [MvPolynomial.logHeight_eq_coeff P (multiMons (Fin n) d) hP_supp]
    congr 1
    ext μ
    simp [hP_coeff μ.1, μ.2]
  -- Check vanishing under `blockSubst (B u)⁻¹`.
  have hvanish (u : Option (Fin s')) (i : Fin n) (N : Fin m × Fin n →₀ ℕ)
      (hN : ∑ h : Fin m, (N (h, i) : ℝ) / d h < (m : ℝ) * (1 / (n : ℝ) - δ_s)) :
      (blockSubst (B u)⁻¹ P).coeff N = 0 := by
    by_cases hmem : N ∈ multiMons (Fin n) d
    · have hNbad : N ∈ badSet i := Finset.mem_filter.mpr ⟨hmem, hN⟩
      let r : RowIdx := (u, ⟨i, ⟨N, hNbad⟩⟩)
      have hzero := congrFun hMatc r
      have heq : (blockSubst (B u)⁻¹ P).coeff N = (Mat *ᵥ c) r := by
        simp only [P, map_sum, coeff_sum, Matrix.mulVec, dotProduct, Mat, r]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [show monomial μ.1 (c μ) = c μ • monomial μ.1 (1 : K) by simp [smul_monomial],
          map_smul, coeff_smul, smul_eq_mul, mul_comm]
      rw [heq, hzero, Pi.zero_apply]
    · exact (isMultiHomogeneous_iff_support_subset.mp (hP_hom.blockSubst (B u)⁻¹))
        |> fun hsub ↦ by_contra fun hc ↦ hmem (hsub (mem_support_iff.mpr hc))
  refine ⟨P, hP_ne, hP_hom, fun i N hN ↦ ⟨?_, fun u ↦ hvanish (some u) i N hN⟩, ?_⟩
  · simpa [B] using hvanish none i N hN
  -- Bound the row heights of `Mat` and deduce the final height bound on `P`.
  have hrow_ht (r : RowIdx) :
      Height.logHeight (Mat r) / Module.finrank ℚ K ≤
        (∑ h : Fin m, (d h : ℝ)) *
          (Real.log n + Real.log (n.factorial : ℝ) + (n : ℝ) * Real.log M) := by
    set S_d := ∑ h : Fin m, d h
    have hSd_cast : (S_d : ℝ) = ∑ h : Fin m, (d h : ℝ) := by simp [S_d]
    rcases eq_or_ne (Mat r) 0 with hr0 | hr_ne
    · rw [hr0, Height.logHeight_zero, zero_div]
      have h1 : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have h2 : (0 : ℝ) ≤ Real.log (n.factorial : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
      have h3 : (0 : ℝ) ≤ Real.log M := Real.log_nonneg hM
      positivity
    · have hdeg_col (μ : ColIdx) : μ.1.degree = S_d := by
        rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun h _ ↦ (mem_multiMons.mp μ.2) h
      have hmul_le :
          Height.mulHeight (Mat r) ^ ((1 : ℝ) / Module.finrank ℚ K) ≤
            ((n : ℝ) * ((n.factorial : ℝ) * M ^ n)) ^ S_d := by
        rw [← finprod_iSup_normAbs_eq_absMulHeight hr_ne]
        have hloc (v : Place K) :
            ⨆ μ : ColIdx, normAbs v (Mat r μ) ≤
              placeArchFactor ((n : ℝ) ^ S_d) v *
                (⨆ p : Fin n × Fin n, normAbs v ((B r.1)⁻¹ p.1 p.2)) ^ S_d := by
          have : Nonempty ColIdx := Fintype.card_pos_iff.mp hNvar_pos
          refine ciSup_le fun μ ↦ ?_
          simpa [Mat, hdeg_col μ] using
            normAbs_coeff_blockSubst_monomial_le (by omega : 1 ≤ n) v (B r.1)⁻¹ μ.1 r.2.2.1
        have hBinv_ne : (fun p : Fin n × Fin n ↦ (B r.1)⁻¹ p.1 p.2) ≠ 0 := by
          have hdet0 := det_ne_zero_of_linearIndependent_rows (hB_li r.1)
          intro h0
          have hinv0 : (B r.1)⁻¹ = 0 := by ext i j; exact congrFun h0 (i, j)
          have hmul := Matrix.mul_nonsing_inv (B r.1) (isUnit_iff_ne_zero.mpr hdet0)
          rw [hinv0, Matrix.mul_zero] at hmul
          exact zero_ne_one (congrFun (congrFun hmul ⟨0, by omega⟩) ⟨0, by omega⟩)
        have hfinL := hasFiniteMulSupport_iSup_normAbs hr_ne
        have hfinR1 := hasFiniteMulSupport_placeArchFactor (K := K) ((n : ℝ) ^ S_d)
        have hfinR2 : HasFiniteMulSupport (fun v : Place K ↦
            (⨆ p : Fin n × Fin n, normAbs v ((B r.1)⁻¹ p.1 p.2)) ^ S_d) :=
          (hasFiniteMulSupport_iSup_normAbs hBinv_ne).subset fun v hv h1 ↦ by
            dsimp only at h1
            exact hv (by dsimp only; rw [h1, one_pow])
        have hfinR : HasFiniteMulSupport (fun v : Place K ↦
            placeArchFactor ((n : ℝ) ^ S_d) v *
              (⨆ p : Fin n × Fin n, normAbs v ((B r.1)⁻¹ p.1 p.2)) ^ S_d) :=
          hfinR1.mul hfinR2
        let T := hfinL.toFinset ∪ hfinR.toFinset
        have hfp_le :
            ∏ᶠ v : Place K, (⨆ μ : ColIdx, normAbs v (Mat r μ)) ≤
              ∏ᶠ v : Place K,
                (placeArchFactor ((n : ℝ) ^ S_d) v *
                  (⨆ p : Fin n × Fin n, normAbs v ((B r.1)⁻¹ p.1 p.2)) ^ S_d) := by
          rw [finprod_eq_prod_of_mulSupport_subset _ (s := T)
                (fun v hv ↦ Finset.mem_union_left _ (hfinL.mem_toFinset.mpr hv)),
            finprod_eq_prod_of_mulSupport_subset _ (s := T)
                (fun v hv ↦ Finset.mem_union_right _ (hfinR.mem_toFinset.mpr hv))]
          exact Finset.prod_le_prod₀
            (fun _ _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _) fun v _ ↦ hloc v
        refine hfp_le.trans ?_
        rw [finprod_mul_distrib hfinR1 hfinR2,
          finprod_placeArchFactor_eq (by positivity),
          ← finprod_pow (hasFiniteMulSupport_iSup_normAbs hBinv_ne), ← mul_pow]
        refine pow_le_pow_left₀ (mul_nonneg (by positivity)
            (finprod_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)) ?_ S_d
        exact mul_le_mul_of_nonneg_left
          (finprod_iSup_normAbs_inv_le (by omega) (hB_li r.1) (hB_one r.1) (hB_ht r.1))
          (by positivity)
      have hposL : 0 < Height.mulHeight (Mat r) ^ ((1 : ℝ) / Module.finrank ℚ K) :=
        Real.rpow_pos_of_pos (Height.mulHeight_pos _) _
      have hlog := Real.log_le_log hposL hmul_le
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hfac_pos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      have hM_pos : 0 < M := zero_lt_one.trans_le hM
      rw [Real.log_rpow (Height.mulHeight_pos _), ← Height.logHeight_eq_log_mulHeight,
        one_div_mul_eq_div, Real.log_pow,
        Real.log_mul hn_pos.ne' (mul_pos hfac_pos (pow_pos hM_pos n)).ne',
        Real.log_mul hfac_pos.ne' (pow_pos hM_pos n).ne', Real.log_pow, hSd_cast] at hlog
      linarith
  -- Combine with Siegel's bound `hc_ht`.
  rw [hP_logH]
  refine hc_ht.trans ?_
  have hden_pos : (0 : ℝ) < (Fintype.card ColIdx : ℝ) - Fintype.card RowIdx := by linarith
  have hratio_le : (Fintype.card RowIdx : ℝ) ≤ (Fintype.card ColIdx : ℝ) - Fintype.card RowIdx := by
    linarith
  have hlogCol : Real.log (Fintype.card ColIdx : ℝ) ≤
      (∑ h : Fin m, (d h : ℝ)) * ((n : ℝ) * Real.log 2) := by
    have hle := card_multiMons_le_two_pow (by omega : 1 ≤ n) d
    have hpos : (0 : ℝ) < Fintype.card ColIdx := by exact_mod_cast hNvar_pos
    rw [Fintype.card_coe]
    have hlog := Real.log_le_log (by exact_mod_cast (by simpa [Fintype.card_coe] using hNvar_pos :
      0 < #(multiMons (Fin n) d))) hle
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_sum] at hlog
    linarith
  have hsum_rows :
      ∑ r : RowIdx, Height.logHeight (Mat r) / Module.finrank ℚ K ≤
        (Fintype.card RowIdx : ℝ) *
          ((∑ h : Fin m, (d h : ℝ)) *
            (Real.log n + Real.log (n.factorial : ℝ) + (n : ℝ) * Real.log M)) := by
    calc ∑ r : RowIdx, Height.logHeight (Mat r) / Module.finrank ℚ K
        ≤ ∑ _r : RowIdx, (∑ h : Fin m, (d h : ℝ)) *
            (Real.log n + Real.log (n.factorial : ℝ) + (n : ℝ) * Real.log M) :=
            Finset.sum_le_sum fun r _ ↦ hrow_ht r
      _ = _ := by simp
  have hfac_nn : 0 ≤ (∑ h : Fin m, (d h : ℝ)) *
      ((n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ) +
        (n : ℝ) * Real.log M) := by
    have h1 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2 : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h3 : (0 : ℝ) ≤ Real.log (n.factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
    have h4 : (0 : ℝ) ≤ Real.log M := Real.log_nonneg hM
    have h5 : (0 : ℝ) ≤ ∑ h : Fin m, (d h : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    positivity
  have hnum_le :
      (Fintype.card RowIdx : ℝ) * (Real.log (Fintype.card ColIdx : ℝ) / 2) +
          ∑ r : RowIdx, Height.logHeight (Mat r) / Module.finrank ℚ K ≤
        ((Fintype.card ColIdx : ℝ) - Fintype.card RowIdx) *
          ((∑ h : Fin m, (d h : ℝ)) *
            ((n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ) +
              (n : ℝ) * Real.log M)) := by
    have hterm1 : (Fintype.card RowIdx : ℝ) * (Real.log (Fintype.card ColIdx : ℝ) / 2) ≤
        (Fintype.card RowIdx : ℝ) * ((∑ h : Fin m, (d h : ℝ)) * ((n : ℝ) * Real.log 2 / 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      linarith
    have hsum_both :
        (Fintype.card RowIdx : ℝ) * (Real.log (Fintype.card ColIdx : ℝ) / 2) +
            ∑ r : RowIdx, Height.logHeight (Mat r) / Module.finrank ℚ K ≤
          (Fintype.card RowIdx : ℝ) *
            ((∑ h : Fin m, (d h : ℝ)) *
              ((n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ) +
                (n : ℝ) * Real.log M)) := by
      linarith
    exact hsum_both.trans (mul_le_mul_of_nonneg_right hratio_le hfac_nn)
  have hdiv_le :
      ((Fintype.card RowIdx : ℝ) * (Real.log (Fintype.card ColIdx : ℝ) / 2) +
          ∑ r : RowIdx, Height.logHeight (Mat r) / Module.finrank ℚ K) /
        ((Fintype.card ColIdx : ℝ) - Fintype.card RowIdx) ≤
      (∑ h : Fin m, (d h : ℝ)) *
        ((n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ) +
          (n : ℝ) * Real.log M) :=
    (div_le_iff₀ hden_pos).mpr (by linarith)
  linarith

end NumberField

end
