/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SpaceCurveDelta

import TauCeti.RingTheory.Ideal.AffineBlowup
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Zariski–Nagata Height-2 Order Inequality in 3D Regular Local Rings

Building on `SpaceCurveDelta.lean` (which establishes 3D local curve `δ`-drop, N-1 preservation,
closed strict-transform point existence, and regular space-curve stability), this file proves the
Zariski–Nagata height-2 order inequality for 3-dimensional regular local rings:

* `mem_maximalIdeal_pow_of_mem_heightTwo_pow`:
  If `S` is a 3D regular local ring (`ringKrullDim S = 3`), `p : Ideal S` is a height-2 N-1 prime
  (`ringKrullDim (S ⧸ p) = 1`, `TauCeti.Ring.IsN1 (S ⧸ p)`), and `f ∈ p^m · S_p`, then
  `f ∈ maximalIdeal S ^ m`.
* `le_ordMax_of_mem_heightTwo_pow`:
  Equivalent `ordMax` formulation (`m ≤ ordMax f` for `f ≠ 0`).

The proof proceeds by strong induction on `deltaInvariant (S ⧸ p)`:
- **Base case (`δ = 0`)**: `S ⧸ p` is regular, so `p = (u, z)` for a regular system of parameters
  `(u, v, z)`. Homogeneous degree-`m` expansion in `(u, z)` shows `p^(m) = p^m`, whence
  `f ∈ p^m ⊆ 𝔪_S^m`.
- **Inductive step (`δ > 0`)**: Choose a closed point `Q` on an affine point-blowup chart `B_j`
  containing the strict-transform prime `p_j` and lying over `𝔪_S`. Then `S₁ := (B_j)_Q` is a 3D
  regular local ring, `p₁ := p_j · S₁` is a height-2 N-1 prime with `δ(S₁ ⧸ p₁) < δ(S ⧸ p)`, the
  strict transform `f₁` of `f` lies in `p₁^m · (S₁)_{p₁}`, so `f₁ ∈ 𝔪_{S₁}^m` by induction, and
  multiplicity non-increase under point blowup (`ordMax_pointBlowup_le`) gives
  `m ≤ ordMax f₁ ≤ ordMax f`.
-/

@[expose] public section

open IsLocalRing TauCeti.Localization

namespace AlgebraicGeometry

universe u

section ZariskiNagataOrder

variable {S : Type u} [CommRing S]

/-- Every element of `Ideal.span {u, z} ^ k` admits a homogeneous degree-`k` expansion in `u, z`. -/
private lemma exists_homog_span_pair_pow {u z : S} :
    ∀ (k : ℕ) (w : S), w ∈ Ideal.span {u, z} ^ k →
      ∃ b : Fin (k + 1) → S, w = ∑ i : Fin (k + 1), b i * u ^ (i : ℕ) * z ^ (k - (i : ℕ)) := by
  intro k
  induction k with
  | zero => intro w _; exact ⟨fun _ ↦ w, by simp⟩
  | succ k ih =>
    intro w hw; rw [pow_succ] at hw
    refine Submodule.mul_induction_on
      (C := fun w ↦ ∃ b : Fin (k + 2) → S,
        w = ∑ i : Fin (k + 2), b i * u ^ (i : ℕ) * z ^ (k + 1 - (i : ℕ))) hw ?_ ?_
    · intro x hx y hy
      obtain ⟨b, rfl⟩ := ih x hx
      obtain ⟨r, t, rfl⟩ := Ideal.mem_span_pair.mp hy
      refine ⟨fun i ↦
          (if h : 0 < (i : ℕ) then r * b ⟨(i : ℕ) - 1, by omega⟩ else 0) +
          (if h : (i : ℕ) < k + 1 then t * b ⟨(i : ℕ), h⟩ else 0), ?_⟩
      have hsum_add : ∀ (f g : Fin (k + 2) → S),
          (∑ i : Fin (k + 2), (f i + g i) * u ^ (i : ℕ) * z ^ (k + 1 - (i : ℕ))) =
          (∑ i : Fin (k + 2), f i * u ^ (i : ℕ) * z ^ (k + 1 - (i : ℕ))) +
          (∑ i : Fin (k + 2), g i * u ^ (i : ℕ) * z ^ (k + 1 - (i : ℕ))) := fun f g ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_add, mul_add, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · symm; rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
        rw [show k + 1 - ((i : ℕ) + 1) = k - (i : ℕ) by omega, pow_succ]; ring
      · symm; rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Fin.val_castSucc, i.2, ↓reduceDIte, Fin.eta]
        rw [show k + 1 - (i : ℕ) = (k - (i : ℕ)) + 1 by omega, pow_succ]; ring
    · intro _ _ ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
      refine ⟨fun i ↦ b₁ i + b₂ i, ?_⟩
      rw [h₁, h₂, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- For a regular sequence `(u, z)` in a 3D regular local ring (`Ideal.span {u, v, z} = 𝔪`),
a homogeneous linear combination `∑_{i ≤ m} c_i u^i z^(m-i) ∈ (u, z)^(m+1)` forces every
coefficient `c_i ∈ (u, z)`. -/
private lemma coeff_mem_span_pair_of_homog_mem_pow [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    ∀ (m : ℕ) (c : Fin (m + 1) → S),
      (∑ i : Fin (m + 1), c i * u ^ (i : ℕ) * z ^ (m - (i : ℕ))) ∈
        Ideal.span {u, z} ^ (m + 1) →
      ∀ i : Fin (m + 1), c i ∈ Ideal.span {u, z} := by
  have hum : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
  have hu2 : u ∉ maximalIdeal S ^ 2 := notMem_maximalIdeal_sq_of_span_three hdim hspan
  have hu_prime : (Ideal.span {u}).IsPrime :=
    TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hum hu2
  have hu0 : u ≠ 0 := fun h0 ↦ hu2 (h0 ▸ zero_mem _)
  have hz_not_u : z ∉ Ideal.span {u} := fun hz ↦ by
    have hp_props := span_pair_dim3_props hdim hspan
    have hpeq : Ideal.span {u, z} = Ideal.span {u} := le_antisymm
      (Ideal.span_le.mpr (by
        rintro a (ha | ha)
        · rw [ha]; exact Ideal.mem_span_singleton_self _
        · rw [ha]; exact hz))
      (Ideal.span_mono (by simp))
    have hsucc := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hu0) hum
    rw [← hpeq, hp_props.2.2.1, hdim] at hsucc; exact absurd hsucc (by decide)
  have hcancel_u : ∀ (k : ℕ) (H : S), u * H ∈ Ideal.span {u, z} ^ (k + 1) →
      H ∈ Ideal.span {u, z} ^ k := fun k H hH ↦ by
    obtain ⟨b, hb⟩ := exists_homog_span_pair_pow (k + 1) (u * H) hH
    rw [Fin.sum_univ_succ] at hb
    simp only [Fin.val_zero, pow_zero, mul_one, Nat.sub_zero, Fin.val_succ] at hb
    have hb0_u : b 0 * z ^ (k + 1) ∈ Ideal.span {u} := by
      rw [show b 0 * z ^ (k + 1) = u * H -
        ∑ i : Fin (k + 1), b i.succ * u ^ ((i : ℕ) + 1) * z ^ (k + 1 - ((i : ℕ) + 1))
        by rw [hb]; ring]
      refine Ideal.sub_mem _ (Ideal.mem_span_singleton.mpr ⟨H, rfl⟩)
        (Ideal.sum_mem _ fun i _ ↦ ?_)
      exact Ideal.mem_span_singleton.mpr
        ⟨b i.succ * u ^ (i : ℕ) * z ^ (k + 1 - ((i : ℕ) + 1)), by rw [pow_succ]; ring⟩
    obtain ⟨b₀', hb₀'⟩ := Ideal.mem_span_singleton.mp
      ((hu_prime.mem_or_mem hb0_u).resolve_right fun hpow ↦
        hz_not_u (hu_prime.mem_of_pow_mem (k + 1) hpow))
    have hH_eq : H = b₀' * z ^ (k + 1) +
        ∑ i : Fin (k + 1), b i.succ * u ^ (i : ℕ) * z ^ (k - (i : ℕ)) := mul_left_cancel₀ hu0 (by
      rw [hb, hb₀', mul_add, Finset.mul_sum]; congr 1
      · ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show k + 1 - ((i : ℕ) + 1) = k - (i : ℕ) by omega, pow_succ]; ring)
    rw [hH_eq]
    refine Ideal.add_mem _ (by
      rw [pow_succ]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
        (Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl)) k))) (Ideal.sum_mem _ fun i _ ↦ ?_)
    rw [mul_assoc]; refine Ideal.mul_mem_left _ _ ?_
    have h1 : u ^ (i : ℕ) * z ^ (k - (i : ℕ)) ∈
        Ideal.span {u, z} ^ ((i : ℕ) + (k - (i : ℕ))) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Or.inl rfl)) _)
        (Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl)) _)
    rwa [show (i : ℕ) + (k - (i : ℕ)) = k by omega] at h1
  intro m
  induction m with
  | zero => intro c hc i; fin_cases i; simpa using hc
  | succ m ih =>
    intro c hc
    have hc0_mem : c 0 ∈ Ideal.span {u, z} := by
      obtain ⟨b, hb⟩ := exists_homog_span_pair_pow (m + 2) _ hc
      have hmod : c 0 * z ^ (m + 1) - b 0 * z ^ (m + 2) ∈ Ideal.span {u} := by
        rw [Fin.sum_univ_succ (n := m + 1), Fin.sum_univ_succ (n := m + 2)] at hb
        simp only [Fin.val_zero, pow_zero, mul_one, Nat.sub_zero, Fin.val_succ] at hb
        have h1 : c 0 * z ^ (m + 1) - b 0 * z ^ (m + 2) =
            (∑ i : Fin (m + 2), b i.succ * u ^ ((i : ℕ) + 1) * z ^ (m + 2 - ((i : ℕ) + 1))) -
            (∑ i : Fin (m + 1), c i.succ * u ^ ((i : ℕ) + 1) * z ^ (m + 1 - ((i : ℕ) + 1))) := by
          linear_combination hb
        rw [h1]
        refine Ideal.sub_mem _ (Ideal.sum_mem _ fun i _ ↦ ?_) (Ideal.sum_mem _ fun i _ ↦ ?_)
        · exact Ideal.mem_span_singleton.mpr
            ⟨b i.succ * u ^ (i : ℕ) * z ^ (m + 2 - ((i : ℕ) + 1)), by rw [pow_succ]; ring⟩
        · exact Ideal.mem_span_singleton.mpr
            ⟨c i.succ * u ^ (i : ℕ) * z ^ (m + 1 - ((i : ℕ) + 1)), by rw [pow_succ]; ring⟩
      have hsub_u : c 0 - b 0 * z ∈ Ideal.span {u} :=
        (hu_prime.mem_or_mem (by
          rwa [show (c 0 - b 0 * z) * z ^ (m + 1) = c 0 * z ^ (m + 1) - b 0 * z ^ (m + 2) by
            rw [pow_succ]; ring])).resolve_right
          fun hpow ↦ hz_not_u (hu_prime.mem_of_pow_mem (m + 1) hpow)
      rw [show c 0 = (c 0 - b 0 * z) + b 0 * z by ring]
      exact Ideal.add_mem _ (Ideal.span_mono (by simp) hsub_u)
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))
    obtain ⟨r₀, t₀, hc0_eq⟩ := Ideal.mem_span_pair.mp hc0_mem
    let c' : Fin (m + 1) → S := fun i ↦ if i = 0 then c 1 + r₀ * z else c i.succ
    have hH_mem : u * (∑ i : Fin (m + 1), c' i * u ^ (i : ℕ) * z ^ (m - (i : ℕ))) ∈
        Ideal.span {u, z} ^ (m + 2) := by
      have hsum_eq :
          u * (∑ i : Fin (m + 1), c' i * u ^ (i : ℕ) * z ^ (m - (i : ℕ))) + t₀ * z ^ (m + 2) =
          ∑ i : Fin (m + 2), c i * u ^ (i : ℕ) * z ^ (m + 1 - (i : ℕ)) := by
        rw [Fin.sum_univ_succ (n := m + 1), Fin.sum_univ_succ (n := m), Fin.sum_univ_succ (n := m)]
        simp only [c', Fin.val_zero, pow_zero, mul_one, Nat.sub_zero, Fin.val_succ, ↓reduceIte,
          Fin.succ_ne_zero]
        have hrest :
            u * (∑ i : Fin m, c i.succ.succ * u ^ ((i : ℕ) + 1) * z ^ (m - ((i : ℕ) + 1))) =
            ∑ i : Fin m,
              c i.succ.succ * u ^ ((i : ℕ) + 1 + 1) * z ^ (m + 1 - ((i : ℕ) + 1 + 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show m + 1 - ((i : ℕ) + 1 + 1) = m - ((i : ℕ) + 1) by omega, pow_succ]; ring
        rw [mul_add, hrest, ← hc0_eq, pow_succ (a := z) (m + 1), pow_succ (a := z) m,
          show (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ from rfl,
          show m + 1 - 1 = m by omega, pow_one]; ring
      rw [show u * (∑ i : Fin (m + 1), c' i * u ^ (i : ℕ) * z ^ (m - (i : ℕ))) =
        (∑ i : Fin (m + 2), c i * u ^ (i : ℕ) * z ^ (m + 1 - (i : ℕ))) - t₀ * z ^ (m + 2) by
        linear_combination hsum_eq]
      exact Ideal.sub_mem _ hc (Ideal.mul_mem_left _ _
        (Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl)) _))
    have hc'_mem := ih c' (hcancel_u (m + 1) _ hH_mem)
    intro i
    refine Fin.cases hc0_mem (fun j ↦ ?_) i
    by_cases hj : j = 0
    · subst hj
      have h1 := hc'_mem 0; simp only [c', ↓reduceIte] at h1
      rw [show (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) from rfl,
        show c 1 = (c 1 + r₀ * z) - r₀ * z by ring]
      exact Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))
    · simpa only [c', hj, ↓reduceIte] using hc'_mem j

/-- Base case (`δ = 0`): for `p = Ideal.span {u, z}` with `Ideal.span {u, v, z} = maximalIdeal S`
and `ringKrullDim S = 3`, `s ∉ p` and `s * f ∈ p ^ m` imply `f ∈ p ^ m`. -/
private lemma mem_span_pair_pow_of_mul_mem [IsRegularLocalRing S] (hdim : ringKrullDim S = 3)
    {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S) :
    ∀ (m : ℕ) {s f : S}, s ∉ Ideal.span {u, z} → s * f ∈ Ideal.span {u, z} ^ m →
      f ∈ Ideal.span {u, z} ^ m := by
  have hp_prime : (Ideal.span {u, z}).IsPrime := (span_pair_dim3_props hdim hspan).2.1
  intro m
  induction m with
  | zero => intro _ _ _ _; rw [pow_zero, Ideal.one_eq_top]; trivial
  | succ m ih =>
    intro s f hs hsf
    obtain ⟨a, rfl⟩ := exists_homog_span_pair_pow m f
      (ih hs (Ideal.pow_le_pow_right (Nat.le_succ m) hsf))
    have hsf_sum : (∑ i : Fin (m + 1), (s * a i) * u ^ (i : ℕ) * z ^ (m - (i : ℕ))) ∈
        Ideal.span {u, z} ^ (m + 1) := by
      have hEq : (∑ i : Fin (m + 1), (s * a i) * u ^ (i : ℕ) * z ^ (m - (i : ℕ))) =
          s * ∑ i : Fin (m + 1), a i * u ^ (i : ℕ) * z ^ (m - (i : ℕ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rwa [hEq]
    have hsa := coeff_mem_span_pair_of_homog_mem_pow hdim hspan m (fun i ↦ s * a i) hsf_sum
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    have hai : a i ∈ Ideal.span {u, z} := (hp_prime.mem_or_mem (hsa i)).resolve_left hs
    rw [pow_succ', mul_assoc]
    have hpow : u ^ (i : ℕ) * z ^ (m - (i : ℕ)) ∈ Ideal.span {u, z} ^ m := by
      have h1 : u ^ (i : ℕ) * z ^ (m - (i : ℕ)) ∈
          Ideal.span {u, z} ^ ((i : ℕ) + (m - (i : ℕ))) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Or.inl rfl)) _)
          (Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl)) _)
      rwa [show (i : ℕ) + (m - (i : ℕ)) = m by omega] at h1
    exact Ideal.mul_mem_mul hai hpow

private lemma ideal_pow_mono {R : Type u} [CommRing R] {I J : Ideal R} (h : I ≤ J) (m : ℕ) :
    I ^ m ≤ J ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih h

private lemma mem_maximalIdeal_pow_of_ordMax_le {R₁ : Type u} [CommRing R₁]
    [IsRegularLocalRing R₁] {R₂ : Type u} [CommRing R₂] [IsRegularLocalRing R₂]
    {x₁ : R₁} (hx₁ : x₁ ≠ 0) {x₂ : R₂} (hx₂ : x₂ ≠ 0) {m : ℕ}
    (hmem : x₂ ∈ maximalIdeal R₂ ^ m) (hle : ordMax x₂ ≤ ordMax x₁) :
    x₁ ∈ maximalIdeal R₁ ^ m :=
  (le_ordMax_iff hx₁ m).mp (((le_ordMax_iff hx₂ m).mpr hmem).trans hle)

end ZariskiNagataOrder

/-- **Zariski–Nagata Height-2 Order Inequality**:
Given a 3D regular local ring `S` (`ringKrullDim S = 3`), a height-2 N-1 prime `p : Ideal S`
(`ringKrullDim (S ⧸ p) = 1`, `TauCeti.Ring.IsN1 (S ⧸ p)`), `f : S`, and `m : ℕ`:
if `algebraMap S (Localization.AtPrime p) f ∈ (p.map (algebraMap S (Localization.AtPrime p))) ^ m`,
then `f ∈ maximalIdeal S ^ m`. -/
theorem mem_maximalIdeal_pow_of_mem_heightTwo_pow {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) (p : Ideal S) [p.IsPrime]
    (hp_dim : ringKrullDim (S ⧸ p) = 1) [TauCeti.Ring.IsN1 (S ⧸ p)]
    {f : S} {m : ℕ}
    (hf : algebraMap S (Localization.AtPrime p) f ∈
      (p.map (algebraMap S (Localization.AtPrime p))) ^ m) :
    f ∈ maximalIdeal S ^ m := by
  classical
  suffices aux : ∀ (k : ℕ) {S : Type u} [CommRing S] [IsRegularLocalRing S]
      (hdim : ringKrullDim S = 3) (p : Ideal S) [p.IsPrime]
      (hp_dim : ringKrullDim (S ⧸ p) = 1) [TauCeti.Ring.IsN1 (S ⧸ p)],
      deltaInvariant (S ⧸ p) ≤ k →
      ∀ {f : S} {m : ℕ},
        algebraMap S (Localization.AtPrime p) f ∈
          (p.map (algebraMap S (Localization.AtPrime p))) ^ m →
        f ∈ maximalIdeal S ^ m from aux (deltaInvariant (S ⧸ p)) hdim p hp_dim le_rfl hf
  intro k
  induction k with
  | zero =>
    intro S _ _ hdim p _ hp_dim _ hk f m hf
    have _ : IsLocalRing (S ⧸ p) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
    have _ : IsRegularLocalRing (S ⧸ p) :=
      (deltaInvariant_eq_zero_iff_isRegularLocalRing hp_dim).mp (Nat.le_zero.mp hk)
    obtain ⟨u, v, z, hspan, hp_eq⟩ :=
      exists_regularSystem_of_isRegularLocalRing_quotient_dim3 hdim p hp_dim
    have hf' : algebraMap S (Localization.AtPrime p) f ∈
        maximalIdeal (Localization.AtPrime p) ^ m := by
      rwa [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p)]
    obtain ⟨s, hs, hsf⟩ := exists_notMem_mul_mem_pow_of_mem_loc_pow p hf'
    rw [hp_eq] at hs hsf
    exact ideal_pow_mono (hp_eq ▸ IsLocalRing.le_maximalIdeal ‹p.IsPrime›.ne_top) m
      (mem_span_pair_pow_of_mul_mem hdim hspan m hs hsf)
  | succ k ih =>
    intro S _ _ hdim p _ hp_dim _ hk f m hf
    by_cases hf0 : f = 0
    · subst hf0; exact zero_mem _
    by_cases hreg : IsRegularLocalRing (S ⧸ p)
    · have _ : IsLocalRing (S ⧸ p) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
      exact ih hdim p hp_dim
        ((deltaInvariant_eq_zero_iff_isRegularLocalRing hp_dim).mpr hreg ▸ Nat.zero_le k) hf
    obtain ⟨u, v, z, hspan⟩ : ∃ u v z : S, Ideal.span {u, v, z} = maximalIdeal S := by
      let _ : Field (S ⧸ maximalIdeal S) := Ideal.Quotient.field (maximalIdeal S)
      obtain ⟨size, _, gen, _, hg_span, _, _⟩ :=
        Ideal.exists_regularSystem_of_quotient (maximalIdeal S)
      have hsize : size = 3 := by have := spanFinrank_maximalIdeal_eq_three hdim; omega
      subst hsize
      refine ⟨gen 0, gen 1, gen 2, ?_⟩
      rw [← hg_span]; congr 1; ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
      · rcases hx with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · fin_cases i
        · exact Or.inl hi.symm
        · exact Or.inr (Or.inl hi.symm)
        · exact Or.inr (Or.inr hi.symm)
    obtain ⟨j, hap, Q, hQ_max, hpQ, haQ, hQ_over⟩ :=
      exists_strictTransform_closed_point_dim3 hdim hspan p hp_dim
    have _ : Q.IsPrime := hQ_max.isPrime
    let a := paramTuple u v z j
    let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
    let p_B := affineBlowupStrictTransformPrime p hap
    let S₁ := Localization.AtPrime Q
    let p₁ : Ideal S₁ := p_B.map (algebraMap B S₁)
    have _ : IsRegularRing B := isRegularRing_pointBlowup hdim hspan j
    have hS₁_reg : IsRegularLocalRing S₁ := inferInstance
    have hp_lt_Q : p_B < Q := lt_of_le_of_ne hpQ fun hEq ↦ by
      have ha : algebraMap S B a ∈ Q := haQ
      rw [← hEq] at ha
      exact notMem_affineBlowupStrictTransformPrime_param p hap ha
    have hprops := (affineBlowup_dim3_strictTransform_props hdim hspan j p hp_dim hap).2.1 Q hp_lt_Q
    have hp₁_prime : p₁.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl S₁ p_B
        (affineBlowupStrictTransformPrime_isPrime p hap)
        (Set.disjoint_left.mpr fun _ hx hP ↦ hx (hpQ hP))
    have hN1₁ : TauCeti.Ring.IsN1 (S₁ ⧸ p₁) :=
      isN1_strictTransform_dim3 hdim hspan j p hp_dim hap Q hpQ haQ
    have hdelta_lt : deltaInvariant (S₁ ⧸ p₁) < deltaInvariant (S ⧸ p) := by
      rw [← deltaAtQuotient_eq_deltaInvariant p_B Q]
      exact delta_strictTransform_dim3_lt hdim hspan j p hp_dim hreg hap Q hpQ haQ
    obtain ⟨f_B, ⟨hf_eq, _⟩, _⟩ :=
      existsUnique_strictTransform_pointBlowup hdim hspan j (mem_maximalIdeal_pow_ordMax hf0)
    let f₁ : S₁ := algebraMap B S₁ f_B
    have hf' : algebraMap S (Localization.AtPrime p) f ∈
        maximalIdeal (Localization.AtPrime p) ^ m := by
      rwa [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p)]
    obtain ⟨s, hs, hsf⟩ := exists_notMem_mul_mem_pow_of_mem_loc_pow p hf'
    have hcomap_p₁ : p₁.comap (algebraMap S S₁) = p := by
      have h1 : p₁.comap (algebraMap B S₁) = p_B :=
        IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl S₁
          (affineBlowupStrictTransformPrime_isPrime p hap)
          (Set.disjoint_left.mpr fun _ hx hP ↦ hx (hpQ hP))
      rw [IsScalarTower.algebraMap_eq S B S₁, ← Ideal.comap_comap, h1]
      exact affineBlowupStrictTransformPrime_comap p hap
    let t₁ : S₁ := algebraMap S S₁ s * algebraMap S S₁ a ^ ordMax f
    have ht₁_not : t₁ ∉ p₁ := fun hmem ↦ by
      rcases hp₁_prime.mem_or_mem hmem with hs1 | ha1
      · exact hs (hcomap_p₁ ▸ hs1)
      · exact hap (hcomap_p₁ ▸ hp₁_prime.mem_of_pow_mem _ ha1)
    have ht₁f₁ : t₁ * f₁ ∈ p₁ ^ m := by
      have hEq : t₁ * f₁ = algebraMap S S₁ (s * f) := by
        rw [map_mul, IsScalarTower.algebraMap_apply S B S₁ f, hf_eq, map_mul, map_pow,
          ← IsScalarTower.algebraMap_apply S B S₁ a]
        dsimp only [t₁, f₁]; ring
      rw [hEq]
      exact ideal_pow_mono (Ideal.map_le_iff_le_comap.mpr hcomap_p₁.ge) m
        (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hsf)
    have hf₁_loc : algebraMap S₁ (Localization.AtPrime p₁) f₁ ∈
        (p₁.map (algebraMap S₁ (Localization.AtPrime p₁))) ^ m := by
      obtain ⟨u₁, hu₁⟩ := IsLocalization.map_units (Localization.AtPrime p₁)
        ⟨t₁, show t₁ ∈ p₁.primeCompl from ht₁_not⟩
      have hmul : algebraMap S₁ (Localization.AtPrime p₁) (t₁ * f₁) ∈
          (p₁.map (algebraMap S₁ (Localization.AtPrime p₁))) ^ m := by
        rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ht₁f₁
      rw [show algebraMap S₁ (Localization.AtPrime p₁) f₁ =
        (u₁⁻¹ : (Localization.AtPrime p₁)ˣ).1 *
          algebraMap S₁ (Localization.AtPrime p₁) (t₁ * f₁) by
        rw [map_mul, ← mul_assoc, ← hu₁, Units.inv_mul, one_mul]]
      exact Ideal.mul_mem_left _ _ hmul
    have hf₁_mem :=
      @ih S₁ _ hS₁_reg hprops.2.1 p₁ hp₁_prime hprops.2.2 hN1₁
        (Nat.le_of_lt_succ (lt_of_lt_of_le hdelta_lt hk)) f₁ m hf₁_loc
    have hf₁_ne0 : f₁ ≠ 0 := fun h0 ↦ by
      have hpow : Submonoid.powers a ≤ nonZeroDivisors S := fun _ ⟨n, hn⟩ ↦
        hn ▸ pow_mem (mem_nonZeroDivisors_of_ne_zero
          fun h ↦ hap (show a ∈ p by rw [h]; exact p.zero_mem)) n
      have _ : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization hpow
      have _ : IsDomain B := Subalgebra.isDomain B
      have hfB0 : f_B = 0 := IsLocalization.injective S₁
        (primeCompl_le_nonZeroDivisors Q) (h0.trans (map_zero _).symm)
      rw [hfB0, mul_zero] at hf_eq
      exact hf0 (IsLocalization.injective (Localization.Away a) hpow
        ((congrArg Subtype.val hf_eq).trans (map_zero _).symm))
    exact @mem_maximalIdeal_pow_of_ordMax_le S _ _ S₁ _ hS₁_reg f hf0 f₁ hf₁_ne0 m hf₁_mem
      (ordMax_pointBlowup_le hdim hspan j hf0 (f_B := f_B) hf_eq Q hQ_over)

/-- Equivalent `ordMax` form of the Zariski–Nagata height-2 order inequality. -/
theorem le_ordMax_of_mem_heightTwo_pow {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) (p : Ideal S) [p.IsPrime]
    (hp_dim : ringKrullDim (S ⧸ p) = 1) [TauCeti.Ring.IsN1 (S ⧸ p)]
    {f : S} (hf0 : f ≠ 0) {m : ℕ}
    (hf : algebraMap S (Localization.AtPrime p) f ∈
      (p.map (algebraMap S (Localization.AtPrime p))) ^ m) :
    m ≤ ordMax f :=
  (le_ordMax_iff hf0 m).mpr (mem_maximalIdeal_pow_of_mem_heightTwo_pow hdim p hp_dim hf)

end AlgebraicGeometry
