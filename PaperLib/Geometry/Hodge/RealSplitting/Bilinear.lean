/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hodge.RealSplitting.Bigrading
public import Mathlib.Algebra.Lie.BaseChange

/-!
# Multiplicativity of Deligne's Real Splitting for Bilinear Maps and Lie Algebras

This module proves that Deligne's real-splitting automorphism `mhs.realSplittingMod` and real
splitting subspaces `mhs.realSplitting p q` are compatible with bilinear pairings respecting lattice
conjugation, the weight filtration, and the Hodge filtration:

- `TauCeti.Hodge.IsCompatibleComplexBilinear`: predicate for a complex bilinear map
  `B : V₁ℂ →ₗ[ℂ] V₂ℂ →ₗ[ℂ] V₃ℂ` intertwining lattice conjugation and preserving `WC` and `F`
  additively;
- `TauCeti.Hodge.IsCompatibleComplexBilinear.map_deligneSplitting`: compatibility with Deligne's
  canonical bigrading;
- `TauCeti.Hodge.IsCompatibleComplexBilinear.commutes_swappedConj`,
  `commutes_realSplittingUnipotent`, `commutes_realSplittingFlow`, `commutes_realSplittingMod`,
  and `map_realSplitting`: compatibility with the swapped conjugation, unipotent operator,
  exponential flow, real-splitting automorphism, and real splitting subspaces (proved without any
  finite-dimensionality assumption via an elementary polynomial-vanishing induction on `ℕ`);
- `TauCeti.Hodge.rationalBilinearToComplex` and
  `TauCeti.Hodge.isCompatibleComplexBilinear_rationalBilinearToComplex`: canonical complexification
  of rational bilinear maps preserving `WQ` and `F`;
- `TauCeti.Hodge.complexLieBracket`, `TauCeti.Hodge.isCompatibleComplexBilinear_lieBracket`,
  `TauCeti.Hodge.MixedHodgeStructure.realSplittingMod_lie`, and
  `TauCeti.Hodge.MixedHodgeStructure.lie_mem_realSplitting`: specialization to a bracket-compatible
  mixed Hodge structure on a rational Lie algebra `𝔤` (with complexification `ℂ ⊗[ℚ] 𝔤`).

## Main declarations

- `TauCeti.Hodge.IsCompatibleComplexBilinear`: compatibility predicate for complex bilinear maps.
- `TauCeti.Hodge.IsCompatibleComplexBilinear.map_deligneSplitting`,
  `TauCeti.Hodge.IsCompatibleComplexBilinear.commutes_realSplittingFlow`,
  `TauCeti.Hodge.IsCompatibleComplexBilinear.commutes_realSplittingMod`,
  `TauCeti.Hodge.IsCompatibleComplexBilinear.map_realSplitting`: multiplicativity of Deligne's
  bigrading, real-splitting flow, automorphism, and real splitting.
- `TauCeti.Hodge.rationalBilinearToComplex`,
  `TauCeti.Hodge.isCompatibleComplexBilinear_rationalBilinearToComplex`: complexification of
  compatible rational bilinear maps.
- `TauCeti.Hodge.complexLieBracket`, `TauCeti.Hodge.isCompatibleComplexBilinear_lieBracket`,
  `TauCeti.Hodge.MixedHodgeStructure.realSplittingMod_lie`,
  `TauCeti.Hodge.MixedHodgeStructure.lie_mem_realSplitting`: Lie automorphism and Lie bigrading
  compatibility on `ℂ ⊗[ℚ] 𝔤`.
-/

public section

namespace TauCeti.Hodge

open scoped TensorProduct

universe u v w u' v' w' u'' v'' w''

/-! ### 1. Polynomial vanishing helper for arbitrary complex vector spaces -/

private theorem coeff_eq_zero_of_sum_nat_pow_smul_eq_zero
    {W : Type*} [AddCommGroup W] [Module ℂ W] :
    ∀ (M : ℕ) (v : Fin (M + 1) → W),
      (∀ n : ℕ, ∑ d : Fin (M + 1), ((n : ℂ) ^ (d : ℕ)) • v d = 0) →
      ∀ d : Fin (M + 1), v d = 0
  | 0, v, hv, d => by
    have h0 := hv 0
    simp at h0
    rwa [Fin.eq_zero d]
  | M + 1, v, hv, d => by
    let w : Fin (M + 1) → W := fun i ↦ ((2 : ℂ) ^ (i : ℕ) - (2 : ℂ) ^ (M + 1)) • v i.castSucc
    have hw : ∀ n : ℕ, ∑ i : Fin (M + 1), ((n : ℂ) ^ (i : ℕ)) • w i = 0 := by
      intro n
      have h2n := hv (2 * n)
      have hn := hv n
      rw [Fin.sum_univ_castSucc] at h2n hn
      have hcomb : (∑ i : Fin (M + 1), (((2 * n : ℕ) : ℂ) ^ (i.castSucc : ℕ)) • v i.castSucc +
            (((2 * n : ℕ) : ℂ) ^ (Fin.last (M + 1) : ℕ)) • v (Fin.last (M + 1))) -
          ((2 : ℂ) ^ (M + 1)) • (∑ i : Fin (M + 1), ((n : ℂ) ^ (i.castSucc : ℕ)) • v i.castSucc +
            ((n : ℂ) ^ (Fin.last (M + 1) : ℕ)) • v (Fin.last (M + 1))) = 0 := by
        rw [h2n, hn, smul_zero, sub_zero]
      rw [smul_add, Finset.smul_sum] at hcomb
      have hlast : (((2 * n : ℕ) : ℂ) ^ (Fin.last (M + 1) : ℕ)) • v (Fin.last (M + 1)) =
          ((2 : ℂ) ^ (M + 1)) •
            (((n : ℂ) ^ (Fin.last (M + 1) : ℕ)) • v (Fin.last (M + 1))) := by
        simp only [Fin.val_last, Nat.cast_mul, Nat.cast_ofNat, mul_pow, smul_smul]
      rw [hlast, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib] at hcomb
      rw [← hcomb]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [w, Fin.val_castSucc, Nat.cast_mul, Nat.cast_ofNat, mul_pow, smul_smul, ← sub_smul]
      congr 1; ring
    have hinit : ∀ i : Fin (M + 1), v i.castSucc = 0 := by
      intro i
      have hi := coeff_eq_zero_of_sum_nat_pow_smul_eq_zero M w hw i
      have hne : (2 : ℂ) ^ (i : ℕ) - (2 : ℂ) ^ (M + 1) ≠ 0 := by
        rw [sub_ne_zero]
        intro heq
        have hnat : (2 : ℕ) ^ (i : ℕ) = (2 : ℕ) ^ (M + 1) := by exact_mod_cast heq
        exact i.isLt.ne ((Nat.pow_right_injective (by norm_num : 2 ≤ 2)) hnat)
      exact (smul_eq_zero.1 hi).resolve_left hne
    refine Fin.lastCases ?_ hinit d
    have h1 := hv 1
    rw [Fin.sum_univ_castSucc] at h1
    simpa [hinit] using h1

/-! ### 2. Multiplicativity for compatible complex bilinear maps -/

section Bilinear

variable {V₁ℤ : Type u} {V₁ℚ : Type v} {V₁ℂ : Type w}
variable {V₂ℤ : Type u'} {V₂ℚ : Type v'} {V₂ℂ : Type w'}
variable {V₃ℤ : Type u''} {V₃ℚ : Type v''} {V₃ℂ : Type w''}
variable [AddCommGroup V₁ℤ] [AddCommGroup V₁ℚ] [Module ℚ V₁ℚ] [AddCommGroup V₁ℂ] [Module ℂ V₁ℂ]
variable [AddCommGroup V₂ℤ] [AddCommGroup V₂ℚ] [Module ℚ V₂ℚ] [AddCommGroup V₂ℂ] [Module ℂ V₂ℂ]
variable [AddCommGroup V₃ℤ] [AddCommGroup V₃ℚ] [Module ℚ V₃ℚ] [AddCommGroup V₃ℂ] [Module ℂ V₃ℂ]
variable {ι₁ℚ : V₁ℤ →ₗ[ℤ] V₁ℚ} {ι₁ℂ : V₁ℤ →ₗ[ℤ] V₁ℂ}
variable {ι₂ℚ : V₂ℤ →ₗ[ℤ] V₂ℚ} {ι₂ℂ : V₂ℤ →ₗ[ℤ] V₂ℂ}
variable {ι₃ℚ : V₃ℤ →ₗ[ℤ] V₃ℚ} {ι₃ℂ : V₃ℤ →ₗ[ℤ] V₃ℂ}
variable {h₁ℚ : IsBaseChange ℚ ι₁ℚ} {h₁ℂ : IsBaseChange ℂ ι₁ℂ}
variable {h₂ℚ : IsBaseChange ℚ ι₂ℚ} {h₂ℂ : IsBaseChange ℂ ι₂ℂ}
variable {h₃ℚ : IsBaseChange ℚ ι₃ℚ} {h₃ℂ : IsBaseChange ℂ ι₃ℂ}

/-- A complex bilinear pairing `B : V₁ℂ →ₗ[ℂ] V₂ℂ →ₗ[ℂ] V₃ℂ` is compatible with three mixed Hodge
structures when it intertwines lattice conjugation and respects both the complexified weight
filtration and the Hodge filtration additively. -/
structure IsCompatibleComplexBilinear
    (mhs₁ : MixedHodgeStructure h₁ℚ h₁ℂ) (mhs₂ : MixedHodgeStructure h₂ℚ h₂ℂ)
    (mhs₃ : MixedHodgeStructure h₃ℚ h₃ℂ) (B : V₁ℂ →ₗ[ℂ] V₂ℂ →ₗ[ℂ] V₃ℂ) : Prop where
  /-- Compatibility with lattice conjugation. -/
  map_conj : ∀ x y, B (latticeConj h₁ℂ x) (latticeConj h₂ℂ y) = latticeConj h₃ℂ (B x y)
  /-- Additive compatibility with the complexified weight filtrations. -/
  map_WC : ∀ j k x y, x ∈ mhs₁.WC j → y ∈ mhs₂.WC k → B x y ∈ mhs₃.WC (j + k)
  /-- Additive compatibility with the Hodge filtrations. -/
  map_F : ∀ p q x y, x ∈ mhs₁.F p → y ∈ mhs₂.F q → B x y ∈ mhs₃.F (p + q)

namespace IsCompatibleComplexBilinear

variable {mhs₁ : MixedHodgeStructure h₁ℚ h₁ℂ} {mhs₂ : MixedHodgeStructure h₂ℚ h₂ℂ}
variable {mhs₃ : MixedHodgeStructure h₃ℚ h₃ℂ} {B : V₁ℂ →ₗ[ℂ] V₂ℂ →ₗ[ℂ] V₃ℂ}

/-- A compatible bilinear map preserves the conjugate Hodge filtration additively. -/
theorem map_conjF (hB : IsCompatibleComplexBilinear mhs₁ mhs₂ mhs₃ B)
    {p q : ℤ} {x : V₁ℂ} {y : V₂ℂ} (hx : x ∈ mhs₁.conjF p) (hy : y ∈ mhs₂.conjF q) :
    B x y ∈ mhs₃.conjF (p + q) := by
  rw [MixedHodgeStructure.mem_conjF_iff] at hx hy ⊢
  rw [← hB.map_conj]
  exact hB.map_F p q _ _ hx hy

/-- A compatible bilinear map preserves Deligne's canonical bigrading additively. -/
theorem map_deligneSplitting (hB : IsCompatibleComplexBilinear mhs₁ mhs₂ mhs₃ B)
    {p₁ q₁ p₂ q₂ : ℤ} {x : V₁ℂ} {y : V₂ℂ}
    (hx : x ∈ mhs₁.deligneSplitting p₁ q₁) (hy : y ∈ mhs₂.deligneSplitting p₂ q₂) :
    B x y ∈ mhs₃.deligneSplitting (p₁ + p₂) (q₁ + q₂) := by
  rw [MixedHodgeStructure.mem_deligneSplitting_iff] at hx hy ⊢
  refine ⟨hB.map_F _ _ _ _ hx.1 hy.1, ?_, ?_⟩
  · have hw : p₁ + q₁ + (p₂ + q₂) = p₁ + p₂ + (q₁ + q₂) := by ring
    exact hw ▸ hB.map_WC _ _ _ _ hx.2.1 hy.2.1
  · set S₃ := (mhs₃.conjF (q₁ + q₂) ⊓ mhs₃.WC (p₁ + p₂ + (q₁ + q₂))) ⊔
      ⨆ k : ℕ, mhs₃.conjF (q₁ + q₂ - (k : ℤ) - 1) ⊓
        mhs₃.WC (p₁ + p₂ + (q₁ + q₂) - (k : ℤ) - 2)
    have hlead_lead : ∀ u ∈ mhs₁.conjF q₁ ⊓ mhs₁.WC (p₁ + q₁),
        ∀ v ∈ mhs₂.conjF q₂ ⊓ mhs₂.WC (p₂ + q₂), B u v ∈ S₃ := by
      intro u hu v hv
      refine Submodule.mem_sup_left ⟨hB.map_conjF hu.1 hv.1, ?_⟩
      have hw : p₁ + q₁ + (p₂ + q₂) = p₁ + p₂ + (q₁ + q₂) := by ring
      exact hw ▸ hB.map_WC _ _ _ _ hu.2 hv.2
    have hlead_tail : ∀ u ∈ mhs₁.conjF q₁ ⊓ mhs₁.WC (p₁ + q₁),
        ∀ v ∈ ⨆ j : ℕ, mhs₂.conjF (q₂ - (j : ℤ) - 1) ⊓ mhs₂.WC (p₂ + q₂ - (j : ℤ) - 2),
          B u v ∈ S₃ := by
      intro u hu v hv
      have hle : (⨆ j : ℕ, mhs₂.conjF (q₂ - (j : ℤ) - 1) ⊓ mhs₂.WC (p₂ + q₂ - (j : ℤ) - 2)) ≤
          S₃.comap (B u) := by
        refine iSup_le fun j w hw ↦ Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j ⟨?_, ?_⟩)
        · have hq : q₁ + (q₂ - (j : ℤ) - 1) = q₁ + q₂ - (j : ℤ) - 1 := by ring
          exact hq ▸ hB.map_conjF hu.1 hw.1
        · have hw' : p₁ + q₁ + (p₂ + q₂ - (j : ℤ) - 2) =
              p₁ + p₂ + (q₁ + q₂) - (j : ℤ) - 2 := by ring
          exact hw' ▸ hB.map_WC _ _ _ _ hu.2 hw.2
      exact hle hv
    have htail_lead : ∀ u ∈ ⨆ i : ℕ, mhs₁.conjF (q₁ - (i : ℤ) - 1) ⊓
          mhs₁.WC (p₁ + q₁ - (i : ℤ) - 2),
        ∀ v ∈ mhs₂.conjF q₂ ⊓ mhs₂.WC (p₂ + q₂), B u v ∈ S₃ := by
      intro u hu v hv
      have hle : (⨆ i : ℕ, mhs₁.conjF (q₁ - (i : ℤ) - 1) ⊓ mhs₁.WC (p₁ + q₁ - (i : ℤ) - 2)) ≤
          S₃.comap (B.flip v) := by
        refine iSup_le fun i w hw ↦ Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i ⟨?_, ?_⟩)
        · have hq : q₁ - (i : ℤ) - 1 + q₂ = q₁ + q₂ - (i : ℤ) - 1 := by ring
          exact hq ▸ hB.map_conjF hw.1 hv.1
        · have hw' : p₁ + q₁ - (i : ℤ) - 2 + (p₂ + q₂) =
              p₁ + p₂ + (q₁ + q₂) - (i : ℤ) - 2 := by ring
          exact hw' ▸ hB.map_WC _ _ _ _ hw.2 hv.2
      exact hle hu
    have htail_tail : ∀ u ∈ ⨆ i : ℕ, mhs₁.conjF (q₁ - (i : ℤ) - 1) ⊓
          mhs₁.WC (p₁ + q₁ - (i : ℤ) - 2),
        ∀ v ∈ ⨆ j : ℕ, mhs₂.conjF (q₂ - (j : ℤ) - 1) ⊓ mhs₂.WC (p₂ + q₂ - (j : ℤ) - 2),
          B u v ∈ S₃ := by
      intro u hu v hv
      have hle1 : (⨆ i : ℕ, mhs₁.conjF (q₁ - (i : ℤ) - 1) ⊓ mhs₁.WC (p₁ + q₁ - (i : ℤ) - 2)) ≤
          S₃.comap (B.flip v) := by
        refine iSup_le fun i w₁ hw₁ ↦ ?_
        have hle2 : (⨆ j : ℕ, mhs₂.conjF (q₂ - (j : ℤ) - 1) ⊓ mhs₂.WC (p₂ + q₂ - (j : ℤ) - 2)) ≤
            S₃.comap (B w₁) := by
          refine iSup_le fun j w₂ hw₂ ↦
            Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (i + j + 1) ⟨?_, ?_⟩)
          · have hq : q₁ - (i : ℤ) - 1 + (q₂ - (j : ℤ) - 1) =
                q₁ + q₂ - ((i + j + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
            exact hq ▸ hB.map_conjF hw₁.1 hw₂.1
          · exact mhs₃.WC_monotone
              (by push_cast; omega : p₁ + q₁ - (i : ℤ) - 2 + (p₂ + q₂ - (j : ℤ) - 2) ≤
                p₁ + p₂ + (q₁ + q₂) - ((i + j + 1 : ℕ) : ℤ) - 2)
              (hB.map_WC _ _ _ _ hw₁.2 hw₂.2)
        exact hle2 hv
      exact hle1 hu
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hx.2.2
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hy.2.2
    simp only [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (hlead_lead u₁ hu₁ v₁ hv₁) (htail_lead u₂ hu₂ v₁ hv₁))
      (Submodule.add_mem _ (hlead_tail u₁ hu₁ v₂ hv₂) (htail_tail u₂ hu₂ v₂ hv₂))

private theorem map_deligneSplitting_below_right (hB : IsCompatibleComplexBilinear mhs₁ mhs₂ mhs₃ B)
    {p₁ q₁ p₂ q₂ : ℤ} {x : V₁ℂ} {y : V₂ℂ}
    (hx : x ∈ mhs₁.deligneSplitting p₁ q₁) (hy : y ∈ mhs₂.deligneSplittingBelow p₂ q₂) :
    B x y ∈ mhs₃.deligneSplittingBelow (p₁ + p₂) (q₁ + q₂) := by
  have hle : mhs₂.deligneSplittingBelow p₂ q₂ ≤
      (mhs₃.deligneSplittingBelow (p₁ + p₂) (q₁ + q₂)).comap (B x) :=
    mhs₂.deligneSplittingBelow_le_iff.2 fun r hr s hs z hz ↦
      mhs₃.deligneSplitting_le_deligneSplittingBelow (by omega) (by omega)
        (hB.map_deligneSplitting hx hz)
  exact hle hy

private theorem map_deligneSplitting_below_left (hB : IsCompatibleComplexBilinear mhs₁ mhs₂ mhs₃ B)
    {p₁ q₁ p₂ q₂ : ℤ} {x : V₁ℂ} {y : V₂ℂ}
    (hx : x ∈ mhs₁.deligneSplittingBelow p₁ q₁) (hy : y ∈ mhs₂.deligneSplitting p₂ q₂) :
    B x y ∈ mhs₃.deligneSplittingBelow (p₁ + p₂) (q₁ + q₂) := by
  have hle : mhs₁.deligneSplittingBelow p₁ q₁ ≤
      (mhs₃.deligneSplittingBelow (p₁ + p₂) (q₁ + q₂)).comap (B.flip y) :=
    mhs₁.deligneSplittingBelow_le_iff.2 fun r hr s hs z hz ↦
      mhs₃.deligneSplitting_le_deligneSplittingBelow (by omega) (by omega)
        (hB.map_deligneSplitting hz hy)
  exact hle hx

private theorem map_deligneSplitting_below_both (hB : IsCompatibleComplexBilinear mhs₁ mhs₂ mhs₃ B)
    {p₁ q₁ p₂ q₂ : ℤ} {x : V₁ℂ} {y : V₂ℂ}
    (hx : x ∈ mhs₁.deligneSplittingBelow p₁ q₁) (hy : y ∈ mhs₂.deligneSplittingBelow p₂ q₂) :
    B x y ∈ mhs₃.deligneSplittingBelow (p₁ + p₂) (q₁ + q₂) := by
  have hle : mhs₁.deligneSplittingBelow p₁ q₁ ≤
      (mhs₃.deligneSplittingBelow (p₁ + p₂) (q₁ + q₂)).comap (B.flip y) :=
    mhs₁.deligneSplittingBelow_le_iff.2 fun r hr s hs z hz ↦
      (mhs₃.deligneSplittingBelow_mono (by omega : r + p₂ ≤ p₁ + p₂)
        (by omega : s + q₂ ≤ q₁ + q₂)) (hB.map_deligneSplitting_below_right hz hy)
  exact hle hx

/-- A compatible bilinear map intertwines the swapped conjugation involutions. -/
theorem commutes_swappedConj (hB : IsCompatibleComplexBilinear mhs₁ mhs₂ mhs₃ B)
    (x : V₁ℂ) (y : V₂ℂ) :
    B (mhs₁.swappedConj x) (mhs₂.swappedConj y) = mhs₃.swappedConj (B x y) := by
  have hpiece : ∀ p₁ q₁ p₂ q₂, ∀ u ∈ mhs₁.deligneSplitting p₁ q₁,
      ∀ v ∈ mhs₂.deligneSplitting p₂ q₂,
      B (mhs₁.swappedConj u) (mhs₂.swappedConj v) = mhs₃.swappedConj (B u v) := by
    intro p₁ q₁ p₂ q₂ u hu v hv
    set u₀ := mhs₁.swappedConj u
    set v₀ := mhs₂.swappedConj v
    set r₁ := latticeConj h₁ℂ u - u₀
    set r₂ := latticeConj h₂ℂ v - v₀
    have hu₀ : u₀ ∈ mhs₁.deligneSplitting q₁ p₁ := mhs₁.swappedConj_mem hu
    have hv₀ : v₀ ∈ mhs₂.deligneSplitting q₂ p₂ := mhs₂.swappedConj_mem hv
    have hr₁ : r₁ ∈ mhs₁.deligneSplittingBelow q₁ p₁ :=
      mhs₁.latticeConj_sub_swappedConj_mem_below hu
    have hr₂ : r₂ ∈ mhs₂.deligneSplittingBelow q₂ p₂ :=
      mhs₂.latticeConj_sub_swappedConj_mem_below hv
    have hconj : latticeConj h₃ℂ (B u v) =
        B u₀ v₀ + (B u₀ r₂ + B r₁ v₀ + B r₁ r₂) := by
      rw [← hB.map_conj, show latticeConj h₁ℂ u = u₀ + r₁ by simp [r₁],
        show latticeConj h₂ℂ v = v₀ + r₂ by simp [r₂]]
      simp only [map_add, LinearMap.add_apply]; abel
    have herr : B u₀ r₂ + B r₁ v₀ + B r₁ r₂ ∈ mhs₃.deligneSplittingBelow (q₁ + q₂) (p₁ + p₂) :=
      Submodule.add_mem _
        (Submodule.add_mem _ (hB.map_deligneSplitting_below_right hu₀ hr₂)
          (hB.map_deligneSplitting_below_left hr₁ hv₀))
        (hB.map_deligneSplitting_below_both hr₁ hr₂)
    rw [mhs₃.swappedConj_of_mem (hB.map_deligneSplitting hu hv), hconj, map_add,
      mhs₃.deligneProj_of_mem (hB.map_deligneSplitting hu₀ hv₀),
      mhs₃.deligneProj_of_mem_below herr, add_zero]
  obtain ⟨s₁, hs₁⟩ := mhs₁.exists_finset_sum_deligneProj x
  obtain ⟨s₂, hs₂⟩ := mhs₂.exists_finset_sum_deligneProj y
  rw [← hs₁, ← hs₂]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun pq₂ _ ↦ Finset.sum_congr rfl fun pq₁ _ ↦ ?_
  exact hpiece pq₁.1 pq₁.2 pq₂.1 pq₂.2 _ (mhs₁.deligneProj_mem _ _ _) _ (mhs₂.deligneProj_mem _ _ _)

/-- A compatible bilinear map intertwines the unipotent operators `realSplittingUnipotent`. -/
theorem commutes_realSplittingUnipotent (hB : IsCompatibleComplexBilinear mhs₁ mhs₂ mhs₃ B)
    (x : V₁ℂ) (y : V₂ℂ) :
    B (mhs₁.realSplittingUnipotent x) (mhs₂.realSplittingUnipotent y) =
      mhs₃.realSplittingUnipotent (B x y) := by
  simp only [MixedHodgeStructure.realSplittingUnipotent_apply]
  rw [hB.map_conj, hB.commutes_swappedConj]

/-- A compatible bilinear map intertwines all powers of `realSplittingUnipotent`. -/
theorem commutes_realSplittingUnipotent_pow (hB : IsCompatibleComplexBilinear mhs₁ mhs₂ mhs₃ B)
    (n : ℕ) (x : V₁ℂ) (y : V₂ℂ) :
    B ((mhs₁.realSplittingUnipotent ^ n) x) ((mhs₂.realSplittingUnipotent ^ n) y) =
      (mhs₃.realSplittingUnipotent ^ n) (B x y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      hB.commutes_realSplittingUnipotent, ih]

/-- **Multiplicativity of the real-splitting flow**: for every `t : ℂ`,
`B (exp(t δ₁) x) (exp(t δ₂) y) = exp(t δ₃) (B x y)`. -/
theorem commutes_realSplittingFlow (hB : IsCompatibleComplexBilinear mhs₁ mhs₂ mhs₃ B)
    (t : ℂ) (x : V₁ℂ) (y : V₂ℂ) :
    B (mhs₁.realSplittingFlow t x) (mhs₂.realSplittingFlow t y) =
      mhs₃.realSplittingFlow t (B x y) := by
  obtain ⟨K₁, hK₁⟩ := mhs₁.isNilpotent_realSplittingLog
  obtain ⟨K₂, hK₂⟩ := mhs₂.isNilpotent_realSplittingLog
  obtain ⟨K₃, hK₃⟩ := mhs₃.isNilpotent_realSplittingLog
  set K := max K₁ (max K₂ K₃) with hKdef
  have hK1 : mhs₁.realSplittingLog ^ K = 0 := by
    rw [hKdef, ← Nat.add_sub_of_le (le_max_left K₁ (max K₂ K₃)), pow_add, hK₁, zero_mul]
  have hK2 : mhs₂.realSplittingLog ^ K = 0 := by
    rw [hKdef, ← Nat.add_sub_of_le ((le_max_left K₂ K₃).trans (le_max_right K₁ _)), pow_add, hK₂,
      zero_mul]
  have hK3 : mhs₃.realSplittingLog ^ K = 0 := by
    rw [hKdef, ← Nat.add_sub_of_le ((le_max_right K₂ K₃).trans (le_max_right K₁ _)), pow_add, hK₃,
      zero_mul]
  let c₁ : ℕ → V₁ℂ :=
    fun i ↦ if i < K then ((i.factorial : ℂ)⁻¹) • (mhs₁.realSplittingLog ^ i) x else 0
  let c₂ : ℕ → V₂ℂ :=
    fun j ↦ if j < K then ((j.factorial : ℂ)⁻¹) • (mhs₂.realSplittingLog ^ j) y else 0
  let c₃ : ℕ → V₃ℂ :=
    fun d ↦ if d < K then ((d.factorial : ℂ)⁻¹) • (mhs₃.realSplittingLog ^ d) (B x y) else 0
  let v : Fin (2 * K + 1) → V₃ℂ := fun d ↦
    (∑ ij ∈ Finset.antidiagonal (d : ℕ), B (c₁ ij.1) (c₂ ij.2)) - c₃ (d : ℕ)
  have hexpand : ∀ z : ℂ,
      B (mhs₁.realSplittingFlow z x) (mhs₂.realSplittingFlow z y) -
        mhs₃.realSplittingFlow z (B x y) =
      ∑ d : Fin (2 * K + 1), (z ^ (d : ℕ)) • v d := by
    intro z
    rw [mhs₁.realSplittingFlow_eq_sum hK1 z, mhs₂.realSplittingFlow_eq_sum hK2 z,
      mhs₃.realSplittingFlow_eq_sum hK3 z]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    have hprod :
        ∑ d : Fin (2 * K + 1), (z ^ (d : ℕ)) •
          ∑ ij ∈ Finset.antidiagonal (d : ℕ), B (c₁ ij.1) (c₂ ij.2) =
        ∑ ij ∈ Finset.range K ×ˢ Finset.range K,
          (z ^ (ij.1 + ij.2)) • B (c₁ ij.1) (c₂ ij.2) := by
      rw [Fin.sum_univ_eq_sum_range (fun d ↦ (z ^ d) •
        ∑ ij ∈ Finset.antidiagonal d, B (c₁ ij.1) (c₂ ij.2))]
      simp_rw [Finset.smul_sum]
      have hsig :
          ∑ d ∈ Finset.range (2 * K + 1),
            ∑ ij ∈ Finset.antidiagonal d, (z ^ d) • B (c₁ ij.1) (c₂ ij.2) =
          ∑ p ∈ (Finset.range (2 * K + 1)).sigma Finset.antidiagonal,
            (z ^ p.1) • B (c₁ p.2.1) (c₂ p.2.2) :=
        Finset.sum_sigma' (Finset.range (2 * K + 1)) Finset.antidiagonal
          (fun d ij ↦ (z ^ d) • B (c₁ ij.1) (c₂ ij.2))
      rw [hsig]
      have hzero : ∀ p ∈ (Finset.range (2 * K + 1)).sigma Finset.antidiagonal,
          ¬ (p.2.1 < K ∧ p.2.2 < K) → (z ^ p.1) • B (c₁ p.2.1) (c₂ p.2.2) = 0 := by
        intro p _ hnot
        by_cases h1 : p.2.1 < K
        · have h2 : ¬ p.2.2 < K := fun h2 ↦ hnot ⟨h1, h2⟩
          simp [c₂, h2]
        · simp [c₁, h1]
      rw [← Finset.sum_filter_of_ne (p := fun p : (d : ℕ) × (ℕ × ℕ) ↦ p.2.1 < K ∧ p.2.2 < K)
        (fun p hp hne ↦ by by_contra hnot; exact hne (hzero p hp hnot))]
      refine Finset.sum_nbij' (fun p ↦ p.2) (fun ij ↦ ⟨ij.1 + ij.2, ij⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter] at hp
        exact Finset.mem_product.2 ⟨Finset.mem_range.2 hp.2.1, Finset.mem_range.2 hp.2.2⟩
      · intro ij hij
        simp only [Finset.mem_product, Finset.mem_range] at hij
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
        exact ⟨⟨by omega, trivial⟩, hij.1, hij.2⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_antidiagonal] at hp
        exact Sigma.ext hp.1.2 (heq_of_eq rfl)
      · intro _ _; rfl
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_antidiagonal] at hp
        rw [hp.1.2]
    have hleft :
        ∑ j ∈ Finset.range K, (z ^ j / (j.factorial : ℂ)) •
          ∑ i ∈ Finset.range K, (z ^ i / (i.factorial : ℂ)) •
            B ((mhs₁.realSplittingLog ^ i) x) ((mhs₂.realSplittingLog ^ j) y) =
        ∑ d : Fin (2 * K + 1), (z ^ (d : ℕ)) •
          ∑ ij ∈ Finset.antidiagonal (d : ℕ), B (c₁ ij.1) (c₂ ij.2) := by
      rw [hprod, Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < K := Finset.mem_range.1 hi
      have hj' : j < K := Finset.mem_range.1 hj
      simp only [c₁, c₂, ite_eq_left hi', ite_eq_left hj', map_smul, LinearMap.smul_apply,
        smul_smul, pow_add]
      congr 1; ring
    have hright :
        ∑ d ∈ Finset.range K, (z ^ d / (d.factorial : ℂ)) • (mhs₃.realSplittingLog ^ d) (B x y) =
        ∑ d : Fin (2 * K + 1), (z ^ (d : ℕ)) • c₃ (d : ℕ) := by
      rw [Fin.sum_univ_eq_sum_range (fun d ↦ (z ^ d) • c₃ d)]
      symm
      rw [← Finset.sum_subset (Finset.range_mono (by omega : K ≤ 2 * K + 1))]
      · refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd' : d < K := Finset.mem_range.1 hd
        simp only [c₃, ite_eq_left hd', smul_smul, div_eq_mul_inv]
      · intro d _ hd
        have hd' : ¬ d < K := by simpa using hd
        simp [c₃, hd']
    rw [hleft, hright, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by simp only [v, smul_sub]
  have hnat : ∀ n : ℕ, ∑ d : Fin (2 * K + 1), ((n : ℂ) ^ (d : ℕ)) • v d = 0 := by
    intro n
    rw [← hexpand (n : ℂ), mhs₁.realSplittingFlow_natCast, mhs₂.realSplittingFlow_natCast,
      mhs₃.realSplittingFlow_natCast, hB.commutes_realSplittingUnipotent_pow, sub_self]
  have hv0 := coeff_eq_zero_of_sum_nat_pow_smul_eq_zero (2 * K) v hnat
  have ht := hexpand t
  simp only [hv0, smul_zero, Finset.sum_const_zero] at ht
  exact sub_eq_zero.1 ht

/-- **Multiplicativity of Deligne's real-splitting automorphism**:
`B (g₁ x) (g₂ y) = g₃ (B x y)`. -/
theorem commutes_realSplittingMod (hB : IsCompatibleComplexBilinear mhs₁ mhs₂ mhs₃ B)
    (x : V₁ℂ) (y : V₂ℂ) :
    B (mhs₁.realSplittingMod x) (mhs₂.realSplittingMod y) = mhs₃.realSplittingMod (B x y) := by
  rw [mhs₁.realSplittingMod_apply, mhs₂.realSplittingMod_apply, mhs₃.realSplittingMod_apply]
  exact hB.commutes_realSplittingFlow (1 / 2 : ℂ) x y

/-- **Multiplicativity of Deligne's real splitting**:
a compatible bilinear map carries `Ĩ₁^{p₁,q₁} × Ĩ₂^{p₂,q₂}` into `Ĩ₃^{p₁+p₂, q₁+q₂}`. -/
theorem map_realSplitting (hB : IsCompatibleComplexBilinear mhs₁ mhs₂ mhs₃ B)
    {p₁ q₁ p₂ q₂ : ℤ} {x : V₁ℂ} {y : V₂ℂ}
    (hx : x ∈ mhs₁.realSplitting p₁ q₁) (hy : y ∈ mhs₂.realSplitting p₂ q₂) :
    B x y ∈ mhs₃.realSplitting (p₁ + p₂) (q₁ + q₂) := by
  rw [MixedHodgeStructure.realSplitting_def] at hx hy ⊢
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, hB.commutes_realSplittingMod]
  exact Submodule.mem_map_of_mem (hB.map_deligneSplitting hu hv)

end IsCompatibleComplexBilinear

/-! ### 3. Complexification of rational bilinear maps -/

/-- The canonical complexification of a rational bilinear map `Bℚ : V₁ℚ →ₗ[ℚ] V₂ℚ →ₗ[ℚ] V₃ℚ`
between abstract base-change models. -/
noncomputable def rationalBilinearToComplex
    (h₁ℚ : IsBaseChange ℚ ι₁ℚ) (h₁ℂ : IsBaseChange ℂ ι₁ℂ)
    (h₂ℚ : IsBaseChange ℚ ι₂ℚ) (h₂ℂ : IsBaseChange ℂ ι₂ℂ)
    (h₃ℚ : IsBaseChange ℚ ι₃ℚ) (h₃ℂ : IsBaseChange ℂ ι₃ℂ)
    (Bℚ : V₁ℚ →ₗ[ℚ] V₂ℚ →ₗ[ℚ] V₃ℚ) : V₁ℂ →ₗ[ℂ] V₂ℂ →ₗ[ℂ] V₃ℂ :=
  let core : (ℂ ⊗[ℚ] V₁ℚ) →ₗ[ℂ] (ℂ ⊗[ℚ] V₂ℚ) →ₗ[ℂ] (ℂ ⊗[ℚ] V₃ℚ) :=
    TensorProduct.curry <|
      TensorProduct.AlgebraTensorModule.map
          (LinearMap.mul' ℂ ℂ) (TensorProduct.lift Bℚ) ∘ₗ
        (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℚ ℚ ℂ ℂ ℂ V₁ℚ ℂ V₂ℚ).toLinearMap
  LinearMap.mk₂ ℂ
    (fun x y ↦ rationalToComplexLinearEquiv h₃ℚ h₃ℂ
      (core ((rationalToComplexLinearEquiv h₁ℚ h₁ℂ).symm x)
        ((rationalToComplexLinearEquiv h₂ℚ h₂ℂ).symm y)))
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

/-- On pure rational tensors, `rationalBilinearToComplex` multiplies scalars and applies `Bℚ`. -/
@[simp]
theorem rationalBilinearToComplex_tmul
    (h₁ℚ : IsBaseChange ℚ ι₁ℚ) (h₁ℂ : IsBaseChange ℂ ι₁ℂ)
    (h₂ℚ : IsBaseChange ℚ ι₂ℚ) (h₂ℂ : IsBaseChange ℂ ι₂ℂ)
    (h₃ℚ : IsBaseChange ℚ ι₃ℚ) (h₃ℂ : IsBaseChange ℂ ι₃ℂ)
    (Bℚ : V₁ℚ →ₗ[ℚ] V₂ℚ →ₗ[ℚ] V₃ℚ) (z₁ z₂ : ℂ) (x : V₁ℚ) (y : V₂ℚ) :
    rationalBilinearToComplex h₁ℚ h₁ℂ h₂ℚ h₂ℂ h₃ℚ h₃ℂ Bℚ
        (rationalToComplexLinearEquiv h₁ℚ h₁ℂ (z₁ ⊗ₜ[ℚ] x))
        (rationalToComplexLinearEquiv h₂ℚ h₂ℂ (z₂ ⊗ₜ[ℚ] y)) =
      rationalToComplexLinearEquiv h₃ℚ h₃ℂ ((z₁ * z₂) ⊗ₜ[ℚ] Bℚ x y) := by
  simp [rationalBilinearToComplex]

/-- The complexification of a rational bilinear map commutes with lattice conjugation. -/
theorem rationalBilinearToComplex_commutes_conj
    (h₁ℚ : IsBaseChange ℚ ι₁ℚ) (h₁ℂ : IsBaseChange ℂ ι₁ℂ)
    (h₂ℚ : IsBaseChange ℚ ι₂ℚ) (h₂ℂ : IsBaseChange ℂ ι₂ℂ)
    (h₃ℚ : IsBaseChange ℚ ι₃ℚ) (h₃ℂ : IsBaseChange ℂ ι₃ℂ)
    (Bℚ : V₁ℚ →ₗ[ℚ] V₂ℚ →ₗ[ℚ] V₃ℚ) (x : V₁ℂ) (y : V₂ℂ) :
    rationalBilinearToComplex h₁ℚ h₁ℂ h₂ℚ h₂ℂ h₃ℚ h₃ℂ Bℚ
        (latticeConj h₁ℂ x) (latticeConj h₂ℂ y) =
      latticeConj h₃ℂ (rationalBilinearToComplex h₁ℚ h₁ℂ h₂ℚ h₂ℂ h₃ℚ h₃ℂ Bℚ x y) := by
  obtain ⟨u, rfl⟩ := (rationalToComplexLinearEquiv h₁ℚ h₁ℂ).surjective x
  obtain ⟨v, rfl⟩ := (rationalToComplexLinearEquiv h₂ℚ h₂ℂ).surjective y
  induction u using TensorProduct.inductionOn with
  | tmul z₁ a =>
    induction v using TensorProduct.inductionOn with
    | tmul z₂ b =>
      rw [latticeConj_rationalToComplexLinearEquiv_tmul,
        latticeConj_rationalToComplexLinearEquiv_tmul,
        rationalBilinearToComplex_tmul, rationalBilinearToComplex_tmul,
        latticeConj_rationalToComplexLinearEquiv_tmul, map_mul]
    | add v₁ v₂ hv₁ hv₂ => simp only [map_add, hv₁, hv₂]
  | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]

/-- A rational bilinear map preserving the rational weight filtrations and whose complexification
preserves the Hodge filtrations defines a compatible complex bilinear map. -/
theorem isCompatibleComplexBilinear_rationalBilinearToComplex
    (mhs₁ : MixedHodgeStructure h₁ℚ h₁ℂ) (mhs₂ : MixedHodgeStructure h₂ℚ h₂ℂ)
    (mhs₃ : MixedHodgeStructure h₃ℚ h₃ℂ) (Bℚ : V₁ℚ →ₗ[ℚ] V₂ℚ →ₗ[ℚ] V₃ℚ)
    (hW : ∀ j k x y, x ∈ mhs₁.WQ j → y ∈ mhs₂.WQ k → Bℚ x y ∈ mhs₃.WQ (j + k))
    (hF : ∀ p q x y, x ∈ mhs₁.F p → y ∈ mhs₂.F q →
      rationalBilinearToComplex h₁ℚ h₁ℂ h₂ℚ h₂ℂ h₃ℚ h₃ℂ Bℚ x y ∈ mhs₃.F (p + q)) :
    IsCompatibleComplexBilinear mhs₁ mhs₂ mhs₃
      (rationalBilinearToComplex h₁ℚ h₁ℂ h₂ℚ h₂ℂ h₃ℚ h₃ℂ Bℚ) where
  map_conj := rationalBilinearToComplex_commutes_conj h₁ℚ h₁ℂ h₂ℚ h₂ℂ h₃ℚ h₃ℂ Bℚ
  map_WC j k x y hx hy := by
    rw [MixedHodgeStructure.WC_def, rationalToComplexSubmodule_eq_span] at hx hy
    have hle1 : Submodule.span ℂ
        ((fun a : V₁ℚ ↦ rationalToComplexLinearEquiv h₁ℚ h₁ℂ (1 ⊗ₜ[ℚ] a)) ''
          (mhs₁.WQ j : Set V₁ℚ)) ≤
        (mhs₃.WC (j + k)).comap
          ((rationalBilinearToComplex h₁ℚ h₁ℂ h₂ℚ h₂ℂ h₃ℚ h₃ℂ Bℚ).flip y) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      have hle2 : Submodule.span ℂ
          ((fun b : V₂ℚ ↦ rationalToComplexLinearEquiv h₂ℚ h₂ℂ (1 ⊗ₜ[ℚ] b)) ''
            (mhs₂.WQ k : Set V₂ℚ)) ≤
          (mhs₃.WC (j + k)).comap
            (rationalBilinearToComplex h₁ℚ h₁ℂ h₂ℚ h₂ℂ h₃ℚ h₃ℂ Bℚ
              (rationalToComplexLinearEquiv h₁ℚ h₁ℂ (1 ⊗ₜ[ℚ] a))) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨b, hb, rfl⟩
        change rationalBilinearToComplex h₁ℚ h₁ℂ h₂ℚ h₂ℂ h₃ℚ h₃ℂ Bℚ _ _ ∈ mhs₃.WC (j + k)
        rw [rationalBilinearToComplex_tmul, one_mul]
        exact rationalToComplexLinearEquiv_one_tmul_mem h₃ℚ h₃ℂ (hW j k a b ha hb)
      exact hle2 hy
    exact hle1 hx
  map_F := hF

end Bilinear

/-! ### 4. Compatibility with rational Lie algebras -/

section LieAlgebraCompatibility

/-- The Lie bracket on `ℂ ⊗[ℚ] 𝔤` bundled as a `ℂ`-bilinear map. -/
noncomputable def complexLieBracket (𝔤 : Type u) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    (ℂ ⊗[ℚ] 𝔤) →ₗ[ℂ] (ℂ ⊗[ℚ] 𝔤) →ₗ[ℂ] (ℂ ⊗[ℚ] 𝔤) :=
  LinearMap.mk₂ ℂ (fun x y ↦ ⁅x, y⁆)
    (fun _ _ _ ↦ add_lie _ _ _)
    (fun _ _ _ ↦ smul_lie _ _ _)
    (fun _ _ _ ↦ lie_add _ _ _)
    (fun _ _ _ ↦ lie_smul _ _ _)

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℚ 𝔤]

/-- Evaluating `complexLieBracket` applies the extended Lie bracket. -/
@[simp]
theorem complexLieBracket_apply (x y : ℂ ⊗[ℚ] 𝔤) :
    complexLieBracket 𝔤 x y = ⁅x, y⁆ := by
  rw [complexLieBracket, LinearMap.mk₂_apply]

/-- A mixed Hodge structure on a rational Lie algebra `𝔤` (with complexification `ℂ ⊗[ℚ] 𝔤`) whose
weight and Hodge filtrations are compatible with the Lie bracket yields a compatible bilinear
bracket. -/
theorem isCompatibleComplexBilinear_lieBracket
    (mhs : MixedHodgeStructure (isBaseChange_restrictScalars_id ℤ ℚ 𝔤)
      (isBaseChange_ratTensorMap ℂ 𝔤))
    (hW : ∀ j k (x y : 𝔤), x ∈ mhs.WQ j → y ∈ mhs.WQ k → ⁅x, y⁆ ∈ mhs.WQ (j + k))
    (hF : ∀ p q (x y : ℂ ⊗[ℚ] 𝔤), x ∈ mhs.F p → y ∈ mhs.F q → ⁅x, y⁆ ∈ mhs.F (p + q)) :
    IsCompatibleComplexBilinear mhs mhs mhs (complexLieBracket 𝔤) where
  map_conj x y := by
    simp only [complexLieBracket_apply]
    induction x using TensorProduct.inductionOn with
    | tmul z₁ a =>
      induction y using TensorProduct.inductionOn with
      | tmul z₂ b =>
        rw [latticeConj_ratTensorMap_tmul, latticeConj_ratTensorMap_tmul,
          LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
          latticeConj_ratTensorMap_tmul, map_mul]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [map_add, lie_add, hy₁, hy₂, lie_add, map_add]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, add_lie, hx₁, hx₂, add_lie, map_add]
  map_WC j k x y hx hy := by
    let hℚg := isBaseChange_restrictScalars_id ℤ ℚ 𝔤
    let hℂg := isBaseChange_ratTensorMap ℂ 𝔤
    have h1 : ∀ a : 𝔤, rationalToComplexLinearEquiv hℚg hℂg (1 ⊗ₜ[ℚ] a) = (1 : ℂ) ⊗ₜ[ℚ] a := by
      intro a
      simpa [hℚg, hℂg] using rationalToComplexLinearEquiv_one_tmul_ι hℚg hℂg a
    have hspan : ∀ m : ℤ, mhs.WC m =
        Submodule.span ℂ ((fun a : 𝔤 ↦ (1 : ℂ) ⊗ₜ[ℚ] a) '' (mhs.WQ m : Set 𝔤)) := by
      intro m
      rw [MixedHodgeStructure.WC_def, rationalToComplexSubmodule_eq_span]
      congr 1
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, (h1 a).symm⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, h1 a⟩
    rw [hspan j] at hx
    rw [hspan k] at hy
    have hle1 : Submodule.span ℂ ((fun a : 𝔤 ↦ (1 : ℂ) ⊗ₜ[ℚ] a) '' (mhs.WQ j : Set 𝔤)) ≤
        (mhs.WC (j + k)).comap ((complexLieBracket 𝔤).flip y) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      have hle2 : Submodule.span ℂ ((fun b : 𝔤 ↦ (1 : ℂ) ⊗ₜ[ℚ] b) '' (mhs.WQ k : Set 𝔤)) ≤
          (mhs.WC (j + k)).comap (complexLieBracket 𝔤 ((1 : ℂ) ⊗ₜ[ℚ] a)) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨b, hb, rfl⟩
        change ⁅(1 : ℂ) ⊗ₜ[ℚ] a, (1 : ℂ) ⊗ₜ[ℚ] b⁆ ∈ mhs.WC (j + k)
        rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hspan (j + k)]
        exact Submodule.subset_span ⟨⁅a, b⁆, hW j k a b ha hb, rfl⟩
      exact hle2 hy
    exact hle1 hx
  map_F p q x y hx hy := by
    rw [complexLieBracket_apply]
    exact hF p q x y hx hy

/-- **Lie automorphism property of Deligne's real-splitting modification**: for a mixed Hodge
structure on a rational Lie algebra `𝔤` whose weight and Hodge filtrations are bracket-compatible,
`mhs.realSplittingMod` is a Lie algebra automorphism of `ℂ ⊗[ℚ] 𝔤`. -/
theorem MixedHodgeStructure.realSplittingMod_lie
    (mhs : MixedHodgeStructure (isBaseChange_restrictScalars_id ℤ ℚ 𝔤)
      (isBaseChange_ratTensorMap ℂ 𝔤))
    (hW : ∀ j k (x y : 𝔤), x ∈ mhs.WQ j → y ∈ mhs.WQ k → ⁅x, y⁆ ∈ mhs.WQ (j + k))
    (hF : ∀ p q (x y : ℂ ⊗[ℚ] 𝔤), x ∈ mhs.F p → y ∈ mhs.F q → ⁅x, y⁆ ∈ mhs.F (p + q))
    (x y : ℂ ⊗[ℚ] 𝔤) :
    mhs.realSplittingMod ⁅x, y⁆ = ⁅mhs.realSplittingMod x, mhs.realSplittingMod y⁆ :=
  ((isCompatibleComplexBilinear_lieBracket mhs hW hF).commutes_realSplittingMod x y).symm

/-- **Lie bigrading compatibility of Deligne's real splitting**: for a bracket-compatible mixed
Hodge structure on a rational Lie algebra `𝔤`, the bracket of `Ĩ^{p₁,q₁}` and `Ĩ^{p₂,q₂}` lies
in `Ĩ^{p₁+p₂, q₁+q₂}`. -/
theorem MixedHodgeStructure.lie_mem_realSplitting
    (mhs : MixedHodgeStructure (isBaseChange_restrictScalars_id ℤ ℚ 𝔤)
      (isBaseChange_ratTensorMap ℂ 𝔤))
    (hW : ∀ j k (x y : 𝔤), x ∈ mhs.WQ j → y ∈ mhs.WQ k → ⁅x, y⁆ ∈ mhs.WQ (j + k))
    (hF : ∀ p q (x y : ℂ ⊗[ℚ] 𝔤), x ∈ mhs.F p → y ∈ mhs.F q → ⁅x, y⁆ ∈ mhs.F (p + q))
    {p₁ q₁ p₂ q₂ : ℤ} {x y : ℂ ⊗[ℚ] 𝔤}
    (hx : x ∈ mhs.realSplitting p₁ q₁) (hy : y ∈ mhs.realSplitting p₂ q₂) :
    ⁅x, y⁆ ∈ mhs.realSplitting (p₁ + p₂) (q₁ + q₂) :=
  (isCompatibleComplexBilinear_lieBracket mhs hW hF).map_realSplitting hx hy

end LieAlgebraCompatibility

end TauCeti.Hodge
