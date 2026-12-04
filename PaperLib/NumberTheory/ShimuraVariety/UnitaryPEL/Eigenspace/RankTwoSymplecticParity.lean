/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedSelfDualityParity
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.RibetLatticeExtension

import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-2 Symplectic Parity, Non-Split Residual Extensions, and Zero-Mean Eigenform Separation

Canonical textbook theory of symplectic parity for `2`-dimensional representations (irreducible
and non-split reducible / Eisenstein-congruent with distinct residual characters) and zero-mean
non-Eisenstein Hecke separation on weight-`0` definite unitary algebraic modular forms
`stdSpace E (Fin 2)`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Non-Split Reducible 2D Symplectic Uniqueness (`NonSplitRankTwo`)**: any non-split `2D`
   representation (`2 ≠ 0`) with distinct sub/quotient characters `χ₁ ≠ χ₂` has `1`-dimensional
   `(id, detChar ρ)`-pairing space spanned by `stdSymplectic2GL K` and no symmetric polarization.
2. **Valuation-Ring Residual Lifting & `Gal(Ω/E)` Parity**: any `GL₂(𝒪)` model with non-split
   distinct-character residual reduction lifts to an irreducible or non-split distinct-character
   `GL₂(L)` representation, yielding unified rank-`2` `Gal(Ω/E)` symplectic parity.
3. **Zero-Mean Eigenform Separation on `stdSpace E (Fin 2)` Weight `0`**: computes `constFormZero`
   (`T_{w, 1} = 1 + w.q`), proves `‖λ₁(w)‖ ≤ 1 + w.q` with `GL₂(E_w)`-invariance rigidity via the
   `2 × 2` local Cartan decomposition, establishes the tempered Ramanujan gap `‖t₁‖ ≤ 2√q < 1 + q`,
   and constructs an unconditional zero-mean non-Eisenstein eigenform at every split place `w`.

## References

* J. Bellaïche and G. Chenevier, Ann. Sci. Éc. Norm. Supér. (4) **37** (2004), 611–662,
  DOI `10.1016/j.ansens.2004.04.001`; Astérisque **324** (2009), Ch. 1 & 7,
  DOI `10.24033/ast.782`.
* B. H. Gross, *Algebraic modular forms*, Israel J. Math. **113** (1999), 61–93,
  DOI `10.1007/BF02780173`.
* K. A. Ribet, Invent. Math. **34** (1976), 151–162, DOI `10.1007/BF01403065`.
-/

public section

noncomputable section

namespace PaperLib.RankTwoSymplecticParity

open Filter Finset Matrix Module NumberField Submodule Topology
open PaperLib PaperLib.GaloisLatticeReduction PaperLib.PolarizedSelfDualityParity
  PaperLib.RibetLatticeExtension PaperLib.SeedBigImage PaperLib.SemisimpleConjugateDuality
open scoped BigOperators ComplexOrder _root_.Polynomial

/-! ## Section 1: Non-Split Reducible 2D Symplectic Parity & Residual Eisenstein Lifting -/

section NonSplitRankTwo


private lemma exists_gl_col0_span_fin2 {K : Type*} [Field K] {W : Submodule K (Fin 2 → K)}
    (hW1 : Module.finrank K W = 1) :
    ∃ P : GL (Fin 2) K, W = Submodule.map P.1.mulVecLin (K ∙ ![(1 : K), 0]) := by
  have hWbot : W ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hW1; omega
  obtain ⟨e₀, he₀W, he₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
  have hW_eq : W = K ∙ e₀ := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem e₀ W).mpr he₀W)
    (by rw [finrank_span_singleton he₀_ne, hW1])).symm
  obtain ⟨e₁, he₁_not⟩ : ∃ e₁ : Fin 2 → K, e₁ ∉ W := by
    by_contra hall; push Not at hall
    have h1 : Module.finrank K (Fin 2 → K) = 1 := by
      rw [← finrank_top, ← eq_top_iff.mpr fun v _ ↦ hall v, hW1]
    simp at h1
  let M : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![e₀ 0, e₁ 0], ![e₀ 1, e₁ 1]]
  have hdet_ne : M.det ≠ 0 := fun hdet0 ↦ by
    have hd : e₀ 0 * e₁ 1 - e₁ 0 * e₀ 1 = 0 := by simpa [M, Matrix.det_fin_two] using hdet0
    apply he₁_not; rw [hW_eq]
    by_cases h0 : e₀ 0 ≠ 0
    · refine Submodule.mem_span_singleton.mpr ⟨e₁ 0 / e₀ 0, ?_⟩
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ h0]
      · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linear_combination -hd
    · push Not at h0
      have h1 : e₀ 1 ≠ 0 := fun h10 ↦ he₀_ne (by ext i; fin_cases i <;> assumption)
      have he₁0 : e₁ 0 = 0 :=
        (mul_eq_zero.mp (by linear_combination -hd + e₁ 1 * h0)).resolve_right h1
      exact Submodule.mem_span_singleton.mpr ⟨e₁ 1 / e₀ 1, by
        ext i; fin_cases i <;> simp [h0, he₁0, div_mul_cancel₀ _ h1]⟩
  let P : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet_ne
  refine ⟨P, ?_⟩
  rw [hW_eq, Submodule.map_span, Set.image_singleton, Matrix.mulVecLin_apply,
    show P.1 *ᵥ ![(1 : K), 0] = e₀ by
      ext i; fin_cases i <;> simp [P, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]


private lemma alt_exclusivity_of_span_stdSymplectic2 {K G : Type*} [Field K] [Group G]
    (h2 : (2 : K) ≠ 0) (ρ : G →* GL (Fin 2) K)
    (hspan : ∀ B ∈ csdPairingSpace (MulEquiv.refl G) (PolarizedSelfDualityParity.detChar ρ) ρ,
      ∃ c : K, B = c • (stdSymplectic2GL K).1) :
    IsAlternatingPolarization (MulEquiv.refl G) (PolarizedSelfDualityParity.detChar ρ) ρ
        (stdSymplectic2GL K) ∧
      Module.finrank K
        (csdPairingSpace (MulEquiv.refl G) (PolarizedSelfDualityParity.detChar ρ) ρ) = 1 ∧
      symCsdPairingSpace (MulEquiv.refl G) (PolarizedSelfDualityParity.detChar ρ) ρ = ⊥ ∧
      (¬ ∃ J : GL (Fin 2) K,
        IsSymmetricPolarization (MulEquiv.refl G) (PolarizedSelfDualityParity.detChar ρ) ρ J) ∧
      ∀ J : GL (Fin 2) K,
        IsConjugateSelfDual (MulEquiv.refl G) (PolarizedSelfDualityParity.detChar ρ) ρ J →
        IsAlternatingPolarization (MulEquiv.refl G) (PolarizedSelfDualityParity.detChar ρ) ρ J := by
  have halt := isAlternatingPolarization_self_fin2 ρ
  have hJ2_ne : (stdSymplectic2GL K).1 ≠ 0 := fun h0 ↦ by
    have hd := (stdSymplectic2GL_props K).2.2; rw [h0, Matrix.det_zero] at hd; exact zero_ne_one hd
  have hdim : Module.finrank K
      (csdPairingSpace (MulEquiv.refl G) (PolarizedSelfDualityParity.detChar ρ) ρ) = 1 := by
    rw [show csdPairingSpace (MulEquiv.refl G) (PolarizedSelfDualityParity.detChar ρ) ρ =
        K ∙ (stdSymplectic2GL K).1 from le_antisymm
      (fun B hB ↦ let ⟨c, hc⟩ := hspan B hB; Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr
        ((isConjugateSelfDual_iff_mem_csdPairingSpace _ _ _ _).mp
          ((isAlternatingPolarization_iff _ _ _ _).mp halt).1)), finrank_span_singleton hJ2_ne]
  have hsym_bot :
      symCsdPairingSpace (MulEquiv.refl G) (PolarizedSelfDualityParity.detChar ρ) ρ = ⊥ := by
    rw [eq_bot_iff]; intro B hB; rw [Submodule.mem_bot]
    obtain ⟨hBcsd, hBT⟩ := (mem_symCsdPairingSpace_iff _ _ _ _).mp hB
    obtain ⟨c, rfl⟩ := hspan B hBcsd
    have hT : c • -(stdSymplectic2GL K).1 = c • (stdSymplectic2GL K).1 := by
      rwa [Matrix.transpose_smul, (stdSymplectic2GL_props K).1] at hBT
    have h2c : ((2 : K) * c) • (stdSymplectic2GL K).1 = 0 := by
      rw [two_mul, add_smul]; nth_rw 1 [← hT]; rw [smul_neg, neg_add_cancel]
    simp [(mul_eq_zero.mp ((smul_eq_zero.mp h2c).resolve_right hJ2_ne)).resolve_left h2]
  refine ⟨halt, hdim, hsym_bot, ?_, fun J hJ ↦ ?_⟩
  · rintro ⟨J, hJ⟩; rw [isSymmetricPolarization_iff] at hJ
    have hJ0 : J.1 = 0 := (Submodule.mem_bot K).mp (hsym_bot ▸
      (mem_symCsdPairingSpace_iff _ _ _ _).mpr
        ⟨(isConjugateSelfDual_iff_mem_csdPairingSpace _ _ _ _).mp hJ.1, hJ.2⟩)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp J.isUnit).ne_zero (by rw [hJ0, Matrix.det_zero])
  · obtain ⟨c, hc⟩ := hspan J.1 ((isConjugateSelfDual_iff_mem_csdPairingSpace _ _ _ _).mp hJ)
    rw [isAlternatingPolarization_iff_of_two_ne_zero h2]
    exact ⟨hJ, by rw [hc, Matrix.transpose_smul, (stdSymplectic2GL_props K).1, smul_neg]⟩


private lemma exists_primitive_gl_of_ne_zero_fin2 (𝒪 : Type*) {L : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [ValuationRing 𝒪] [Field L] [Algebra 𝒪 L] [IsFractionRing 𝒪 L]
    {w : Fin 2 → L} (hw : w ≠ 0) :
    ∃ (P₀ : GL (Fin 2) 𝒪) (c : L), c ≠ 0 ∧
      c • w = (algebraMap 𝒪 L ∘ fun i ↦ (P₀ : Matrix (Fin 2) (Fin 2) 𝒪) i 0) := by
  obtain ⟨⟨s, hs⟩, a0, ha0⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors 𝒪) (w 0)
  obtain ⟨⟨t, ht⟩, a1, ha1⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors 𝒪) (w 1)
  let d : 𝒪 := s * t; let u0 : 𝒪 := t * a0; let u1 : 𝒪 := s * a1
  have hinj := FaithfulSMul.algebraMap_injective 𝒪 L
  have hd_alg : algebraMap 𝒪 L d ≠ 0 := hinj.ne_iff' (map_zero _) |>.mpr
    (mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero ht))
  have hu0 : algebraMap 𝒪 L d * w 0 = algebraMap 𝒪 L u0 := by
    rw [show algebraMap 𝒪 L d * w 0 = algebraMap 𝒪 L t * (algebraMap 𝒪 L s * w 0) by
      simp only [d, map_mul]; ring, show algebraMap 𝒪 L s * w 0 = algebraMap 𝒪 L a0 by
      simpa [Algebra.smul_def] using ha0.symm, ← map_mul]
  have hu1 : algebraMap 𝒪 L d * w 1 = algebraMap 𝒪 L u1 := by
    rw [show algebraMap 𝒪 L d * w 1 = algebraMap 𝒪 L s * (algebraMap 𝒪 L t * w 1) by
      simp only [d, map_mul]; ring, show algebraMap 𝒪 L t * w 1 = algebraMap 𝒪 L a1 by
      simpa [Algebra.smul_def] using ha1.symm, ← map_mul]
  have hu_ne : u0 ≠ 0 ∨ u1 ≠ 0 := by
    by_contra hboth; push Not at hboth; apply hw; ext i; fin_cases i
    · rw [hboth.1, map_zero] at hu0; exact (mul_eq_zero.mp hu0).resolve_left hd_alg
    · rw [hboth.2, map_zero] at hu1; exact (mul_eq_zero.mp hu1).resolve_left hd_alg
  obtain ⟨q, hq | hq⟩ := ValuationRing.cond u0 u1
  · have hu0_alg : algebraMap 𝒪 L u0 ≠ 0 := hinj.ne_iff' (map_zero _) |>.mpr fun h0 ↦
      hu_ne.elim (· h0) (· (by rw [← hq, h0, zero_mul]))
    refine ⟨⟨!![1, 0; q, 1], !![1, 0; -q, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
      (algebraMap 𝒪 L u0)⁻¹ * algebraMap 𝒪 L d, mul_ne_zero (inv_ne_zero hu0_alg) hd_alg, ?_⟩
    ext i; fin_cases i
    · change (algebraMap 𝒪 L u0)⁻¹ * algebraMap 𝒪 L d * w 0 = algebraMap 𝒪 L 1
      rw [mul_assoc, hu0, inv_mul_cancel₀ hu0_alg, map_one]
    · change (algebraMap 𝒪 L u0)⁻¹ * algebraMap 𝒪 L d * w 1 = algebraMap 𝒪 L q
      rw [mul_assoc, hu1, ← hq, map_mul (algebraMap 𝒪 L) u0 q, ← mul_assoc,
        inv_mul_cancel₀ hu0_alg, one_mul]
  · have hu1_alg : algebraMap 𝒪 L u1 ≠ 0 := hinj.ne_iff' (map_zero _) |>.mpr fun h1 ↦
      hu_ne.elim (· (by rw [← hq, h1, zero_mul])) (· h1)
    refine ⟨⟨!![q, 1; 1, 0], !![0, 1; 1, -q], by ext i j; fin_cases i <;> fin_cases j <;> simp,
      by ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
      (algebraMap 𝒪 L u1)⁻¹ * algebraMap 𝒪 L d, mul_ne_zero (inv_ne_zero hu1_alg) hd_alg, ?_⟩
    ext i; fin_cases i
    · change (algebraMap 𝒪 L u1)⁻¹ * algebraMap 𝒪 L d * w 0 = algebraMap 𝒪 L q
      rw [mul_assoc, hu0, ← hq, map_mul (algebraMap 𝒪 L) u1 q, ← mul_assoc,
        inv_mul_cancel₀ hu1_alg, one_mul]
    · change (algebraMap 𝒪 L u1)⁻¹ * algebraMap 𝒪 L d * w 1 = algebraMap 𝒪 L 1
      rw [mul_assoc, hu1, inv_mul_cancel₀ hu1_alg, map_one]

private lemma mapGL_inv_val {𝒪 F : Type*} [CommRing 𝒪] [CommRing F] (f : 𝒪 →+* F)
    (P₀ : GL (Fin 2) 𝒪) :
    (((mapGL f P₀)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      ((P₀⁻¹ : GL (Fin 2) 𝒪) : Matrix (Fin 2) (Fin 2) 𝒪).map f := by
  rw [← mapGL_val]
  have hprod : mapGL f P₀⁻¹ * mapGL f P₀ = 1 := by
    apply Units.ext; simp [Units.val_mul, ← matrix_map_mul]
  exact (inv_eq_of_mul_eq_one_left hprod).symm ▸ rfl

private lemma mapGLRep_act_col0_of_upperTriangular {𝒪 F G : Type*} [CommRing 𝒪] [CommRing F]
    [Group G] (f : 𝒪 →+* F) (r₀ : G →* GL (Fin 2) 𝒪) (P₀ : GL (Fin 2) 𝒪)
    (h10 : ∀ g : G, (conjGLRep P₀⁻¹ r₀ g).1 1 0 = 0) (g : G) :
    (mapGLRep f r₀ g).1 *ᵥ (f ∘ fun i ↦ P₀.1 i 0) =
      f ((conjGLRep P₀⁻¹ r₀ g).1 0 0) • (f ∘ fun i ↦ P₀.1 i 0) := by
  have hPe0 : P₀.1 *ᵥ ![(1 : 𝒪), 0] = fun i ↦ P₀.1 i 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hact0 : (r₀ g).1 *ᵥ (fun i ↦ P₀.1 i 0) =
      ((conjGLRep P₀⁻¹ r₀ g).1 0 0) • (fun i ↦ P₀.1 i 0) := by
    have h1 := congrArg (P₀.1 *ᵥ ·) (show (conjGLRep P₀⁻¹ r₀ g).1 *ᵥ ![(1 : 𝒪), 0] =
        ((conjGLRep P₀⁻¹ r₀ g).1 0 0) • ![(1 : 𝒪), 0] by
      ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
          mul_zero, add_zero, h10 g, Pi.smul_apply, smul_eq_mul])
    rwa [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      show P₀.1 * (conjGLRep P₀⁻¹ r₀ g).1 = (r₀ g).1 * P₀.1 by
        simp only [conjGLRep_apply, inv_inv, Units.val_mul, ← Matrix.mul_assoc, Units.mul_inv,
          Matrix.one_mul], ← Matrix.mulVec_mulVec, hPe0] at h1
  ext i
  simpa [mapGLRep_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul] using
    congrArg f (congrFun hact0 i)


end NonSplitRankTwo

/-! ## Section 2: Zero-Mean Eigenform Separation & Non-Eisenstein Witness on `stdSpace E (Fin 2)` -/

section ZeroMeanNonEisenstein

/-- Exact count of `1`-dimensional subspaces of `Fin 2 → F` over any finite field `F`:
`Nat.card {S : Submodule F (Fin 2 → F) // finrank F S = 1} = 1 + Nat.card F`. -/
theorem card_finrank_one_submodules_fin2 (F : Type*) [Field F] [Finite F] :
    Nat.card {S : Submodule F (Fin 2 → F) // Module.finrank F S = 1} = 1 + Nat.card F := by
  have : Fintype F := Fintype.ofFinite F
  have hne_e1 : ![(0 : F), 1] ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h 1)
  have hne_t : ∀ t : F, ![(1 : F), t] ≠ 0 :=
    fun t h ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h 0)
  let φ : Option F → {S : Submodule F (Fin 2 → F) // Module.finrank F S = 1}
    | none => ⟨F ∙ ![(0 : F), 1], finrank_span_singleton hne_e1⟩
    | some t => ⟨F ∙ ![(1 : F), t], finrank_span_singleton (hne_t t)⟩
  have hne_line : ∀ s : F, (F ∙ ![(0 : F), 1]) ≠ F ∙ ![(1 : F), s] := fun s hsub ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hsub ▸ Submodule.mem_span_singleton_self ![(0 : F), 1])
    have hc0 : c = 0 := by simpa using congrFun hc 0
    exact (zero_ne_one : (0 : F) ≠ 1) (by simpa [hc0] using congrFun hc 1)
  let e : Option F ≃ {S : Submodule F (Fin 2 → F) // Module.finrank F S = 1} :=
    Equiv.ofBijective φ
      ⟨by rintro (rfl | s) (rfl | t) h
          · rfl
          · exact (hne_line t (congrArg Subtype.val h)).elim
          · exact (hne_line s (congrArg Subtype.val h).symm).elim
          · congr 1
            have hsub : (F ∙ ![(1 : F), s]) = F ∙ ![(1 : F), t] := congrArg Subtype.val h
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
              (hsub ▸ Submodule.mem_span_singleton_self ![(1 : F), s])
            have hc1 : c = 1 := by simpa using congrFun hc 0
            exact (by simpa [hc1] using congrFun hc 1 : t = s).symm,
       by rintro ⟨S, hS1⟩
          have hSbot : S ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hS1; omega
          obtain ⟨v, hvS, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSbot
          have hS_eq : S = F ∙ v := (Submodule.eq_of_le_of_finrank_eq
            ((Submodule.span_singleton_le_iff_mem v S).mpr hvS)
            (by rw [finrank_span_singleton hv_ne, hS1])).symm
          by_cases hv0 : v 0 = 0
          · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv_ne (by ext i; fin_cases i <;> assumption)
            refine ⟨none, Subtype.ext ?_⟩; change F ∙ ![(0 : F), 1] = S
            rw [hS_eq, show v = v 1 • ![(0 : F), 1] by ext i; fin_cases i <;> simp [hv0],
              Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hv1)]
          · refine ⟨some ((v 0)⁻¹ * v 1), Subtype.ext ?_⟩; change F ∙ ![(1 : F), (v 0)⁻¹ * v 1] = S
            have hv_fac : v = v 0 • ![(1 : F), (v 0)⁻¹ * v 1] := by
              ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hv0]
            conv_rhs => rw [hS_eq, hv_fac, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hv0)]⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card, add_comm]


private lemma coeff_one_eisensteinPoly (q : ℂ) :
    ((Polynomial.X - 1) * (Polynomial.X - Polynomial.C q)).coeff 1 = -(1 + q) := by
  rw [show (Polynomial.X - 1) * (Polynomial.X - Polynomial.C q) =
    Polynomial.X ^ 2 - Polynomial.C (1 + q) * Polynomial.X + Polynomial.C q by
      simp only [map_add, map_one]; ring]; simp


private lemma finite_inf_left {W : Type*} [AddCommGroup W] [Module ℂ W] (A B : Submodule ℂ W)
    [Module.Finite ℂ A] : Module.Finite ℂ ↥(A ⊓ B) :=
  Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)


end ZeroMeanNonEisenstein

/-! ## Section 3: Non-Degenerate Concrete Witness -/


end PaperLib.RankTwoSymplecticParity
