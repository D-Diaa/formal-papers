module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.FiberFiltration
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.BaseQuotBridge

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.BaseQuotLinearity
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.GradedSlice
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.GradedSliceLift

/-!
# Inductive Rigidity Step for Linear Hypersurface Quotients

This module proves the core inductive step of the Ghosh–Gupta–Pal rigidity theorem
(`MvPolynomial.mk_X_none_mem_kerSubalgebra_fiberQuot`): if `Q ≠ 0`, `2 ≤ d`, `b.eval 0 ≠ 0`,
`f ∈ K[Z_0, Z_1]` is irreducible and neither linearizable nor contained in `K[u]` for any
coordinate `u` over an infinite field `K`, and every LFI higher `K`-derivation on `BaseQuot Q f`
kills every `X_i` (`i : σ`), then every LFI higher `K`-derivation on `FiberQuot Q d b f ε` kills
`X (Sum.inl none)`.

The proof homogenizes a nontrivial LFI higher derivation `D` via `exists_homogenized_LFI_fiberQuot`
to a homogeneous LFI `Dh` of slope `M : ℚ` on `GradedFiberQuot Q d (b.eval 0) f` and eliminates all
cases for `M` assuming `X (Sum.inl none) ∉ ker D`:
- `x ∈ ker Dh ∧ y ∈ ker Dh` descends mod `(x - 1)` to a nontrivial LFI on `BaseQuot Q f` killing
  all `X_i` and `Y`, contradicting the hypothesis on `f`.
- `M < 0` forces `x ∈ ker Dh` and `y ∉ ker Dh`, embedding `ker D` into `ker Dh_bar` and
  contradicting transcendence degrees `|σ| + 2 ≤ |σ| + 1`.
- `M > 0 ∧ x ∉ ker Dh` applies `graded_slice_structure` to produce a coordinate factorization
  `-f = c * t^k * P(t)^d` (`k ≥ 1`, `d ≥ 2`), contradicting the hypothesis on `f` via
  `isLinearizable_of_coordinate_poly_factor`.
-/

public section

namespace MvPolynomial

open PaperLib.MvPolynomial
open Algebra Algebra.HigherDerivation

section Helpers

variable {K : Type*} [Field K]

private lemma xB_ne_zero {σ : Type*} {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ)
    {c : K} (hc : c ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) :
    (Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
      (X (Sum.inl none)) : GradedFiberQuot Q d c f) ≠ 0 := by
  have : IsDomain (BaseQuot Q f) :=
    isDomain_quotient_linearHypersurface hQ (exists_mem_support_ne_zero_of_irreducible hf) 0
  intro h0
  have h1 := congr_arg (gradedEvalXOne Q d hc f) h0
  rw [gradedEvalXOne_X_none, map_zero] at h1
  exact one_ne_zero h1

private lemma x_mem_ker_of_slope_nonpos {σ : Type*} {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    (d : ℕ) {c : K} (hc : c ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    {Dh : HigherDerivation K (GradedFiberQuot Q d c f)} (hDh : Dh.IsLFI)
    {M : ℚ} (hHom : IsHomogeneousOfSlope (gradedComp Q d c f) Dh M) (hM : M ≤ 0) :
    Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0}) (X (Sum.inl none)) ∈
      Dh.kerSubalgebra hDh.1 := by
  have : IsDomain (GradedFiberQuot Q d c f) :=
    isDomain_quotient_linearHypersurface (fiberCoeff_ne_zero hQ d (by simpa using hc))
      (exists_mem_support_ne_zero_of_irreducible hf) _
  let xB : GradedFiberQuot Q d c f := Ideal.Quotient.mk _ (X (Sum.inl none))
  by_contra hx
  let N := Dh.tdeg hDh.2.1 xB
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    exact hx ((tdeg_eq_zero_iff hDh.1 hDh.2.1).mp hN0)
  have hu_ne : Dh N xB ≠ 0 := apply_tdeg_ne_zero hDh.1 hDh.2.1 (xB_ne_zero hQ d hc hf)
  have hu_ker : Dh N xB ∈ Dh.kerSubalgebra hDh.1 := apply_tdeg_mem_kerSubalgebra hDh xB
  have hx_hom : gradedComp Q d c f (-1) xB = xB := by
    simpa [xB] using gradedComp_mk_X Q d c f (Sum.inl none)
  have hex : ∃ l : ℤ, (N : ℚ) * M = l := by
    by_contra hni; push Not at hni; exact hu_ne ((hHom N (-1) xB hx_hom).2 hni)
  obtain ⟨l, hl⟩ := hex
  have hl_nonpos : l ≤ 0 := by
    have hq : (l : ℚ) ≤ 0 := hl ▸ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) hM
    exact_mod_cast hq
  have hu_hom : gradedComp Q d c f (-1 + l) (Dh N xB) = Dh N xB :=
    (hHom N (-1) xB hx_hom).1 l hl
  obtain ⟨v, hv⟩ := x_dvd_of_gradedComp_neg Q d c f (by omega : -1 + l < 0) hu_hom
  have hv_ne : v ≠ 0 := fun h0 ↦ hu_ne (hv.trans (by rw [h0, mul_zero]))
  exact hx ((hDh.mul_mem_kerSubalgebra_iff (xB_ne_zero hQ d hc hf) hv_ne).mp (hv ▸ hu_ker)).1

private lemma y_mem_ker_of_slope_nonneg {σ : Type*} {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    {d : ℕ} (hd : 1 ≤ d) {c : K} (hc : c ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    {Dh : HigherDerivation K (GradedFiberQuot Q d c f)} (hDh : Dh.IsLFI)
    {M : ℚ} (hHom : IsHomogeneousOfSlope (gradedComp Q d c f) Dh M) (hM : 0 ≤ M) :
    Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
      (X (Sum.inr (Sum.inl ()))) ∈ Dh.kerSubalgebra hDh.1 := by
  have : IsDomain (GradedFiberQuot Q d c f) :=
    isDomain_quotient_linearHypersurface (fiberCoeff_ne_zero hQ d (by simpa using hc))
      (exists_mem_support_ne_zero_of_irreducible hf) _
  let yB : GradedFiberQuot Q d c f := Ideal.Quotient.mk _ (X (Sum.inr (Sum.inl ())))
  by_contra hy
  let N := Dh.tdeg hDh.2.1 yB
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    exact hy ((tdeg_eq_zero_iff hDh.1 hDh.2.1).mp hN0)
  have hu_ne : Dh N yB ≠ 0 :=
    apply_tdeg_ne_zero hDh.1 hDh.2.1 (gradedFiberQuot_mk_Y_ne_zero hQ d hc hf)
  have hu_ker : Dh N yB ∈ Dh.kerSubalgebra hDh.1 := apply_tdeg_mem_kerSubalgebra hDh yB
  have hy_hom : gradedComp Q d c f (d : ℤ) yB = yB := by
    simpa [yB] using gradedComp_mk_X Q d c f (Sum.inr (Sum.inl ()))
  have hex : ∃ l : ℤ, (N : ℚ) * M = l := by
    by_contra hni; push Not at hni; exact hu_ne ((hHom N (d : ℤ) yB hy_hom).2 hni)
  obtain ⟨l, hl⟩ := hex
  have hl_nonneg : 0 ≤ l := by
    have hq : (0 : ℚ) ≤ (l : ℚ) := hl ▸ mul_nonneg (Nat.cast_nonneg N) hM
    exact_mod_cast hq
  have hu_hom : gradedComp Q d c f ((d : ℤ) + l) (Dh N yB) = Dh N yB :=
    (hHom N (d : ℤ) yB hy_hom).1 l hl
  obtain ⟨v, hv⟩ := y_dvd_of_gradedComp_pos Q d c f (by omega : 0 < (d : ℤ) + l) hu_hom
  have hv_ne : v ≠ 0 := fun h0 ↦ hu_ne (hv.trans (by rw [h0, mul_zero]))
  exact hy ((hDh.mul_mem_kerSubalgebra_iff
    (gradedFiberQuot_mk_Y_ne_zero hQ d hc hf) hv_ne).mp (hv ▸ hu_ker)).1

private lemma exists_quotient_LFI_baseQuot {σ : Type*} {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    (d : ℕ) {c : K} (hc : c ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    {Dh : HigherDerivation K (GradedFiberQuot Q d c f)} (hDh : Dh.IsLFI)
    (hnt : Dh.kerSubalgebra hDh.1 ≠ ⊤)
    {M : ℚ} (hHom : IsHomogeneousOfSlope (gradedComp Q d c f) Dh M)
    (hx : Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0}) (X (Sum.inl none)) ∈
      Dh.kerSubalgebra hDh.1) :
    ∃ (Dbar : HigherDerivation K (BaseQuot Q f)) (hDbar : Dbar.IsLFI),
      Dbar.kerSubalgebra hDbar.1 ≠ ⊤ ∧
      ∀ n b, Dbar n (gradedEvalXOne Q d hc f b) = gradedEvalXOne Q d hc f (Dh n b) := by
  let B := GradedFiberQuot Q d c f
  let xB : B := Ideal.Quotient.mk _ (X (Sum.inl none))
  let I : Ideal B := Ideal.span {xB - 1}
  have hI_inv : ∀ a ∈ I, ∀ n, Dh n a ∈ I :=
    span_singleton_invariant hDh.1 ((Dh.kerSubalgebra hDh.1).sub_mem hx
      (Dh.kerSubalgebra hDh.1).one_mem)
  let Dq : HigherDerivation K (B ⧸ I) := Dh.quotient hDh.2.1 I hI_inv
  have hDq : Dq.IsLFI := isLFI_quotient hDh I hI_inv
  let eQ : (B ⧸ I) ≃ₐ[K] BaseQuot Q f :=
    (Ideal.quotientEquivAlgOfEq K (ker_gradedEvalXOne Q d hc f).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (gradedEvalXOne_surjective Q d hc f))
  have heQ_mk : ∀ b : B, eQ (Ideal.Quotient.mk I b) = gradedEvalXOne Q d hc f b := fun _ ↦ rfl
  let Dbar : HigherDerivation K (BaseQuot Q f) := Dq.conjAlgEquiv eQ
  have hDbar : Dbar.IsLFI := hDq.conjAlgEquiv eQ
  have hact : ∀ n (b : B),
      Dbar n (gradedEvalXOne Q d hc f b) = gradedEvalXOne Q d hc f (Dh n b) := fun n b ↦ by
    change eQ (Dq n (eQ.symm (eQ (Ideal.Quotient.mk I b)))) = _
    rw [AlgEquiv.symm_apply_apply]
    dsimp only [Dq]
    rw [HigherDerivation.quotient_mk]
    exact heQ_mk (Dh n b)
  refine ⟨Dbar, hDbar, ?_, hact⟩
  rw [kerSubalgebra_ne_top_iff]
  obtain ⟨n, hn, b, hnb⟩ := (kerSubalgebra_ne_top_iff hDh.1).mp hnt
  obtain ⟨s, hs⟩ := gradedComp_sum Q d c f b
  have hex_k : ∃ k ∈ s, Dh n (gradedComp Q d c f k b) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnb
    rw [hs, map_sum]
    exact Finset.sum_eq_zero hall
  obtain ⟨k, _, hkn⟩ := hex_k
  let bk := gradedComp Q d c f k b
  have hbk_hom : gradedComp Q d c f k bk = bk := gradedComp_idem Q d c f k b
  have hex_l : ∃ l : ℤ, (n : ℚ) * M = l := by
    by_contra hni; push Not at hni; exact hkn ((hHom n k bk hbk_hom).2 hni)
  obtain ⟨l, hl⟩ := hex_l
  have hDhbk_hom : gradedComp Q d c f (k + l) (Dh n bk) = Dh n bk :=
    (hHom n k bk hbk_hom).1 l hl
  refine ⟨n, hn, gradedEvalXOne Q d hc f bk, ?_⟩
  rw [hact]
  exact gradedEvalXOne_ne_zero_of_gradedComp hQ d hc hf hkn hDhbk_hom

private lemma false_of_x_mem_ker_and_y_mem_ker [Infinite K] {σ : Type*} [Finite σ]
    {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {c : K} (hc : c ≠ 0)
    {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (hnlin : ¬ (IsLinearizable f ∨ ∃ u : MvPolynomial (Fin 2) K, u.IsCoordinate ∧
      f ∈ Algebra.adjoin K ({u} : Set (MvPolynomial (Fin 2) K))))
    (hIH : ∀ (D₀ : HigherDerivation K (BaseQuot Q f)) (hD₀ : D₀.IsLFI) (i : σ),
      Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inl i)) ∈ D₀.kerSubalgebra hD₀.1)
    {Dh : HigherDerivation K (GradedFiberQuot Q d c f)} (hDh : Dh.IsLFI)
    (hnt : Dh.kerSubalgebra hDh.1 ≠ ⊤)
    {M : ℚ} (hHom : IsHomogeneousOfSlope (gradedComp Q d c f) Dh M)
    (hx : Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0}) (X (Sum.inl none)) ∈
      Dh.kerSubalgebra hDh.1)
    (hy : Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
      (X (Sum.inr (Sum.inl ()))) ∈ Dh.kerSubalgebra hDh.1) : False := by
  obtain ⟨Dbar, hDbar, hDbar_nt, hact⟩ :=
    exists_quotient_LFI_baseQuot hQ d hc hf hDh hnt hHom hx
  have hY : Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inr (Sum.inl ()))) ∈
      Dbar.kerSubalgebra hDbar.1 := by
    have hybar : gradedEvalXOne Q d hc f (Ideal.Quotient.mk _ (X (Sum.inr (Sum.inl ())))) ∈
        Dbar.kerSubalgebra hDbar.1 := fun n hn ↦ by
      rw [hact, hy n hn, map_zero]
    rw [gradedEvalXOne_X_Y, map_mul] at hybar
    have hC : (Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (C c⁻¹) : BaseQuot Q f) =
        algebraMap K (BaseQuot Q f) c⁻¹ := by
      rw [← Ideal.Quotient.algebraMap_eq, C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply K (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K) (BaseQuot Q f)]
    rw [hC] at hybar
    have hsmul := (Dbar.kerSubalgebra hDbar.1).smul_mem hybar c
    have heq : c • (algebraMap K (BaseQuot Q f) c⁻¹ *
        Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inr (Sum.inl ())))) =
        Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inr (Sum.inl ()))) := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    rwa [heq] at hsmul
  exact hnlin (isLinearizable_or_exists_isCoordinate_adjoin_of_exists_LFI_baseQuot_killing_X_and_Y
    hQ hf hDbar hDbar_nt (hIH Dbar hDbar) hY)

private lemma false_of_slope_neg [Infinite K] {σ : Type*} [Finite σ]
    {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ) {b : Polynomial K} (hb0 : b.eval 0 ≠ 0)
    {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (hnlin : ¬ (IsLinearizable f ∨ ∃ u : MvPolynomial (Fin 2) K, u.IsCoordinate ∧
      f ∈ Algebra.adjoin K ({u} : Set (MvPolynomial (Fin 2) K)))) (ε : K)
    (hIH : ∀ (D₀ : HigherDerivation K (BaseQuot Q f)) (hD₀ : D₀.IsLFI) (i : σ),
      Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inl i)) ∈ D₀.kerSubalgebra hD₀.1)
    {D : HigherDerivation K (FiberQuot Q d b f ε)} (hD : D.IsLFI)
    (hD_nt : D.kerSubalgebra hD.1 ≠ ⊤)
    (hxF : Ideal.Quotient.mk (Ideal.span {fiberPoly Q d b f ε}) (X (Sum.inl none)) ∉
      D.kerSubalgebra hD.1)
    {M : ℚ} (hM : M < 0)
    {Dh : HigherDerivation K (GradedFiberQuot Q d (b.eval 0) f)} (hDh : Dh.IsLFI)
    (hDh_nt : Dh.kerSubalgebra hDh.1 ≠ ⊤)
    (hHom : IsHomogeneousOfSlope (gradedComp Q d (b.eval 0) f) Dh M)
    (hDh_ker : ∀ (k : ℤ) (a : FiberQuot Q d b f ε) (ha : a ∈ fiberFilt Q d b f ε hQ hb0 k),
      a ∈ D.kerSubalgebra hD.1 →
      fiberGr Q d b f ε hQ hb0 hf k ⟨a, ha⟩ ∈ Dh.kerSubalgebra hDh.1) : False := by
  let _ : Fintype σ := Fintype.ofFinite σ
  have : IsDomain (FiberQuot Q d b f ε) :=
    isDomain_quotient_linearHypersurface (fiberCoeff_ne_zero hQ d hb0)
      (exists_mem_support_ne_zero_of_irreducible hf) _
  have : IsDomain (GradedFiberQuot Q d (b.eval 0) f) :=
    isDomain_quotient_linearHypersurface (fiberCoeff_ne_zero hQ d (by simpa using hb0))
      (exists_mem_support_ne_zero_of_irreducible hf) _
  have : IsDomain (BaseQuot Q f) :=
    isDomain_quotient_linearHypersurface hQ (exists_mem_support_ne_zero_of_irreducible hf) 0
  have hxB : Ideal.Quotient.mk _ (X (Sum.inl none)) ∈ Dh.kerSubalgebra hDh.1 :=
    x_mem_ker_of_slope_nonpos hQ d hb0 hf hDh hHom (le_of_lt hM)
  have hyB_not : Ideal.Quotient.mk _ (X (Sum.inr (Sum.inl ()))) ∉ Dh.kerSubalgebra hDh.1 :=
    fun hyB ↦ false_of_x_mem_ker_and_y_mem_ker hQ d hb0 hf hnlin hIH hDh hDh_nt hHom hxB hyB
  obtain ⟨Dbar, hDbar, hDbar_nt, hact⟩ :=
    exists_quotient_LFI_baseQuot hQ d hb0 hf hDh hDh_nt hHom hxB
  have hker_le_zero : ∀ a ∈ D.kerSubalgebra hD.1, a ∈ fiberFilt Q d b f ε hQ hb0 0 := fun a ha ↦ by
    by_cases ha0 : a = 0
    · rw [ha0]; exact (fiberFilt Q d b f ε hQ hb0 0).zero_mem
    · obtain ⟨k, hmem, hgr_ne⟩ := exists_deg_fiberFilt_of_ne_zero hQ d hb0 hf ε ha0
      by_cases hk : k ≤ 0
      · exact fiberFilt_mono hQ d hb0 f ε hk hmem
      · exfalso
        have hu_ker := hDh_ker k a hmem ha
        have hu_hom := gradedComp_fiberGr hQ d hb0 hf ε k ⟨a, hmem⟩
        obtain ⟨v, hv⟩ := y_dvd_of_gradedComp_pos Q d (b.eval 0) f (by omega : 0 < k) hu_hom
        have hv_ne : v ≠ 0 := fun h0 ↦ hgr_ne (hv.trans (by rw [h0, mul_zero]))
        exact hyB_not ((hDh.mul_mem_kerSubalgebra_iff
          (gradedFiberQuot_mk_Y_ne_zero hQ d hb0 hf) hv_ne).mp (hv ▸ hu_ker)).1
  let Φ : D.kerSubalgebra hD.1 →ₐ[K] Dbar.kerSubalgebra hDbar.1 :=
    { toFun := fun a ↦
        ⟨gradedEvalXOne Q d hb0 f (fiberGr Q d b f ε hQ hb0 hf 0 ⟨a.1, hker_le_zero a.1 a.2⟩),
          fun n hn ↦ by rw [hact, hDh_ker 0 a.1 (hker_le_zero a.1 a.2) a.2 n hn, map_zero]⟩
      map_one' := by
        apply Subtype.ext
        change gradedEvalXOne Q d hb0 f (fiberGr Q d b f ε hQ hb0 hf 0 ⟨1, _⟩) = 1
        rw [fiberGr_one, map_one]
      map_mul' := fun a₁ a₂ ↦ by
        apply Subtype.ext
        change gradedEvalXOne Q d hb0 f (fiberGr Q d b f ε hQ hb0 hf 0 ⟨a₁.1 * a₂.1, _⟩) =
          gradedEvalXOne Q d hb0 f (fiberGr Q d b f ε hQ hb0 hf 0 ⟨a₁.1, _⟩) *
            gradedEvalXOne Q d hb0 f (fiberGr Q d b f ε hQ hb0 hf 0 ⟨a₂.1, _⟩)
        have hmul : fiberGr Q d b f ε hQ hb0 hf 0
              ⟨a₁.1 * a₂.1, hker_le_zero (a₁.1 * a₂.1) ((D.kerSubalgebra hD.1).mul_mem a₁.2 a₂.2)⟩ =
            fiberGr Q d b f ε hQ hb0 hf 0 ⟨a₁.1, hker_le_zero a₁.1 a₁.2⟩ *
              fiberGr Q d b f ε hQ hb0 hf 0 ⟨a₂.1, hker_le_zero a₂.1 a₂.2⟩ :=
          fiberGr_mul hQ d hb0 hf ε 0 0 ⟨a₁.1, hker_le_zero a₁.1 a₁.2⟩
            ⟨a₂.1, hker_le_zero a₂.1 a₂.2⟩
        rw [hmul, map_mul]
      map_zero' := by
        apply Subtype.ext
        change gradedEvalXOne Q d hb0 f (fiberGr Q d b f ε hQ hb0 hf 0 0) = 0
        rw [map_zero, map_zero]
      map_add' := fun a₁ a₂ ↦ by
        apply Subtype.ext
        change gradedEvalXOne Q d hb0 f
          (fiberGr Q d b f ε hQ hb0 hf 0
            (⟨a₁.1, hker_le_zero a₁.1 a₁.2⟩ + ⟨a₂.1, hker_le_zero a₂.1 a₂.2⟩)) =
          gradedEvalXOne Q d hb0 f (fiberGr Q d b f ε hQ hb0 hf 0 ⟨a₁.1, _⟩) +
            gradedEvalXOne Q d hb0 f (fiberGr Q d b f ε hQ hb0 hf 0 ⟨a₂.1, _⟩)
        rw [map_add, map_add]
      commutes' := fun r ↦ by
        apply Subtype.ext
        have h1 : (⟨((algebraMap K (D.kerSubalgebra hD.1)) r : FiberQuot Q d b f ε),
            hker_le_zero _ ((algebraMap K (D.kerSubalgebra hD.1)) r).2⟩ :
            fiberFilt Q d b f ε hQ hb0 0) = r • ⟨1, fiberFilt_one hQ d hb0 f ε⟩ := by
          apply Subtype.ext
          change algebraMap K (FiberQuot Q d b f ε) r = r • (1 : FiberQuot Q d b f ε)
          exact Algebra.algebraMap_eq_smul_one r
        change gradedEvalXOne Q d hb0 f (fiberGr Q d b f ε hQ hb0 hf 0 _) =
          algebraMap K (BaseQuot Q f) r
        rw [h1, map_smul, fiberGr_one, map_smul, map_one, Algebra.algebraMap_eq_smul_one] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨a, ha⟩ h0
    apply Subtype.ext
    change a = 0
    have hev0 : gradedEvalXOne Q d hb0 f
        (fiberGr Q d b f ε hQ hb0 hf 0 ⟨a, hker_le_zero a ha⟩) = 0 := congr_arg Subtype.val h0
    have hgr0 : fiberGr Q d b f ε hQ hb0 hf 0 ⟨a, hker_le_zero a ha⟩ = 0 := by
      by_contra hne
      exact gradedEvalXOne_ne_zero_of_gradedComp hQ d hb0 hf hne
        (gradedComp_fiberGr hQ d hb0 hf ε 0 ⟨a, hker_le_zero a ha⟩) hev0
    have hneg1 : a ∈ fiberFilt Q d b f ε hQ hb0 (-1) :=
      (fiberGr_eq_zero_iff hQ d hb0 hf ε 0 ⟨a, hker_le_zero a ha⟩).mp hgr0
    obtain ⟨q, hq⟩ := dvd_of_mem_fiberFilt_neg_one hQ d hb0 hf ε hneg1
    by_contra ha_ne
    have hxF_ne : (Ideal.Quotient.mk (Ideal.span {fiberPoly Q d b f ε}) (X (Sum.inl none)) :
        FiberQuot Q d b f ε) ≠ 0 := fun h ↦ ha_ne (hq.trans (by rw [h, zero_mul]))
    have hq_ne : q ≠ 0 := fun h ↦ ha_ne (hq.trans (by rw [h, mul_zero]))
    exact hxF ((hD.mul_mem_kerSubalgebra_iff hxF_ne hq_ne).mp (hq ▸ ha)).1
  have htr_D : Algebra.trdeg K (D.kerSubalgebra hD.1) + 1 = (Fintype.card σ + 3 : ℕ) := by
    rw [hD.trdeg_kerSubalgebra_add_one hD_nt]
    have hF := trdeg_quotient_linearHypersurface (fiberCoeff_ne_zero hQ d hb0)
      (exists_mem_support_ne_zero_of_irreducible hf) (C ε * X none)
    rw [Fintype.card_option] at hF
    change Algebra.trdeg K (MvPolynomial _ K ⧸ Ideal.span {fiberPoly Q d b f ε}) = _
    rw [fiberPoly_def, hF]
  have htr_bar : Algebra.trdeg K (Dbar.kerSubalgebra hDbar.1) + 1 = (Fintype.card σ + 2 : ℕ) := by
    rw [hDbar.trdeg_kerSubalgebra_add_one hDbar_nt]
    change Algebra.trdeg K (MvPolynomial _ K ⧸ Ideal.span {basePoly Q f}) = _
    rw [basePoly_def]
    exact trdeg_quotient_linearHypersurface hQ (exists_mem_support_ne_zero_of_irreducible hf) 0
  have hle := _root_.trdeg_le_of_injective Φ hΦ_inj
  have hle1 : Algebra.trdeg K (D.kerSubalgebra hD.1) + 1 ≤
      Algebra.trdeg K (Dbar.kerSubalgebra hDbar.1) + 1 := add_le_add hle le_rfl
  rw [htr_D, htr_bar] at hle1
  have hnat : Fintype.card σ + 3 ≤ Fintype.card σ + 2 := by exact_mod_cast hle1
  omega


private lemma false_of_slope_pos_x_not_mem_ker [Infinite K] {σ : Type*} [Finite σ]
    {Q : MvPolynomial σ K} (hQ : Q ≠ 0) {d : ℕ} (hd : 2 ≤ d) {c : K} (hc : c ≠ 0)
    {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (hnlin : ¬ (IsLinearizable f ∨ ∃ u : MvPolynomial (Fin 2) K, u.IsCoordinate ∧
      f ∈ Algebra.adjoin K ({u} : Set (MvPolynomial (Fin 2) K))))
    (hIH : ∀ (D₀ : HigherDerivation K (BaseQuot Q f)) (hD₀ : D₀.IsLFI) (i : σ),
      Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inl i)) ∈ D₀.kerSubalgebra hD₀.1)
    {M : ℚ} (hM : 0 < M)
    {Dh : HigherDerivation K (GradedFiberQuot Q d c f)} (hDh : Dh.IsLFI)
    (hDh_nt : Dh.kerSubalgebra hDh.1 ≠ ⊤)
    (hHom : IsHomogeneousOfSlope (gradedComp Q d c f) Dh M)
    (hxB_not : Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
      (X (Sum.inl none)) ∉ Dh.kerSubalgebra hDh.1) : False := by
  let B := GradedFiberQuot Q d c f
  have : IsDomain B :=
    isDomain_quotient_linearHypersurface
      (fiberCoeff_ne_zero hQ d (b := Polynomial.C c) (by simpa using hc))
      (exists_mem_support_ne_zero_of_irreducible hf) _
  have : IsDomain (BaseQuot Q f) :=
    isDomain_quotient_linearHypersurface hQ (exists_mem_support_ne_zero_of_irreducible hf) 0
  let xB : B := Ideal.Quotient.mk _ (X (Sum.inl none))
  let yB : B := Ideal.Quotient.mk _ (X (Sum.inr (Sum.inl ())))
  have hxB_ne : xB ≠ 0 := xB_ne_zero hQ d hc hf
  have hyB_ne : yB ≠ 0 := gradedFiberQuot_mk_Y_ne_zero hQ d hc hf
  have hxB_hom : gradedComp Q d c f (-1) xB = xB := by
    simpa [xB] using gradedComp_mk_X Q d c f (Sum.inl none)
  have hyB_hom : gradedComp Q d c f (d : ℤ) yB = yB := by
    simpa [yB] using gradedComp_mk_X Q d c f (Sum.inr (Sum.inl ()))
  have hdy_pos : (0 : ℤ) < (d : ℤ) := by omega
  have hyB_ker : yB ∈ Dh.kerSubalgebra hDh.1 :=
    y_mem_ker_of_slope_nonneg hQ (by omega) hc hf hDh hHom (le_of_lt hM)
  have hker_hom : ∀ (k : ℤ) (a : B), a ≠ 0 → gradedComp Q d c f k a = a →
      a ∈ Dh.kerSubalgebra hDh.1 →
      ∃ (b₀ : B) (r : ℕ), b₀ ∈ Dh.kerSubalgebra hDh.1 ∧ gradedComp Q d c f 0 b₀ = b₀ ∧
        a = b₀ * yB ^ r := by
    intro k a ha0 hah hak
    have hk_nn : 0 ≤ k := by
      by_contra hlt
      obtain ⟨v, hv⟩ := x_dvd_of_gradedComp_neg Q d c f (by omega : k < 0) hah
      have hv_ne : v ≠ 0 := fun h0 ↦ ha0 (hv.trans (by rw [h0, mul_zero]))
      exact hxB_not ((hDh.mul_mem_kerSubalgebra_iff hxB_ne hv_ne).mp (hv ▸ hak)).1
    have hd_dvd : (d : ℤ) ∣ k := by
      by_contra hndvd
      obtain ⟨v, hv⟩ := x_dvd_of_gradedComp_not_dvd Q d c f hndvd hah
      have hv_ne : v ≠ 0 := fun h0 ↦ ha0 (hv.trans (by rw [h0, mul_zero]))
      exact hxB_not ((hDh.mul_mem_kerSubalgebra_iff hxB_ne hv_ne).mp (hv ▸ hak)).1
    rcases hd_dvd with ⟨q, hq⟩
    have hq_nn : 0 ≤ q := by nlinarith
    let r : ℕ := q.toNat
    have hk_eq : (r : ℤ) * d = k := by
      have : (r : ℤ) = q := Int.toNat_of_nonneg hq_nn
      rw [this, mul_comm]; exact hq.symm
    obtain ⟨b₀, hb₀_hom, ha_eq⟩ :=
      exists_deg_zero_mul_y_pow_of_gradedComp Q (by omega) c f r (hk_eq ▸ hah)
    have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ ha0 (ha_eq.trans (by rw [h0, zero_mul]))
    have hb₀_ker : b₀ ∈ Dh.kerSubalgebra hDh.1 :=
      ((hDh.mul_mem_kerSubalgebra_iff hb₀_ne (pow_ne_zero r hyB_ne)).mp (ha_eq ▸ hak)).1
    exact ⟨b₀, r, hb₀_ker, hb₀_hom, ha_eq⟩
  let S := gradedKerSubmonoid (gradedComp Q d c f) (gradedComp_one Q d c f)
    (gradedComp_mul Q d c f) Dh hDh.1 yB
  let R' := Localization S
  have hS_nzd : S ≤ nonZeroDivisors B :=
    gradedKerSubmonoid_le_nonZeroDivisors (gradedComp Q d c f) (gradedComp_one Q d c f)
      (gradedComp_mul Q d c f) Dh hDh.1 hyB_ne
  let _ : IsDomain R' := IsLocalization.isDomain_of_le_nonZeroDivisors R' hS_nzd
  have hB_inj : Function.Injective (algebraMap B R') := IsLocalization.injective R' hS_nzd
  obtain ⟨E, _, yU, w_s, N₀, s', hN₀_pos, hw_s, hyU_eq, hmem_E, hE_frac, hdvd_deg, hcop⟩ :=
    graded_slice_structure (gradedComp Q d c f) (gradedComp_idem Q d c f)
      (gradedComp_orth Q d c f) (gradedComp_sum Q d c f) (gradedComp_one Q d c f)
      (gradedComp_mul Q d c f) hDh hDh_nt hHom yB (d : ℤ) hyB_ne hdy_pos hyB_hom hyB_ker
      hker_hom
  have hgcd : Int.gcd (d : ℤ) w_s = 1 := by
    have hd1 : ((Int.gcd (d : ℤ) w_s : ℕ) : ℤ) ∣ -1 := hdvd_deg (-1) xB hxB_ne hxB_hom
    have hd2 : ((Int.gcd (d : ℤ) w_s : ℕ) : ℤ) ∣ (1 : ℕ) := by simpa using dvd_neg.mp hd1
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd2)
  obtain ⟨ht_inj_E, hnorm, ht_frac⟩ := hcop hgcd
  have hC₀_unit : ∀ u : nonZeroDivisors ((Dh.kerSubalgebra hDh.1).comap (baseQuotToGraded Q d c f)),
      IsUnit (algebraMap B R' (baseQuotToGraded Q d c f u.1.1)) := fun u ↦ by
    have hb_ne : baseQuotToGraded Q d c f u.1.1 ≠ 0 := fun h0 ↦
      nonZeroDivisors.ne_zero u.2 (Subtype.ext (baseQuotToGraded_injective Q d hc f
        (h0.trans (map_zero _).symm)))
    have hmemS : baseQuotToGraded Q d c f u.1.1 ∈ S :=
      ⟨baseQuotToGraded Q d c f u.1.1, 0, hb_ne, u.1.2, gradedComp_baseQuotToGraded Q d c f u.1.1,
        by simp⟩
    exact IsLocalization.map_units R' ⟨baseQuotToGraded Q d c f u.1.1, hmemS⟩
  have hnorm' : ∀ (n : ℤ) (a : B), gradedComp Q d c f n a = a →
      ∃ (e : ℤ) (k : ℕ) (P : Polynomial E), k < d ∧ e * (d : ℤ) + (k : ℤ) * w_s = n ∧
        algebraMap B R' a = ((yU ^ e : R'ˣ) : R') * s' ^ k *
          Polynomial.aeval (R := E) (((yU ^ (-w_s) : R'ˣ) : R') * s' ^ (d : ℤ).toNat) P :=
    fun n a ha ↦ by simpa using hnorm n a ha
  exact false_of_graded_slice_structure hQ hd hc hf hnlin hIH hDh hDh_nt hHom hyB_ker hker_hom
    hB_inj hC₀_unit E yU w_s s' (((yU ^ (-w_s) : R'ˣ) : R') * s' ^ (d : ℤ).toNat)
    (by rw [Int.toNat_natCast]) hyU_eq hmem_E hE_frac hgcd ht_inj_E hnorm' ht_frac

end Helpers

/-- **Inductive Rigidity Step**: over an infinite field `K` and finite variable type `σ`, suppose
`Q : MvPolynomial σ K` is nonzero, `2 ≤ d`, `b : Polynomial K` satisfies `b.eval 0 ≠ 0`,
`f : MvPolynomial (Fin 2) K` is irreducible and neither linearizable nor contained in `K[u]` for
any coordinate `u`, and every LFI higher `K`-derivation on `BaseQuot Q f` kills every `X_i`
(`i : σ`). Then every LFI higher `K`-derivation on `FiberQuot Q d b f ε` kills
`X (Sum.inl none)`. -/
theorem mk_X_none_mem_kerSubalgebra_fiberQuot
    {K : Type*} [Field K] [Infinite K] {σ : Type*} [Finite σ]
    {Q : MvPolynomial σ K} (hQ : Q ≠ 0) {d : ℕ} (hd : 2 ≤ d)
    {b : Polynomial K} (hb0 : b.eval 0 ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (hnlin : ¬ (IsLinearizable f ∨ ∃ u : MvPolynomial (Fin 2) K, u.IsCoordinate ∧
      f ∈ Algebra.adjoin K ({u} : Set (MvPolynomial (Fin 2) K)))) (ε : K)
    (hIH : ∀ (D₀ : HigherDerivation K (BaseQuot Q f)) (hD₀ : D₀.IsLFI) (i : σ),
      Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inl i)) ∈ D₀.kerSubalgebra hD₀.1)
    {D : HigherDerivation K (FiberQuot Q d b f ε)} (hD : D.IsLFI) :
    Ideal.Quotient.mk (Ideal.span {fiberPoly Q d b f ε}) (X (Sum.inl none)) ∈
      D.kerSubalgebra hD.1 := by
  by_cases htriv : D.kerSubalgebra hD.1 = ⊤
  · rw [htriv]; trivial
  · by_contra hxF
    obtain ⟨M, Dh, hDh, hDh_nt, hHom, hDh_ker⟩ :=
      exists_homogenized_LFI_fiberQuot hQ d hb0 hf ε hD htriv
    rcases lt_trichotomy M 0 with hM_neg | rfl | hM_pos
    · exact false_of_slope_neg hQ d hb0 hf hnlin ε hIH hD htriv hxF hM_neg hDh hDh_nt hHom hDh_ker
    · exact false_of_x_mem_ker_and_y_mem_ker hQ d hb0 hf hnlin hIH hDh hDh_nt hHom
        (x_mem_ker_of_slope_nonpos hQ d hb0 hf hDh hHom le_rfl)
        (y_mem_ker_of_slope_nonneg hQ (by omega) hb0 hf hDh hHom le_rfl)
    · by_cases hxB : Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C (b.eval 0)) f 0})
          (X (Sum.inl none)) ∈ Dh.kerSubalgebra hDh.1
      · exact false_of_x_mem_ker_and_y_mem_ker hQ d hb0 hf hnlin hIH hDh hDh_nt hHom hxB
          (y_mem_ker_of_slope_nonneg hQ (by omega) hb0 hf hDh hHom (le_of_lt hM_pos))
      · exact false_of_slope_pos_x_not_mem_ker hQ hd hb0 hf hnlin hIH hM_pos hDh hDh_nt hHom hxB

end MvPolynomial
