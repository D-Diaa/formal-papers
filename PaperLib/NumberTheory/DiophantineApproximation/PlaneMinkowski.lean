/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.SymPowMinkowski
import TauCeti.Order.Hom.PowersetCard

/-!
# Two-Dimensional Cramer Reduction and Twisted Second Vector

Reduces any 2-dimensional subspace `W ⊆ K^n` to `K²` with distortion at most `2` and identical
twisted subspace determinant, proving:

1. `exists_cramer_reduction_of_finrank_two`: basis `b'` of `W` and forms/weights `(L', c')` on `K²`
   with `twistedSubspaceDet L' c' Q ⊤ = twistedSubspaceDet L c Q W` and
   `H_{L'}(u) ≤ H_L(x) ≤ 2 * H_{L'}(u)` uniformly across all finite extensions `E / K`.
2. `exists_twistedHeight_le_of_finrank_two`: Roy–Thunder first minimum `≤ (4 + ε) * Δ(W)^(1/2)`.
3. `exists_second_vector_of_finrank_two`: given `x₀ ∈ W \ {0}` with `H(x₀)^2 ≤ 400 * Δ(W)`,
   produces `z ∈ lift W` linearly independent from `lift x₀` with `H(x₀) * H_E(z) ≤ 800 * Δ(W)`.
-/

public section

noncomputable section

open Module Set Set.powersetCard TauCeti TauCeti.GlobalNumberFields TauCeti.NumberField
open NumberField NumberField.InfinitePlace
open IsDedekindDomain
open scoped NumberField Matrix

namespace NumberField

universe u

private theorem finite_range_of_out_eq {α β : Type*} {S : Finset α} {f : α → β} {f₀ : β}
    (hf : ∀ v ∉ S, f v = f₀) : (Set.range f).Finite := by
  refine ((S.finite_toSet.image f).insert f₀).subset ?_
  rintro _ ⟨v, rfl⟩
  by_cases hv : v ∈ S
  · exact Set.mem_insert_of_mem _ ⟨v, hv, rfl⟩
  · left
    exact hf v hv

/-! ### Two-dimensional Cramer reduction and twisted second vector -/

section CramerTwist

/-- `2 × 2` Cramer identity for any three rows `(a, b, c)` in `R²` and vector `u ∈ R²`. -/
private theorem cramer_two_identity {R : Type*} [CommRing R] (a b c u : Fin 2 → R) :
    (a 0 * b 1 - a 1 * b 0) * (c ⬝ᵥ u) =
      (c 0 * b 1 - c 1 * b 0) * (a ⬝ᵥ u) + (a 0 * c 1 - a 1 * c 0) * (b ⬝ᵥ u) := by
  simp only [dotProduct, Fin.sum_univ_two]
  ring

/-- Helper: determinant of a `2 × 2` submatrix indexed by two distinct indices `{i, j}` equals
`± plucker` on that pair. -/
private theorem abs_submatrix_two_eq_plucker {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (v : Place K) (y : Fin 2 → Fin n → K) {i j : Fin n} (hij : i ≠ j) :
    let t : powersetCard (Fin n) 2 := ⟨{i, j}, Finset.card_pair hij⟩
    normAbs v (y 0 i * y 1 j - y 1 i * y 0 j) = normAbs v (plucker y t) := by
  intro t
  let e0 := ofFinEmbEquiv.symm t 0
  let e1 := ofFinEmbEquiv.symm t 1
  have he0 : e0 ∈ ({i, j} : Finset (Fin n)) :=
    (mem_range_ofFinEmbEquiv_symm_iff_mem t e0).mp ⟨0, rfl⟩
  have he1 : e1 ∈ ({i, j} : Finset (Fin n)) :=
    (mem_range_ofFinEmbEquiv_symm_iff_mem t e1).mp ⟨1, rfl⟩
  have hne : e0 ≠ e1 := (ofFinEmbEquiv.symm t).injective.ne (by decide)
  have hpl : plucker y t = y 0 e0 * y 1 e1 - y 0 e1 * y 1 e0 := by
    rw [plucker_apply, Matrix.det_fin_two]; rfl
  rw [hpl]
  simp only [Finset.mem_insert, Finset.mem_singleton] at he0 he1
  rcases he0 with h0i | h0j <;> rcases he1 with h1i | h1j
  · exact (hne (h0i.trans h1i.symm)).elim
  · rw [h0i, h1j]; congr 1; ring
  · rw [h0j, h1i]
    have hneg : y 0 i * y 1 j - y 1 i * y 0 j = -(y 0 j * y 1 i - y 0 i * y 1 j) := by ring
    rw [hneg, normAbs_neg]
  · exact (hne (h0j.trans h1j.symm)).elim

/-- **Cramer Reduction for 2-Dimensional Subspaces**: given a 2-dimensional subspace `W ⊆ K^n`,
there exist a basis `b'` of `W`, an enlarged finite set of places `S'` (containing all infinite
places), linear forms `L'` (`coordForms` outside `S'`), and weights `c'` (`0` outside `S'`) on `K²`
such that `twistedSubspaceDet L' c' Q ⊤ = twistedSubspaceDet L c Q W` and, over EVERY finite
extension `E / K` and for EVERY `u : Fin 2 → E`, letting
`x = u 0 • liftVec K E (b' 0) + u 1 • liftVec K E (b' 1)`,
both `twistedHeight L'_E c'_E Q u ≤ twistedHeight L_E c_E Q x` and
`twistedHeight L_E c_E Q x ≤ 2 * twistedHeight L'_E c'_E Q u` hold. -/
theorem exists_cramer_reduction_of_finrank_two {K : Type u} [Field K] [NumberField K]
    {n : ℕ} {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v) (hcout : ∀ v ∉ S, c v = 0)
    {Q : ℝ} (hQ : 0 < Q) {W : Submodule K (Fin n → K)} (hW : Module.finrank K W = 2) :
    ∃ (b' : Module.Basis (Fin 2) K W) (S' : Finset (Place K))
      (L' : Place K → Fin 2 → Fin 2 → K) (c' : Place K → Fin 2 → ℝ),
      (∀ w : InfinitePlace K, Sum.inr w ∈ S') ∧
      (∀ v, LinearIndependent K (L' v)) ∧
      (∀ v ∉ S', L' v = coordForms K 2 v) ∧
      (∀ v ∉ S', c' v = 0) ∧
      twistedSubspaceDet L' c' Q ⊤ = twistedSubspaceDet L c Q W ∧
      ∀ (E : Type u) [Field E] [NumberField E] [Algebra K E] (u : Fin 2 → E),
        let x : Fin n → E :=
          u 0 • liftVec K E (b' 0 : Fin n → K) + u 1 • liftVec K E (b' 1 : Fin n → K)
        twistedHeight (liftForms K E L') (liftWeights K E c') Q u ≤
          twistedHeight (liftForms K E L) (liftWeights K E c) Q x ∧
        twistedHeight (liftForms K E L) (liftWeights K E c) Q x ≤
          2 * twistedHeight (liftForms K E L') (liftWeights K E c') Q u := by
  classical
  let b : Module.Basis (Fin 2) K W := Module.finBasisOfFinrankEq K W hW
  have hb_li : LinearIndependent K (fun k : Fin 2 ↦ (b k : Fin n → K)) :=
    b.linearIndependent.map' W.subtype W.ker_subtype
  -- Pick `s₀ : powersetCard (Fin n) 2` where the `2 × 2` minor of `b` is nonzero.
  have hpl_ne : plucker (fun k : Fin 2 ↦ (b k : Fin n → K)) ≠ 0 :=
    (plucker_ne_zero_iff _).mpr hb_li
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hpl_ne
  let j₀ : Fin n := ofFinEmbEquiv.symm s₀ 0
  let j₁ : Fin n := ofFinEmbEquiv.symm s₀ 1
  -- Normalize `b` so that its `s₀`-submatrix is `I₂`.
  let P₀ : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun k m ↦ (b k : Fin n → K) (ofFinEmbEquiv.symm s₀ m)
  have hP₀_det : P₀.det ≠ 0 := by simpa [P₀, plucker_apply] using hs₀
  have hP₀_unit : IsUnit P₀ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hP₀_det)
  let Pinv : Matrix (Fin 2) (Fin 2) K := P₀⁻¹
  have hPinv_mul : Pinv * P₀ = 1 := Matrix.nonsing_inv_mul P₀ (isUnit_iff_ne_zero.mpr hP₀_det)
  have hPinv_det : Pinv.det ≠ 0 := by
    have h := congrArg Matrix.det hPinv_mul
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  let b'_vec : Fin 2 → W := fun k ↦ ∑ m : Fin 2, Pinv k m • b m
  have hb'_li : LinearIndependent K b'_vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ m : Fin 2, (∑ k : Fin 2, g k * Pinv k m) • b m = 0 := by
      calc ∑ m : Fin 2, (∑ k : Fin 2, g k * Pinv k m) • b m
          = ∑ k : Fin 2, g k • (∑ m : Fin 2, Pinv k m • b m) := by
            simp_rw [Finset.smul_sum, Finset.sum_smul, smul_smul]
            rw [Finset.sum_comm]
        _ = 0 := hg
    have hcoeff := Fintype.linearIndependent_iff.mp b.linearIndependent _ hg'
    have hmul : Pinvᵀ *ᵥ g = 0 := by
      ext m
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hcoeff m
    have hunitT : IsUnit Pinvᵀ :=
      (Matrix.isUnit_iff_isUnit_det _).mpr
        (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hPinv_det)
    have hg0 : g = 0 := by
      have h1 := congrArg (Pinvᵀ⁻¹ *ᵥ ·) hmul
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitT),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    intro k; exact congrFun hg0 k
  let b' : Module.Basis (Fin 2) K W :=
    Module.Basis.mk hb'_li
      (hb'_li.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hW])).ge
  have hb'_coe (k : Fin 2) (i : Fin n) :
      (b' k : Fin n → K) i = ∑ m : Fin 2, Pinv k m * (b m : Fin n → K) i := by
    simp [b', b'_vec]
  have hb'_s₀ (k m : Fin 2) :
      (b' k : Fin n → K) (ofFinEmbEquiv.symm s₀ m) = if k = m then 1 else 0 := by
    rw [hb'_coe]
    have h := congrFun (congrFun hPinv_mul k) m
    simpa [Matrix.mul_apply, Matrix.one_apply, P₀] using h
  -- Build finite place set `S'` containing `S`, all infinite places, and all poles of `b'`.
  let badFinset (k : Fin 2) (i : Fin n) : Finset (Place K) :=
    if h : (b' k : Fin n → K) i = 0 then ∅
    else (hasFiniteMulSupport_normAbs h).toFinset
  let S' : Finset (Place K) :=
    S ∪ Finset.univ.image Sum.inr ∪
      Finset.univ.biUnion fun p : Fin 2 × Fin n ↦ badFinset p.1 p.2
  have hInf_S' : ∀ w : InfinitePlace K, Sum.inr w ∈ S' := fun w ↦
    Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ w)))
  have hS_sub' : S ⊆ S' := Finset.subset_union_left.trans Finset.subset_union_left
  have hb'_le_one {v : Place K} (hv : v ∉ S') (k : Fin 2) (i : Fin n) :
      normAbs v ((b' k : Fin n → K) i) ≤ 1 := by
    by_cases h0 : (b' k : Fin n → K) i = 0
    · simp [h0]
    · have hnot : v ∉ badFinset k i := fun hmem ↦
        hv (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(k, i), Finset.mem_univ _, hmem⟩))
      have hnot' : v ∉ (hasFiniteMulSupport_normAbs h0).toFinset := by
        simpa [badFinset, h0] using hnot
      have hnot_supp :
          v ∉ Function.mulSupport (fun w : Place K ↦ normAbs w ((b' k : Fin n → K) i)) :=
        fun hmem ↦ hnot' ((Set.Finite.mem_toFinset (hasFiniteMulSupport_normAbs h0)).mpr hmem)
      exact le_of_eq (Function.notMem_mulSupport.mp hnot_supp)
  -- Define `M_v i k = L v i ⬝ᵥ b' k` and pick maximizer `s_v` at each place `v`.
  let M_v (v : Place K) (i : Fin n) (k : Fin 2) : K := L v i ⬝ᵥ (b' k : Fin n → K)
  have hval_out {v : Place K} (hv : v ∉ S') :
      ∀ s : powersetCard (Fin n) 2,
        normAbs v (plucker (fun k i ↦ M_v v i k) s) * Q ^ (-∑ i ∈ s.1, c v i) ≤ 1 := by
    intro s
    have hvS : v ∉ S := fun h ↦ hv (hS_sub' h)
    have hc0 : c v = 0 := hcout v hvS
    have hLv : L v = coordForms K n v := hLout v hvS
    have hM (i : Fin n) (k : Fin 2) : M_v v i k = (b' k : Fin n → K) i := by
      simp [M_v, hLv, coordForms_apply, single_dotProduct]
    rw [hc0]
    simp only [Pi.zero_apply, Finset.sum_const_zero, neg_zero, Real.rpow_zero, mul_one]
    cases v with
    | inr w => exact (hv (hInf_S' w)).elim
    | inl p =>
      rw [plucker_apply, Matrix.det_fin_two]
      simp only [hM]
      have hna : IsNonarchimedean (HeightOneSpectrum.adicAbv K p) :=
        HeightOneSpectrum.isNonarchimedean_adicAbv K p
      rw [normAbs_inl, sub_eq_add_neg]
      have hadic_le (k : Fin 2) (i : Fin n) :
          HeightOneSpectrum.adicAbv K p ((b' k : Fin n → K) i) ≤ 1 := by
        rw [← normalizedAbsValue_inl, ← normAbs_pow_finrank]
        exact pow_le_one₀ (normAbs_nonneg _ _) (hb'_le_one hv k i)
      have h1 : HeightOneSpectrum.adicAbv K p
          ((b' 0 : Fin n → K) (ofFinEmbEquiv.symm s 0) *
            (b' 1 : Fin n → K) (ofFinEmbEquiv.symm s 1) +
            -((b' 0 : Fin n → K) (ofFinEmbEquiv.symm s 1) *
              (b' 1 : Fin n → K) (ofFinEmbEquiv.symm s 0))) ≤ 1 := by
        refine (hna _ _).trans (max_le ?_ ?_)
        · rw [map_mul]
          exact (mul_le_mul_of_nonneg_right (hadic_le 0 _) (AbsoluteValue.nonneg _ _)).trans
            (by simpa using hadic_le 1 (ofFinEmbEquiv.symm s 1))
        · rw [map_neg_eq_map, map_mul]
          exact (mul_le_mul_of_nonneg_right (hadic_le 0 _) (AbsoluteValue.nonneg _ _)).trans
            (by simpa using hadic_le 1 (ofFinEmbEquiv.symm s 0))
      exact Real.rpow_le_one (AbsoluteValue.nonneg _ _) h1 (one_div_nonneg.mpr (Nat.cast_nonneg _))
  have hs₀_out {v : Place K} (hv : v ∉ S') :
      plucker (fun k i ↦ M_v v i k) s₀ = 1 := by
    have hLv : L v = coordForms K n v := hLout v (fun h ↦ hv (hS_sub' h))
    rw [plucker_apply, Matrix.det_fin_two]
    have hM (m k : Fin 2) : M_v v (ofFinEmbEquiv.symm s₀ m) k = if k = m then 1 else 0 := by
      simp [M_v, hLv, coordForms_apply, single_dotProduct, hb'_s₀]
    simp [hM]
  have hNE_pow : (Finset.univ : Finset (powersetCard (Fin n) 2)).Nonempty :=
    ⟨s₀, Finset.mem_univ s₀⟩
  have _ : Nonempty (powersetCard (Fin n) 2) := ⟨s₀⟩
  let s_v (v : Place K) : powersetCard (Fin n) 2 :=
    if v ∈ S' then
      (Finset.exists_max_image Finset.univ
        (fun s : powersetCard (Fin n) 2 ↦
          normAbs v (plucker (fun k i ↦ M_v v i k) s) * Q ^ (-∑ i ∈ s.1, c v i))
        hNE_pow).choose
    else s₀
  have hs_v_max (v : Place K) (s : powersetCard (Fin n) 2) :
      normAbs v (plucker (fun k i ↦ M_v v i k) s) * Q ^ (-∑ i ∈ s.1, c v i) ≤
        normAbs v (plucker (fun k i ↦ M_v v i k) (s_v v)) * Q ^ (-∑ i ∈ (s_v v).1, c v i) := by
    by_cases hv : v ∈ S'
    · simp only [s_v, ite_eq_left hv]
      exact (Finset.exists_max_image Finset.univ
        (fun s : powersetCard (Fin n) 2 ↦
          normAbs v (plucker (fun k i ↦ M_v v i k) s) * Q ^ (-∑ i ∈ s.1, c v i))
        hNE_pow).choose_spec.2 s (Finset.mem_univ s)
    · simp only [s_v, ite_eq_right hv, hs₀_out hv, map_one, hcout v (fun h ↦ hv (hS_sub' h)),
        Pi.zero_apply, Finset.sum_const_zero, neg_zero, Real.rpow_zero, mul_one]
      simpa [hcout v (fun h ↦ hv (hS_sub' h))] using hval_out hv s
  have hdet_sv_ne (v : Place K) : plucker (fun k i ↦ M_v v i k) (s_v v) ≠ 0 := by
    have hloc_pos : 0 < localTwistedSubspaceDet L c Q v (fun k ↦ (b' k : Fin n → K)) := by
      rw [localTwistedSubspaceDet_def]
      have hli_img : LinearIndependent K (fun k : Fin 2 ↦ fun i : Fin n ↦ M_v v i k) := by
        have hli_b : LinearIndependent K (fun k : Fin 2 ↦ (b' k : Fin n → K)) :=
          b'.linearIndependent.map' W.subtype W.ker_subtype
        have hdetL : (Matrix.of (L v)).det ≠ 0 := by
          rw [← Pi.basisFun_det_apply]
          exact ((Module.Basis.is_basis_iff_det (Pi.basisFun K (Fin n))).mp
            ⟨hL v, (hL v).span_eq_top_of_card_eq_finrank' (by simp)⟩).ne_zero
        have hinj : Function.Injective (Matrix.of (L v)).mulVecLin := by
          intro x y hxy
          have hunit : IsUnit (Matrix.of (L v)).det := isUnit_iff_ne_zero.mpr hdetL
          have h1 := congrArg ((Matrix.of (L v))⁻¹ *ᵥ ·) hxy
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul _ hunit] using h1
        exact hli_b.map' (Matrix.of (L v)).mulVecLin (LinearMap.ker_eq_bot.mpr hinj)
      obtain ⟨s1, hs1⟩ := Function.ne_iff.mp ((plucker_ne_zero_iff _).mpr hli_img)
      exact lt_of_lt_of_le
        (mul_pos (normAbs_pos v hs1) (Real.rpow_pos_of_pos hQ _))
        (le_ciSup (f := fun s : powersetCard (Fin n) 2 ↦
          normAbs v (plucker (fun k i ↦ L v i ⬝ᵥ (b' k : Fin n → K)) s) *
            Q ^ (-∑ i ∈ s.1, c v i)) (Set.finite_range _).bddAbove s1)
    have hle : localTwistedSubspaceDet L c Q v (fun k ↦ (b' k : Fin n → K)) ≤
        normAbs v (plucker (fun k i ↦ M_v v i k) (s_v v)) * Q ^ (-∑ i ∈ (s_v v).1, c v i) := by
      rw [localTwistedSubspaceDet_def]
      exact ciSup_le fun s ↦ hs_v_max v s
    intro h0
    have hpos := hloc_pos.trans_le hle
    rw [h0, map_zero, zero_mul] at hpos
    exact lt_irrefl _ hpos
  -- Define `L'` and `c'` on `K²`.
  let L' : Place K → Fin 2 → Fin 2 → K := fun v k ↦
    if v ∈ S' then M_v v (ofFinEmbEquiv.symm (s_v v) k) else coordForms K 2 v k
  let c' : Place K → Fin 2 → ℝ := fun v k ↦
    if v ∈ S' then c v (ofFinEmbEquiv.symm (s_v v) k) else 0
  have hL'_eq (v : Place K) (k : Fin 2) :
      L' v k = M_v v (ofFinEmbEquiv.symm (s_v v) k) := by
    by_cases hv : v ∈ S'
    · simp [L', hv]
    · simp only [L', s_v, ite_eq_right hv]
      ext m
      have hLv : L v = coordForms K n v := hLout v (fun h ↦ hv (hS_sub' h))
      simp [coordForms_apply, M_v, hLv, single_dotProduct, hb'_s₀, Pi.single_apply, eq_comm]
  have hc'_eq (v : Place K) (k : Fin 2) :
      c' v k = c v (ofFinEmbEquiv.symm (s_v v) k) := by
    by_cases hv : v ∈ S'
    · simp [c', hv]
    · simp [c', hv, hcout v (fun h ↦ hv (hS_sub' h))]
  have hdet_L' (v : Place K) :
      (Matrix.of (L' v)).det = plucker (fun k i ↦ M_v v i k) (s_v v) := by
    rw [plucker_apply, ← Matrix.det_transpose]
    congr 1; ext k m; simp [hL'_eq]
  have hLI_L' (v : Place K) : LinearIndependent K (L' v) := by
    have hunit : IsUnit ((Pi.basisFun K (Fin 2)).det (L' v)) := by
      rw [Pi.basisFun_det_apply, hdet_L']
      exact isUnit_iff_ne_zero.mpr (hdet_sv_ne v)
    exact ((Module.Basis.is_basis_iff_det (Pi.basisFun K (Fin 2))).mpr hunit).1
  have hL'_out : ∀ v ∉ S', L' v = coordForms K 2 v := fun v hv ↦ by ext k m; simp [L', hv]
  have hc'_out : ∀ v ∉ S', c' v = 0 := fun v hv ↦ by ext k; simp [c', hv]
  -- Equality of global determinants: `twistedSubspaceDet L' c' Q ⊤ = twistedSubspaceDet L c Q W`.
  have hdet_eq : twistedSubspaceDet L' c' Q ⊤ = twistedSubspaceDet L c Q W := by
    let bTop : Module.Basis (Fin 2) K (⊤ : Submodule K (Fin 2 → K)) :=
      (Pi.basisFun K (Fin 2)).map Submodule.topEquiv.symm
    rw [twistedSubspaceDet_eq_of_basis L' c' Q bTop, twistedSubspaceDet_eq_of_basis L c Q b']
    refine finprod_congr fun v ↦ ?_
    have hloc_L' : localTwistedSubspaceDet L' c' Q v (fun k ↦ (bTop k : Fin 2 → K)) =
        normAbs v (plucker (fun k i ↦ M_v v i k) (s_v v)) * Q ^ (-∑ i ∈ (s_v v).1, c v i) := by
      let sTop : powersetCard (Fin 2) 2 := ⟨Finset.univ, Finset.card_fin 2⟩
      have hsTop : ∀ s : powersetCard (Fin 2) 2, s = sTop := fun s ↦
        Subtype.ext (Finset.eq_univ_of_card s.1 (by rw [s.2, Fintype.card_fin]))
      have _ : Unique (powersetCard (Fin 2) 2) := ⟨⟨sTop⟩, hsTop⟩
      rw [localTwistedSubspaceDet_def, ciSup_unique]
      have hdef : (default : powersetCard (Fin 2) 2) = sTop := hsTop default
      rw [hdef]
      have he0 : ofFinEmbEquiv.symm sTop 0 = 0 := by
        have hlt := (ofFinEmbEquiv.symm sTop).strictMono (by decide : (0 : Fin 2) < 1)
        omega
      have he1 : ofFinEmbEquiv.symm sTop 1 = 1 := by
        have hlt := (ofFinEmbEquiv.symm sTop).strictMono (by decide : (0 : Fin 2) < 1)
        omega
      have hpl : plucker (fun k i ↦ L' v i ⬝ᵥ (bTop k : Fin 2 → K)) sTop =
          (Matrix.of (L' v)).det := by
        rw [plucker_apply, ← Matrix.det_transpose]
        congr 1; ext i k
        have hbk : (bTop k : Fin 2 → K) = Pi.single k 1 := by simp [bTop, Pi.basisFun_apply]
        simp only [Matrix.transpose_apply, Matrix.of_apply, hbk, dotProduct_single, mul_one]
        fin_cases i <;> simp [he0, he1]
      have hsum_c : ∑ i ∈ sTop.1, c' v i = ∑ i ∈ (s_v v).1, c v i := by
        rw [← Set.powersetCard.sum_comp_ofFinEmbEquiv_symm (s_v v) (c v)]
        simp [sTop, hc'_eq]
      rw [hpl, hdet_L', hsum_c]
    have hloc_L : localTwistedSubspaceDet L c Q v (fun k ↦ (b' k : Fin n → K)) =
        normAbs v (plucker (fun k i ↦ M_v v i k) (s_v v)) * Q ^ (-∑ i ∈ (s_v v).1, c v i) := by
      rw [localTwistedSubspaceDet_def]
      exact le_antisymm (ciSup_le fun s ↦ hs_v_max v s)
        (le_ciSup (f := fun s : powersetCard (Fin n) 2 ↦
          normAbs v (plucker (fun k i ↦ L v i ⬝ᵥ (b' k : Fin n → K)) s) *
            Q ^ (-∑ i ∈ s.1, c v i)) (Set.finite_range _).bddAbove (s_v v))
    rw [hloc_L', hloc_L]
  refine ⟨b', S', L', c', hInf_S', hLI_L', hL'_out, hc'_out, hdet_eq, ?_⟩
  -- Prove the two-sided height comparison over every extension `E / K`.
  intro E _ _ _ u
  dsimp only
  let x : Fin n → E :=
    u 0 • liftVec K E (b' 0 : Fin n → K) + u 1 • liftVec K E (b' 1 : Fin n → K)
  have hx_zero_iff : x = 0 ↔ u = 0 := by
    constructor
    · intro hx0
      have hb'E := (liftBasis (E := E) b').linearIndependent.map'
        (liftSubmodule K E W).subtype (liftSubmodule K E W).ker_subtype
      have hlin := Fintype.linearIndependent_iff.mp hb'E u
      have hsum : ∑ k : Fin 2, u k • ((liftBasis (E := E) b' k : Fin n → E)) = 0 := by
        rw [Fin.sum_univ_two]; simpa [liftBasis_coe] using hx0
      ext k; exact hlin hsum k
    · intro hu0; simp [x, hu0]
  by_cases hu0 : u = 0
  · simp only [hu0, Pi.zero_apply, zero_smul, add_zero, twistedHeight_zero]
    exact ⟨le_rfl, by norm_num⟩
  · have hx0 : x ≠ 0 := mt hx_zero_iff.mp hu0
    have hdot_x (w : Place E) (i : Fin n) :
        liftForms K E L w i ⬝ᵥ x =
          (fun k : Fin 2 ↦ algebraMap K E (M_v (placeDown K w) i k)) ⬝ᵥ u := by
      simp only [x, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        liftForms_apply, liftVec_apply, M_v, map_sum, map_mul, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hloc_lower (w : Place E) :
        twistedLocalHeight (liftForms K E L') (liftWeights K E c') Q w u ≤
          twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q w x := by
      rw [twistedLocalHeight_def, twistedLocalHeight_def]
      refine ciSup_le fun k ↦ ?_
      let v := placeDown K w
      let ik := ofFinEmbEquiv.symm (s_v v) k
      have hL_eq : liftForms K E L' w k ⬝ᵥ u = liftForms K E L w ik ⬝ᵥ x := by
        rw [hdot_x]
        congr 1; ext j; simp [liftForms_apply, hL'_eq, v, ik]
      have hc_eq : liftWeights K E c' w k = liftWeights K E c w ik := by
        simp only [liftWeights_apply, hc'_eq, v, ik]
      rw [hL_eq, hc_eq]
      exact le_ciSup (f := fun i : Fin n ↦
        normAbs w (liftForms K E L w i ⬝ᵥ x) * Q ^ (-liftWeights K E c w i))
        (Set.finite_range _).bddAbove ik
    have hloc_upper (w : Place E) :
        twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q w x ≤
          placeArchFactor 2 w *
            twistedLocalHeight (liftForms K E L') (liftWeights K E c') Q w u := by
      rw [twistedLocalHeight_def]
      let v := placeDown K w
      let i₀ := ofFinEmbEquiv.symm (s_v v) 0
      let i₁ := ofFinEmbEquiv.symm (s_v v) 1
      have _ : Nonempty (Fin n) := ⟨i₀⟩
      have hsum_sv : ∑ j ∈ (s_v v).1, c v j = c v i₀ + c v i₁ := by
        rw [← Set.powersetCard.sum_comp_ofFinEmbEquiv_symm (s_v v) (c v), Fin.sum_univ_two]
      let Δ : K := M_v v i₀ 0 * M_v v i₁ 1 - M_v v i₀ 1 * M_v v i₁ 0
      have hΔ_eq : Δ = plucker (fun k i ↦ M_v v i k) (s_v v) := by
        rw [plucker_apply, Matrix.det_fin_two]; simp only [Δ, i₀, i₁, Matrix.of_apply]; ring
      have hΔ_ne : Δ ≠ 0 := hΔ_eq ▸ hdet_sv_ne v
      have hΔ_pos : 0 < normAbs w (algebraMap K E Δ) :=
        normAbs_pos w ((map_ne_zero (algebraMap K E)).mpr hΔ_ne)
      refine ciSup_le fun i ↦ ?_
      let Δ₁ : K := M_v v i 0 * M_v v i₁ 1 - M_v v i 1 * M_v v i₁ 0
      let Δ₀ : K := M_v v i₀ 0 * M_v v i 1 - M_v v i₀ 1 * M_v v i 0
      have hcramer : algebraMap K E Δ * (liftForms K E L w i ⬝ᵥ x) =
          algebraMap K E Δ₁ * (liftForms K E L' w 0 ⬝ᵥ u) +
            algebraMap K E Δ₀ * (liftForms K E L' w 1 ⬝ᵥ u) := by
        have h0 : liftForms K E L' w 0 = fun k ↦ algebraMap K E (M_v v i₀ k) := by
          ext k; simp [liftForms_apply, hL'_eq, v, i₀]
        have h1 : liftForms K E L' w 1 = fun k ↦ algebraMap K E (M_v v i₁ k) := by
          ext k; simp [liftForms_apply, hL'_eq, v, i₁]
        rw [hdot_x, h0, h1]
        have h := cramer_two_identity
          (fun k ↦ algebraMap K E (M_v v i₀ k))
          (fun k ↦ algebraMap K E (M_v v i₁ k))
          (fun k ↦ algebraMap K E (M_v v i k)) u
        simpa [Δ, Δ₁, Δ₀, map_sub, map_mul] using h
      have hΔ₁_bound :
          normAbs w (algebraMap K E Δ₁) * Q ^ (-liftWeights K E c w i) ≤
            normAbs w (algebraMap K E Δ) * Q ^ (-liftWeights K E c' w 0) := by
        have hK_le : normAbs v Δ₁ * Q ^ (-c v i) ≤ normAbs v Δ * Q ^ (-c v i₀) := by
          by_cases hii₁ : i = i₁
          · subst hii₁
            have h0 : Δ₁ = 0 := by simp [Δ₁]; ring
            rw [h0, map_zero, zero_mul]
            exact mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _)
          · let t₁ : powersetCard (Fin n) 2 := ⟨{i, i₁}, Finset.card_pair hii₁⟩
            have hpl1 : normAbs v Δ₁ = normAbs v (plucker (fun k j ↦ M_v v j k) t₁) :=
              abs_submatrix_two_eq_plucker v (fun k j ↦ M_v v j k) hii₁
            have hmax := hs_v_max v t₁
            rw [← hpl1, ← hΔ_eq, Finset.sum_pair hii₁, hsum_sv, neg_add, neg_add,
              Real.rpow_add hQ, Real.rpow_add hQ, ← mul_assoc, ← mul_assoc] at hmax
            exact le_of_mul_le_mul_right hmax (Real.rpow_pos_of_pos hQ _)
        have hdeg_nonneg : 0 ≤ (localDeg K w : ℝ) / Module.finrank K E := by positivity
        have hrpow := Real.rpow_le_rpow
          (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _)) hK_le hdeg_nonneg
        rw [Real.mul_rpow (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _),
          Real.mul_rpow (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _),
          ← normAbs_algebraMap, ← normAbs_algebraMap,
          ← Real.rpow_mul hQ.le, ← Real.rpow_mul hQ.le] at hrpow
        have he1 : -c v i * ((localDeg K w : ℝ) / Module.finrank K E) =
            -liftWeights K E c w i := by simp only [liftWeights_apply, v]; ring
        have he2 : -c v i₀ * ((localDeg K w : ℝ) / Module.finrank K E) =
            -liftWeights K E c' w 0 := by simp only [liftWeights_apply, hc'_eq, v, i₀]; ring
        rw [he1, he2] at hrpow
        exact hrpow
      have hΔ₀_bound :
          normAbs w (algebraMap K E Δ₀) * Q ^ (-liftWeights K E c w i) ≤
            normAbs w (algebraMap K E Δ) * Q ^ (-liftWeights K E c' w 1) := by
        have hK_le : normAbs v Δ₀ * Q ^ (-c v i) ≤ normAbs v Δ * Q ^ (-c v i₁) := by
          by_cases hii₀ : i₀ = i
          · subst hii₀
            have h0 : Δ₀ = 0 := by simp [Δ₀]; ring
            rw [h0, map_zero, zero_mul]
            exact mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _)
          · let t₀ : powersetCard (Fin n) 2 := ⟨{i₀, i}, Finset.card_pair hii₀⟩
            have hpl0 : normAbs v Δ₀ = normAbs v (plucker (fun k j ↦ M_v v j k) t₀) :=
              abs_submatrix_two_eq_plucker v (fun k j ↦ M_v v j k) hii₀
            have hmax := hs_v_max v t₀
            rw [← hpl0, ← hΔ_eq, Finset.sum_pair hii₀, hsum_sv, neg_add, neg_add,
              Real.rpow_add hQ, Real.rpow_add hQ] at hmax
            have hmax' : normAbs v Δ₀ * Q ^ (-c v i) * Q ^ (-c v i₀) ≤
                normAbs v Δ * Q ^ (-c v i₁) * Q ^ (-c v i₀) := by
              linarith
            exact le_of_mul_le_mul_right hmax' (Real.rpow_pos_of_pos hQ _)
        have hdeg_nonneg : 0 ≤ (localDeg K w : ℝ) / Module.finrank K E := by positivity
        have hrpow := Real.rpow_le_rpow
          (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _)) hK_le hdeg_nonneg
        rw [Real.mul_rpow (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _),
          Real.mul_rpow (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _),
          ← normAbs_algebraMap, ← normAbs_algebraMap,
          ← Real.rpow_mul hQ.le, ← Real.rpow_mul hQ.le] at hrpow
        have he1 : -c v i * ((localDeg K w : ℝ) / Module.finrank K E) =
            -liftWeights K E c w i := by simp only [liftWeights_apply, v]; ring
        have he2 : -c v i₁ * ((localDeg K w : ℝ) / Module.finrank K E) =
            -liftWeights K E c' w 1 := by simp only [liftWeights_apply, hc'_eq, v, i₁]; ring
        rw [he1, he2] at hrpow
        exact hrpow
      have hsum2 := normAbs_sum_le w (Finset.univ : Finset (Fin 2))
        ![algebraMap K E Δ₁ * (liftForms K E L' w 0 ⬝ᵥ u),
          algebraMap K E Δ₀ * (liftForms K E L' w 1 ⬝ᵥ u)]
      have hcard2 : (max 1 (Finset.univ : Finset (Fin 2)).card : ℝ) = 2 := by
        rw [Finset.card_univ, Fintype.card_fin]; norm_num
      rw [hcard2, Fin.sum_univ_two] at hsum2
      have hmul_le : normAbs w (algebraMap K E Δ) *
          (normAbs w (liftForms K E L w i ⬝ᵥ x) * Q ^ (-liftWeights K E c w i)) ≤
          normAbs w (algebraMap K E Δ) *
            (placeArchFactor 2 w *
              twistedLocalHeight (liftForms K E L') (liftWeights K E c') Q w u) := by
        calc normAbs w (algebraMap K E Δ) *
              (normAbs w (liftForms K E L w i ⬝ᵥ x) * Q ^ (-liftWeights K E c w i))
            = normAbs w (algebraMap K E Δ * (liftForms K E L w i ⬝ᵥ x)) *
                Q ^ (-liftWeights K E c w i) := by rw [map_mul, mul_assoc]
          _ = normAbs w (algebraMap K E Δ₁ * (liftForms K E L' w 0 ⬝ᵥ u) +
                algebraMap K E Δ₀ * (liftForms K E L' w 1 ⬝ᵥ u)) *
                Q ^ (-liftWeights K E c w i) := by rw [hcramer]
          _ ≤ placeArchFactor 2 w *
                (⨆ k : (Finset.univ : Finset (Fin 2)),
                  normAbs w (![algebraMap K E Δ₁ * (liftForms K E L' w 0 ⬝ᵥ u),
                    algebraMap K E Δ₀ * (liftForms K E L' w 1 ⬝ᵥ u)] k.1)) *
                Q ^ (-liftWeights K E c w i) :=
              mul_le_mul_of_nonneg_right hsum2 (Real.rpow_nonneg hQ.le _)
          _ = placeArchFactor 2 w *
                (Q ^ (-liftWeights K E c w i) *
                  ⨆ k : (Finset.univ : Finset (Fin 2)),
                    normAbs w (![algebraMap K E Δ₁ * (liftForms K E L' w 0 ⬝ᵥ u),
                      algebraMap K E Δ₀ * (liftForms K E L' w 1 ⬝ᵥ u)] k.1)) := by ring
          _ ≤ placeArchFactor 2 w *
                (normAbs w (algebraMap K E Δ) *
                  twistedLocalHeight (liftForms K E L') (liftWeights K E c') Q w u) := by
              refine mul_le_mul_of_nonneg_left ?_ (placeArchFactor_nonneg (by norm_num) w)
              rw [Real.mul_iSup_of_nonneg (Real.rpow_nonneg hQ.le _)]
              have _ : Nonempty (Finset.univ : Finset (Fin 2)) := ⟨⟨0, Finset.mem_univ 0⟩⟩
              refine ciSup_le fun ⟨k, _⟩ ↦ ?_
              fin_cases k
              · change Q ^ (-liftWeights K E c w i) *
                  normAbs w (algebraMap K E Δ₁ * (liftForms K E L' w 0 ⬝ᵥ u)) ≤ _
                rw [map_mul]
                calc Q ^ (-liftWeights K E c w i) *
                      (normAbs w (algebraMap K E Δ₁) * normAbs w (liftForms K E L' w 0 ⬝ᵥ u))
                    = (normAbs w (algebraMap K E Δ₁) * Q ^ (-liftWeights K E c w i)) *
                        normAbs w (liftForms K E L' w 0 ⬝ᵥ u) := by ring
                  _ ≤ (normAbs w (algebraMap K E Δ) * Q ^ (-liftWeights K E c' w 0)) *
                        normAbs w (liftForms K E L' w 0 ⬝ᵥ u) :=
                      mul_le_mul_of_nonneg_right hΔ₁_bound (normAbs_nonneg _ _)
                  _ = normAbs w (algebraMap K E Δ) *
                        (normAbs w (liftForms K E L' w 0 ⬝ᵥ u) *
                          Q ^ (-liftWeights K E c' w 0)) := by ring
                  _ ≤ normAbs w (algebraMap K E Δ) *
                        twistedLocalHeight (liftForms K E L') (liftWeights K E c') Q w u := by
                      refine mul_le_mul_of_nonneg_left ?_ (normAbs_nonneg _ _)
                      rw [twistedLocalHeight_def]
                      exact le_ciSup (f := fun m : Fin 2 ↦
                        normAbs w (liftForms K E L' w m ⬝ᵥ u) * Q ^ (-liftWeights K E c' w m))
                        (Set.finite_range _).bddAbove 0
              · change Q ^ (-liftWeights K E c w i) *
                  normAbs w (algebraMap K E Δ₀ * (liftForms K E L' w 1 ⬝ᵥ u)) ≤ _
                rw [map_mul]
                calc Q ^ (-liftWeights K E c w i) *
                      (normAbs w (algebraMap K E Δ₀) * normAbs w (liftForms K E L' w 1 ⬝ᵥ u))
                    = (normAbs w (algebraMap K E Δ₀) * Q ^ (-liftWeights K E c w i)) *
                        normAbs w (liftForms K E L' w 1 ⬝ᵥ u) := by ring
                  _ ≤ (normAbs w (algebraMap K E Δ) * Q ^ (-liftWeights K E c' w 1)) *
                        normAbs w (liftForms K E L' w 1 ⬝ᵥ u) :=
                      mul_le_mul_of_nonneg_right hΔ₀_bound (normAbs_nonneg _ _)
                  _ = normAbs w (algebraMap K E Δ) *
                        (normAbs w (liftForms K E L' w 1 ⬝ᵥ u) *
                          Q ^ (-liftWeights K E c' w 1)) := by ring
                  _ ≤ normAbs w (algebraMap K E Δ) *
                        twistedLocalHeight (liftForms K E L') (liftWeights K E c') Q w u := by
                      refine mul_le_mul_of_nonneg_left ?_ (normAbs_nonneg _ _)
                      rw [twistedLocalHeight_def]
                      exact le_ciSup (f := fun m : Fin 2 ↦
                        normAbs w (liftForms K E L' w m ⬝ᵥ u) * Q ^ (-liftWeights K E c' w m))
                        (Set.finite_range _).bddAbove 1
          _ = normAbs w (algebraMap K E Δ) *
                (placeArchFactor 2 w *
                  twistedLocalHeight (liftForms K E L') (liftWeights K E c') Q w u) := by ring
      exact le_of_mul_le_mul_left hmul_le hΔ_pos
    have hfin_L' : Function.HasFiniteMulSupport
        (fun w : Place E ↦ twistedLocalHeight (liftForms K E L') (liftWeights K E c') Q w u) :=
      hasFiniteMulSupport_twistedLocalHeight (liftForms_linearIndependent hLI_L')
        (finite_range_of_out_eq (f₀ := fun i : Fin 2 ↦ Pi.single i (1 : E)) fun w hw ↦ by
          rw [liftForms_out hL'_out hw]; ext i j; exact congrFun (coordForms_apply w i) j)
        (hasFiniteSupport_of_out_eq_zero fun w hw ↦ liftWeights_out hc'_out hw) hu0
    have hfin_L : Function.HasFiniteMulSupport
        (fun w : Place E ↦ twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q w x) :=
      hasFiniteMulSupport_twistedLocalHeight (liftForms_linearIndependent hL)
        (finite_range_of_out_eq (f₀ := fun i : Fin n ↦ Pi.single i (1 : E)) fun w hw ↦ by
          rw [liftForms_out hLout hw]; ext i j; exact congrFun (coordForms_apply w i) j)
        (hasFiniteSupport_of_out_eq_zero fun w hw ↦ liftWeights_out hcout hw) hx0
    have hfin_2 := hasFiniteMulSupport_placeArchFactor (K := E) (2 : ℝ)
    rw [twistedHeight_of_ne_zero hu0, twistedHeight_of_ne_zero hx0]
    refine ⟨?_, ?_⟩
    · exact finprod_le_finprod₀ hfin_L' (fun w ↦ twistedLocalHeight_nonneg hQ.le w u)
        hfin_L hloc_lower
    · calc ∏ᶠ w : Place E, twistedLocalHeight (liftForms K E L) (liftWeights K E c) Q w x
          ≤ ∏ᶠ w : Place E,
              placeArchFactor 2 w *
                twistedLocalHeight (liftForms K E L') (liftWeights K E c') Q w u :=
            finprod_le_finprod₀ hfin_L (fun w ↦ twistedLocalHeight_nonneg hQ.le w x)
              (hfin_2.mul hfin_L') hloc_upper
        _ = (∏ᶠ w : Place E, placeArchFactor 2 w) *
              ∏ᶠ w : Place E, twistedLocalHeight (liftForms K E L') (liftWeights K E c') Q w u :=
            finprod_mul_distrib hfin_2 hfin_L'
        _ = 2 * ∏ᶠ w : Place E,
              twistedLocalHeight (liftForms K E L') (liftWeights K E c') Q w u := by
            rw [finprod_placeArchFactor_eq zero_lt_two]

/-- **Absolute Minkowski First Minimum for 2-Dimensional Subspaces**:
for any 2-dimensional subspace `W ⊆ K^n` and `ε > 0`, there exist a finite extension `E / K`
(in the same universe) and a nonzero vector `x ∈ liftSubmodule K E W` with
`twistedHeight (liftForms K E L) (liftWeights K E c) Q x` bounded by
`(4 + ε) * twistedSubspaceDet L c Q W ^ (1/2)`. -/
theorem exists_twistedHeight_le_of_finrank_two {K : Type u} [Field K] [NumberField K]
    {n : ℕ} {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v) (hcout : ∀ v ∉ S, c v = 0)
    {Q : ℝ} (hQ : 0 < Q) {W : Submodule K (Fin n → K)} (hW : Module.finrank K W = 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (x : Fin n → E),
      x ∈ liftSubmodule K E W ∧ x ≠ 0 ∧
      twistedHeight (liftForms K E L) (liftWeights K E c) Q x ≤
        (4 + ε) * twistedSubspaceDet L c Q W ^ ((1 : ℝ) / 2) := by
  obtain ⟨b', S', L', c', _, hLI', hL'out, hc'out, hdet_eq, hcomp⟩ :=
    exists_cramer_reduction_of_finrank_two hL hLout hcout hQ hW
  obtain ⟨E, _, hNF_E, _, u, hu0, hu_le⟩ :=
    exists_twistedHeight_le_of_fin_two hLI' hL'out hc'out hQ (half_pos hε)
  let x : Fin n → E :=
    u 0 • liftVec K E (b' 0 : Fin n → K) + u 1 • liftVec K E (b' 1 : Fin n → K)
  have hxW : x ∈ liftSubmodule K E W :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (mem_liftSubmodule_of_mem (E := E) (b' 0).2))
      (Submodule.smul_mem _ _ (mem_liftSubmodule_of_mem (E := E) (b' 1).2))
  have hx0 : x ≠ 0 := by
    intro h0
    have hb'E := (liftBasis (E := E) b').linearIndependent.map'
      (liftSubmodule K E W).subtype (liftSubmodule K E W).ker_subtype
    have hsum : ∑ k : Fin 2, u k • ((liftBasis (E := E) b' k : Fin n → E)) = 0 := by
      rw [Fin.sum_univ_two]; simpa [liftBasis_coe] using h0
    exact hu0 (funext (Fintype.linearIndependent_iff.mp hb'E u hsum))
  have hupper := (hcomp E u).2
  refine ⟨E, inferInstance, hNF_E, inferInstance, x, hxW, hx0, ?_⟩
  calc twistedHeight (liftForms K E L) (liftWeights K E c) Q x
      ≤ 2 * twistedHeight (liftForms K E L') (liftWeights K E c') Q u := hupper
    _ ≤ 2 * ((2 + ε / 2) * twistedSubspaceDet L' c' Q ⊤ ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hu_le zero_le_two
    _ = (4 + ε) * twistedSubspaceDet L c Q W ^ ((1 : ℝ) / 2) := by rw [hdet_eq]; ring

/-- **Twisted Second Vector for 2-Dimensional Subspaces**:
given a 2-dimensional subspace `W ⊆ K^n` and `x₀ ∈ W \ {0}` satisfying
`twistedHeight L c Q x₀ ^ 2 ≤ 400 * twistedSubspaceDet L c Q W`, there exist a finite extension
`E / K` (in the same universe) and `z ∈ liftSubmodule K E W` such that `![liftVec K E x₀, z]` is
linearly independent over `E` and
`twistedHeight L c Q x₀ * twistedHeight (liftForms K E L) (liftWeights K E c) Q z` is bounded by
`800 * twistedSubspaceDet L c Q W`. -/
theorem exists_second_vector_of_finrank_two {K : Type u} [Field K] [NumberField K]
    {n : ℕ} {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v) (hcout : ∀ v ∉ S, c v = 0)
    {Q : ℝ} (hQ : 0 < Q) {W : Submodule K (Fin n → K)} (hW : Module.finrank K W = 2)
    {x₀ : Fin n → K} (hx₀W : x₀ ∈ W) (hx₀_ne : x₀ ≠ 0)
    (hx₀_le : twistedHeight L c Q x₀ ^ 2 ≤ 400 * twistedSubspaceDet L c Q W) :
    ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (_ : Algebra K E) (z : Fin n → E),
      z ∈ liftSubmodule K E W ∧
      LinearIndependent E ![liftVec K E x₀, z] ∧
      twistedHeight L c Q x₀ *
        twistedHeight (liftForms K E L) (liftWeights K E c) Q z ≤
        800 * twistedSubspaceDet L c Q W := by
  classical
  obtain ⟨b', S', L', c', hInf_S', hLI', hL'out, hc'out, hdet_eq, hcomp⟩ :=
    exists_cramer_reduction_of_finrank_two hL hLout hcout hQ hW
  let u₀ : Fin 2 → K := fun k ↦ b'.repr ⟨x₀, hx₀W⟩ k
  have hx₀_eq : x₀ = u₀ 0 • (b' 0 : Fin n → K) + u₀ 1 • (b' 1 : Fin n → K) := by
    have hval := congrArg Subtype.val (b'.sum_repr ⟨x₀, hx₀W⟩)
    rw [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
      Submodule.coe_smul_of_tower] at hval
    exact hval.symm
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0; apply hx₀_ne; simp [hx₀_eq, h0]
  -- Evaluate `hcomp` over `K` itself to relate `H_{L'}(u₀)` and `H_L(x₀)`.
  have hcomp_K : twistedHeight L' c' Q u₀ ≤ twistedHeight L c Q x₀ ∧
      twistedHeight L c Q x₀ ≤ 2 * twistedHeight L' c' Q u₀ := by
    have h := hcomp K u₀
    have hvec_eq : u₀ 0 • liftVec K K (b' 0 : Fin n → K) +
        u₀ 1 • liftVec K K (b' 1 : Fin n → K) = liftVec K K x₀ := by
      rw [hx₀_eq]; rfl
    have hu_eq : u₀ = liftVec K K u₀ := rfl
    dsimp only at h
    rw [hvec_eq, twistedHeight_lift hL hLout hcout hQ x₀] at h
    conv_lhs at h => rw [hu_eq]
    conv_rhs at h => rw [hu_eq]
    rw [twistedHeight_lift hLI' hL'out hc'out hQ u₀] at h
    exact h
  have hHu₀_pos : 0 < twistedHeight L' c' Q u₀ := by
    rw [twistedHeight_of_ne_zero hu₀_ne,
      finprod_eq_prod _ (hasFiniteMulSupport_twistedLocalHeight hLI'
        (finite_range_of_out_eq (f₀ := fun i : Fin 2 ↦ Pi.single i (1 : K)) fun v hv ↦ by
          rw [hL'out v hv]; ext i j; exact congrFun (coordForms_apply v i) j)
        (hasFiniteSupport_of_out_eq_zero hc'out) hu₀_ne)]
    exact Finset.prod_pos fun v _ ↦ twistedLocalHeight_pos hQ (hLI' v) hu₀_ne
  have hΔ_pos : 0 < twistedSubspaceDet L' c' Q ⊤ := by
    have h0 := hHu₀_pos
    have hsq := sq_pos_of_pos h0
    have h1 : twistedHeight L' c' Q u₀ ^ 2 ≤ 400 * twistedSubspaceDet L' c' Q ⊤ := by
      rw [hdet_eq]
      exact (pow_le_pow_left₀ h0.le hcomp_K.1 2).trans hx₀_le
    linarith
  -- Pick an infinite place `v₀` of `K` and the maximizing form index `i₀ : Fin 2` for `u₀`.
  have hInf_nonempty : Nonempty (InfinitePlace K) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hsum := InfinitePlace.sum_mult_eq (K := K)
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact Module.finrank_pos.ne' hsum.symm
  let v₀ : InfinitePlace K := Classical.arbitrary (InfinitePlace K)
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2))
    (fun i : Fin 2 ↦ normAbs (Sum.inr v₀) (L' (Sum.inr v₀) i ⬝ᵥ u₀) * Q ^ (-c' (Sum.inr v₀) i))
    ⟨0, Finset.mem_univ 0⟩
  have hT_ge : (10 : ℝ) ≤ 4000 * twistedSubspaceDet L' c' Q ⊤ / twistedHeight L' c' Q u₀ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hHu₀_pos)]
    have h1 : twistedHeight L' c' Q u₀ ^ 2 ≤ 400 * twistedSubspaceDet L' c' Q ⊤ := by
      rw [hdet_eq]
      exact (pow_le_pow_left₀ hHu₀_pos.le hcomp_K.1 2).trans hx₀_le
    linarith
  let T : ℝ := 4000 * twistedSubspaceDet L' c' Q ⊤ / twistedHeight L' c' Q u₀ ^ 2
  have hT_pos : 0 < T := lt_of_lt_of_le (by norm_num) hT_ge
  have hT_ge1 : 1 ≤ T := le_trans (by norm_num) hT_ge
  have hlogT_nonneg : 0 ≤ Real.log T := Real.log_nonneg hT_ge1
  -- Twist the weight at `(Sum.inr v₀, i₀)` by `-log T` using base `e = Real.exp 1`.
  let cT : Place K → Fin 2 → ℝ := fun v i ↦
    c' v i * Real.log Q - if v = Sum.inr v₀ ∧ i = i₀ then Real.log T else 0
  have hcT_out : ∀ v ∉ S', cT v = 0 := fun v hv ↦ by
    ext i
    have hv_ne : v ≠ Sum.inr v₀ := fun h ↦ hv (h ▸ hInf_S' v₀)
    simp [cT, hc'out v hv, hv_ne]
  have hexp_cT_eq (v : Place K) (i : Fin 2) :
      (Real.exp 1) ^ (-cT v i) =
        Q ^ (-c' v i) * (if v = Sum.inr v₀ ∧ i = i₀ then T else 1) := by
    rw [Real.exp_one_rpow]
    simp only [cT]
    split_ifs with h
    · rw [neg_sub, Real.exp_sub, Real.exp_log hT_pos,
        show c' v i * Real.log Q = Real.log Q * c' v i by ring,
        ← Real.rpow_def_of_pos hQ, div_eq_mul_inv, ← Real.rpow_neg hQ.le, mul_comm]
    · rw [sub_zero, show -(c' v i * Real.log Q) = Real.log Q * (-c' v i) by ring,
        ← Real.rpow_def_of_pos hQ, mul_one]
  -- Evaluate `twistedHeight L' cT (Real.exp 1) u₀ = T * twistedHeight L' c' Q u₀`.
  have hH_cT_u₀ : twistedHeight L' cT (Real.exp 1) u₀ = T * twistedHeight L' c' Q u₀ := by
    have hloc (v : Place K) :
        twistedLocalHeight L' cT (Real.exp 1) v u₀ =
          (if v = Sum.inr v₀ then T else 1) * twistedLocalHeight L' c' Q v u₀ := by
      rw [twistedLocalHeight_def, twistedLocalHeight_def]
      by_cases hv : v = Sum.inr v₀
      · subst hv
        rw [ite_eq_left rfl]
        have hi₀_eq :
            normAbs (Sum.inr v₀) (L' (Sum.inr v₀) i₀ ⬝ᵥ u₀) * Q ^ (-c' (Sum.inr v₀) i₀) =
              ⨆ i : Fin 2,
                normAbs (Sum.inr v₀) (L' (Sum.inr v₀) i ⬝ᵥ u₀) * Q ^ (-c' (Sum.inr v₀) i) :=
          le_antisymm
            (le_ciSup (f := fun i : Fin 2 ↦
              normAbs (Sum.inr v₀) (L' (Sum.inr v₀) i ⬝ᵥ u₀) * Q ^ (-c' (Sum.inr v₀) i))
              (Set.finite_range _).bddAbove i₀)
            (ciSup_le fun i ↦ hi₀_max i (Finset.mem_univ i))
        rw [← hi₀_eq]
        refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
        · rw [hexp_cT_eq]
          by_cases hi : i = i₀
          · subst hi; simp only [and_self, ite_true]; linarith
          · simp only [hi, and_false, ite_false, mul_one]
            exact (hi₀_max i (Finset.mem_univ i)).trans
              (le_mul_of_one_le_left
                (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _)) hT_ge1)
        · have h := le_ciSup (f := fun i : Fin 2 ↦
            normAbs (Sum.inr v₀) (L' (Sum.inr v₀) i ⬝ᵥ u₀) *
              (Real.exp 1) ^ (-cT (Sum.inr v₀) i)) (Set.finite_range _).bddAbove i₀
          rw [hexp_cT_eq, ite_eq_left ⟨rfl, rfl⟩] at h
          linarith
      · rw [ite_eq_right hv, one_mul]
        congr 1 with i
        rw [hexp_cT_eq, ite_eq_right (fun h ↦ hv h.1), mul_one]
    rw [twistedHeight_of_ne_zero hu₀_ne, twistedHeight_of_ne_zero hu₀_ne]
    simp_rw [hloc]
    have hfin1 :
        Function.HasFiniteMulSupport (fun v : Place K ↦ if v = Sum.inr v₀ then T else 1) := by
      refine (Set.finite_singleton (Sum.inr v₀ : Place K)).subset fun v hv ↦ ?_
      by_contra hne
      exact hv (by simp [Set.mem_singleton_iff.not.mp hne])
    have hfin2 : Function.HasFiniteMulSupport (fun v : Place K ↦ twistedLocalHeight L' c' Q v u₀) :=
      hasFiniteMulSupport_twistedLocalHeight hLI'
        (finite_range_of_out_eq (f₀ := fun i : Fin 2 ↦ Pi.single i (1 : K)) fun v hv ↦ by
          rw [hL'out v hv]; ext i j; exact congrFun (coordForms_apply v i) j)
        (hasFiniteSupport_of_out_eq_zero hc'out) hu₀_ne
    rw [finprod_mul_distrib hfin1 hfin2]
    congr 1
    rw [finprod_eq_single _ (Sum.inr v₀) (fun v hv ↦ ite_eq_right hv), ite_eq_left rfl]
  -- Evaluate `twistedSubspaceDet L' cT (Real.exp 1) ⊤ = T * twistedSubspaceDet L' c' Q ⊤`.
  have hΔ_cT : twistedSubspaceDet L' cT (Real.exp 1) ⊤ = T * twistedSubspaceDet L' c' Q ⊤ := by
    rw [twistedSubspaceDet_top hLI' hL'out hcT_out (Real.exp_pos 1),
      twistedSubspaceDet_top hLI' hL'out hc'out hQ]
    have hsum : ∑ v ∈ S', ∑ i : Fin 2, cT v i =
        (∑ v ∈ S', ∑ i : Fin 2, c' v i) * Real.log Q - Real.log T := by
      simp only [cT, Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1
      rw [Finset.sum_eq_single (Sum.inr v₀)]
      · rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro v _ hv
        exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ hv h.1
      · intro h; exact (h (hInf_S' v₀)).elim
    rw [hsum, Real.exp_one_rpow, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hT_pos,
      show -((∑ v ∈ S', ∑ i : Fin 2, c' v i) * Real.log Q) =
        Real.log Q * (-∑ v ∈ S', ∑ i : Fin 2, c' v i) by ring,
      ← Real.rpow_def_of_pos hQ]
    ring
  -- Apply `exists_twistedHeight_le_of_fin_two` with `ε = 1` to `(L', cT, Real.exp 1)`.
  obtain ⟨E, _, hNF_E, _, u₁, hu₁_ne, hu₁_le⟩ :=
    exists_twistedHeight_le_of_fin_two hLI' hL'out hcT_out (Real.exp_pos 1) zero_lt_one
  rw [show (2 : ℝ) + 1 = 3 by norm_num, hΔ_cT] at hu₁_le
  -- Show `H_{L'_E, c'_E, Q}(u₁) ≤ H_{L'_E, cT_E, e}(u₁)`.
  have hH_le_cT : twistedHeight (liftForms K E L') (liftWeights K E c') Q u₁ ≤
      twistedHeight (liftForms K E L') (liftWeights K E cT) (Real.exp 1) u₁ := by
    rw [twistedHeight_of_ne_zero hu₁_ne, twistedHeight_of_ne_zero hu₁_ne]
    refine finprod_le_finprod₀
      (hasFiniteMulSupport_twistedLocalHeight (liftForms_linearIndependent hLI')
        (finite_range_of_out_eq (f₀ := fun i : Fin 2 ↦ Pi.single i (1 : E)) fun w hw ↦ by
          rw [liftForms_out hL'out hw]; ext i j; exact congrFun (coordForms_apply w i) j)
        (hasFiniteSupport_of_out_eq_zero fun w hw ↦ liftWeights_out hc'out hw) hu₁_ne)
      (fun w ↦ twistedLocalHeight_nonneg hQ.le w u₁)
      (hasFiniteMulSupport_twistedLocalHeight (liftForms_linearIndependent hLI')
        (finite_range_of_out_eq (f₀ := fun i : Fin 2 ↦ Pi.single i (1 : E)) fun w hw ↦ by
          rw [liftForms_out hL'out hw]; ext i j; exact congrFun (coordForms_apply w i) j)
        (hasFiniteSupport_of_out_eq_zero fun w hw ↦ liftWeights_out hcT_out hw) hu₁_ne)
      fun w ↦ ?_
    rw [twistedLocalHeight_def, twistedLocalHeight_def]
    refine ciSup_le fun i ↦ ?_
    refine le_trans ?_ (le_ciSup (f := fun j : Fin 2 ↦
      normAbs w (liftForms K E L' w j ⬝ᵥ u₁) * (Real.exp 1) ^ (-liftWeights K E cT w j))
      (Set.finite_range _).bddAbove i)
    refine mul_le_mul_of_nonneg_left ?_ (normAbs_nonneg _ _)
    rw [Real.exp_one_rpow, Real.rpow_def_of_pos hQ, Real.exp_le_exp]
    simp only [liftWeights_apply, cT]
    have hdeg_nn : 0 ≤ (localDeg K w : ℝ) / Module.finrank K E := by positivity
    have hif_nn : 0 ≤ if placeDown K w = Sum.inr v₀ ∧ i = i₀ then Real.log T else 0 := by
      split_ifs <;> linarith
    nlinarith
  -- `u₁` is linearly independent from `liftVec K E u₀` since its `cT`-height is strictly smaller.
  have hu₁_lt : twistedHeight (liftForms K E L') (liftWeights K E cT) (Real.exp 1) u₁ <
      twistedHeight (liftForms K E L') (liftWeights K E cT) (Real.exp 1) (liftVec K E u₀) := by
    rw [twistedHeight_lift hLI' hL'out hcT_out (Real.exp_pos 1), hH_cT_u₀]
    refine hu₁_le.trans_lt ?_
    have hsq_lt : (3 * (T * twistedSubspaceDet L' c' Q ⊤) ^ ((1 : ℝ) / 2)) ^ 2 <
        (T * twistedHeight L' c' Q u₀) ^ 2 := by
      have h1 : (3 * (T * twistedSubspaceDet L' c' Q ⊤) ^ ((1 : ℝ) / 2)) ^ 2 =
          9 * (T * twistedSubspaceDet L' c' Q ⊤) := by
        rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
        norm_num
      have hT_eq : T * twistedHeight L' c' Q u₀ ^ 2 = 4000 * twistedSubspaceDet L' c' Q ⊤ :=
        div_mul_cancel₀ _ (sq_pos_of_pos hHu₀_pos).ne'
      rw [h1, mul_pow, show T ^ 2 * twistedHeight L' c' Q u₀ ^ 2 =
        T * (T * twistedHeight L' c' Q u₀ ^ 2) by ring, hT_eq]
      nlinarith [mul_pos hT_pos hΔ_pos]
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hT_pos.le hHu₀_pos.le) hsq_lt
  have hLI_u : LinearIndependent E ![liftVec K E u₀, u₁] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
    by_cases hg1 : g 1 = 0
    · have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero] at hg
        exact (smul_eq_zero.mp hg).resolve_right (mt (liftVec_eq_zero_iff u₀).mp hu₀_ne)
      intro k; fin_cases k <;> [exact hg0; exact hg1]
    · exfalso
      have heq : u₁ = (-(g 0 / g 1)) • liftVec K E u₀ := by
        have h1 : g 1 • u₁ = -(g 0 • liftVec K E u₀) := eq_neg_of_add_eq_zero_right hg
        calc u₁ = (g 1)⁻¹ • (g 1 • u₁) := (inv_smul_smul₀ hg1 u₁).symm
          _ = (g 1)⁻¹ • (-(g 0 • liftVec K E u₀)) := by rw [h1]
          _ = (-(g 0 / g 1)) • liftVec K E u₀ := by
              rw [smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
      have hsc_ne : -(g 0 / g 1) ≠ 0 := by
        intro h0; rw [h0, zero_smul] at heq; exact hu₁_ne heq
      rw [heq, twistedHeight_smul hsc_ne (liftVec K E u₀)] at hu₁_lt
      exact lt_irrefl _ hu₁_lt
  -- Map `u₁` back to `z ∈ liftSubmodule K E W`.
  let z : Fin n → E :=
    u₁ 0 • liftVec K E (b' 0 : Fin n → K) + u₁ 1 • liftVec K E (b' 1 : Fin n → K)
  have hzW : z ∈ liftSubmodule K E W :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (mem_liftSubmodule_of_mem (E := E) (b' 0).2))
      (Submodule.smul_mem _ _ (mem_liftSubmodule_of_mem (E := E) (b' 1).2))
  have hlift_x₀ : liftVec K E x₀ =
      liftVec K E u₀ 0 • liftVec K E (b' 0 : Fin n → K) +
        liftVec K E u₀ 1 • liftVec K E (b' 1 : Fin n → K) := by
    ext j
    simp only [hx₀_eq, liftVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
  have hLI_xz : LinearIndependent E ![liftVec K E x₀, z] := by
    let φ : (Fin 2 → E) →ₗ[E] (Fin n → E) :=
      (liftSubmodule K E W).subtype.comp (liftBasis (E := E) b').equivFun.symm.toLinearMap
    have hφ_ker : LinearMap.ker φ = ⊥ := by
      rw [LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot, LinearEquiv.ker]
    have hφ_apply (v : Fin 2 → E) :
        φ v = v 0 • liftVec K E (b' 0 : Fin n → K) + v 1 • liftVec K E (b' 1 : Fin n → K) := by
      simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype,
        Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, Submodule.coe_add,
        Submodule.coe_smul_of_tower, liftBasis_coe]
    have hcomp_eq : (![liftVec K E x₀, z] : Fin 2 → Fin n → E) = φ ∘ ![liftVec K E u₀, u₁] := by
      ext k j
      fin_cases k
      · simp [hφ_apply, hlift_x₀]
      · simp [hφ_apply, z]
    rw [hcomp_eq]
    exact hLI_u.map' φ hφ_ker
  have hHz_le : twistedHeight (liftForms K E L) (liftWeights K E c) Q z ≤
      2 * (3 * (T * twistedSubspaceDet L' c' Q ⊤) ^ ((1 : ℝ) / 2)) :=
    (hcomp E u₁).2.trans (mul_le_mul_of_nonneg_left (hH_le_cT.trans hu₁_le) zero_le_two)
  refine ⟨E, inferInstance, hNF_E, inferInstance, z, hzW, hLI_xz, ?_⟩
  have hprod_bound :
      twistedHeight L c Q x₀ * twistedHeight (liftForms K E L) (liftWeights K E c) Q z ≤
        12 * (4000 : ℝ) ^ ((1 : ℝ) / 2) * twistedSubspaceDet L' c' Q ⊤ := by
    have hsq_eq : twistedHeight L' c' Q u₀ * (T * twistedSubspaceDet L' c' Q ⊤) ^ ((1 : ℝ) / 2) =
        (4000 : ℝ) ^ ((1 : ℝ) / 2) * twistedSubspaceDet L' c' Q ⊤ := by
      have harg : T * twistedSubspaceDet L' c' Q ⊤ =
          4000 * (twistedSubspaceDet L' c' Q ⊤ / twistedHeight L' c' Q u₀) ^ 2 := by
        simp only [T]; field_simp [hHu₀_pos.ne']
      rw [harg, Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (_ / _),
        ← Real.rpow_mul (div_nonneg hΔ_pos.le hHu₀_pos.le)]
      norm_num
      field_simp [hHu₀_pos.ne']
    calc twistedHeight L c Q x₀ * twistedHeight (liftForms K E L) (liftWeights K E c) Q z
        ≤ (2 * twistedHeight L' c' Q u₀) *
            (2 * (3 * (T * twistedSubspaceDet L' c' Q ⊤) ^ ((1 : ℝ) / 2))) :=
          mul_le_mul hcomp_K.2 hHz_le (twistedHeight_nonneg hQ.le _) (by positivity)
      _ = 12 * (twistedHeight L' c' Q u₀ * (T * twistedSubspaceDet L' c' Q ⊤) ^ ((1 : ℝ) / 2)) := by
          ring
      _ = 12 * (4000 : ℝ) ^ ((1 : ℝ) / 2) * twistedSubspaceDet L' c' Q ⊤ := by
          rw [hsq_eq]; ring
  have h12_le : 12 * (4000 : ℝ) ^ ((1 : ℝ) / 2) ≤ 800 := by
    have hsq : (12 * (4000 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 ≤ (800 : ℝ) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((4000 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hsq
  calc twistedHeight L c Q x₀ * twistedHeight (liftForms K E L) (liftWeights K E c) Q z
      ≤ 12 * (4000 : ℝ) ^ ((1 : ℝ) / 2) * twistedSubspaceDet L' c' Q ⊤ := hprod_bound
    _ ≤ 800 * twistedSubspaceDet L' c' Q ⊤ := mul_le_mul_of_nonneg_right h12_le hΔ_pos.le
    _ = 800 * twistedSubspaceDet L c Q W := by rw [hdet_eq]

end CramerTwist


end NumberField
