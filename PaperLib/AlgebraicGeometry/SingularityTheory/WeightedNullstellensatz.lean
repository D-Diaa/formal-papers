/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.WeightedHilbert
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Finite-Field Nullstellensatz Isolated-Singularity Lifting and Calabi--Yau Witnesses

This module proves finite-field Nullstellensatz and coordinate-power lifting theorems for
weighted-homogeneous hypersurface singularities, showing that an isolated singularity over
$\overline{\mathbb{F}_p}$ (or coordinate-power membership $X_i^{N_i} \in J(f_p)$ over
$\mathbb{Z}/p\mathbb{Z}$) lifts to finite Milnor number over every characteristic-zero field,
and provides concrete five-variable Calabi--Yau and four-variable sharpness witnesses.

## Main declarations

- `MvPolynomial.hasFiniteMilnorNumber_of_forall_exists_X_pow_mem`,
  `MvPolynomial.exists_X_pow_mem_of_zeroLocus_subset_zero`,
  `MvPolynomial.hasFiniteMilnorNumber_of_zeroLocus_subset_zero`.
- `MvPolynomial.hasFiniteMilnorNumber_map_charZero_of_forall_exists_X_pow_mem`,
  `MvPolynomial.hasFiniteMilnorNumber_map_charZero_of_zeroLocus_subset_zero`.
- `MvPolynomial.calabiYau_five_var_chain_witness`,
  `MvPolynomial.steenbrink_four_var_sharpness_witness`.
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Finite-field Nullstellensatz isolated-singularity lifting -/

section NullstellensatzLifting

/-- If every coordinate power `(X i) ^ N_i` lies in `jacobianIdeal g`, then `g` has finite
Milnor number. -/
theorem hasFiniteMilnorNumber_of_forall_exists_X_pow_mem {k σ : Type*} [Field k] [Finite σ]
    {g : MvPolynomial σ k} (h : ∀ i : σ, ∃ N : ℕ, (X i : MvPolynomial σ k) ^ N ∈ jacobianIdeal g) :
    HasFiniteMilnorNumber g := by
  classical
  cases nonempty_fintype σ
  choose N hN using h
  change RingTheory.HasFiniteMilnorNumber (MvPolynomial.pderiv (R := k)) g
  rw [RingTheory.hasFiniteMilnorNumber_iff_finite]
  let S : Finset (MilnorAlgebra g) :=
    (Finset.univ : Finset (∀ i : σ, Fin (N i))).image
      fun m ↦ mkMilnor g (∏ i : σ, X i ^ (m i : ℕ))
  refine Module.finite_def.mpr ⟨S, eq_top_iff.mpr fun x _ ↦ ?_⟩
  obtain ⟨P, rfl⟩ := RingTheory.mkMilnor_surjective (MvPolynomial.pderiv (R := k)) g x
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e _ ↦ ?_
  rw [show mkMilnor g (monomial e (P.coeff e)) = P.coeff e • mkMilnor g (monomial e (1 : k)) by
    rw [← AlgHom.map_smul_of_tower, smul_monomial, smul_eq_mul, mul_one]]
  refine Submodule.smul_mem _ _ ?_
  by_cases hlt : ∀ i : σ, e i < N i
  · let m : ∀ i : σ, Fin (N i) := fun i ↦ ⟨e i, hlt i⟩
    have hmon : (monomial e (1 : k) : MvPolynomial σ k) = ∏ i : σ, X i ^ (m i : ℕ) := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    exact hmon ▸ Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ m)))
  · push Not at hlt
    obtain ⟨i, hi⟩ := hlt
    rw [RingTheory.mkMilnor_eq_zero_iff.mpr (monomial_mem_jacobianIdeal_of_X_pow_mem (hN i) hi 1)]
    exact Submodule.zero_mem _

/-- Over any algebraically closed extension `K / k`, if `zeroLocus K I ⊆ {0}` for an ideal
`I ⊆ k[X_i : i ∈ σ]` (`[Finite σ]`), then every variable power `(X i) ^ N_i` belongs to `I`. -/
theorem exists_X_pow_mem_of_zeroLocus_subset_zero {k K σ : Type*} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [Finite σ] {I : Ideal (MvPolynomial σ k)}
    (hzero : MvPolynomial.zeroLocus K I ⊆ {0}) (i : σ) :
    ∃ N : ℕ, (X i : MvPolynomial σ k) ^ N ∈ I := by
  have hmem : (X i : MvPolynomial σ k) ∈
      MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus K I) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := hzero hx
    subst hx0; simp
  rwa [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem

/-- If `zeroLocus K (jacobianIdeal g) ⊆ {0}` for an algebraically closed extension `K / k`, then
`g` has finite Milnor number. -/
theorem hasFiniteMilnorNumber_of_zeroLocus_subset_zero {k K σ : Type*} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [Finite σ] {g : MvPolynomial σ k}
    (hzero : MvPolynomial.zeroLocus K (jacobianIdeal g) ⊆ {0}) :
    HasFiniteMilnorNumber g :=
  hasFiniteMilnorNumber_of_forall_exists_X_pow_mem
    (fun i ↦ exists_X_pow_mem_of_zeroLocus_subset_zero hzero i)

private lemma isWeightedHomogeneous_map {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {w : σ → ℕ} {d : ℕ} {f : MvPolynomial σ R}
    (hf : f.IsWeightedHomogeneous w d) :
    (map φ f).IsWeightedHomogeneous w d := fun _ hd ↦
  hf fun h0 ↦ hd (by simp [coeff_map, h0])

private lemma coeff_map_mul_pderiv {R S σ : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial σ R) (i : σ) (e e' : σ →₀ ℕ) :
    (monomial e (1 : S) * pderiv i (map φ f)).coeff e' =
      φ ((monomial e (1 : R) * pderiv i f).coeff e') := by
  rw [pderiv_map, show (monomial e (1 : S) : MvPolynomial σ S) = map φ (monomial e (1 : R)) by simp,
    ← map_mul, coeff_map]

private lemma exists_submatrix_det_ne_zero_of_surjective {k α β : Type*} [Field k]
    [Fintype α] [Fintype β] [DecidableEq α]
    (M : Matrix α β k) (hsurj : Function.Surjective M.mulVecLin) :
    ∃ g : α → β, (M.submatrix id g).det ≠ 0 := by
  classical
  let cols : β → (α → k) := fun j a ↦ M a j
  have hspan_top : Submodule.span k (Set.range cols) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, hx⟩ := hsurj y
    have hy : y = ∑ j : β, x j • cols j := by
      ext a; have ha := congrFun hx a
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, cols, Finset.sum_apply,
        smul_eq_mul, mul_comm] using ha.symm
    exact hy ▸ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨κ, a, _, hsp, hli⟩ := exists_linearIndependent' k cols
  let b : Module.Basis κ k (α → k) :=
    (Module.Basis.span hli).map (LinearEquiv.ofTop _ (hsp.trans hspan_top))
  have : Finite κ := Module.Finite.finite_basis b
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Fintype.card α := by
    have hb := Module.finrank_eq_card_basis b
    rw [Module.finrank_fintype_fun_eq_card] at hb
    exact hb.symm
  let eqv : α ≃ κ := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ eqv, ?_⟩
  let N : Matrix α α k := M.submatrix id (a ∘ eqv)
  have hN_surj : Function.Surjective N.mulVec := fun y ↦ by
    let b' : Module.Basis α k (α → k) := b.reindex eqv.symm
    have hcoeff : ∀ x : α, b' x = cols (a (eqv x)) := fun x ↦ by
      simp [b', b, Module.Basis.span_apply]
    refine ⟨fun x ↦ b'.repr y x, ?_⟩
    ext r
    have hsum_r := congrFun (b'.sum_repr y) r
    simpa [N, Matrix.mulVec, dotProduct, hcoeff, cols, Finset.sum_apply, smul_eq_mul, mul_comm]
      using hsum_r
  have hunit : IsUnit N := Matrix.mulVec_surjective_iff_isUnit.mp hN_surj
  exact ((Matrix.isUnit_iff_isUnit_det N).mp hunit).ne_zero

private lemma lift_homogeneous_piece_inclusion {σ : Type*} [Finite σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} (f : MvPolynomial σ ℤ)
    (hf : f.IsWeightedHomogeneous w d) {p : ℕ} [Fact (Nat.Prime p)]
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hmem_p : ∀ e' : σ →₀ ℕ, Finsupp.weight w e' = m →
      monomial e' (1 : ZMod p) ∈ jacobianIdeal (map (Int.castRingHom (ZMod p)) f)) :
    ∀ e' : σ →₀ ℕ, Finsupp.weight w e' = m →
      monomial e' (1 : K) ∈ jacobianIdeal (map (Int.castRingHom K) f) := by
  classical
  cases nonempty_fintype σ
  let fp : MvPolynomial σ (ZMod p) := map (Int.castRingHom (ZMod p)) f
  let fK : MvPolynomial σ K := map (Int.castRingHom K) f
  let SBm := (Finsupp.finite_of_nat_weight_eq w (fun i ↦ (hw i).ne') m).toFinset
  let SWm := (Finsupp.finite_of_nat_weight_le w (fun i ↦ (hw i).ne') m).toFinset
  let SIm := (Finset.univ ×ˢ SWm).filter fun q ↦ Finsupp.weight w q.2 + (d - w q.1) = m
  let A : Matrix SBm SIm ℤ := fun b q ↦ (monomial q.1.2 (1 : ℤ) * pderiv q.1.1 f).coeff b.1
  let Ap : Matrix SBm SIm (ZMod p) := A.map (Int.castRingHom (ZMod p))
  let AK : Matrix SBm SIm K := A.map (Int.castRingHom K)
  have hfp_hom : fp.IsWeightedHomogeneous w d := isWeightedHomogeneous_map _ hf
  have hfK_hom : fK.IsWeightedHomogeneous w d := isWeightedHomogeneous_map _ hf
  have hAp_surj : Function.Surjective Ap.mulVecLin := by
    intro y
    let P : MvPolynomial σ (ZMod p) := ∑ b : SBm, monomial b.1 (y b)
    have hP_mem : P ∈ RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := ZMod p)) fp :=
      Ideal.sum_mem _ fun b _ ↦ by
        have h1 : (monomial b.1 (1 : ZMod p)) ∈
            RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := ZMod p)) fp :=
          hmem_p b.1 ((Set.Finite.mem_toFinset _).mp b.2)
        rw [← mul_one (y b), ← C_mul_monomial]
        exact Ideal.mul_mem_left _ (C (y b)) h1
    rw [RingTheory.jacobianIdeal_def] at hP_mem
    obtain ⟨h, hsum, hh_wt⟩ := exists_finsupp_sum_mul_eq_weightedHomogeneousComponent
      (r := fun i ↦ pderiv i fp) (e := fun i ↦ d - w i) hfp_hom.pderiv_nat hP_mem m
    have hP_hom : P.IsWeightedHomogeneous w m :=
      IsWeightedHomogeneous.sum _ _ _ fun b _ ↦
        isWeightedHomogeneous_monomial w b.1 _ ((Set.Finite.mem_toFinset _).mp b.2)
    rw [weightedHomogeneousComponent_eq_self hP_hom] at hsum
    refine ⟨fun q ↦ (h q.1.1).coeff q.1.2, ?_⟩
    ext b
    have hb_coeff : P.coeff b.1 = y b := by
      simp only [P, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single b (fun _ _ hne ↦ by simp [Subtype.coe_injective.ne hne])
        (fun hnot ↦ absurd (Finset.mem_univ b) hnot)]
      simp
    rw [← hb_coeff, ← hsum, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    have hcoeff_h : (h.sum fun i q ↦ q * pderiv i fp).coeff b.1 =
        ∑ i : σ, ∑ e ∈ SWm with Finsupp.weight w e + (d - w i) = m,
          (h i).coeff e * (monomial e (1 : ZMod p) * pderiv i fp).coeff b.1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), coeff_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hhi : h i = ∑ e ∈ SWm with Finsupp.weight w e + (d - w i) = m,
          (h i).coeff e • monomial e (1 : ZMod p) := by
        conv_lhs => rw [(h i).as_sum]
        have hsub : (h i).support ⊆ SWm.filter (fun e ↦ Finsupp.weight w e + (d - w i) = m) :=
          fun e he ↦ Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
            (hh_wt i e he ▸ Nat.le_add_right _ _), hh_wt i e he⟩
        rw [Finset.sum_subset hsub (fun e _ hnot ↦ by
          simp only [mem_support_iff, not_not] at hnot; simp [hnot])]
        exact Finset.sum_congr rfl fun e _ ↦ by rw [smul_monomial, smul_eq_mul, mul_one]
      conv_lhs => rw [hhi, Finset.sum_mul, coeff_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [smul_mul_assoc, coeff_smul, smul_eq_mul]
    rw [hcoeff_h]
    have hsum_prod : (∑ i : σ, ∑ e ∈ SWm with Finsupp.weight w e + (d - w i) = m,
        (h i).coeff e * (monomial e (1 : ZMod p) * pderiv i fp).coeff b.1) =
        ∑ q ∈ SIm, (h q.1).coeff q.2 * (monomial q.2 (1 : ZMod p) * pderiv q.1 fp).coeff b.1 := by
      simp only [SIm, Finset.sum_filter]
      rw [← Finset.sum_product']
    rw [hsum_prod, ← Finset.sum_coe_sort SIm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_comm (Ap b q)]
    congr 1
    exact (coeff_map_mul_pderiv (Int.castRingHom (ZMod p)) f q.1.1 q.1.2 b.1).symm
  obtain ⟨g, hg_det⟩ := exists_submatrix_det_ne_zero_of_surjective Ap hAp_surj
  have hZ_det : (A.submatrix id g).det ≠ 0 := fun h0 ↦ by
    have hp_det := (Int.castRingHom (ZMod p)).map_det_submatrix A id g
    rw [h0, map_zero] at hp_det; exact hg_det hp_det.symm
  have hK_det : (AK.submatrix id g).det ≠ 0 := by
    rw [← (Int.castRingHom K).map_det_submatrix A id g]; exact Int.cast_ne_zero.mpr hZ_det
  have hK_surj : Function.Surjective (AK.submatrix id g).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hK_det))
  intro e' he'
  let b₀ : SBm := ⟨e', (Set.Finite.mem_toFinset _).mpr he'⟩
  obtain ⟨v, hv⟩ := hK_surj (Pi.single b₀ (1 : K))
  let Q : MvPolynomial σ K :=
    ∑ b' : SBm, C (v b') * (monomial (g b').1.2 (1 : K) * pderiv (g b').1.1 fK)
  have hQ_mem : Q ∈ RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := K)) fK :=
    Ideal.sum_mem _ fun b' _ ↦ Ideal.mul_mem_left _ (C (v b'))
      (Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ fK _))
  have hQ_hom : Q.IsWeightedHomogeneous w m := by
    refine IsWeightedHomogeneous.sum _ _ _ fun b' _ ↦ ?_
    have hgb := Finset.mem_filter.mp (g b').2
    by_cases hwi : w (g b').1.1 ≤ d
    · have hm_eq : Finsupp.weight w (g b').1.2 + (d - w (g b').1.1) = m := hgb.2
      have h12 := (isWeightedHomogeneous_monomial w (g b').1.2 (1 : K) rfl).mul
        (hfK_hom.pderiv_nat (g b').1.1)
      rw [hm_eq] at h12
      exact h12.C_mul (v b')
    · rw [pderiv_eq_zero_of_lt_weight hfK_hom (Nat.lt_of_not_ge hwi), mul_zero, mul_zero]
      exact isWeightedHomogeneous_zero K w m
  have hQ_eq : Q = monomial e' (1 : K) := by
    ext d'; rw [coeff_monomial]
    by_cases hd' : Finsupp.weight w d' = m
    · let b : SBm := ⟨d', (Set.Finite.mem_toFinset _).mpr hd'⟩
      have hb_row := congrFun hv b
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq] at hb_row
      have hQ_coeff : Q.coeff d' = ∑ b' : SBm, AK b (g b') * v b' := by
        simp only [Q, coeff_sum, coeff_C_mul]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [mul_comm (v b')]; congr 1
        exact coeff_map_mul_pderiv (Int.castRingHom K) f (g b').1.1 (g b').1.2 d'
      rw [hQ_coeff, hb_row]
      by_cases hdb : d' = e'
      · subst hdb; simp [show b = b₀ from Subtype.ext rfl]
      · have hbb : b ≠ b₀ := fun h ↦ hdb (congrArg Subtype.val h)
        simp [hbb, Ne.symm hdb]
    · simp [hQ_hom.coeff_eq_zero d' hd', show e' ≠ d' from fun h ↦ hd' (h ▸ he')]
  exact hQ_eq ▸ hQ_mem

/-- **Coordinate-power isolated-singularity lifting from `ZMod p` to characteristic zero**:
for `f : MvPolynomial σ ℤ` weighted homogeneous of degree `d` with positive weights `w`, if every
coordinate power `(X i) ^ N_i` lies in `jacobianIdeal (map (Int.castRingHom (ZMod p)) f)`, then
both `map (Int.castRingHom (ZMod p)) f` and `map (Int.castRingHom K) f` (for any characteristic-zero
field `K`) have finite Milnor number. -/
theorem hasFiniteMilnorNumber_map_charZero_of_forall_exists_X_pow_mem {σ : Type*} [Finite σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ ℤ}
    (hf : f.IsWeightedHomogeneous w d) (p : ℕ) [Fact (Nat.Prime p)]
    (hpow : ∀ i : σ, ∃ N : ℕ,
      (X i : MvPolynomial σ (ZMod p)) ^ N ∈ jacobianIdeal (map (Int.castRingHom (ZMod p)) f)) :
    HasFiniteMilnorNumber (map (Int.castRingHom (ZMod p)) f) ∧
      ∀ (K : Type*) [Field K] [CharZero K], HasFiniteMilnorNumber (map (Int.castRingHom K) f) := by
  refine ⟨hasFiniteMilnorNumber_of_forall_exists_X_pow_mem hpow, fun K _ _ ↦ ?_⟩
  rcases isEmpty_or_nonempty σ with hemp | hne
  · change RingTheory.HasFiniteMilnorNumber (MvPolynomial.pderiv (R := K)) _
    rw [RingTheory.hasFiniteMilnorNumber_iff_finite]
    have : Module.Finite K (MvPolynomial σ K) :=
      Module.Finite.equiv (MvPolynomial.isEmptyAlgEquiv K σ).symm.toLinearEquiv
    exact Module.Finite.of_surjective
      (mkMilnor (map (Int.castRingHom K) f)).toLinearMap (RingTheory.mkMilnor_surjective _ _)
  · classical
    cases nonempty_fintype σ
    choose N hN using hpow
    let M₀ : ℕ := (∑ i : σ, N i * w i) + 1
    let wMax : ℕ := Finset.univ.sup' Finset.univ_nonempty w
    have hwindow_p : ∀ m, M₀ ≤ m → m < M₀ + wMax → ∀ e' : σ →₀ ℕ, Finsupp.weight w e' = m →
        monomial e' (1 : ZMod p) ∈ jacobianIdeal (map (Int.castRingHom (ZMod p)) f) := by
      intro m hm_ge _ e' he'
      have hex : ∃ i : σ, N i ≤ e' i := by
        by_contra hnot
        push Not at hnot
        have hsum_lt : Finsupp.weight w e' ≤ ∑ i : σ, N i * w i := by
          rw [Finsupp.weight_eq_sum]
          exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (w i) (hnot i).le
        omega
      obtain ⟨i, hi⟩ := hex
      exact monomial_mem_jacobianIdeal_of_X_pow_mem (hN i) hi 1
    have hall_K : ∀ m : ℕ, M₀ ≤ m → ∀ e' : σ →₀ ℕ, Finsupp.weight w e' = m →
        monomial e' (1 : K) ∈ jacobianIdeal (map (Int.castRingHom K) f) := by
      intro m
      induction m using Nat.strong_induction_on with | ind m ih =>
      intro hm e' he'
      by_cases hlt : m < M₀ + wMax
      · exact lift_homogeneous_piece_inclusion hw f hf (hwindow_p m hm hlt) e' he'
      · have he'_ne : e' ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at he'; omega
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp he'_ne
        have hle_single : Finsupp.single i 1 ≤ e' := fun j ↦ by
          by_cases hij : j = i
          · subst hij; simpa using Nat.one_le_iff_ne_zero.mpr hi
          · simp [Finsupp.single_eq_of_ne hij]
        let e'' : σ →₀ ℕ := e' - Finsupp.single i 1
        have he''_add : e'' + Finsupp.single i 1 = e' := tsub_add_cancel_of_le hle_single
        have hwt_eq : Finsupp.weight w e'' + w i = m := by
          rw [← he', ← he''_add, map_add, Finsupp.weight_single, one_smul]
        have hwi_le : w i ≤ wMax := Finset.le_sup' w (Finset.mem_univ i)
        have ih_mem := ih (Finsupp.weight w e'') (by have := hw i; omega) (by omega) e'' rfl
        rw [show monomial e' (1 : K) = X i * monomial e'' (1 : K) by
          rw [X, monomial_mul_monomial, one_mul, add_comm, he''_add]]
        exact Ideal.mul_mem_left _ _ ih_mem
    change RingTheory.HasFiniteMilnorNumber (MvPolynomial.pderiv (R := K)) _
    rw [RingTheory.hasFiniteMilnorNumber_iff_finite]
    let fK := map (Int.castRingHom K) f
    let Slt := (Finsupp.finite_of_nat_weight_lt w (fun i ↦ (hw i).ne') M₀).toFinset
    refine Module.finite_def.mpr
      ⟨Slt.image fun e ↦ mkMilnor fK (monomial e 1), eq_top_iff.mpr fun x _ ↦ ?_⟩
    obtain ⟨P, rfl⟩ := RingTheory.mkMilnor_surjective (MvPolynomial.pderiv (R := K)) fK x
    rw [P.as_sum, map_sum]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    rw [show mkMilnor fK (monomial e (P.coeff e)) = P.coeff e • mkMilnor fK (monomial e (1 : K)) by
      rw [← AlgHom.map_smul_of_tower, smul_monomial, smul_eq_mul, mul_one]]
    refine Submodule.smul_mem _ _ ?_
    by_cases hlt : Finsupp.weight w e < M₀
    · exact Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hlt)))
    · rw [RingTheory.mkMilnor_eq_zero_iff.mpr
        (hall_K (Finsupp.weight w e) (Nat.le_of_not_lt hlt) e rfl)]
      exact Submodule.zero_mem _

/-- **Finite-field Nullstellensatz isolated-singularity lifting**: for `f : MvPolynomial σ ℤ`
weighted homogeneous of degree `d` with positive weights `w` and a prime `p`, if
`MvPolynomial.zeroLocus (AlgebraicClosure (ZMod p))` of
`jacobianIdeal (map (Int.castRingHom (ZMod p)) f)` is contained in `{0}`, then
`map (Int.castRingHom (ZMod p)) f` has finite Milnor number AND `map (Int.castRingHom K) f` has
finite Milnor number over every characteristic-zero field `K`. -/
theorem hasFiniteMilnorNumber_map_charZero_of_zeroLocus_subset_zero {σ : Type*} [Finite σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ ℤ}
    (hf : f.IsWeightedHomogeneous w d) (p : ℕ) [Fact (Nat.Prime p)]
    (hzero : MvPolynomial.zeroLocus (AlgebraicClosure (ZMod p))
      (jacobianIdeal (map (Int.castRingHom (ZMod p)) f)) ⊆ {0}) :
    HasFiniteMilnorNumber (map (Int.castRingHom (ZMod p)) f) ∧
      ∀ (K : Type*) [Field K] [CharZero K], HasFiniteMilnorNumber (map (Int.castRingHom K) f) :=
  hasFiniteMilnorNumber_map_charZero_of_forall_exists_X_pow_mem hw hf p
    fun i ↦ exists_X_pow_mem_of_zeroLocus_subset_zero hzero i

end NullstellensatzLifting

/-! ### 2. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma zmod101_nat_ne_zero (h101 : Fact (Nat.Prime 101)) {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n < 101) : (n : AlgebraicClosure (ZMod 101)) ≠ 0 := by
  have hne : (n : ZMod 101) ≠ 0 := fun h0 ↦ by
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hn2] at hval
    omega
  simpa [map_natCast] using (algebraMap (ZMod 101) (AlgebraicClosure (ZMod 101))).injective.ne hne

/-- Concrete five-variable non-Brieskorn--Pham Calabi--Yau chain witness:
$f = x_0^4 x_1 + x_1^5 + x_2^5 + x_3^5 + x_4^5 \in \mathbb{Z}[x_0, \dots, x_4]$ with weights
$(1, 1, 1, 1, 1)$ and degree $5 = \sum w_i$. Its singular locus over
$\overline{\mathbb{F}_{101}}$ is $\{0\}$, lifting via the Nullstellensatz to finite Milnor
number over $\mathbb{Z}/101\mathbb{Z}$ and $\mathbb{Q}$, with $\dim_{\mathbb{Q}} M(f) = 1024$
(Milnor--Orlik), top graded piece $\dim_{\mathbb{Q}} R(f)_{15} = 1$, even $\mu_0$, and odd
`algebraicCNFormula`. -/
theorem calabiYau_five_var_chain_witness :
    let : Fact (Nat.Prime 101) := ⟨by decide⟩
    let fZ : MvPolynomial (Fin 5) ℤ :=
      X 0 ^ 4 * X 1 + X 1 ^ 5 + X 2 ^ 5 + X 3 ^ 5 + X 4 ^ 5
    let w : Fin 5 → ℕ := ![1, 1, 1, 1, 1]
    let f101 : MvPolynomial (Fin 5) (ZMod 101) := map (Int.castRingHom (ZMod 101)) fZ
    let fQ : MvPolynomial (Fin 5) ℚ := map (Int.castRingHom ℚ) fZ
    HasFiniteMilnorNumber f101 ∧
      HasFiniteMilnorNumber fQ ∧
      Module.finrank ℚ (MilnorAlgebra fQ) = 1024 ∧
      Module.finrank ℚ (weightedJacobianPiece w fQ 15) = 1 ∧
      Even (steenbrinkMuZero ℚ w 5 fQ) ∧
      Odd (algebraicCNFormula ℚ w 5 fQ) := by
  intro hp101 fZ w f101 fQ
  have hw : ∀ i : Fin 5, 0 < w i := fun i ↦ by fin_cases i <;> decide
  have hwd : ∀ i : Fin 5, w i ≤ 5 := fun i ↦ by fin_cases i <;> decide
  have hd : (5 : ℕ) = ∑ i : Fin 5, w i := by decide
  have hfZ : fZ.IsWeightedHomogeneous w 5 := by
    refine ((((((isWeightedHomogeneous_X ℤ w 0).pow 4).mul
      (isWeightedHomogeneous_X ℤ w 1)).add ?_).add ?_).add ?_).add ?_ <;>
      exact (isWeightedHomogeneous_X ℤ w _).pow 5
  have hp_eval : pderiv (0 : Fin 5) f101 = 4 * X 0 ^ 3 * X 1 ∧
      pderiv (1 : Fin 5) f101 = X 0 ^ 4 + 5 * X 1 ^ 4 ∧
      pderiv (2 : Fin 5) f101 = 5 * X 2 ^ 4 ∧
      pderiv (3 : Fin 5) f101 = 5 * X 3 ^ 4 ∧
      pderiv (4 : Fin 5) f101 = 5 * X 4 ^ 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · simp only [f101, fZ, map_add, map_mul, map_pow, map_X, pderiv_mul, pderiv_pow,
          pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 5) ≠ 1),
          pderiv_X_of_ne (by decide : (0 : Fin 5) ≠ 2),
          pderiv_X_of_ne (by decide : (0 : Fin 5) ≠ 3),
          pderiv_X_of_ne (by decide : (0 : Fin 5) ≠ 4),
          pderiv_X_of_ne (by decide : (1 : Fin 5) ≠ 0),
          pderiv_X_of_ne (by decide : (1 : Fin 5) ≠ 2),
          pderiv_X_of_ne (by decide : (1 : Fin 5) ≠ 3),
          pderiv_X_of_ne (by decide : (1 : Fin 5) ≠ 4),
          pderiv_X_of_ne (by decide : (2 : Fin 5) ≠ 0),
          pderiv_X_of_ne (by decide : (2 : Fin 5) ≠ 1),
          pderiv_X_of_ne (by decide : (2 : Fin 5) ≠ 3),
          pderiv_X_of_ne (by decide : (2 : Fin 5) ≠ 4),
          pderiv_X_of_ne (by decide : (3 : Fin 5) ≠ 0),
          pderiv_X_of_ne (by decide : (3 : Fin 5) ≠ 1),
          pderiv_X_of_ne (by decide : (3 : Fin 5) ≠ 2),
          pderiv_X_of_ne (by decide : (3 : Fin 5) ≠ 4),
          pderiv_X_of_ne (by decide : (4 : Fin 5) ≠ 0),
          pderiv_X_of_ne (by decide : (4 : Fin 5) ≠ 1),
          pderiv_X_of_ne (by decide : (4 : Fin 5) ≠ 2),
          pderiv_X_of_ne (by decide : (4 : Fin 5) ≠ 3)]
        ring
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := hp_eval
  have hzero : MvPolynomial.zeroLocus (AlgebraicClosure (ZMod 101)) (jacobianIdeal f101) ⊆ {0} := by
    intro x hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx
    have h4ne : (4 : AlgebraicClosure (ZMod 101)) ≠ 0 :=
      zmod101_nat_ne_zero hp101 (by decide) (by decide)
    have h5ne : (5 : AlgebraicClosure (ZMod 101)) ≠ 0 :=
      zmod101_nat_ne_zero hp101 (by decide) (by decide)
    have h0 : 4 * x 0 ^ 3 * x 1 = 0 := by
      simpa [hp0] using hx _ (RingTheory.derivation_mem_jacobianIdeal _ f101 0)
    have h1 : x 0 ^ 4 + 5 * x 1 ^ 4 = 0 := by
      simpa [hp1] using hx _ (RingTheory.derivation_mem_jacobianIdeal _ f101 1)
    have h2 : 5 * x 2 ^ 4 = 0 := by
      simpa [hp2] using hx _ (RingTheory.derivation_mem_jacobianIdeal _ f101 2)
    have h3 : 5 * x 3 ^ 4 = 0 := by
      simpa [hp3] using hx _ (RingTheory.derivation_mem_jacobianIdeal _ f101 3)
    have h4 : 5 * x 4 ^ 4 = 0 := by
      simpa [hp4] using hx _ (RingTheory.derivation_mem_jacobianIdeal _ f101 4)
    have hx2 : x 2 = 0 :=
      (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp ((mul_eq_zero.mp h2).resolve_left h5ne)
    have hx3 : x 3 = 0 :=
      (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp ((mul_eq_zero.mp h3).resolve_left h5ne)
    have hx4 : x 4 = 0 :=
      (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp ((mul_eq_zero.mp h4).resolve_left h5ne)
    have hx01 : x 0 = 0 ∧ x 1 = 0 := by
      have hprod : x 0 ^ 3 * x 1 = 0 :=
        (mul_eq_zero.mp (by simpa [mul_assoc] using h0)).resolve_left h4ne
      rcases mul_eq_zero.mp hprod with hx0p | hx1
      · have hx0 : x 0 = 0 := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hx0p
        rw [hx0, zero_pow (by decide), zero_add] at h1
        exact ⟨hx0,
          (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp ((mul_eq_zero.mp h1).resolve_left h5ne)⟩
      · rw [hx1, zero_pow (by decide), mul_zero, add_zero] at h1
        exact ⟨(pow_eq_zero_iff (by decide : 4 ≠ 0)).mp h1, hx1⟩
    rw [Set.mem_singleton_iff]; ext i
    fin_cases i <;> simp [hx01.1, hx01.2, hx2, hx3, hx4]
  obtain ⟨hfin101, hfinAll⟩ :=
    hasFiniteMilnorNumber_map_charZero_of_zeroLocus_subset_zero hw hfZ 101 hzero
  have hfinQ := hfinAll ℚ
  have hfQ : fQ.IsWeightedHomogeneous w 5 := isWeightedHomogeneous_map _ hfZ
  have hmilnorOrlik := finrank_milnorAlgebra_eq_prod_div_sub_one ℚ hw hwd hfQ hfinQ
  rw [Fin.prod_univ_five] at hmilnorOrlik
  norm_num [w] at hmilnorOrlik
  have hfinrank : Module.finrank ℚ (MilnorAlgebra fQ) = 1024 := by exact_mod_cast hmilnorOrlik
  have htop : Module.finrank ℚ (weightedJacobianPiece w fQ 15) = 1 := by
    simpa using finrank_weightedJacobianPiece_calabiYau_top (Fintype.card_fin 5) hw hd hfQ hfinQ
  exact ⟨hfin101, hfinQ, hfinrank, htop,
    even_steenbrinkMuZero ℚ (Fintype.card_fin 5) hw (by decide) hwd hfQ hfinQ,
    odd_algebraicCNFormula ℚ (Fintype.card_fin 5) hw (by decide) hwd hfQ hfinQ⟩

/-- Sharpness counterexample for the five-variable hypothesis in Steenbrink parity: in `4`
variables (`Fin 4`), `brieskornPham ![2, 2, 2, 2]` with weights `![1, 1, 1, 1]` and degree `2`
has finite Milnor number, yet `steenbrinkMuZero = 1` (odd) and `algebraicCNFormula = 2` (even). -/
theorem steenbrink_four_var_sharpness_witness :
    let w : Fin 4 → ℕ := ![1, 1, 1, 1]
    let f : MvPolynomial (Fin 4) ℚ := brieskornPham ![2, 2, 2, 2]
    HasFiniteMilnorNumber f ∧
      steenbrinkMuZero ℚ w 2 f = 1 ∧
      ¬ Even (steenbrinkMuZero ℚ w 2 f) ∧
      algebraicCNFormula ℚ w 2 f = 2 ∧
      ¬ Odd (algebraicCNFormula ℚ w 2 f) := by
  intro w f
  have ha₀ : ∀ i : Fin 4, ((![2, 2, 2, 2] i : ℕ) : ℚ) ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
  have hfin : HasFiniteMilnorNumber f := by
    rw [hasFiniteMilnorNumber_def, milnorNumber_brieskornPham ![2, 2, 2, 2] ha₀]
    norm_num [Fin.prod_univ_four]
    exact ENat.natCast_lt_top 1
  have hw : ∀ i : Fin 4, 0 < w i := fun i ↦ by fin_cases i <;> decide
  have hwd : ∀ i : Fin 4, w i ≤ 2 := fun i ↦ by fin_cases i <;> decide
  have hf : f.IsWeightedHomogeneous w 2 := by
    dsimp only [f]; rw [brieskornPham_def]
    refine IsWeightedHomogeneous.sum _ _ _ fun i _ ↦ ?_
    have hexp : (![2, 2, 2, 2] : Fin 4 → ℕ) i = 2 := by fin_cases i <;> rfl
    have hi : (2 : ℕ) = 2 • w i := by fin_cases i <;> decide
    rw [hexp]; conv_rhs => rw [hi]
    exact (isWeightedHomogeneous_X ℚ w i).pow 2
  have hD : Fintype.card (Fin 4) * 2 - 2 * ∑ i : Fin 4, w i = 0 := by decide
  have hfinrank : Module.finrank ℚ (MilnorAlgebra f) = 1 := by
    have hmo := finrank_milnorAlgebra_eq_prod_div_sub_one ℚ hw hwd hf hfin
    rw [Fin.prod_univ_four] at hmo
    norm_num [w] at hmo
    exact_mod_cast hmo
  have hpiece0 : Module.finrank ℚ (weightedJacobianPiece w f 0) = 1 := by
    have hsum := finrank_milnorAlgebra_eq_sum_weightedJacobianPiece hw hwd hf hfin
    rw [hD, Finset.sum_range_one, hfinrank] at hsum
    exact hsum.symm
  have hdeg0 : (steenbrinkSpectralDeg w 2 0).den = 1 := by
    rw [steenbrinkSpectralDeg_den_eq_one_iff w (by decide)]; decide
  have hmu0 : steenbrinkMuZero ℚ w 2 f = 1 := by
    rw [steenbrinkMuZero_def, hD, Finset.sum_range_one, ite_eq_left hdeg0, hpiece0]
  have hmup : steenbrinkMuPlus ℚ w 2 f = 0 := by
    rw [steenbrinkMuPlus_def, hD, Finset.sum_range_one, ite_eq_right (fun h ↦ h.1 hdeg0)]
  have hmum : steenbrinkMuMinus ℚ w 2 f = 0 := by
    rw [steenbrinkMuMinus_def, hD, Finset.sum_range_one, ite_eq_right (fun h ↦ h.1 hdeg0)]
  have hcn : algebraicCNFormula ℚ w 2 f = 2 := by
    rw [algebraicCNFormula_def, hfinrank, hmup, hmum]; norm_num
  refine ⟨hfin, hmu0, ?_, hcn, ?_⟩
  · rw [hmu0]; decide
  · rw [hcn]; intro ⟨r, hr⟩; omega

end Witnesses

end MvPolynomial
