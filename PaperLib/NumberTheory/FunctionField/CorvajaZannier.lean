module

public import PaperLib.NumberTheory.FunctionField.ShiftedUnitGcd

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity
import TauCeti.FieldTheory.FunctionField.Differential.Independence
import TauCeti.FieldTheory.FunctionField.Differential.Wronskian
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Place.Filtration

/-!
# Corvaja–Zannier Bounds on Shifted-Unit GCDs and Subgroup Points on Plane Curves

This module proves Theorem 2 of Corvaja and Zannier (2013, *J. Eur. Math. Soc.* **15**(5),
1655–1676) under standard Lean axioms, bounding the degree of the greatest common zero divisor
`(1 - u)₀ ⊓ (1 - v)₀` of two multiplicatively independent non-`p`-th-power units in a
one-dimensional algebraic function field over an algebraically closed field of prime
characteristic `p`, together with its unconditional Frobenius-descent and plane-curve subgroup
corollaries.

The proof reduces along the finite separable extension `F / k⟮u, v⟯` via the Hurwitz genus formula
and tame different divisor, establishes `k`-linear independence of rectangular monomials `u^i v^j`
below the minimal polynomial degree `[k⟮u, v⟯ : k⟮u⟯]`, upgrades `k`-linear independence to
`F ^ p`-linear independence via Frobenius pole congruence when `(a - 1) H(u) + (b - 1) H(v) < p`,
and compares local order-filtration Wronskian bounds on `{u^i v^j - 1 : (i, j) ≠ (0, 0)}` against
the canonical divisor and the product formula.

## Main declarations

* `TauCeti.corvajaZannier_gcd_bound`: Corvaja–Zannier GCD bound for non-`p`-th-power units
  (Corvaja–Zannier 2013, Theorem 2).
* `TauCeti.corvajaZannier_gcd_bound_of_mulIndep`: Corvaja–Zannier GCD bound without non-`p`-th-power
  hypotheses via the Frobenius height factorization `H(w ^ p) = p * H(w)`.
* `TauCeti.card_places_valuation_sub_lt_one_le`: bound on places where multiplicatively independent
  units specialize to roots of unity of orders dividing `m` and `n`.
* `TauCeti.card_torusSubgroupZeros_le`: general upper bound on `|(L × H) ∩ C|` for any plane curve
  `φ(x, y) = 0` over a finite field `E` of characteristic `p` that is irreducible over `Ē` with
  multiplicatively independent coordinate functions modulo `Ēˣ` (explicitly retaining both
  coordinate-projection degrees `H_{F/K}(x) = [F : K(x)]` and `H_{F/K}(y) = [F : K(y)]`).

Elementary bounds (`deg((1 - u)₀ ⊓ (1 - v)₀) ≤ min(H(u), H(v))`, `|S| ≥ 3`, `χ ≥ 1`) and
three hypothesis-sharpness counterexamples (`exists_mulDep_counterexample_corvajaZannier`,
`exists_posChar_linear_term_sharp_ratFunc`, `exists_curve_subgroup_omitting_degrees_counterexample`)
are proved in `PaperLib.NumberTheory.FunctionField.ShiftedUnitGcd`.
-/

public section

open scoped IntermediateField Polynomial
open KaehlerDifferential

namespace TauCeti

open AlgebraicGeometry

section PrivateHelpers

private lemma exists_basis_mem_submodules {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {N : ℕ} (hdim : Module.finrank K V = N)
    (U : Fin N → Submodule K V) (hU : ∀ j : Fin N, N - j.1 ≤ Module.finrank K (U j)) :
    ∃ b : Module.Basis (Fin N) K V, ∀ j : Fin N, b j ∈ U j := by
  classical
  have hstep : ∀ (m : ℕ) (hm : m ≤ N), ∃ w : Fin m → V,
      LinearIndependent K w ∧ ∀ i : Fin m, w i ∈ U ⟨N - 1 - i.1, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      exact fun _ ↦ ⟨Fin.elim0, linearIndependent_empty_type, fun i ↦ i.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨w, hw_li, hw_mem⟩ := ih (by omega)
      let S : Submodule K V := Submodule.span K (Set.range w)
      have hS_dim : Module.finrank K S = m := by
        rw [finrank_span_eq_card hw_li, Fintype.card_fin]
      let j : Fin N := ⟨N - 1 - m, by omega⟩
      have hj_dim : m + 1 ≤ Module.finrank K (U j) := by
        have h1 := hU j
        have h2 : j.1 = N - 1 - m := rfl
        omega
      have hnot_le : ¬ U j ≤ S := fun hle ↦ by
        have := Submodule.finrank_mono hle; omega
      obtain ⟨x, hxU, hxS⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
      refine ⟨Fin.snoc w x, Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_, fun i ↦ ?_⟩
      · rw [Fin.sum_univ_castSucc, Fin.snoc_last] at hg
        simp only [Fin.snoc_castSucc] at hg
        have hglast : g (Fin.last m) = 0 := by
          by_contra hne
          apply hxS
          have hxeq : x = -((g (Fin.last m))⁻¹ • ∑ i₀ : Fin m, g i₀.castSucc • w i₀) := by
            have h1 : (g (Fin.last m))⁻¹ • (g (Fin.last m) • x) =
                (g (Fin.last m))⁻¹ • (-∑ i₀ : Fin m, g i₀.castSucc • w i₀) :=
              congrArg ((g (Fin.last m))⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
            rwa [inv_smul_smul₀ hne, smul_neg] at h1
          rw [hxeq]
          exact neg_mem (Submodule.smul_mem _ _
            (sum_mem fun i₀ _ ↦ Submodule.smul_mem _ _
              (Submodule.subset_span (Set.mem_range_self i₀))))
        rw [hglast, zero_smul, add_zero] at hg
        refine Fin.lastCases hglast (fun i₀ ↦ ?_) i
        exact Fintype.linearIndependent_iff.mp hw_li (fun i₀ ↦ g i₀.castSucc) hg i₀
      · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
        · simpa only [Fin.snoc_last, Fin.val_last] using hxU
        · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hw_mem i₀
  obtain ⟨w, hw_li, hw_mem⟩ := hstep N le_rfl
  let v : Fin N → V := fun j ↦ w j.rev
  have hv_li : LinearIndependent K v := hw_li.comp Fin.rev Fin.rev_injective
  let b : Module.Basis (Fin N) K V :=
    basisOfLinearIndependentOfCardEqFinrank' v hv_li (by rw [Fintype.card_fin, hdim])
  refine ⟨b, fun j ↦ ?_⟩
  have hm := hw_mem j.rev
  rw [show b j = w j.rev from congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v _ _) j]
  convert hm using 2
  ext
  simp only [Fin.val_rev]
  omega

private lemma wronskian_basis_mem_filtration_of_basis {k F : Type*} [Field k] [Field F]
    [Algebra k F] {P : Place k F} {t : F} (ht : P.ord t = 1) (htr : Transcendental k t)
    [Algebra.IsSeparable k⟮t⟯ F] [Algebra.IsSeparable k P.ResidueField]
    {V₁ : Submodule k F} {N : ℕ} (b₀ b₁ : Module.Basis (Fin N) k V₁)
    {m : Fin N → ℤ} (hm : ∀ s : Fin N, (b₁ s : F) ∈ P.filtration (m s)) :
    (derivativeOfSeparating htr).wronskian (fun s ↦ (b₀ s : F)) ∈
      P.filtration (∑ s, m s - (N * (N - 1) / 2 : ℕ)) := by
  let A : Matrix (Fin N) (Fin N) k := Matrix.of fun i j ↦ b₁.repr (b₀ j) i
  have hsum : (fun j : Fin N ↦ (b₀ j : F)) = fun j ↦ ∑ i : Fin N, A i j • (b₁ i : F) := by
    funext j
    have h := congrArg Subtype.val (b₁.sum_repr (b₀ j))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    simpa only [A, Matrix.of_apply] using h.symm
  rw [hsum, Derivation.wronskian_sum_smul, mul_comm _ (algebraMap k F A.det), ← Algebra.smul_def]
  exact Submodule.smul_mem _ A.det (P.wronskian_derivativeOfSeparating_mem_filtration ht htr hm)

private lemma linearIndependent_monomials_of_adjoin_eq_top {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {u v : Fˣ}
    (hu_tr : Transcendental k (u : F)) (hgen : k⟮(u : F), (v : F)⟯ = ⊤)
    {a b : ℕ} (hb : b ≤ functionFieldHeight hF (u : F)) :
    LinearIndependent k (fun idx : Fin a × Fin b ↦ (u : F) ^ idx.1.1 * (v : F) ^ idx.2.1) := by
  have : FiniteDimensional k⟮(u : F)⟯ F := hF.finiteDimensional_adjoin hu_tr
  have hv_int : IsIntegral k⟮(u : F)⟯ (v : F) := Algebra.IsIntegral.isIntegral (v : F)
  have htop : k⟮(u : F)⟯⟮(v : F)⟯ = ⊤ := IntermediateField.restrictScalars_injective k <| by
    rw [IntermediateField.adjoin_simple_adjoin_simple, hgen, IntermediateField.restrictScalars_top]
  have hfin_eq : Module.finrank k⟮(u : F)⟯ F = (minpoly k⟮(u : F)⟯ (v : F)).natDegree := by
    rw [← IntermediateField.adjoin.finrank hv_int]
    exact (((IntermediateField.equivOfEq htop).trans
      IntermediateField.topEquiv).toLinearEquiv).symm.finrank_eq
  have hb_deg : b ≤ (minpoly k⟮(u : F)⟯ (v : F)).natDegree := by
    rwa [functionFieldHeight_eq_finrank_adjoin hF hu_tr, hfin_eq] at hb
  refine Fintype.linearIndependent_iff.mpr fun c hc ⟨i₀, j₀⟩ ↦ ?_
  let u' : k⟮(u : F)⟯ := IntermediateField.AdjoinSimple.gen k (u : F)
  let q : Fin b → k⟮(u : F)⟯ := fun j ↦
    ∑ i : Fin a, algebraMap k k⟮(u : F)⟯ (c (i, j)) * u' ^ i.1
  have hq_map : ∀ j : Fin b,
      algebraMap k⟮(u : F)⟯ F (q j) = ∑ i : Fin a, c (i, j) • (u : F) ^ i.1 := fun j ↦ by
    simp only [q, map_sum, map_mul, map_pow, ← IsScalarTower.algebraMap_apply k k⟮(u : F)⟯ F,
      Algebra.smul_def]
    rfl
  let P : k⟮(u : F)⟯[X] := ∑ j : Fin b, Polynomial.C (q j) * Polynomial.X ^ j.1
  have hP_eval : Polynomial.aeval (v : F) P = 0 := by
    simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hq_map,
      Finset.sum_mul, smul_mul_assoc]
    rwa [Finset.sum_comm, ← Fintype.sum_prod_type']
  have hP_zero : P = 0 := by
    by_contra hP_ne
    have hdvd : minpoly k⟮(u : F)⟯ (v : F) ∣ P := minpoly.dvd k⟮(u : F)⟯ (v : F) hP_eval
    have hdeg_le : (minpoly k⟮(u : F)⟯ (v : F)).natDegree ≤ P.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hP_ne
    have hP_lt : P.natDegree < b := by
      have hpos : 0 < b := j₀.pos
      have hle : P.natDegree ≤ b - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
          (Polynomial.natDegree_C_mul_X_pow_le (q j) j.1).trans (by omega)
      omega
    omega
  have hqj0 : q j₀ = 0 := by
    have hcoeff := congrArg (·.coeff j₀.1) hP_zero
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single j₀
      (fun j _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hne)
      (fun h ↦ (h (Finset.mem_univ j₀)).elim),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoeff
    exact hcoeff
  let r : k[X] := ∑ i : Fin a, Polynomial.C (c (i, j₀)) * Polynomial.X ^ i.1
  have hr_eval : Polynomial.aeval (u : F) r = 0 := by
    simp only [r, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      ← Algebra.smul_def]
    rw [← hq_map j₀, hqj0, map_zero]
  have hr_zero : r = 0 := by
    by_contra hr_ne
    exact hu_tr ⟨r, hr_ne, hr_eval⟩
  have hrcoeff := congrArg (·.coeff i₀.1) hr_zero
  simp only [r, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hrcoeff
  rwa [Finset.sum_eq_single i₀
    (fun i _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hne)
    (fun h ↦ (h (Finset.mem_univ i₀)).elim),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hrcoeff

private lemma linearIndependent_frobenius_of_linearIndependent {k F : Type*} [Field k]
    [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [Field F] [CharP F p] [Algebra k F]
    (hF : IsFunctionField k F) {u v : Fˣ} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hli_k : LinearIndependent k
      (fun idx : Fin a × Fin b ↦ (u : F) ^ idx.1.1 * (v : F) ^ idx.2.1))
    (hht : (a - 1) * functionFieldHeight hF (u : F) +
      (b - 1) * functionFieldHeight hF (v : F) < p) :
    LinearIndependent (frobenius F p).fieldRange
      (fun idx : Fin a × Fin b ↦ (u : F) ^ idx.1.1 * (v : F) ^ idx.2.1) := by
  classical
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  set f : Fin a × Fin b → F := fun idx ↦ (u : F) ^ idx.1.1 * (v : F) ^ idx.2.1
  set K_p : Subfield F := (frobenius F p).fieldRange
  by_contra hnot_li
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨g0, hsum0, idx₀, hg0_ne⟩ := hnot_li
  let g : Fin a × Fin b → K_p := fun idx ↦ g0 idx * (g0 idx₀)⁻¹
  have hg_idx₀ : g idx₀ = 1 := mul_inv_cancel₀ hg0_ne
  have hg_sum : ∑ idx : Fin a × Fin b, (g idx : F) * f idx = 0 := by
    have h1 : ∑ idx : Fin a × Fin b, (g0 idx : F) * f idx = 0 := hsum0
    calc ∑ idx, (g idx : F) * f idx
        = ((g0 idx₀)⁻¹ : K_p) * ∑ idx, (g0 idx : F) * f idx := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          simp only [g, Subfield.coe_mul]; ring
      _ = 0 := by rw [h1, mul_zero]
  let c : Fin a × Fin b → F := fun idx ↦
    if idx = idx₀ then 1 else (g idx).2.choose
  have hc_pow : ∀ idx, (c idx) ^ p = (g idx : F) := fun idx ↦ by
    dsimp only [c]
    split_ifs with h
    · subst h; rw [one_pow, hg_idx₀, OneMemClass.coe_one]
    · exact (g idx).2.choose_spec
  have hc_idx₀ : c idx₀ = 1 := by simp only [c, ↓reduceIte]
  have hexists_not_const : ∃ idx₁, c idx₁ ∉ Set.range (algebraMap k F) := by
    by_contra! hall
    choose α hα using hall
    have hrel : ∑ idx : Fin a × Fin b, (α idx ^ p) • f idx = 0 := by
      simpa only [Algebra.smul_def, map_pow, hα, hc_pow] using hg_sum
    have h0 := Fintype.linearIndependent_iff.mp hli_k (fun idx ↦ α idx ^ p) hrel idx₀
    have hc0 : (c idx₀) ^ p = 0 := by rw [← hα idx₀, ← map_pow, h0, map_zero]
    rw [hc_idx₀, one_pow] at hc0
    exact one_ne_zero hc0
  obtain ⟨idx₁, hnot_const⟩ := hexists_not_const
  have hc₁_tr : Transcendental k (c idx₁) := by
    rwa [Transcendental, hF.isAlgebraic_iff_mem_range_algebraMap hF hex]
  obtain ⟨P, hP_neg⟩ := Place.exists_ord_neg hF hc₁_tr
  have hP_deg : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  let S_ne : Finset (Fin a × Fin b) := Finset.univ.filter fun idx ↦ c idx ≠ 0
  have hidx₁_mem : idx₁ ∈ S_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁_tr.ne_zero⟩
  obtain ⟨idx₂, hidx₂_mem, hidx₂_min⟩ :=
    S_ne.exists_min_image (fun idx ↦ P.ord (c idx)) ⟨idx₁, hidx₁_mem⟩
  set m : ℤ := P.ord (c idx₂)
  have hm_neg : m < 0 := (hidx₂_min idx₁ hidx₁_mem).trans_lt hP_neg
  obtain ⟨t, ht, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  have ht_ne : t ≠ 0 := fun h0 ↦ by simp [h0] at ht
  let d : Fin a × Fin b → F := fun idx ↦ t ^ (-m) * c idx
  have hd_int : ∀ idx, d idx ∈ P.integers := fun idx ↦ by
    dsimp only [d]
    rcases eq_or_ne (c idx) 0 with hc0 | hc_ne
    · simp [hc0]
    · rw [P.mem_integers_iff_ord_nonneg, P.ord_mul (zpow_ne_zero _ ht_ne) hc_ne, P.ord_zpow, ht]
      have hmin := hidx₂_min idx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_ne⟩)
      dsimp only [m] at hmin ⊢
      omega
  have hd₂_ord : P.ord (d idx₂) = 0 := by
    have hc₂_ne : c idx₂ ≠ 0 := (Finset.mem_filter.mp hidx₂_mem).2
    rw [P.ord_mul (zpow_ne_zero _ ht_ne) hc₂_ne, P.ord_zpow, ht]
    dsimp only [m]; ring
  have hres_bij : Function.Bijective (algebraMap k P.ResidueField) := by
    rw [← Algebra.finrank_eq_one_iff_bijective_algebraMap, ← P.degree_eq_finrank]
    exact hP_deg
  choose α hα using fun idx ↦
    hres_bij.2 (IsLocalRing.residue P.integers ⟨d idx, hd_int idx⟩)
  have hsub_mem : ∀ idx, d idx - algebraMap k F (α idx) ∈ P.filtration 1 := fun idx ↦ by
    have hres_eq : IsLocalRing.residue P.integers ⟨d idx, hd_int idx⟩ =
        IsLocalRing.residue P.integers ⟨algebraMap k F (α idx), P.algebraMap_mem_integers _⟩ :=
      (hα idx).symm
    exact (P.residue_eq_iff_sub_mem_filtration_one).mp hres_eq
  have hα₂_ne : α idx₂ ≠ 0 := fun h0 ↦ by
    have hm1 := hsub_mem idx₂
    rw [h0, map_zero, sub_zero] at hm1
    have hd₂_ne : d idx₂ ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ ht_ne) (Finset.mem_filter.mp hidx₂_mem).2
    have hle := (P.mem_filtration_iff_le_ord hd₂_ne).mp hm1
    omega
  let r : Fin a × Fin b → F := fun idx ↦ d idx - algebraMap k F (α idx)
  have hd_pow : ∀ idx, (d idx) ^ p = algebraMap k F (α idx ^ p) + (r idx) ^ p := fun idx ↦ by
    have heq : d idx = algebraMap k F (α idx) + r idx := by dsimp only [r]; ring
    rw [heq, add_pow_char, map_pow]
  have hr_pow_mem : ∀ idx, (r idx) ^ p ∈ P.filtration (p : ℤ) := fun idx ↦ by
    have hprod := P.prod_mem_filtration (Finset.range p) (a := fun _ ↦ (1 : ℤ))
      (z := fun _ ↦ r idx) (fun _ _ ↦ hsub_mem idx)
    simpa only [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] using hprod
  let ψ : F := ∑ idx : Fin a × Fin b, (α idx ^ p) • f idx
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    have h0' := Fintype.linearIndependent_iff.mp hli_k (fun idx ↦ α idx ^ p) h0 idx₂
    exact pow_ne_zero p hα₂_ne h0'
  have hf_pole : ∀ (Q : Place k F) (idx : Fin a × Fin b),
      f idx ∈ Q.filtration
        (-((a - 1 : ℕ) : ℤ) * (Divisor.poles hF u).coeff Q -
          ((b - 1 : ℕ) : ℤ) * (Divisor.poles hF v).coeff Q) := fun Q idx ↦ by
    have hf_ne : f idx ≠ 0 := mul_ne_zero (pow_ne_zero _ u.ne_zero) (pow_ne_zero _ v.ne_zero)
    rw [Q.mem_filtration_iff_le_ord hf_ne,
      Q.ord_mul (pow_ne_zero _ u.ne_zero) (pow_ne_zero _ v.ne_zero),
      Q.ord_pow, Q.ord_pow, Divisor.coeff_poles, Divisor.coeff_poles]
    have hi : (idx.1.1 : ℤ) ≤ ((a - 1 : ℕ) : ℤ) := by have := idx.1.2; omega
    have hj : (idx.2.1 : ℤ) ≤ ((b - 1 : ℕ) : ℤ) := by have := idx.2.2; omega
    have hu_ge : -((-Q.ord (u : F)) ⊔ 0) ≤ Q.ord (u : F) := by omega
    have hv_ge : -((-Q.ord (v : F)) ⊔ 0) ≤ Q.ord (v : F) := by omega
    have hu_nonneg : 0 ≤ (-Q.ord (u : F)) ⊔ 0 := le_max_right _ _
    have hv_nonneg : 0 ≤ (-Q.ord (v : F)) ⊔ 0 := le_max_right _ _
    nlinarith [Int.natCast_nonneg idx.1.1, Int.natCast_nonneg idx.2.1]
  have hψ_eq_neg : ψ = -∑ idx : Fin a × Fin b, (r idx) ^ p * f idx := by
    have hsum_d : ∑ idx : Fin a × Fin b, (d idx) ^ p * f idx = 0 := by
      calc ∑ idx, (d idx) ^ p * f idx
          = (t ^ (-m)) ^ p * ∑ idx, (g idx : F) * f idx := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            dsimp only [d]
            rw [← hc_pow idx, mul_pow, mul_assoc]
        _ = 0 := by rw [hg_sum, mul_zero]
    simp_rw [hd_pow, add_mul, Finset.sum_add_distrib] at hsum_d
    have hψ_def : ψ = ∑ idx : Fin a × Fin b, algebraMap k F (α idx ^ p) * f idx := by
      simp only [ψ, Algebra.smul_def]
    rw [← hψ_def] at hsum_d
    exact eq_neg_of_add_eq_zero_left hsum_d
  have hψ_P : (p : ℤ) - ((a - 1 : ℕ) : ℤ) * (Divisor.poles hF u).coeff P -
      ((b - 1 : ℕ) : ℤ) * (Divisor.poles hF v).coeff P ≤ P.ord ψ := by
    rw [← P.mem_filtration_iff_le_ord hψ_ne, hψ_eq_neg]
    refine neg_mem (Submodule.sum_mem _ fun idx _ ↦ ?_)
    have hm := P.mul_mem_filtration (hr_pow_mem idx) (hf_pole P idx)
    convert hm using 2; ring
  have hψ_Q : ∀ Q : Place k F,
      -((a - 1 : ℕ) : ℤ) * (Divisor.poles hF u).coeff Q -
        ((b - 1 : ℕ) : ℤ) * (Divisor.poles hF v).coeff Q ≤ Q.ord ψ := fun Q ↦ by
    rw [← Q.mem_filtration_iff_le_ord hψ_ne]
    exact Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _ (hf_pole Q idx)
  let ψu : Fˣ := Units.mk0 ψ hψ_ne
  have hdiv_le : (p : ℤ) • WeilDivisor.ofPoint P -
      ((a - 1 : ℕ) : ℤ) • Divisor.poles hF u -
      ((b - 1 : ℕ) : ℤ) • Divisor.poles hF v ≤ Divisor.principal hF ψu := by
    refine WeilDivisor.le_iff.mpr fun Q ↦ ?_
    simp only [ψu, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, Divisor.coeff_principal,
      Units.val_mk0]
    by_cases hQP : Q = P
    · subst hQP
      rw [WeilDivisor.coeff_ofPoint_self]
      linarith
    · rw [WeilDivisor.coeff_ofPoint_of_ne hQP]
      have := hψ_Q Q
      linarith
  have hdeg_le := Divisor.degree_le_of_le hdiv_le
  rw [Divisor.degree_sub, Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_zsmul,
    Divisor.degree_zsmul, Divisor.degree_ofPoint, hP_deg, Divisor.degree_principal,
    ← natCast_functionFieldHeight_units_eq_degree_poles hF u,
    ← natCast_functionFieldHeight_units_eq_degree_poles hF v] at hdeg_le
  omega

private lemma wronskian_gcd_bound_of_linearIndependent_frobenius {k F : Type*} [Field k]
    [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] [Field F] [CharP F p] [Algebra k F]
    (hF : IsFunctionField k F) {u v : Fˣ} (hind : IsMulIndepModConstants k F u v)
    (hdu : KaehlerDifferential.D k F (u : F) ≠ 0) {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hli_Fp : LinearIndependent (frobenius F p).fieldRange
      (fun idx : Fin a × Fin b ↦ (u : F) ^ idx.1.1 * (v : F) ^ idx.2.1)) :
    ((a * b - 1 : ℕ) : ℤ) *
        Divisor.degree (shiftedUnitGcdDivisor hF hind.one_sub_left_ne_zero
          hind.one_sub_right_ne_zero) ≤
      ((a - 1 : ℕ) : ℤ) * (functionFieldHeight hF (u : F) : ℤ) +
        ((b - 1 : ℕ) : ℤ) * (functionFieldHeight hF (v : F) : ℤ) +
        (((a * b - 1) * (a * b - 2) / 2 : ℕ) : ℤ) * unitPairEulerChar hF u v := by
  classical
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  have hk_frob : ∀ c : k, algebraMap k F c ∈ (frobenius F p).fieldRange := fun c ↦ by
    obtain ⟨d, rfl⟩ := surjective_frobenius k p c
    exact ⟨algebraMap k F d, (RingHom.map_frobenius (algebraMap k F) p d).symm⟩
  let K_p : IntermediateField k F := (frobenius F p).fieldRange.toIntermediateField hk_frob
  set N : ℕ := a * b - 1 with hN_def
  have hN_add : N + 1 = a * b := by have : 4 ≤ a * b := Nat.mul_le_mul ha hb; omega
  set f : Fin a × Fin b → F := fun idx ↦ (u : F) ^ idx.1.1 * (v : F) ^ idx.2.1
  let zeroIdx : Fin a × Fin b := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hf_zero : f zeroIdx = 1 := by simp [f, zeroIdx]
  have hli_Kp : LinearIndependent K_p f := hli_Fp
  have hli_k : LinearIndependent k f := by
    refine Fintype.linearIndependent_iff.mpr fun c hc idx ↦ ?_
    have hc' : ∑ i, (algebraMap k K_p (c i)) • f i = 0 := by
      simpa only [IsScalarTower.algebraMap_smul] using hc
    have h0 := Fintype.linearIndependent_iff.mp hli_Kp _ hc' idx
    exact (algebraMap k K_p).injective (by rwa [map_zero])
  let I' := { idx : Fin a × Fin b // idx ≠ zeroIdx }
  have hcard_I' : Fintype.card I' = N := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_subtype_eq, hN_def]
  let eI : Fin N ≃ I' := (Fintype.equivFinOfCardEq hcard_I').symm
  let g₀ : Fin N → F := fun s ↦ f (eI s).1 - 1
  have hg₀_Kp : LinearIndependent K_p g₀ := by
    refine Fintype.linearIndependent_iff.mpr fun c hc s₀ ↦ ?_
    let c' : Fin a × Fin b → K_p := fun idx ↦
      if h : idx = zeroIdx then -∑ s : Fin N, c s else c (eI.symm ⟨idx, h⟩)
    have hc'_sum : ∑ idx : Fin a × Fin b, c' idx • f idx = 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ zeroIdx)]
      have herase : ∑ idx ∈ Finset.univ.erase zeroIdx, c' idx • f idx =
          ∑ s : Fin N, c s • f (eI s).1 := by
        refine Finset.sum_bij (fun idx hidx ↦ eI.symm ⟨idx, Finset.ne_of_mem_erase hidx⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun idx₁ h₁ idx₂ h₂ heq ↦ ?_)
          (fun s _ ↦ ⟨(eI s).1, Finset.mem_erase.mpr ⟨(eI s).2, Finset.mem_univ _⟩, by simp⟩)
          (fun idx hidx ↦ ?_)
        · exact congrArg Subtype.val (eI.symm.injective heq)
        · simp [c', Finset.ne_of_mem_erase hidx]
      rw [herase]
      simp only [c', dite_true, hf_zero, neg_smul]
      have hc_expand : ∑ s : Fin N, c s • (f (eI s).1 - 1) =
          (∑ s : Fin N, c s • f (eI s).1) - (∑ s : Fin N, c s) • (1 : F) := by
        simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [← sub_eq_add_neg, ← hc_expand]
      exact hc
    have h0 := Fintype.linearIndependent_iff.mp hli_Kp c' hc'_sum (eI s₀).1
    simpa [c', (eI s₀).2] using h0
  have hg₀_k : LinearIndependent k g₀ := by
    refine Fintype.linearIndependent_iff.mpr fun c hc s₀ ↦ ?_
    have hc' : ∑ s, (algebraMap k K_p (c s)) • g₀ s = 0 := by
      simpa only [IsScalarTower.algebraMap_smul] using hc
    exact (algebraMap k K_p).injective
      (by simpa using Fintype.linearIndependent_iff.mp hg₀_Kp _ hc' s₀)
  have hu_sep_adjoin : Algebra.IsSeparable k⟮(u : F)⟯ F :=
    hF.isSeparable_adjoin_iff_D_ne_zero.mpr hdu
  have hu_not_frob : (u : F) ∉ (frobenius F p).fieldRange := fun hm ↦
    hdu ((hF.D_eq_zero_iff_mem_fieldRange_frobenius p (u : F)).mpr hm)
  have hu_tr : Transcendental k (u : F) :=
    (hF.transcendental_and_isSeparable_adjoin_of_notMem_fieldRange_frobenius p hu_not_frob).1
  have hu_sep : Algebra.IsSeparatingElement k (u : F) := ⟨hu_tr, hu_sep_adjoin⟩
  let Dx : Derivation k F F := derivativeOfSeparating hu_tr
  have hDx_zero_iff : ∀ y : F, Dx y = 0 ↔ y ∈ K_p := fun y ↦ by
    have hsmul := derivativeOfSeparating_smul_D hu_tr y
    have hd_iff : Dx y = 0 ↔ KaehlerDifferential.D k F y = 0 :=
      ⟨fun h0 ↦ by rw [← hsmul, h0, zero_smul],
       fun hD0 ↦ by
        rw [hD0] at hsmul
        exact (smul_eq_zero.mp hsmul).resolve_right hdu⟩
    exact hd_iff.trans (hF.D_eq_zero_iff_mem_fieldRange_frobenius p y)
  let Dx_Kp : Derivation K_p F F :=
    { toLinearMap :=
        { toFun := Dx
          map_add' := Dx.map_add
          map_smul' := fun r x ↦ by
            have hr0 : Dx (r : F) = 0 := (hDx_zero_iff (r : F)).mpr r.2
            have hl := Dx.leibniz (r : F) x
            simp only [smul_eq_mul, hr0, mul_zero, add_zero] at hl
            exact hl }
      map_one_eq_zero' := Dx.map_one_eq_zero
      leibniz' := Dx.leibniz }
  have hW_ne : Dx.wronskian g₀ ≠ 0 := by
    have hconst : ∀ y : F, Dx_Kp y = 0 → ∃ r : K_p, algebraMap K_p F r = y := fun y hy ↦
      ⟨⟨y, (hDx_zero_iff y).mp hy⟩, rfl⟩
    have hW_eq : Dx_Kp.wronskian g₀ = Dx.wronskian g₀ := by
      simp only [Derivation.wronskian_def]; rfl
    exact hW_eq ▸ Dx_Kp.wronskian_ne_zero_of_linearIndependent hconst hg₀_Kp
  set W_val : F := Dx.wronskian g₀
  set W_can : Divisor k F := weilDifferentialDivisorOfSeparating hF hex hu_sep
  set D_gcd : Divisor k F :=
    shiftedUnitGcdDivisor hF hind.one_sub_left_ne_zero hind.one_sub_right_ne_zero
  set S : Finset (Place k F) := divisorSupport hF u ∪ divisorSupport hF v
  let V₁ : Submodule k F := Submodule.span k (Set.range g₀)
  have hV₁_dim : Module.finrank k V₁ = N := by
    rw [finrank_span_eq_card hg₀_k, Fintype.card_fin]
  have hN_pos : 0 < N := by have : 4 ≤ a * b := Nat.mul_le_mul ha hb; omega
  have : FiniteDimensional k V₁ := Module.finite_of_finrank_pos (by rwa [hV₁_dim])
  let b₀ : Module.Basis (Fin N) k V₁ := Module.Basis.span hg₀_k
  have hb₀_coe : (fun s : Fin N ↦ (b₀ s : F)) = g₀ := by
    funext s; exact congrArg Subtype.val (Module.Basis.span_apply hg₀_k s)
  let W_sub : Submodule k F := Submodule.span k (Set.range f)
  have hW_dim : Module.finrank k W_sub = N + 1 := by
    rw [finrank_span_eq_card hli_k, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hN_add]
  have : FiniteDimensional k W_sub :=
    Module.finite_of_finrank_pos (by rw [hW_dim]; exact Nat.succ_pos N)
  have hV₁_le_W : V₁ ≤ W_sub := Submodule.span_le.mpr <| by
    rintro _ ⟨s, rfl⟩
    change f (eI s).1 - 1 ∈ W_sub
    rw [← hf_zero]
    exact sub_mem (Submodule.subset_span ⟨(eI s).1, rfl⟩) (Submodule.subset_span ⟨zeroIdx, rfl⟩)
  have hlocal : ∀ P : Place k F,
      if P ∈ S then
        -((N * (N - 1) / 2 : ℕ) : ℤ) * W_can.coeff P +
            (∑ idx : Fin a × Fin b, P.ord (f idx)) -
            ((a - 1 : ℕ) : ℤ) * (Divisor.zeros hF u).coeff P -
            ((b - 1 : ℕ) : ℤ) * (Divisor.zeros hF v).coeff P -
            ((N * (N - 1) / 2 : ℕ) : ℤ) ≤ P.ord W_val
      else
        -((N * (N - 1) / 2 : ℕ) : ℤ) * W_can.coeff P +
          (N : ℤ) * D_gcd.coeff P ≤ P.ord W_val := by
    intro P
    have hP_deg : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
    have : Algebra.IsSeparable k P.ResidueField := P.isSeparable_residueField_of_perfectField hF
    have : Module.Finite k P.ResidueField := P.finiteDimensional_residueField hF
    obtain ⟨t, ht, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
    obtain ⟨htr, hsep_t⟩ := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF ht
    have hd_ne : Dx t ≠ 0 := derivativeOfSeparating_ne_zero hu_tr
    have hW_trans : W_val = Dx t ^ (N * (N - 1) / 2) *
        (derivativeOfSeparating htr).wronskian g₀ :=
      wronskian_eq_pow_mul_wronskian_derivativeOfSeparating htr Dx g₀
    have hWt_ne : (derivativeOfSeparating htr).wronskian g₀ ≠ 0 :=
      right_ne_zero_of_mul (hW_trans ▸ hW_ne)
    have hDxt_ord : P.ord (Dx t) = -W_can.coeff P := by
      have hsub := P.ord_derivativeOfSeparating_eq_sub hF hex hu_tr htr
      rw [weilDifferentialOrder_weilDifferentialOfSeparating_eq_zero hF hex htr ht, zero_sub,
        ← coeff_weilDifferentialDivisor, ← weilDifferentialDivisorOfSeparating_def] at hsub
      exact hsub
    have hW_ord : P.ord W_val = -((N * (N - 1) / 2 : ℕ) : ℤ) * W_can.coeff P +
        P.ord ((derivativeOfSeparating htr).wronskian g₀) := by
      rw [hW_trans, P.ord_mul (pow_ne_zero _ hd_ne) hWt_ne, P.ord_pow, hDxt_ord]; ring
    split_ifs with hPS
    · let eM : Fin (N + 1) ≃ Fin a × Fin b := (Fin.castOrderIso hN_add).toEquiv.trans
        finProdFinEquiv.symm
      let σ : Equiv.Perm (Fin (N + 1)) := Tuple.sort (fun l ↦ P.ord (f (eM l)))
      let π : Fin (N + 1) ≃ Fin a × Fin b := σ.trans eM
      have hπ_mono : Monotone (fun l : Fin (N + 1) ↦ P.ord (f (π l))) :=
        Tuple.monotone_sort (fun l ↦ P.ord (f (eM l)))
      let F_sub : Fin N → Submodule k F := fun s ↦
        Submodule.span k (Set.range fun r : Fin (N + 1 - s.1) ↦
          f (π ⟨s.1 + r.1, by omega⟩))
      have hF_le_W : ∀ s : Fin N, F_sub s ≤ W_sub := fun s ↦
        Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact Submodule.subset_span ⟨_, rfl⟩)
      have hF_dim : ∀ s : Fin N, Module.finrank k (F_sub s) = N + 1 - s.1 := fun s ↦ by
        have hinj : Function.Injective
            (fun r : Fin (N + 1 - s.1) ↦ π ⟨s.1 + r.1, by omega⟩) := fun r₁ r₂ heq ↦ by
          have := Fin.mk.inj (π.injective heq); ext; omega
        have hli_s : LinearIndependent k
            (fun r : Fin (N + 1 - s.1) ↦ f (π ⟨s.1 + r.1, by omega⟩)) :=
          hli_k.comp _ hinj
        rw [finrank_span_eq_card hli_s, Fintype.card_fin]
      let U : Fin N → Submodule k V₁ := fun s ↦ (F_sub s).submoduleOf V₁
      have hU_dim : ∀ s : Fin N, N - s.1 ≤ Module.finrank k (U s) := fun s ↦ by
        have : FiniteDimensional k (F_sub s) :=
          Module.finite_of_finrank_pos (by rw [hF_dim s]; omega)
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq V₁ (F_sub s)
        have hsup_le : Module.finrank k ↥(V₁ ⊔ F_sub s) ≤ N + 1 := by
          rw [← hW_dim]
          exact Submodule.finrank_mono (sup_le hV₁_le_W (hF_le_W s))
        have hU_eq : U s = Submodule.comap V₁.subtype (V₁ ⊓ F_sub s) := by
          ext x
          exact ⟨fun hx ↦ ⟨x.2, hx⟩, fun hx ↦ hx.2⟩
        have heq_inf : Module.finrank k (U s) = Module.finrank k ↥(V₁ ⊓ F_sub s) := by
          rw [hU_eq]
          exact (Submodule.comapSubtypeEquivOfLe (inf_le_left : V₁ ⊓ F_sub s ≤ V₁)).finrank_eq
        rw [← heq_inf, hV₁_dim, hF_dim s] at hgrass
        omega
      obtain ⟨b₁, hb₁⟩ := exists_basis_mem_submodules hV₁_dim U hU_dim
      have hb₁_filt : ∀ s : Fin N, (b₁ s : F) ∈ P.filtration (P.ord (f (π s.castSucc))) :=
        fun s ↦ by
          have hmemF : (b₁ s : F) ∈ F_sub s := hb₁ s
          refine Submodule.span_le.mpr ?_ hmemF
          rintro _ ⟨r, rfl⟩
          have hle_idx : s.castSucc ≤ (⟨s.1 + r.1, by omega⟩ : Fin (N + 1)) := by
            change s.1 ≤ s.1 + r.1; omega
          exact P.filtration_antitone (hπ_mono hle_idx) (P.mem_filtration_ord _)
      have hW_mem := wronskian_basis_mem_filtration_of_basis ht htr b₀ b₁ hb₁_filt
      rw [hb₀_coe] at hW_mem
      have hWt_le := (P.mem_filtration_iff_le_ord hWt_ne).mp hW_mem
      have hsum_cast : ∑ s : Fin N, P.ord (f (π s.castSucc)) =
          (∑ idx : Fin a × Fin b, P.ord (f idx)) - P.ord (f (π (Fin.last N))) := by
        have htot : ∑ l : Fin (N + 1), P.ord (f (π l)) = ∑ idx : Fin a × Fin b, P.ord (f idx) :=
          Equiv.sum_comp π (fun idx ↦ P.ord (f idx))
        rw [Fin.sum_univ_castSucc] at htot
        linarith
      have hlast_le : P.ord (f (π (Fin.last N))) ≤
          ((a - 1 : ℕ) : ℤ) * (Divisor.zeros hF u).coeff P +
            ((b - 1 : ℕ) : ℤ) * (Divisor.zeros hF v).coeff P := by
        set idxL := π (Fin.last N)
        rw [show f idxL = (u : F) ^ idxL.1.1 * (v : F) ^ idxL.2.1 from rfl,
          P.ord_mul (pow_ne_zero _ u.ne_zero) (pow_ne_zero _ v.ne_zero),
          P.ord_pow, P.ord_pow, Divisor.coeff_zeros, Divisor.coeff_zeros]
        have hi : (idxL.1.1 : ℤ) ≤ ((a - 1 : ℕ) : ℤ) := by have := idxL.1.2; omega
        have hj : (idxL.2.1 : ℤ) ≤ ((b - 1 : ℕ) : ℤ) := by have := idxL.2.2; omega
        have hu_le : P.ord (u : F) ≤ P.ord (u : F) ⊔ 0 := le_max_left _ _
        have hv_le : P.ord (v : F) ≤ P.ord (v : F) ⊔ 0 := le_max_left _ _
        have hu_nonneg : 0 ≤ P.ord (u : F) ⊔ 0 := le_max_right _ _
        have hv_nonneg : 0 ≤ P.ord (v : F) ⊔ 0 := le_max_right _ _
        nlinarith [Int.natCast_nonneg idxL.1.1, Int.natCast_nonneg idxL.2.1]
      linarith
    · simp only [S, Finset.mem_union, mem_divisorSupport_iff, not_or, not_not] at hPS
      have hu_int : (u : F) ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hPS.1.ge
      have hv_int : (v : F) ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hPS.2.ge
      set e : ℤ := D_gcd.coeff P
      have he_nonneg : 0 ≤ e :=
        WeilDivisor.coeff_le_coeff
          (shiftedUnitGcdDivisor_nonneg hF hind.one_sub_left_ne_zero hind.one_sub_right_ne_zero) P
      have hu1_mem : (u : F) - 1 ∈ P.filtration e := by
        have h1u : (1 : F) - (u : F) ∈ P.filtration e := by
          rcases eq_or_lt_of_le he_nonneg with he0 | he_pos
          · rw [← he0, P.mem_filtration_zero_iff]
            exact sub_mem (one_mem _) hu_int
          · rw [P.mem_filtration_iff_le_ord hind.one_sub_left_ne_zero]
            have hc : e = min (max (P.ord (1 - (u : F))) 0) (max (P.ord (1 - (v : F))) 0) :=
              coeff_shiftedUnitGcdDivisor hF _ _ P
            omega
        simpa only [neg_sub] using neg_mem h1u
      have hv1_mem : (v : F) - 1 ∈ P.filtration e := by
        have h1v : (1 : F) - (v : F) ∈ P.filtration e := by
          rcases eq_or_lt_of_le he_nonneg with he0 | he_pos
          · rw [← he0, P.mem_filtration_zero_iff]
            exact sub_mem (one_mem _) hv_int
          · rw [P.mem_filtration_iff_le_ord hind.one_sub_right_ne_zero]
            have hc : e = min (max (P.ord (1 - (u : F))) 0) (max (P.ord (1 - (v : F))) 0) :=
              coeff_shiftedUnitGcdDivisor hF _ _ P
            omega
        simpa only [neg_sub] using neg_mem h1v
      have hV₁_le_e : V₁ ≤ P.filtration e := Submodule.span_le.mpr <| by
        rintro _ ⟨s, rfl⟩
        change (u : F) ^ (eI s).1.1.1 * (v : F) ^ (eI s).1.2.1 - 1 ∈ P.filtration e
        rw [show (u : F) ^ (eI s).1.1.1 * (v : F) ^ (eI s).1.2.1 - 1 =
            ((u : F) ^ (eI s).1.1.1 - 1) * (v : F) ^ (eI s).1.2.1 +
              ((v : F) ^ (eI s).1.2.1 - 1) by ring]
        refine add_mem ?_ (P.pow_sub_one_mem_filtration hv_int hv1_mem _)
        have hvpow : (v : F) ^ (eI s).1.2.1 ∈ P.filtration 0 :=
          P.mem_filtration_zero_iff.mpr (pow_mem hv_int _)
        simpa only [add_zero] using
          P.mul_mem_filtration (P.pow_sub_one_mem_filtration hu_int hu1_mem _) hvpow
      let U : Fin N → Submodule k V₁ := fun j ↦ (P.filtration (e + j.1)).submoduleOf V₁
      have hU_dim : ∀ j : Fin N, N - j.1 ≤ Module.finrank k (U j) := fun j ↦ by
        let Q_mod := ↥(P.filtration e) ⧸ (P.filtration (e + j.1)).submoduleOf (P.filtration e)
        have : FiniteDimensional k Q_mod := P.finiteDimensional_quotient_filtration e (e + j.1)
        let φ : V₁ →ₗ[k] Q_mod :=
          (Submodule.mkQ _).comp (Submodule.inclusion hV₁_le_e)
        have hker : LinearMap.ker φ = U j := by
          ext x
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          rfl
        have hrk := LinearMap.finrank_range_add_finrank_ker φ
        have hrange_le : Module.finrank k (LinearMap.range φ) ≤ j.1 := by
          have h1 := Submodule.finrank_le (LinearMap.range φ)
          have h2 := P.finrank_quotient_filtration_add e j.1
          rw [hP_deg, mul_one] at h2
          exact h1.trans h2.le
        rw [hker, hV₁_dim] at hrk
        omega
      obtain ⟨b₁, hb₁⟩ := exists_basis_mem_submodules hV₁_dim U hU_dim
      have hb₁_filt : ∀ s : Fin N, (b₁ s : F) ∈ P.filtration (e + s.1) := fun s ↦ hb₁ s
      have hW_mem := wronskian_basis_mem_filtration_of_basis ht htr b₀ b₁ hb₁_filt
      rw [hb₀_coe] at hW_mem
      have hWt_le := (P.mem_filtration_iff_le_ord hWt_ne).mp hW_mem
      have hsum_s : ∑ s : Fin N, (e + (s.1 : ℤ)) - ((N * (N - 1) / 2 : ℕ) : ℤ) = (N : ℤ) * e := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ℤ)) N,
          ← Nat.cast_sum, Finset.sum_range_id]
        ring
      linarith
  let E_S : Divisor k F := ∑ P ∈ S, WeilDivisor.ofPoint P
  let D_mon : Divisor k F :=
    ∑ idx : Fin a × Fin b, Divisor.principal hF (u ^ idx.1.1 * v ^ idx.2.1)
  let D_low : Divisor k F :=
    -((N * (N - 1) / 2 : ℕ) : ℤ) • W_can + (N : ℤ) • D_gcd + D_mon -
      ((a - 1 : ℕ) : ℤ) • Divisor.zeros hF u -
      ((b - 1 : ℕ) : ℤ) • Divisor.zeros hF v -
      ((N * (N - 1) / 2 : ℕ) : ℤ) • E_S
  have hD_le : D_low ≤ Divisor.principal hF (Units.mk0 W_val hW_ne) := by
    refine WeilDivisor.le_iff.mpr fun P ↦ ?_
    have hloc := hlocal P
    have hE_coeff : E_S.coeff P = if P ∈ S then 1 else 0 := WeilDivisor.coeff_sum_ofPoint S P
    have hmon_coeff : D_mon.coeff P = ∑ idx : Fin a × Fin b, P.ord (f idx) := by
      simp only [D_mon, WeilDivisor.coeff, Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun idx _ ↦ by
        change (Divisor.principal hF (u ^ idx.1.1 * v ^ idx.2.1)).coeff P = P.ord (f idx)
        simp [Divisor.coeff_principal, f]
    simp only [D_low, WeilDivisor.coeff_sub, WeilDivisor.coeff_add,
      WeilDivisor.coeff_zsmul, Divisor.coeff_principal, Units.val_mk0, hE_coeff, hmon_coeff]
    split_ifs at hloc ⊢ with hPS
    · have hD_gcd0 : D_gcd.coeff P = 0 := by
        by_contra hne
        exact notMem_divisorSupport_of_mem_support_shiftedUnitGcdDivisor hF
          (WeilDivisor.mem_support_iff.mpr hne) hPS
      rw [hD_gcd0, mul_zero, add_zero, mul_one]
      linarith
    · simp only [S, Finset.mem_union, mem_divisorSupport_iff, not_or, not_not] at hPS
      have hf0 : ∀ idx : Fin a × Fin b, P.ord (f idx) = 0 := fun idx ↦ by
        rw [show f idx = (u : F) ^ idx.1.1 * (v : F) ^ idx.2.1 from rfl,
          P.ord_mul (pow_ne_zero _ u.ne_zero) (pow_ne_zero _ v.ne_zero),
          P.ord_pow, P.ord_pow, hPS.1, hPS.2]; ring
      have hzu0 : (Divisor.zeros hF u).coeff P = 0 := by simp [Divisor.coeff_zeros, hPS.1]
      have hzv0 : (Divisor.zeros hF v).coeff P = 0 := by simp [Divisor.coeff_zeros, hPS.2]
      simp only [hf0, Finset.sum_const_zero, hzu0, hzv0, mul_zero, add_zero, sub_zero]
      linarith
  have hdeg := Divisor.degree_le_of_le hD_le
  have hdeg_mon : Divisor.degree D_mon = 0 := by
    simp only [D_mon, map_sum, Divisor.degree_principal, Finset.sum_const_zero]
  have hdeg_ES : Divisor.degree E_S = (S.card : ℤ) := by
    simp only [E_S, map_sum, Divisor.degree_ofPoint]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun P _ ↦ by
      rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, Nat.cast_one]
  rw [Divisor.degree_principal, Divisor.degree_sub, Divisor.degree_sub, Divisor.degree_sub,
    Divisor.degree_add, Divisor.degree_add, Divisor.degree_zsmul,
    Divisor.degree_zsmul, Divisor.degree_zsmul, Divisor.degree_zsmul, Divisor.degree_zsmul,
    degree_weilDifferentialDivisorOfSeparating, hdeg_mon, hdeg_ES,
    ← natCast_functionFieldHeight_units_eq_degree_zeros hF u,
    ← natCast_functionFieldHeight_units_eq_degree_zeros hF v] at hdeg
  have hχ : unitPairEulerChar hF u v = (S.card : ℤ) + 2 * (genus k F : ℤ) - 2 :=
    unitPairEulerChar_eq_card_of_isAlgClosed hF u v
  have hN2 : N * (N - 1) / 2 = N * (a * b - 2) / 2 := rfl
  rw [hN2] at hdeg
  have hKχ : ((N * (a * b - 2) / 2 : ℕ) : ℤ) * unitPairEulerChar hF u v =
      ((N * (a * b - 2) / 2 : ℕ) : ℤ) * (S.card : ℤ) +
        ((N * (a * b - 2) / 2 : ℕ) : ℤ) * (2 * (genus k F : ℤ) - 2) := by
    rw [hχ]; ring
  linarith

private lemma cz_params_bounds {Hu Hv p d : ℕ} (hd55 : 55 ≤ d)
    (hd_Hu : d ≤ Hu) (hd_Hv : d ≤ Hv) (hlin : 12 * Hu * Hv < p * d) :
    6 ≤ 6 * Hv / d ∧ 6 ≤ 6 * Hu / d ∧ 6 * Hu / d ≤ Hu ∧
      (6 * Hv / d - 1) * Hu + (6 * Hu / d - 1) * Hv < p := by
  set a : ℕ := 6 * Hv / d
  set b : ℕ := 6 * Hu / d
  have ha6 : 6 ≤ a := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hb6 : 6 ≤ b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have ha_mul : a * d ≤ 6 * Hv := Nat.div_mul_le_self (6 * Hv) d
  have hb_mul : b * d ≤ 6 * Hu := Nat.div_mul_le_self (6 * Hu) d
  have hb_Hu : b ≤ Hu := by
    have hbd : b * d ≤ Hu * d :=
      hb_mul.trans (by rw [Nat.mul_comm Hu d]; exact Nat.mul_le_mul_right Hu (by omega : 6 ≤ d))
    exact Nat.le_of_mul_le_mul_right hbd (by omega)
  refine ⟨ha6, hb6, hb_Hu, ?_⟩
  have ha1 : (a - 1) * d < 6 * Hv := by
    have hsub : (a - 1) * d + d = a * d := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    omega
  have hb1 : (b - 1) * d < 6 * Hu := by
    have hsub : (b - 1) * d + d = b * d := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ b)]
    omega
  have hmul_lt : ((a - 1) * Hu + (b - 1) * Hv) * d < p * d := by
    have h1 : (a - 1) * Hu * d < 6 * Hv * Hu := by
      rw [Nat.mul_right_comm]
      exact Nat.mul_lt_mul_of_pos_right ha1 (by omega : 0 < Hu)
    have h2 : (b - 1) * Hv * d < 6 * Hu * Hv := by
      rw [Nat.mul_right_comm]
      exact Nat.mul_lt_mul_of_pos_right hb1 (by omega : 0 < Hv)
    have hsum : ((a - 1) * Hu + (b - 1) * Hv) * d =
        (a - 1) * Hu * d + (b - 1) * Hv * d := Nat.add_mul _ _ d
    have h12 : 6 * Hv * Hu + 6 * Hu * Hv = 12 * Hu * Hv := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

private lemma cz_wronskian_arith_false {Hu Hv d : ℕ} {χ : ℤ}
    (hd55 : 55 ≤ d) (hd_Hu : d ≤ Hu) (hd_Hv : d ≤ Hv) (hχ1 : 1 ≤ χ)
    (hcube : 54 * (Hu : ℤ) * (Hv : ℤ) * χ < (d : ℤ) ^ 3)
    (hwron : ((6 * Hv / d * (6 * Hu / d) - 1 : ℕ) : ℤ) * (d : ℤ) ≤
      ((6 * Hv / d - 1 : ℕ) : ℤ) * (Hu : ℤ) +
        ((6 * Hu / d - 1 : ℕ) : ℤ) * (Hv : ℤ) +
        (((6 * Hv / d * (6 * Hu / d) - 1) *
          (6 * Hv / d * (6 * Hu / d) - 2) / 2 : ℕ) : ℤ) * χ) :
    False := by
  set a : ℕ := 6 * Hv / d
  set b : ℕ := 6 * Hu / d
  set N : ℕ := a * b - 1
  have ha6 : 6 ≤ a := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hb6 : 6 ≤ b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hab36 : 36 ≤ a * b := Nat.mul_le_mul ha6 hb6
  have hN_pos_nat : 0 < N := by dsimp only [N]; omega
  have hN_pos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN_pos_nat
  have ha_mul : a * d ≤ 6 * Hv := Nat.div_mul_le_self (6 * Hv) d
  have hb_mul : b * d ≤ 6 * Hu := Nat.div_mul_le_self (6 * Hu) d
  have ha_gt : 3 * Hv < a * d := by
    have hlt : 6 * Hv < d * (a + 1) := Nat.lt_mul_div_succ (6 * Hv) (by omega : 0 < d)
    have hle : d * (a + 1) ≤ 2 * (a * d) := by
      have : a + 1 ≤ 2 * a := by omega
      calc d * (a + 1) ≤ d * (2 * a) := Nat.mul_le_mul_left d this
        _ = 2 * (a * d) := by ring
    omega
  have hb_gt : 3 * Hu < b * d := by
    have hlt : 6 * Hu < d * (b + 1) := Nat.lt_mul_div_succ (6 * Hu) (by omega : 0 < d)
    have hle : d * (b + 1) ≤ 2 * (b * d) := by
      have : b + 1 ≤ 2 * b := by omega
      calc d * (b + 1) ≤ d * (2 * b) := Nat.mul_le_mul_left d this
        _ = 2 * (b * d) := by ring
    omega
  have hterm1 : 3 * (((a - 1 : ℕ) : ℤ) * (Hu : ℤ)) < (N : ℤ) * (d : ℤ) := by
    have hN_ge : (a - 1) * b ≤ N := by
      have hmul : (a - 1) * b + b = a * b := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ a)]
      dsimp only [N]; omega
    have h1 : 3 * ((a - 1) * Hu) < (a - 1) * (b * d) := by
      rw [show 3 * ((a - 1) * Hu) = (a - 1) * (3 * Hu) by ring]
      exact Nat.mul_lt_mul_of_pos_left hb_gt (by omega : 0 < a - 1)
    have h2 : (a - 1) * (b * d) ≤ N * d := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right d hN_ge
    exact_mod_cast h1.trans_le h2
  have hterm2 : 3 * (((b - 1 : ℕ) : ℤ) * (Hv : ℤ)) < (N : ℤ) * (d : ℤ) := by
    have hN_ge : (b - 1) * a ≤ N := by
      have hmul : (b - 1) * a + a = b * a := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ b)]
      rw [Nat.mul_comm b a] at hmul
      dsimp only [N]; omega
    have h1 : 3 * ((b - 1) * Hv) < (b - 1) * (a * d) := by
      rw [show 3 * ((b - 1) * Hv) = (b - 1) * (3 * Hv) by ring]
      exact Nat.mul_lt_mul_of_pos_left ha_gt (by omega : 0 < b - 1)
    have h2 : (b - 1) * (a * d) ≤ N * d := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right d hN_ge
    exact_mod_cast h1.trans_le h2
  have hterm3 : 3 * (((N * (a * b - 2) / 2 : ℕ) : ℤ) * χ) < (N : ℤ) * (d : ℤ) := by
    set K : ℕ := N * (a * b - 2) / 2
    have h2K : 2 * K ≤ N * (a * b) :=
      (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left N (Nat.sub_le _ _))
    have hab_d2 : ((a * b : ℕ) : ℤ) * (d : ℤ) ^ 2 ≤ 36 * (Hu : ℤ) * (Hv : ℤ) := by
      calc ((a * b : ℕ) : ℤ) * (d : ℤ) ^ 2
          = (((a * d) * (b * d) : ℕ) : ℤ) := by push_cast; ring
        _ ≤ (((6 * Hv) * (6 * Hu) : ℕ) : ℤ) := by
            exact_mod_cast Nat.mul_le_mul ha_mul hb_mul
        _ = 36 * (Hu : ℤ) * (Hv : ℤ) := by push_cast; ring
    have h2K_Z : 2 * (K : ℤ) ≤ (N : ℤ) * ((a * b : ℕ) : ℤ) := by exact_mod_cast h2K
    have hχ_nonneg : 0 ≤ χ := by omega
    have hd2_pos : 0 < 2 * (d : ℤ) ^ 2 := by positivity
    have hmul_d2 : 2 * (d : ℤ) ^ 2 * (3 * ((K : ℤ) * χ)) <
        2 * (d : ℤ) ^ 2 * ((N : ℤ) * (d : ℤ)) := by
      calc 2 * (d : ℤ) ^ 2 * (3 * ((K : ℤ) * χ))
          = (2 * (K : ℤ)) * (3 * (d : ℤ) ^ 2 * χ) := by ring
        _ ≤ ((N : ℤ) * ((a * b : ℕ) : ℤ)) * (3 * (d : ℤ) ^ 2 * χ) :=
            mul_le_mul_of_nonneg_right h2K_Z (by positivity)
        _ = (3 * (N : ℤ) * χ) * (((a * b : ℕ) : ℤ) * (d : ℤ) ^ 2) := by ring
        _ ≤ (3 * (N : ℤ) * χ) * (36 * (Hu : ℤ) * (Hv : ℤ)) :=
            mul_le_mul_of_nonneg_left hab_d2 (by positivity)
        _ = 2 * (N : ℤ) * (54 * (Hu : ℤ) * (Hv : ℤ) * χ) := by ring
        _ < 2 * (N : ℤ) * (d : ℤ) ^ 3 :=
            mul_lt_mul_of_pos_left hcube (by positivity)
        _ = 2 * (d : ℤ) ^ 2 * ((N : ℤ) * (d : ℤ)) := by ring
    exact lt_of_mul_lt_mul_left hmul_d2 hd2_pos.le
  linarith

private theorem corvajaZannier_gcd_bound_of_adjoin_eq_top {k F : Type*} [Field k] [IsAlgClosed k]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    {u v : Fˣ} (hind : IsMulIndepModConstants k F u v)
    (hdu : KaehlerDifferential.D k F (u : F) ≠ 0)
    (hgen : k⟮(u : F), (v : F)⟯ = ⊤) :
    (Divisor.degree (shiftedUnitGcdDivisor hF hind.one_sub_left_ne_zero
        hind.one_sub_right_ne_zero) : ℝ) ≤
      max
        (3 * (2 * (functionFieldHeight hF (u : F) : ℝ) *
            (functionFieldHeight hF (v : F) : ℝ) *
            (unitPairEulerChar hF u v : ℝ)) ^ ((1 : ℝ) / 3))
        (12 * (functionFieldHeight hF (u : F) : ℝ) *
          (functionFieldHeight hF (v : F) : ℝ) / (p : ℝ)) := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  have hp_prime : p.Prime := Fact.out
  by_cases hbase : p ≤ 12 ∨
      min (functionFieldHeight hF (u : F)) (functionFieldHeight hF (v : F)) ≤ 54
  · exact degree_shiftedUnitGcdDivisor_le_of_le_twelve_or_min_height_le hF hex hind
      hp_prime.pos hbase
  push Not at hbase
  obtain ⟨_hp12, hmin54⟩ := hbase
  set Hu : ℕ := functionFieldHeight hF (u : F)
  set Hv : ℕ := functionFieldHeight hF (v : F)
  set χ : ℤ := unitPairEulerChar hF u v
  set d_int : ℤ := Divisor.degree (shiftedUnitGcdDivisor hF hind.one_sub_left_ne_zero
    hind.one_sub_right_ne_zero)
  have hHu55 : 55 ≤ Hu := le_trans (by omega : 55 ≤ min Hu Hv) (Nat.min_le_left _ _)
  have hHv55 : 55 ≤ Hv := le_trans (by omega : 55 ≤ min Hu Hv) (Nat.min_le_right _ _)
  have hχ1 : 1 ≤ χ := one_le_unitPairEulerChar_of_isMulIndepModConstants hF hex hind
  have hd_nonneg : 0 ≤ d_int := Divisor.degree_nonneg
    (shiftedUnitGcdDivisor_nonneg hF hind.one_sub_left_ne_zero hind.one_sub_right_ne_zero)
  have hd_le_min : d_int ≤ min (Hu : ℤ) (Hv : ℤ) :=
    degree_shiftedUnitGcdDivisor_le_min_height hF hind.one_sub_left_ne_zero
      hind.one_sub_right_ne_zero
  by_contra! hgt
  rw [max_lt_iff] at hgt
  obtain ⟨hgt_cube, hgt_lin⟩ := hgt
  have hprod_pos : (0 : ℝ) < 2 * (Hu : ℝ) * (Hv : ℝ) * (χ : ℝ) := by
    have : (1 : ℝ) ≤ (Hu : ℝ) := by exact_mod_cast (by omega : 1 ≤ Hu)
    have : (1 : ℝ) ≤ (Hv : ℝ) := by exact_mod_cast (by omega : 1 ≤ Hv)
    have : (1 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ1
    positivity
  have hcube : 54 * (Hu : ℝ) * (Hv : ℝ) * (χ : ℝ) < (d_int : ℝ) ^ 3 := by
    have h3 := pow_lt_pow_left₀ hgt_cube (by positivity) (by decide : 3 ≠ 0)
    rw [mul_pow, show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow hprod_pos.le (by decide)] at h3
    linarith
  have hcube_int : 54 * (Hu : ℤ) * (Hv : ℤ) * χ < d_int ^ 3 := by exact_mod_cast hcube
  have hd55 : 55 ≤ d_int := by
    have h12 : (55 * 55 : ℤ) ≤ (Hu : ℤ) * (Hv : ℤ) := by
      exact_mod_cast Nat.mul_le_mul hHu55 hHv55
    have hge : (54 * 55 * 55 : ℤ) ≤ 54 * (Hu : ℤ) * (Hv : ℤ) * χ := by
      calc (54 * 55 * 55 : ℤ) ≤ (54 * ((Hu : ℤ) * (Hv : ℤ))) * 1 := by linarith
        _ ≤ (54 * ((Hu : ℤ) * (Hv : ℤ))) * χ :=
            mul_le_mul_of_nonneg_left hχ1 (by positivity)
        _ = 54 * (Hu : ℤ) * (Hv : ℤ) * χ := by ring
    by_contra! hlt
    have hd54 : d_int ≤ 54 := by omega
    have hd3_le : d_int ^ 3 ≤ (54 : ℤ) ^ 3 := pow_le_pow_left₀ hd_nonneg hd54 3
    linarith
  set d : ℕ := d_int.toNat
  have hd_eq : (d : ℤ) = d_int := Int.toNat_of_nonneg hd_nonneg
  have hd55_nat : 55 ≤ d := by omega
  have hd_le_Hu : d ≤ Hu := by
    have := hd_le_min.trans (min_le_left _ _); omega
  have hd_le_Hv : d ≤ Hv := by
    have := hd_le_min.trans (min_le_right _ _); omega
  have hlin_nat : 12 * Hu * Hv < p * d := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    rw [div_lt_iff₀ hp_pos, ← hd_eq, Int.cast_natCast, mul_comm (d : ℝ) (p : ℝ)] at hgt_lin
    have hR : ((12 * Hu * Hv : ℕ) : ℝ) < ((p * d : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hR
  obtain ⟨ha6, hb6, hb_le_Hu, hht_lt_p⟩ := cz_params_bounds hd55_nat hd_le_Hu hd_le_Hv hlin_nat
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hu_not_frob : (u : F) ∉ (frobenius F p).fieldRange := fun hm ↦
    hdu ((hF.D_eq_zero_iff_mem_fieldRange_frobenius p (u : F)).mpr hm)
  have hu_tr : Transcendental k (u : F) :=
    (hF.transcendental_and_isSeparable_adjoin_of_notMem_fieldRange_frobenius p hu_not_frob).1
  have hli_k := linearIndependent_monomials_of_adjoin_eq_top (a := 6 * Hv / d)
    hF hu_tr hgen hb_le_Hu
  have hli_Fp := linearIndependent_frobenius_of_linearIndependent hF
    (by omega) (by omega) hli_k hht_lt_p
  have hwron : ((6 * Hv / d * (6 * Hu / d) - 1 : ℕ) : ℤ) * (d : ℤ) ≤
      ((6 * Hv / d - 1 : ℕ) : ℤ) * (Hu : ℤ) +
        ((6 * Hu / d - 1 : ℕ) : ℤ) * (Hv : ℤ) +
        (((6 * Hv / d * (6 * Hu / d) - 1) *
          (6 * Hv / d * (6 * Hu / d) - 2) / 2 : ℕ) : ℤ) * χ := by
    rw [hd_eq]
    exact wronskian_gcd_bound_of_linearIndependent_frobenius hF hind hdu
      (by omega) (by omega) hli_Fp
  rw [← hd_eq] at hcube_int
  exact cz_wronskian_arith_false hd55_nat hd_le_Hu hd_le_Hv hχ1 hcube_int hwron

end PrivateHelpers

/-- **Corvaja–Zannier GCD bound in positive characteristic**: let `F / k` be an algebraic function
field of one variable over an algebraically closed field `k` of prime characteristic `p`, and let
`u, v : Fˣ` be multiplicatively independent modulo `kˣ` (`IsMulIndepModConstants k F u v`) with
`D k F u ≠ 0` and `D k F v ≠ 0` (so neither `u` nor `v` lies in `F ^ p`). Then
`deg((1 - u)₀ ⊓ (1 - v)₀) ≤ max(3 (2 H(u) H(v) χ(u, v)) ^ (1 / 3), 12 H(u) H(v) / p)`,
where `H(u) = H_{F/k}(u)` is the global height and `χ(u, v) = |supp(u) ∪ supp(v)| + 2g - 2`.

Reference:
* P. Corvaja and U. Zannier (2013), *Greatest common divisors of `u - 1`, `v - 1` in positive
  characteristic and rational points on curves over finite fields*, J. Eur. Math. Soc. (JEMS)
  **15**, no. 5, 1655–1676, Theorem 2. -/
theorem corvajaZannier_gcd_bound {k F : Type*} [Field k] [IsAlgClosed k]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    {u v : Fˣ} (hind : IsMulIndepModConstants k F u v)
    (hdu : KaehlerDifferential.D k F (u : F) ≠ 0)
    (hdv : KaehlerDifferential.D k F (v : F) ≠ 0) :
    (Divisor.degree (shiftedUnitGcdDivisor hF hind.one_sub_left_ne_zero
        hind.one_sub_right_ne_zero) : ℝ) ≤
      max
        (3 * (2 * (functionFieldHeight hF (u : F) : ℝ) *
            (functionFieldHeight hF (v : F) : ℝ) *
            (unitPairEulerChar hF u v : ℝ)) ^ ((1 : ℝ) / 3))
        (12 * (functionFieldHeight hF (u : F) : ℝ) *
          (functionFieldHeight hF (v : F) : ℝ) / (p : ℝ)) := by
  classical
  have _ := hdv
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  let L : IntermediateField k F := k⟮(u : F), (v : F)⟯
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have hexL : IsIntegrallyClosedIn k L := isIntegrallyClosedIn_of_isAlgClosed
  have huL : (u : F) ∈ L := IntermediateField.subset_adjoin k {(u : F), (v : F)} (by simp)
  have hvL : (v : F) ∈ L := IntermediateField.subset_adjoin k {(u : F), (v : F)} (by simp)
  let u₀ : Lˣ := Units.mk0 ⟨(u : F), huL⟩ (fun h ↦ u.ne_zero (congrArg Subtype.val h))
  let v₀ : Lˣ := Units.mk0 ⟨(v : F), hvL⟩ (fun h ↦ v.ne_zero (congrArg Subtype.val h))
  have hu_map : Units.map (algebraMap L F : L →* F) u₀ = u := Units.ext rfl
  have hv_map : Units.map (algebraMap L F : L →* F) v₀ = v := Units.ext rfl
  have hu_sep_adjoin : Algebra.IsSeparable k⟮(u : F)⟯ F :=
    hF.isSeparable_adjoin_iff_D_ne_zero.mpr hdu
  have hu_not_frob : (u : F) ∉ (frobenius F p).fieldRange := fun hm ↦
    hdu ((hF.D_eq_zero_iff_mem_fieldRange_frobenius p (u : F)).mpr hm)
  have hu_tr : Transcendental k (u : F) :=
    (hF.transcendental_and_isSeparable_adjoin_of_notMem_fieldRange_frobenius p hu_not_frob).1
  have : FiniteDimensional k⟮(u : F)⟯ F := hF.finiteDimensional_adjoin hu_tr
  have hle_uL : k⟮(u : F)⟯ ≤ L := IntermediateField.adjoin_simple_le_iff.mpr huL
  let _ : Algebra k⟮(u : F)⟯ L := (IntermediateField.inclusion hle_uL).toRingHom.toAlgebra
  have : IsScalarTower k⟮(u : F)⟯ L F := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional L F := FiniteDimensional.right k⟮(u : F)⟯ L F
  have : Algebra.IsAlgebraic L F := Algebra.IsAlgebraic.of_finite L F
  have : Algebra.IsSeparable L F := Algebra.isSeparable_tower_top_of_isSeparable k⟮(u : F)⟯ L F
  have hL : IsFunctionField k L := hF.of_isAlgebraic_top
  have hgen₀ : k⟮(u₀ : L), (v₀ : L)⟯ = (⊤ : IntermediateField k L) :=
    eq_top_iff.mpr fun z _ ↦ by
      have hmap : k⟮(u₀ : L), (v₀ : L)⟯.map L.val = L := by
        rw [IntermediateField.adjoin_map]
        change IntermediateField.adjoin k (L.val '' {(u₀ : L), (v₀ : L)}) = L
        rw [Set.image_pair]
        rfl
      have hz : (z : F) ∈ k⟮(u₀ : L), (v₀ : L)⟯.map L.val := hmap.symm ▸ z.2
      obtain ⟨y, hy, hyz⟩ := hz
      exact Subtype.ext hyz ▸ hy
  have hind₀ : IsMulIndepModConstants k L u₀ v₀ := fun a b ⟨c, hc⟩ ↦
    hind a b ⟨c, by
      have hcF := congrArg (algebraMap L F) hc
      rw [← IsScalarTower.algebraMap_apply k L F c] at hcF
      have hrhs : algebraMap L F ((u₀ ^ a * v₀ ^ b : Lˣ) : L) = ((u ^ a * v ^ b : Fˣ) : F) := by
        rw [← hu_map, ← hv_map, ← map_zpow, ← map_zpow, ← map_mul]
        rfl
      exact hcF.trans hrhs⟩
  have hdu₀ : KaehlerDifferential.D k L (u₀ : L) ≠ 0 := fun h0 ↦ by
    obtain ⟨w, hw⟩ := (hL.D_eq_zero_iff_mem_fieldRange_frobenius p (u₀ : L)).mp h0
    apply hu_not_frob
    exact ⟨algebraMap L F w, by rw [← RingHom.map_frobenius, hw]; rfl⟩
  set d₀ : ℕ := Module.finrank L F
  have hd₀_pos : 1 ≤ d₀ := Module.finrank_pos
  have hfk_one : Module.finrank k k = 1 := Module.finrank_self k
  have hHu_scale : functionFieldHeight hF (u : F) = d₀ * functionFieldHeight hL (u₀ : L) := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, natCast_functionFieldHeight_units_eq_degree_zeros hF u,
      natCast_functionFieldHeight_units_eq_degree_zeros hL u₀, ← hu_map,
      ← Divisor.conorm_zeros k F hL hF u₀, Divisor.degree_conorm_of_finrank_eq_one k F hL hfk_one]
  have hHv_scale : functionFieldHeight hF (v : F) = d₀ * functionFieldHeight hL (v₀ : L) := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, natCast_functionFieldHeight_units_eq_degree_zeros hF v,
      natCast_functionFieldHeight_units_eq_degree_zeros hL v₀, ← hv_map,
      ← Divisor.conorm_zeros k F hL hF v₀, Divisor.degree_conorm_of_finrank_eq_one k F hL hfk_one]
  have hdeg_scale : Divisor.degree (shiftedUnitGcdDivisor hF hind.one_sub_left_ne_zero
      hind.one_sub_right_ne_zero) =
      (d₀ : ℤ) * Divisor.degree (shiftedUnitGcdDivisor hL hind₀.one_sub_left_ne_zero
        hind₀.one_sub_right_ne_zero) := by
    have hconorm : Divisor.conorm k F (shiftedUnitGcdDivisor hL hind₀.one_sub_left_ne_zero
        hind₀.one_sub_right_ne_zero) =
        shiftedUnitGcdDivisor hF hind.one_sub_left_ne_zero hind.one_sub_right_ne_zero := by
      refine WeilDivisor.ext fun P ↦ ?_
      rw [Divisor.coeff_conorm, coeff_shiftedUnitGcdDivisor, coeff_shiftedUnitGcdDivisor]
      have h1u : P.ord ((1 : F) - (u : F)) =
          (Place.ramificationIdx L P : ℤ) * (P.restrict k L).ord ((1 : L) - (u₀ : L)) := by
        have hmap1u : algebraMap L F ((1 : L) - (u₀ : L)) = (1 : F) - (u : F) := by
          rw [map_sub, map_one]; rfl
        rw [← hmap1u, P.ord_algebraMap_restrict k L]
      have h1v : P.ord ((1 : F) - (v : F)) =
          (Place.ramificationIdx L P : ℤ) * (P.restrict k L).ord ((1 : L) - (v₀ : L)) := by
        have hmap1v : algebraMap L F ((1 : L) - (v₀ : L)) = (1 : F) - (v : F) := by
          rw [map_sub, map_one]; rfl
        rw [← hmap1v, P.ord_algebraMap_restrict k L]
      rw [h1u, h1v, mul_min_of_nonneg _ _ (Int.natCast_nonneg _),
        mul_max_of_nonneg _ _ (Int.natCast_nonneg _),
        mul_max_of_nonneg _ _ (Int.natCast_nonneg _), mul_zero]
    rw [← hconorm, Divisor.degree_conorm_of_finrank_eq_one k F hL hfk_one]
  have hχ_scale : (d₀ : ℤ) * unitPairEulerChar hL u₀ v₀ ≤ unitPairEulerChar hF u v := by
    set S₀ := divisorSupport hL u₀ ∪ divisorSupport hL v₀
    set S := divisorSupport hF u ∪ divisorSupport hF v
    let E₀ : Divisor k L := ∑ Q ∈ S₀, WeilDivisor.ofPoint Q
    let E : Divisor k F := ∑ P ∈ S, WeilDivisor.ofPoint P
    have hmem_S : ∀ P : Place k F, P ∈ S ↔ P.restrict k L ∈ S₀ := fun P ↦ by
      have hu_supp : P ∈ divisorSupport hF u ↔ P.restrict k L ∈ divisorSupport hL u₀ := by
        rw [divisorSupport_def, divisorSupport_def, ← hu_map,
          ← Divisor.conorm_principal k F hL hF u₀, Divisor.mem_support_conorm_iff]
      have hv_supp : P ∈ divisorSupport hF v ↔ P.restrict k L ∈ divisorSupport hL v₀ := by
        rw [divisorSupport_def, divisorSupport_def, ← hv_map,
          ← Divisor.conorm_principal k F hL hF v₀, Divisor.mem_support_conorm_iff]
      simp only [S, S₀, Finset.mem_union, hu_supp, hv_supp]
    have hE₀_coeff : ∀ Q : Place k L, E₀.coeff Q = if Q ∈ S₀ then 1 else 0 :=
      WeilDivisor.coeff_sum_ofPoint S₀
    have hE_coeff : ∀ P : Place k F, E.coeff P = if P ∈ S then 1 else 0 :=
      WeilDivisor.coeff_sum_ofPoint S
    have hconorm_le : Divisor.conorm k F E₀ ≤ E + Divisor.tameDifferent k F hL := by
      refine WeilDivisor.le_iff.mpr fun P ↦ ?_
      rw [Divisor.coeff_conorm, WeilDivisor.coeff_add, hE₀_coeff, hE_coeff,
        Divisor.coeff_tameDifferent]
      have he_pos := Place.ramificationIdx_pos L P
      by_cases hPS : P ∈ S
      · have hPS₀ : P.restrict k L ∈ S₀ := (hmem_S P).mp hPS
        simp only [hPS, hPS₀, ↓reduceIte]
        omega
      · have hPS₀ : P.restrict k L ∉ S₀ := mt (hmem_S P).mpr hPS
        simp only [hPS, hPS₀, ↓reduceIte]
        omega
    have hdeg_E₀ : Divisor.degree E₀ = (S₀.card : ℤ) := by
      simp only [E₀, map_sum, Divisor.degree_ofPoint]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      exact Finset.sum_congr rfl fun Q _ ↦ by
        rw [Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hL, Nat.cast_one]
    have hdeg_E : Divisor.degree E = (S.card : ℤ) := by
      simp only [E, map_sum, Divisor.degree_ofPoint]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      exact Finset.sum_congr rfl fun P _ ↦ by
        rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, Nat.cast_one]
    have hdeg_conorm := Divisor.degree_le_of_le hconorm_le
    rw [Divisor.degree_conorm_of_finrank_eq_one k F hL hfk_one, Divisor.degree_add,
      hdeg_E₀, hdeg_E] at hdeg_conorm
    have hhurwitz := geometricDegree_mul_add_degree_tameDifferent_le hL hF hexL hex
    rw [geometricDegree_eq_finrank] at hhurwitz
    rw [unitPairEulerChar_eq_card_of_isAlgClosed hL u₀ v₀,
      unitPairEulerChar_eq_card_of_isAlgClosed hF u v]
    linarith
  have hcz₀ := corvajaZannier_gcd_bound_of_adjoin_eq_top hL hind₀ hdu₀ hgen₀
  have hd₀_R : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀_pos
  have hd₀_nonneg : (0 : ℝ) ≤ (d₀ : ℝ) := by positivity
  rw [hdeg_scale, hHu_scale, hHv_scale]
  push_cast
  have hscale_le := mul_le_mul_of_nonneg_left hcz₀ hd₀_nonneg
  rw [mul_max_of_nonneg _ _ hd₀_nonneg] at hscale_le
  refine hscale_le.trans (max_le_max ?_ ?_)
  · set A : ℝ := 2 * (functionFieldHeight hL (u₀ : L) : ℝ) *
      (functionFieldHeight hL (v₀ : L) : ℝ) * (unitPairEulerChar hL u₀ v₀ : ℝ)
    set B : ℝ := 2 * ((d₀ : ℝ) * (functionFieldHeight hL (u₀ : L) : ℝ)) *
      ((d₀ : ℝ) * (functionFieldHeight hL (v₀ : L) : ℝ)) * (unitPairEulerChar hF u v : ℝ)
    have hχ₀_nonneg : (0 : ℝ) ≤ (unitPairEulerChar hL u₀ v₀ : ℝ) := by
      have := one_le_unitPairEulerChar_of_isMulIndepModConstants hL hexL hind₀
      exact_mod_cast (by omega : (0 : ℤ) ≤ unitPairEulerChar hL u₀ v₀)
    have hχ_nonneg : (0 : ℝ) ≤ (unitPairEulerChar hF u v : ℝ) := by
      have := one_le_unitPairEulerChar_of_isMulIndepModConstants hF hex hind
      exact_mod_cast (by omega : (0 : ℤ) ≤ unitPairEulerChar hF u v)
    have hA_nonneg : 0 ≤ A := by positivity
    have hB_nonneg : 0 ≤ B := by positivity
    have hχR : (d₀ : ℝ) * (unitPairEulerChar hL u₀ v₀ : ℝ) ≤
        (unitPairEulerChar hF u v : ℝ) := by exact_mod_cast hχ_scale
    have hd3_le : (d₀ : ℝ) ^ 3 * A ≤ B := by
      have heq : (d₀ : ℝ) ^ 3 * A = 2 * ((d₀ : ℝ) * (functionFieldHeight hL (u₀ : L) : ℝ)) *
          ((d₀ : ℝ) * (functionFieldHeight hL (v₀ : L) : ℝ)) *
          ((d₀ : ℝ) * (unitPairEulerChar hL u₀ v₀ : ℝ)) := by dsimp only [A]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hχR (by positivity)
    by_contra! hlt
    have hpow := pow_lt_pow_left₀ hlt (by positivity) (by decide : 3 ≠ 0)
    rw [mul_pow, mul_pow, mul_pow, show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow hB_nonneg (by decide),
      Real.rpow_inv_natCast_pow hA_nonneg (by decide)] at hpow
    linarith
  · have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hnum : (d₀ : ℝ) * (12 * (functionFieldHeight hL (u₀ : L) : ℝ) *
          (functionFieldHeight hL (v₀ : L) : ℝ)) ≤
        12 * ((d₀ : ℝ) * (functionFieldHeight hL (u₀ : L) : ℝ)) *
          ((d₀ : ℝ) * (functionFieldHeight hL (v₀ : L) : ℝ)) := by
      have : (d₀ : ℝ) ≤ (d₀ : ℝ) ^ 2 := by nlinarith
      have hprod_nonneg : (0 : ℝ) ≤ 12 * (functionFieldHeight hL (u₀ : L) : ℝ) *
          (functionFieldHeight hL (v₀ : L) : ℝ) := by positivity
      calc (d₀ : ℝ) * (12 * (functionFieldHeight hL (u₀ : L) : ℝ) *
              (functionFieldHeight hL (v₀ : L) : ℝ))
          ≤ (d₀ : ℝ) ^ 2 * (12 * (functionFieldHeight hL (u₀ : L) : ℝ) *
              (functionFieldHeight hL (v₀ : L) : ℝ)) :=
            mul_le_mul_of_nonneg_right this hprod_nonneg
        _ = 12 * ((d₀ : ℝ) * (functionFieldHeight hL (u₀ : L) : ℝ)) *
              ((d₀ : ℝ) * (functionFieldHeight hL (v₀ : L) : ℝ)) := by ring
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum hp_nonneg

/-- **Corvaja–Zannier GCD bound without `p`-th-power exclusions**: if `u, v : Fˣ` are
multiplicatively independent modulo `kˣ` over an algebraically closed field `k` of characteristic
`p > 0`, the Corvaja–Zannier inequality holds without assuming `D k F u ≠ 0` or `D k F v ≠ 0`:
whenever `u = w ^ p` (or `v = w ^ p`), `w ∉ k` gives `H(u) = p H(w) ≥ p`, so the elementary bound
`deg((1 - u)₀ ⊓ (1 - v)₀) ≤ min(H(u), H(v))` is already dominated by `12 H(u) H(v) / p`. -/
theorem corvajaZannier_gcd_bound_of_mulIndep {k F : Type*} [Field k] [IsAlgClosed k]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    {u v : Fˣ} (hind : IsMulIndepModConstants k F u v) :
    (Divisor.degree (shiftedUnitGcdDivisor hF hind.one_sub_left_ne_zero
        hind.one_sub_right_ne_zero) : ℝ) ≤
      max
        (3 * (2 * (functionFieldHeight hF (u : F) : ℝ) *
            (functionFieldHeight hF (v : F) : ℝ) *
            (unitPairEulerChar hF u v : ℝ)) ^ ((1 : ℝ) / 3))
        (12 * (functionFieldHeight hF (u : F) : ℝ) *
          (functionFieldHeight hF (v : F) : ℝ) / (p : ℝ)) := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  by_cases hdu : KaehlerDifferential.D k F (u : F) = 0
  · obtain ⟨w, hw⟩ := (IsFunctionField.D_eq_zero_iff_mem_fieldRange_frobenius hF p (u : F)).mp hdu
    have hw_eq : w ^ p = (u : F) := hw
    have hw_tr : Transcendental k w := by
      rw [Transcendental, hF.isAlgebraic_iff_mem_range_algebraMap hF hex]
      rintro ⟨c, hc⟩
      exact hind.left_notMem_range ⟨c ^ p, by rw [map_pow, hc, hw_eq]⟩
    have : FiniteDimensional k⟮w⟯ F := hF.finiteDimensional_adjoin hw_tr
    have hw_pos : 1 ≤ functionFieldHeight hF w := by
      rw [functionFieldHeight_eq_finrank_adjoin hF hw_tr]
      exact Module.finrank_pos
    have hHu_ge : p ≤ functionFieldHeight hF (u : F) := by
      rw [← hw_eq, functionFieldHeight_pow]
      exact le_mul_of_one_le_right (Nat.zero_le p) hw_pos
    have hdeg_le : (Divisor.degree (shiftedUnitGcdDivisor hF hind.one_sub_left_ne_zero
        hind.one_sub_right_ne_zero) : ℝ) ≤ (functionFieldHeight hF (v : F) : ℝ) := by
      exact_mod_cast (degree_shiftedUnitGcdDivisor_le_min_height hF
        hind.one_sub_left_ne_zero hind.one_sub_right_ne_zero).trans (min_le_right _ _)
    refine hdeg_le.trans (le_trans ?_ (le_max_right _ _))
    rw [le_div_iff₀ hp_pos]
    have hHu_real : (p : ℝ) ≤ (functionFieldHeight hF (u : F) : ℝ) := by exact_mod_cast hHu_ge
    have hHv_nonneg : (0 : ℝ) ≤ (functionFieldHeight hF (v : F) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · by_cases hdv : KaehlerDifferential.D k F (v : F) = 0
    · obtain ⟨w, hw⟩ :=
        (IsFunctionField.D_eq_zero_iff_mem_fieldRange_frobenius hF p (v : F)).mp hdv
      have hw_eq : w ^ p = (v : F) := hw
      have hw_tr : Transcendental k w := by
        rw [Transcendental, hF.isAlgebraic_iff_mem_range_algebraMap hF hex]
        rintro ⟨c, hc⟩
        exact hind.right_notMem_range ⟨c ^ p, by rw [map_pow, hc, hw_eq]⟩
      have : FiniteDimensional k⟮w⟯ F := hF.finiteDimensional_adjoin hw_tr
      have hw_pos : 1 ≤ functionFieldHeight hF w := by
        rw [functionFieldHeight_eq_finrank_adjoin hF hw_tr]
        exact Module.finrank_pos
      have hHv_ge : p ≤ functionFieldHeight hF (v : F) := by
        rw [← hw_eq, functionFieldHeight_pow]
        exact le_mul_of_one_le_right (Nat.zero_le p) hw_pos
      have hdeg_le : (Divisor.degree (shiftedUnitGcdDivisor hF hind.one_sub_left_ne_zero
          hind.one_sub_right_ne_zero) : ℝ) ≤ (functionFieldHeight hF (u : F) : ℝ) := by
        exact_mod_cast (degree_shiftedUnitGcdDivisor_le_min_height hF
          hind.one_sub_left_ne_zero hind.one_sub_right_ne_zero).trans (min_le_left _ _)
      refine hdeg_le.trans (le_trans ?_ (le_max_right _ _))
      rw [le_div_iff₀ hp_pos]
      have hHv_real : (p : ℝ) ≤ (functionFieldHeight hF (v : F) : ℝ) := by exact_mod_cast hHv_ge
      have hHu_nonneg : (0 : ℝ) ≤ (functionFieldHeight hF (u : F) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · exact corvajaZannier_gcd_bound hF hind hdu hdv

/-- **Corvaja–Zannier root-of-unity specialization bound**: if `x, y : Fˣ` are multiplicatively
independent modulo `kˣ`, `1 ≤ m`, `1 ≤ n`, and `ι : α → Place k F` is injective on `T : Finset α`
with `x, y` specializing modulo `𝔪_{ι t}` to `m`-th and `n`-th roots of unity in `k` for every
`t ∈ T`, then
`T.card ≤ max(3 (2 H(x) H(y) m n χ(x, y)) ^ (1 / 3), 12 H(x) H(y) m n / p)`. -/
theorem card_places_valuation_sub_lt_one_le {k F : Type*} [Field k] [IsAlgClosed k]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    {x y : Fˣ} (hind : IsMulIndepModConstants k F x y) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {α : Type*} (T : Finset α) (ι : α → Place k F) (hinj : Set.InjOn ι T)
    (hspec : ∀ t ∈ T, ∃ a b : k, a ^ m = 1 ∧ b ^ n = 1 ∧
      (ι t).valuation ((x : F) - algebraMap k F a) < 1 ∧
      (ι t).valuation ((y : F) - algebraMap k F b) < 1) :
    (T.card : ℝ) ≤
      max
        (3 * (2 * (functionFieldHeight hF (x : F) : ℝ) *
            (functionFieldHeight hF (y : F) : ℝ) *
            (m : ℝ) * (n : ℝ) * (unitPairEulerChar hF x y : ℝ)) ^ ((1 : ℝ) / 3))
        (12 * (functionFieldHeight hF (x : F) : ℝ) *
          (functionFieldHeight hF (y : F) : ℝ) * (m : ℝ) * (n : ℝ) / (p : ℝ)) := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hind_mn : IsMulIndepModConstants k F (x ^ m) (y ^ n) := hind.pow hm0 hn0
  have hcard_int : (T.card : ℤ) ≤ Divisor.degree (shiftedUnitGcdDivisor hF
      hind_mn.one_sub_left_ne_zero hind_mn.one_sub_right_ne_zero) :=
    card_le_degree_shiftedUnitGcdDivisor_of_valuation_sub_lt_one hF hm hn
      hind_mn.one_sub_left_ne_zero hind_mn.one_sub_right_ne_zero T ι hinj hspec
  have hcard_real : (T.card : ℝ) ≤ (Divisor.degree (shiftedUnitGcdDivisor hF
      hind_mn.one_sub_left_ne_zero hind_mn.one_sub_right_ne_zero) : ℝ) := by
    exact_mod_cast hcard_int
  have hcz := corvajaZannier_gcd_bound_of_mulIndep hF hind_mn
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    functionFieldHeight_pow, functionFieldHeight_pow,
    unitPairEulerChar_pow hF x y hm0 hn0] at hcz
  push_cast at hcz
  refine hcard_real.trans (hcz.trans (le_of_eq ?_))
  congr 1
  · congr 2; ring
  · ring

/-- **Corvaja–Zannier bound for multiplicative subgroup points on an irreducible plane curve**:
let `E` be a finite field of characteristic `p`, `K` an algebraically closed extension of `E`,
`φ : MvPolynomial (Fin 2) E` a bivariate polynomial whose base change `φ_K` to `K` is irreducible,
and `F / K` an algebraic function field containing units `x, y : Fˣ` that are multiplicatively
independent modulo `Kˣ` and satisfy `φ_K(x, y) = 0`. Then for any subgroups `L, H ≤ Eˣ`,
`|torusSubgroupZeros φ L H| ≤ max(3 (2 d_x d_y |L| |H| χ(x, y)) ^ (1 / 3), 12 d_x d_y |L| |H| / p)`,
where `d_x = H_{F/K}(x)` and `d_y = H_{F/K}(y)`. -/
theorem card_torusSubgroupZeros_le {E : Type*} [Field E] [Fintype E]
    {p : ℕ} [Fact p.Prime] [CharP E p] {K : Type*} [Field K] [IsAlgClosed K] [Algebra E K]
    {F : Type*} [Field F] [Algebra K F] (hF : IsFunctionField K F)
    {φ : MvPolynomial (Fin 2) E} (hφ : Irreducible (MvPolynomial.map (algebraMap E K) φ))
    {x y : Fˣ} (hind : IsMulIndepModConstants K F x y)
    (heval : MvPolynomial.aeval ![(x : F), (y : F)] (MvPolynomial.map (algebraMap E K) φ) = 0)
    (L H : Subgroup Eˣ) :
    ((torusSubgroupZeros φ L H).card : ℝ) ≤
      max
        (3 * (2 * (functionFieldHeight hF (x : F) : ℝ) *
            (functionFieldHeight hF (y : F) : ℝ) *
            (Nat.card L : ℝ) * (Nat.card H : ℝ) *
            (unitPairEulerChar hF x y : ℝ)) ^ ((1 : ℝ) / 3))
        (12 * (functionFieldHeight hF (x : F) : ℝ) *
          (functionFieldHeight hF (y : F) : ℝ) *
          (Nat.card L : ℝ) * (Nat.card H : ℝ) / (p : ℝ)) := by
  classical
  have : CharP K p := charP_of_injective_algebraMap (algebraMap E K).injective p
  have hex : IsIntegrallyClosedIn K F := isIntegrallyClosedIn_of_isAlgClosed
  have hx_tr : Transcendental K (x : F) := by
    rw [Transcendental, hF.isAlgebraic_iff_mem_range_algebraMap hF hex]
    exact hind.left_notMem_range
  have hm : 1 ≤ Nat.card L := Nat.card_pos
  have hn : 1 ≤ Nat.card H := Nat.card_pos
  set T := torusSubgroupZeros φ L H
  let P_def : Place K F := (Place.exists_ord_pos hF hx_tr).choose
  have heval_map : ∀ (ψ : MvPolynomial (Fin 2) E) (a b : E),
      MvPolynomial.eval ![algebraMap E K a, algebraMap E K b]
        (MvPolynomial.map (algebraMap E K) ψ) =
      algebraMap E K (MvPolynomial.eval ![a, b] ψ) := fun ψ a b ↦ by
    induction ψ using MvPolynomial.induction_on with
    | C c => simp
    | add r s hr hs => simp only [map_add, hr, hs]
    | mul_X r i hr => fin_cases i <;> simp [map_mul, hr]
  have hexists_P : ∀ t ∈ T, ∃ P : Place K F,
      P.valuation ((x : F) - algebraMap K F (algebraMap E K (t.1 : E))) < 1 ∧
      P.valuation ((y : F) - algebraMap K F (algebraMap E K (t.2 : E))) < 1 := by
    intro t ht
    obtain ⟨_, _, hpt⟩ := mem_torusSubgroupZeros.mp ht
    exact exists_place_valuation_sub_lt_one_of_aeval_eq_zero hF hφ hx_tr heval
      (by rw [heval_map, hpt, map_zero])
  let ι : Eˣ × Eˣ → Place K F := fun t ↦
    if ht : t ∈ T then (hexists_P t ht).choose else P_def
  have hι_spec : ∀ t (ht : t ∈ T),
      (ι t).valuation ((x : F) - algebraMap K F (algebraMap E K (t.1 : E))) < 1 ∧
      (ι t).valuation ((y : F) - algebraMap K F (algebraMap E K (t.2 : E))) < 1 := fun t ht ↦ by
    simpa [ι, ht] using (hexists_P t ht).choose_spec
  have hinj : Set.InjOn ι T := by
    intro t₁ ht₁ t₂ ht₂ h12
    have h₁ := hι_spec t₁ ht₁
    have h₂ := hι_spec t₂ ht₂
    rw [← h12] at h₂
    have heq1 : (t₁.1 : E) = (t₂.1 : E) :=
      (algebraMap E K).injective (eq_of_place_valuation_sub_lt_one h₁.1 h₂.1)
    have heq2 : (t₁.2 : E) = (t₂.2 : E) :=
      (algebraMap E K).injective (eq_of_place_valuation_sub_lt_one h₁.2 h₂.2)
    exact Prod.ext (Units.ext heq1) (Units.ext heq2)
  refine card_places_valuation_sub_lt_one_le hF hind hm hn T ι hinj fun t ht ↦ ?_
  obtain ⟨htL, htH, _⟩ := mem_torusSubgroupZeros.mp ht
  have hpowL : (t.1 : E) ^ Nat.card L = 1 := by
    have hg : (⟨t.1, htL⟩ : L) ^ Nat.card L = 1 := pow_card_eq_one'
    have hu : t.1 ^ Nat.card L = 1 := congrArg Subtype.val hg
    rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
  have hpowH : (t.2 : E) ^ Nat.card H = 1 := by
    have hg : (⟨t.2, htH⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
    have hu : t.2 ^ Nat.card H = 1 := congrArg Subtype.val hg
    rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
  exact ⟨algebraMap E K (t.1 : E), algebraMap E K (t.2 : E),
    by rw [← map_pow, hpowL, map_one], by rw [← map_pow, hpowH, map_one],
    (hι_spec t ht).1, (hι_spec t ht).2⟩

end TauCeti
