/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.DoubleSchubert.SingleSchubert
public import PaperLib.RepresentationTheory.HeckeAlgebra.QuiverHecke.DividedDifference
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import PaperLib.Combinatorics.DoubleSchubert.DominantPerm
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Demazure and Grassmannian Schur Identifications for Schubert Polynomials

Connects the finitary symmetric-group single Schubert polynomial `schubertPoly` to the
finite-alphabet Demazure divided-difference polynomial `PaperLib.MvPolynomial.schubertDemazurePoly`
and, on Grassmannian permutations, to the Schur polynomial `TauCeti.diagramSchurPoly`. All results
are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Combinatorics.DoubleSchubert.schubertPoly_eq_schubertDemazurePoly`: exact agreement of
  `schubertPoly R (ofPermFin n w)` with `MvPolynomial.rename Fin.val (schubertDemazurePoly R w)`.
* `PaperLib.Combinatorics.DoubleSchubert.schubertPoly_grassmannianPerm`: Grassmannian Schubert
  equals Schur, identifying `schubertPoly R (grassmannianPerm μ m)` with
  `MvPolynomial.rename Fin.val (diagramSchurPoly m R μ)` whenever `μ.colLen 0 ≤ m`, via dominant
  shift by `longestPerm (m - 1)` and Jacobi's bialternant identity.
* `PaperLib.Combinatorics.DoubleSchubert.schubertPoly_grassmannianPerm_two_one`: concrete
  evaluation $\mathfrak{S}_{w_{(2,1); 2}}(x) = x_0^2 x_1 + x_0 x_1^2 = s_{(2,1)}(x_0, x_1)$.
* `PaperLib.Combinatorics.DoubleSchubert.diagramSchurPoly_one_two_one_ne_schubertPoly`: rank
  boundary sharpness at $\mu = (2, 1)$ and $m = 1 < \mu'_0 = 2$.
* `PaperLib.Combinatorics.DoubleSchubert.schubertPoly_swapPerm_one_three`: five-term
  non-Grassmannian witness $\mathfrak{S}_{t_{1, 3}}(x)$ (`1432`).

## References

* S. C. Billey, W. Jockusch, and R. P. Stanley, *Some combinatorial properties of Schubert
  polynomials*, J. Algebraic Combin. 2 (1993), no. 4, 345–374, doi:10.1023/A:1022419800503.
* N. Bergeron and S. Billey, *RC-graphs and Schubert polynomials*, Experiment. Math. 2 (1993),
  no. 4, 257–269, doi:10.1080/10586458.1993.10504567.
* S. Fomin and R. P. Stanley, *Schubert polynomials and the nilCoxeter algebra*, Adv. Math. 103
  (1994), no. 2, 196–207, doi:10.1006/aima.1994.1009.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press, 1995,
  doi:10.1093/oso/9780198534891.001.0001.
* W. Fulton, *Young Tableaux: With Applications to Representation Theory and Geometry*, Cambridge
  Univ. Press, 1997, doi:10.1017/CBO9780511626241.
* A. Knutson and E. Miller, *Gröbner geometry of Schubert polynomials*, Ann. of Math. (2) 161
  (2005), no. 3, 1245–1318, doi:10.4007/annals.2005.161.1245.
* E. Miller and B. Sturmfels, *Combinatorial Commutative Algebra*, Graduate Texts in Mathematics,
  vol. 227, Springer, 2005, doi:10.1007/b138602.

## Tags

Schubert polynomial, Demazure polynomial, Schur polynomial, Grassmannian permutation,
divided difference, Young diagram
-/

public section

open _root_.Combinatorics.DoubleSchubert (DoublePoly IsDominant SymmInf adjNatDivDiff
  adjNatDivDiff_eq_iff apply_lt_of_mem_symmSubgroup coe_simpleReflection coe_swapPerm
  coxeterLength coxeterLength_elemCyclePerm coxeterLength_grassmannianPerm
  coxeterLength_longestPerm divDiff divDiff_eq_prod_of_reduced divDiff_schubertPoly
  doubleSchubert_eq_of_mem_symmSubgroup elemCyclePerm elemCyclePerm_of_le evalCoeffZero
  evalCoeffZero_def exists_mem_symmSubgroup grassmannianPerm grassmannianPerm_apply_of_lt
  grassmannianPerm_strictMono_ge isDominant_iff_succ_le lehmerCode lehmerCode_apply_eq_card_Ioo
  lehmerCode_eq_zero_iff_forall_lt lehmerCode_grassmannianPerm lehmerCode_injective
  lehmerCode_longestPerm_of_gt lehmerCode_longestPerm_of_le longestPerm longestPerm_apply_of_gt
  longestPerm_apply_of_le longestPerm_def longestPerm_mem_symmSubgroup map_divDiff
  map_schubertPoly ofPermFin ofPermFin_mem_symmSubgroup schubertPoly schubertPoly_def
  schubertPoly_eq_divDiff_longestPerm schubertPoly_longestPerm schubertPoly_ne_zero
  schubertPoly_of_isDominant schubertPoly_one splitFinAlgEquiv splitFinAlgEquiv_X_of_lt
  splitFinAlgEquiv_divDiff sum_lehmerCode_eq_coxeterLength sum_range_lehmerCode_eq_coxeterLength
  swapPerm swapPerm_inv swapPerm_mem_symmSubgroup symmSubgroup symmSubgroupEquivPermFin_ofPermFin
  symmSubgroup_mono topDoubleSchubert topDoubleSchubert_def wordProd wordProd_cons wordProd_nil
  xPoly yPoly)

namespace PaperLib.Combinatorics.DoubleSchubert

section DemazureAndGrassmannianSchur

open PaperLib.MvPolynomial

private lemma evalCoeffZero_divDiff {R : Type*} [CommRing R] (w : SymmInf) (P : DoublePoly R) :
    evalCoeffZero R (divDiff (MvPolynomial ℕ R) w P) = divDiff R w (evalCoeffZero R P) := by
  rw [evalCoeffZero_def]
  exact map_divDiff (MvPolynomial.eval (fun _ ↦ (0 : R))) w P

private lemma map_permDividedDiff_poly {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂] {n : ℕ}
    (ψ : S₁ →+* S₂) (w : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) S₁) :
    MvPolynomial.map ψ (permDividedDiff S₁ w f) =
      permDividedDiff S₂ w (MvPolynomial.map ψ f) := by
  obtain ⟨ω, hω, rfl⟩ := (TauCeti.permCoxeterSystem n).exists_isReduced w
  rw [permDividedDiff_wordProd hω, permDividedDiff_wordProd hω]
  clear hω; induction ω generalizing f with
  | nil => simp
  | cons r ω ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    have hadj : ∀ g, MvPolynomial.map ψ (adjDividedDiff S₁ r g) =
        adjDividedDiff S₂ r (MvPolynomial.map ψ g) := fun g ↦ by
      symm; rw [adjDividedDiff_eq_iff]
      simpa only [map_mul, map_sub, MvPolynomial.map_X, MvPolynomial.map_rename] using
        congrArg (MvPolynomial.map ψ) (mul_adjDividedDiff (R := S₁) r g)
    rw [hadj, ih]

private lemma splitFinAlgEquiv_rename_val {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) :
    splitFinAlgEquiv R n (MvPolynomial.rename Fin.val f) = MvPolynomial.map MvPolynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, splitFinAlgEquiv_X_of_lt R i.isLt]

private lemma divDiff_ofPermFin_rename_val {R : Type*} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) R) :
    divDiff R (ofPermFin n σ) (MvPolynomial.rename Fin.val f) =
      MvPolynomial.rename Fin.val (permDividedDiff R σ f) := by
  apply (splitFinAlgEquiv R n).injective
  rw [splitFinAlgEquiv_divDiff (ofPermFin_mem_symmSubgroup n σ),
    symmSubgroupEquivPermFin_ofPermFin, splitFinAlgEquiv_rename_val,
    splitFinAlgEquiv_rename_val, map_permDividedDiff_poly]

private lemma evalCoeffZero_topDoubleSchubert (R : Type*) [CommRing R] (m : ℕ) :
    evalCoeffZero R (topDoubleSchubert R m) =
      MvPolynomial.rename Fin.val (staircaseMonomial R (m + 1)) := by
  rw [topDoubleSchubert_def, map_prod, staircaseMonomial_def, map_prod]
  simp only [map_pow, MvPolynomial.rename_X, Nat.add_sub_cancel]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ (MvPolynomial.X i : MvPolynomial ℕ R) ^ (m - i)),
    Finset.prod_range_succ, Nat.sub_self, pow_zero, mul_one]
  have hfilter : ((Finset.range m ×ˢ Finset.range m).filter fun p : ℕ × ℕ ↦ p.1 + p.2 < m) =
      ((Finset.range m).sigma (fun i ↦ Finset.range (m - i))).image fun q ↦ (q.1, q.2) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
      Finset.mem_sigma, Sigma.exists, Prod.mk.injEq]
    exact ⟨fun ⟨⟨hi, _⟩, hij⟩ ↦
        ⟨i, j, ⟨hi, Nat.lt_sub_of_add_lt (Nat.add_comm i j ▸ hij)⟩, rfl, rfl⟩,
      fun ⟨_, _, ⟨hi, hij⟩, rfl, rfl⟩ ↦
        ⟨⟨hi, lt_of_lt_of_le hij (Nat.sub_le _ _)⟩, Nat.add_comm j i ▸ Nat.add_lt_of_lt_sub hij⟩⟩
  rw [hfilter, Finset.prod_image (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h ↦ by
      simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)),
    Finset.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_congr rfl fun j _ ↦ show evalCoeffZero R (xPoly i - yPoly j) =
      (MvPolynomial.X i : MvPolynomial ℕ R) by simp]
  rw [Finset.prod_const, Finset.card_range]

/-- Agreement with `PaperLib.MvPolynomial.schubertDemazurePoly`: for every
$w \in \mathrm{Perm}(\mathrm{Fin}\,n)$, $\mathfrak{S}_w(x)$ is the inclusion of
`PaperLib.MvPolynomial.schubertDemazurePoly R w`. -/
theorem schubertPoly_eq_schubertDemazurePoly (R : Type*) [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) :
    schubertPoly R (ofPermFin n w) =
      MvPolynomial.rename Fin.val (schubertDemazurePoly R w) := by
  rcases n with _ | m
  · rw [Subsingleton.elim w 1, map_one, schubertPoly_one, schubertDemazurePoly_def,
      Subsingleton.elim (1⁻¹ * Fin.revPerm : Equiv.Perm (Fin 0)) 1,
      permDividedDiff_one, one_apply_eq_self,
      staircaseMonomial_zero, map_one]
  · rw [schubertPoly_def,
      doubleSchubert_eq_of_mem_symmSubgroup (ofPermFin_mem_symmSubgroup (m + 1) w),
      evalCoeffZero_divDiff, evalCoeffZero_topDoubleSchubert, longestPerm_def, ← map_inv,
      ← map_mul, divDiff_ofPermFin_rename_val, schubertDemazurePoly_def]

private lemma prod_map_adjDividedDiff_mul_of_isSymmetric {R : Type*} [CommRing R] {n : ℕ}
    (ω : List (Fin (n - 1))) {P : MvPolynomial (Fin n) R} (hP : P.IsSymmetric)
    (g : MvPolynomial (Fin n) R) :
    ((ω.map (adjDividedDiff R)).prod) (P * g) =
      P * ((ω.map (adjDividedDiff R)).prod) g := by
  induction ω generalizing g with
  | nil => simp
  | cons r ω ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [ih g, adjDividedDiff_apply,
      swapDividedDiff_mul_of_rename_swap_eq _ (by
        rw [← TauCeti.BraidGroup.transposition_eq_swap]
        exact hP _), ← adjDividedDiff_apply]

private lemma permDividedDiff_mul_of_isSymmetric {R : Type*} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) {P : MvPolynomial (Fin n) R} (hP : P.IsSymmetric)
    (g : MvPolynomial (Fin n) R) :
    permDividedDiff R w (P * g) = P * permDividedDiff R w g := by
  obtain ⟨ω, hω, rfl⟩ := (TauCeti.permCoxeterSystem n).exists_isReduced w
  rw [permDividedDiff_wordProd hω]
  exact prod_map_adjDividedDiff_mul_of_isSymmetric ω hP g

private lemma permDividedDiff_revPerm_rename_transposition {R : Type*} [CommRing R] {n : ℕ}
    (r : Fin (n - 1)) (g : MvPolynomial (Fin n) R) :
    permDividedDiff R (Fin.revPerm : Equiv.Perm (Fin n))
        (MvPolynomial.rename (TauCeti.BraidGroup.transposition r) g) =
      -permDividedDiff R (Fin.revPerm : Equiv.Perm (Fin n)) g := by
  have hw0 := isLongest_permCoxeterSystem_revPerm n
  have hlen := hw0.length_mul_add_length (TauCeti.BraidGroup.transposition r)
  have hrev_inv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
    inv_eq_of_mul_eq_one_right (by ext i; simp)
  have hinv_len : (TauCeti.permCoxeterSystem n).length
      (Fin.revPerm * TauCeti.BraidGroup.transposition r : Equiv.Perm (Fin n)) =
      (TauCeti.permCoxeterSystem n).length
        (TauCeti.BraidGroup.transposition r * Fin.revPerm : Equiv.Perm (Fin n)) := by
    rw [← (TauCeti.permCoxeterSystem n).length_inv, mul_inv_rev,
      TauCeti.BraidGroup.transposition_eq_swap, Equiv.swap_inv, hrev_inv]
  have hmul : (Fin.revPerm * TauCeti.BraidGroup.transposition r : Equiv.Perm (Fin n)) *
      TauCeti.BraidGroup.transposition r = Fin.revPerm := by
    rw [mul_assoc, TauCeti.BraidGroup.transposition_mul_self, mul_one]
  have hadd : (TauCeti.permCoxeterSystem n).length
      ((Fin.revPerm * TauCeti.BraidGroup.transposition r) *
        TauCeti.BraidGroup.transposition r : Equiv.Perm (Fin n)) =
      (TauCeti.permCoxeterSystem n).length
        (Fin.revPerm * TauCeti.BraidGroup.transposition r : Equiv.Perm (Fin n)) +
      (TauCeti.permCoxeterSystem n).length (TauCeti.BraidGroup.transposition r) := by
    rw [hmul, hinv_len]; exact hlen.symm
  have hop := permDividedDiff_mul_of_length_add (R := R) hadd
  rw [hmul, permDividedDiff_transposition] at hop
  rw [← hop, mul_apply_eq_comp, mul_apply_eq_comp, adjDividedDiff_apply,
    TauCeti.BraidGroup.transposition_eq_swap, swapDividedDiff_rename_swap_self,
    ← adjDividedDiff_apply, map_neg]

private lemma permDividedDiff_revPerm_rename {R : Type*} [CommRing R] {n : ℕ}
    (π : Equiv.Perm (Fin n)) (g : MvPolynomial (Fin n) R) :
    permDividedDiff R (Fin.revPerm : Equiv.Perm (Fin n)) (MvPolynomial.rename π g) =
      Equiv.Perm.sign π • permDividedDiff R (Fin.revPerm : Equiv.Perm (Fin n)) g := by
  obtain ⟨ω, -, rfl⟩ := (TauCeti.permCoxeterSystem n).exists_isReduced π
  induction ω with
  | nil => simp
  | cons r ω ih =>
    rw [CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple, Equiv.Perm.coe_mul,
      ← MvPolynomial.rename_rename, permDividedDiff_revPerm_rename_transposition, ih,
      map_mul, mul_smul, TauCeti.BraidGroup.transposition_eq_swap,
      Equiv.Perm.sign_swap (TauCeti.BraidGroup.strand_ne_strandSucc r),
      Units.smul_def, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]

private lemma permDividedDiff_revPerm_alternant (N : ℕ) (e : Fin N → ℕ) :
    permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin N))
        (TauCeti.alternant (Fin N) ℤ e) =
      (Nat.factorial N : ℤ) •
        permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin N))
          (∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) ℤ) ^ e i) := by
  rw [TauCeti.alternant_eq_sum, map_sum]
  have hterm : ∀ τ : Equiv.Perm (Fin N),
      permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin N))
        (Equiv.Perm.sign τ • ∏ i : Fin N, (MvPolynomial.X (τ i) : MvPolynomial (Fin N) ℤ) ^
          e i) =
        permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin N))
          (∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) ℤ) ^ e i) := fun τ ↦ by
    have hprod : (∏ i : Fin N, (MvPolynomial.X (τ i) : MvPolynomial (Fin N) ℤ) ^ e i) =
        MvPolynomial.rename τ
          (∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) ℤ) ^ e i) := by
      rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ by simp
    rw [Units.smul_def, map_smul, hprod, permDividedDiff_revPerm_rename, Units.smul_def,
      ← mul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, natCast_zsmul]

private lemma permDividedDiff_revPerm_alternant_staircase (N : ℕ) :
    permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin N))
        (TauCeti.alternant (Fin N) ℤ (fun j ↦ N - 1 - j)) =
      (Nat.factorial N : ℤ) • (1 : MvPolynomial (Fin N) ℤ) := by
  rw [permDividedDiff_revPerm_alternant, ← staircaseMonomial_def,
    permDividedDiff_revPerm_staircaseMonomial]

private lemma permDividedDiff_revPerm_beta_monomial (N : ℕ) (μ : YoungDiagram)
    (hm : μ.colLen 0 ≤ N) :
    permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin N))
        (∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) ℤ) ^ μ.betaNumber N i.val) =
      TauCeti.diagramSchurPoly N ℤ μ := by
  have hbi := congrArg (permDividedDiff ℤ (Fin.revPerm : Equiv.Perm (Fin N)))
    (TauCeti.diagramSchurPoly_mul_alternant (R := ℤ) N μ hm)
  rw [permDividedDiff_mul_of_isSymmetric Fin.revPerm (TauCeti.isSymmetric_diagramSchurPoly N ℤ μ),
    permDividedDiff_revPerm_alternant_staircase, mul_smul_comm, mul_one,
    permDividedDiff_revPerm_alternant] at hbi
  ext d
  have hd := congrArg (fun p : MvPolynomial (Fin N) ℤ ↦ p.coeff d) hbi
  simp only [MvPolynomial.coeff_smul, smul_eq_mul] at hd
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)) hd).symm

private lemma lehmerCode_grassmannianPerm_mul_longestPerm (μ : YoungDiagram) (k i : ℕ) :
    lehmerCode (grassmannianPerm μ (k + 1) * longestPerm k) i =
      if i < k + 1 then μ.betaNumber (k + 1) i else 0 := by
  let u := grassmannianPerm μ (k + 1)
  let v := u * longestPerm k
  have hv_le : ∀ j ≤ k, (v : Equiv.Perm ℕ) j = (k - j) + μ.rowLen j := fun j hj ↦ by
    have hk : k - j < k + 1 := by omega
    simp only [v, u, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      longestPerm_apply_of_le hj, grassmannianPerm_apply_of_lt μ hk,
      show k + 1 - 1 - (k - j) = j by omega]
  have hv_gt : ∀ j ≥ k + 1, (v : Equiv.Perm ℕ) j = (u : Equiv.Perm ℕ) j := fun j hj ↦ by
    simp only [v, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      longestPerm_apply_of_gt (by omega : k < j)]
  split_ifs with hi
  · obtain ⟨N₀, hvN₀⟩ := exists_mem_symmSubgroup v
    set M := μ.betaNumber (k + 1) i
    set N := max N₀ (max (k + 1) (M + 1))
    have hvN : v ∈ symmSubgroup N := symmSubgroup_mono (le_max_left _ _) hvN₀
    have hv_eq : (v : Equiv.Perm ℕ) i = M := by
      dsimp only [M]; rw [hv_le i (by omega), YoungDiagram.betaNumber_def, Nat.add_sub_cancel]; ring
    rw [lehmerCode_apply_eq_card_Ioo hvN i]
    have hset : ((Finset.Ioo i N).filter fun j ↦ (v : Equiv.Perm ℕ) j < (v : Equiv.Perm ℕ) i) =
        (Finset.range N).filter fun j ↦ (v : Equiv.Perm ℕ) j < M := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range, hv_eq]
      refine ⟨fun ⟨⟨_, hjN⟩, hjv⟩ ↦ ⟨hjN, hjv⟩, fun ⟨hjN, hjv⟩ ↦ ⟨⟨?_, hjN⟩, hjv⟩⟩
      by_contra hji; have hjk : j ≤ k := by omega
      rw [hv_le j hjk] at hjv
      have hanti := μ.rowLen_anti j i (by omega)
      simp only [M, YoungDiagram.betaNumber_def, Nat.add_sub_cancel] at hjv; omega
    rw [hset, ← Finset.card_image_of_injective _ (v : Equiv.Perm ℕ).injective]
    have himg : ((Finset.range N).filter fun j ↦ (v : Equiv.Perm ℕ) j < M).image
        (v : Equiv.Perm ℕ) = Finset.range M := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨_, ⟨_, hjv⟩, hy⟩ ↦ hy ▸ hjv, fun hyM ↦ ?_⟩
      refine ⟨((v⁻¹ : SymmInf) : Equiv.Perm ℕ) y, ⟨?_, ?_⟩, ?_⟩
      · exact apply_lt_of_mem_symmSubgroup (inv_mem hvN) (by omega)
      · simpa using hyM
      · simp
    rw [himg, Finset.card_range]
  · rw [lehmerCode_eq_zero_iff_forall_lt]
    intro j hij
    rw [hv_gt i (by omega), hv_gt j (by omega)]
    exact grassmannianPerm_strictMono_ge μ (k + 1)
      (a := ⟨i, by omega⟩) (b := ⟨j, by omega⟩) hij

/-- **Grassmannian Schubert polynomials equal Schur polynomials**: for any Young diagram $\mu$
with $\mu'_0 \le m$ and any commutative ring $R$,
$\mathfrak{S}_{w_{\mu; m}}(x) = \mathrm{rename}\,\mathrm{Fin.val}\,(s_\mu(x_0, \dots, x_{m-1}))$. -/
theorem schubertPoly_grassmannianPerm (R : Type*) [CommRing R] (μ : YoungDiagram) (m : ℕ)
    (hm : μ.colLen 0 ≤ m) :
    schubertPoly R (grassmannianPerm μ m) =
      MvPolynomial.rename Fin.val (TauCeti.diagramSchurPoly m R μ) := by
  -- Step 1: Reduce to `R = ℤ` by base change along `Int.castRingHom R`.
  suffices hZ : schubertPoly ℤ (grassmannianPerm μ m) =
      MvPolynomial.rename Fin.val (TauCeti.diagramSchurPoly m ℤ μ) by
    rw [← map_schubertPoly (Int.castRingHom R) (grassmannianPerm μ m), hZ,
      MvPolynomial.map_rename, TauCeti.map_diagramSchurPoly]
  rcases m with _ | k
  -- Step 2: Handle the degenerate rank `m = 0`, where `μ = ⊥` and `w_{μ; 0} = 1`.
  · have hμ0 : μ = ⊥ := YoungDiagram.rowLen_injective (funext fun i ↦
      (YoungDiagram.rowLen_eq_zero_of_colLen_le (hm.trans (Nat.zero_le i))).trans
        (by simp : (⊥ : YoungDiagram).rowLen i = 0).symm)
    have hg1 : grassmannianPerm μ 0 = 1 := lehmerCode_injective <| by
      ext i; simp [lehmerCode_grassmannianPerm]
    subst hμ0; rw [hg1, schubertPoly_one, TauCeti.diagramSchurPoly_bot, map_one]
  -- Step 3: Shift `u = w_{μ; k + 1}` by `w₀ = longestPerm k` to the dominant permutation `v`.
  · set u := grassmannianPerm μ (k + 1)
    set w₀ := longestPerm k
    set v := u * w₀
    have hv_code : ∀ i : ℕ, lehmerCode v i = if i < k + 1 then μ.betaNumber (k + 1) i else 0 :=
      lehmerCode_grassmannianPerm_mul_longestPerm μ k
    have hv_dom : IsDominant v := (isDominant_iff_succ_le v).mpr fun i ↦ by
      rw [hv_code, hv_code]
      split_ifs with h1 h2 h2
      · exact (μ.betaNumber_lt_betaNumber (Nat.lt_succ_self i) h1).le
      · omega
      · exact Nat.zero_le _
      · exact le_rfl
    have hv_len : coxeterLength v = μ.card + (k + 1).choose 2 := by
      have hv_supp : ∀ i ≥ k + 1, lehmerCode v i = 0 := fun i hi ↦ by
        rw [hv_code, ite_eq_right (by omega)]
      rw [← sum_lehmerCode_eq_coxeterLength v,
        Finsupp.sum_of_support_subset _ (s := Finset.range (k + 1))
          (Finset.subset_iff.mpr fun i hi ↦ Finset.mem_range.mpr (by
            by_contra hge
            exact (Finsupp.mem_support_iff.mp hi) (hv_supp i (by omega)))) _ (fun _ _ ↦ rfl),
        ← Fin.sum_univ_eq_sum_range,
        Finset.sum_congr rfl (fun (i : Fin (k + 1)) _ ↦ by rw [hv_code, ite_eq_left i.isLt]),
        YoungDiagram.sum_betaNumber μ hm]
      congr 1
      rw [← coxeterLength_longestPerm k, ← sum_range_lehmerCode_eq_coxeterLength
        (longestPerm_mem_symmSubgroup k), ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [lehmerCode_longestPerm_of_le (Nat.le_of_lt_succ i.isLt), Nat.add_sub_cancel]
    -- Step 4: Recover `schubertPoly ℤ u` via `divDiff ℤ w₀` on `schubertPoly ℤ v`.
    have hstep : divDiff ℤ w₀ (schubertPoly ℤ v) = schubertPoly ℤ u := by
      have hmul : v * w₀⁻¹ = u := by simp [v]
      have hadd : coxeterLength (v * w₀⁻¹) + coxeterLength w₀ = coxeterLength v := by
        rw [hmul, coxeterLength_grassmannianPerm hm, coxeterLength_longestPerm, hv_len]
      rw [divDiff_schubertPoly, ite_eq_left hadd, hmul]
    have hv_poly : schubertPoly ℤ v = MvPolynomial.rename Fin.val
        (∏ i : Fin (k + 1), (MvPolynomial.X i : MvPolynomial (Fin (k + 1)) ℤ) ^
          μ.betaNumber (k + 1) i.val) := by
      rw [schubertPoly_of_isDominant hv_dom, MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_of_support_subset _ (s := Finset.range (k + 1))
          (fun i hi ↦ Finset.mem_range.mpr <| by
            by_contra hge
            exact (Finsupp.mem_support_iff.mp hi) (by rw [hv_code, ite_eq_right (by omega)]))
          _ (fun _ _ ↦ pow_zero _),
        map_prod, ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow, MvPolynomial.rename_X, hv_code, ite_eq_left i.isLt]
    rw [← hstep, hv_poly, show w₀ = ofPermFin (k + 1) Fin.revPerm from longestPerm_def k,
      divDiff_ofPermFin_rename_val, permDividedDiff_revPerm_beta_monomial (k + 1) μ hm]

end DemazureAndGrassmannianSchur

section Witnesses

private lemma colLen_zero_twoOne :
    (YoungDiagram.ofRowLens [2, 1] (by decide)).colLen 0 = 2 :=
  le_antisymm
    (not_lt.mp fun h ↦ by
      simpa using (YoungDiagram.mem_ofRowLens.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)).1)
    (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_ofRowLens.mpr ⟨by decide, by decide⟩))

/-- Concrete Grassmannian witness: for $\mu = (2, 1)$ and $m = 2$,
$\mathfrak{S}_{w_{(2,1); 2}}(x) = x_0^2 x_1 + x_0 x_1^2 = s_{(2,1)}(x_0, x_1)$. -/
theorem schubertPoly_grassmannianPerm_two_one :
    schubertPoly ℤ (grassmannianPerm (YoungDiagram.ofRowLens [2, 1] (by decide)) 2) =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  classical
  let μ := YoungDiagram.ofRowLens [2, 1] (by decide)
  rw [schubertPoly_grassmannianPerm ℤ μ 2 colLen_zero_twoOne.le]
  have hcells : μ.cells = {(0, 0), (0, 1), (1, 0)} := by
    ext ⟨i, j⟩
    simp only [μ, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens, List.length_cons,
      List.length_nil, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp
  have hfix : ∀ S : TauCeti.BoundedSSYT 2 μ, S.1 0 0 = 0 ∧ S.1 1 0 = 1 := fun S ↦ by
    have h00_lt : S.1 0 0 < S.1 1 0 :=
      S.1.col_strict (j := 0) zero_lt_one (by rw [← YoungDiagram.mem_cells, hcells]; simp)
    have h10_lt : S.1 1 0 < 2 := S.2 1 0 (by rw [← YoungDiagram.mem_cells, hcells]; simp)
    omega
  have hmk : ∀ b : Fin 2, ∃ T : TauCeti.BoundedSSYT 2 μ,
      T.1 0 1 = b.val ∧ T.weight =
        if b = 0 then Finsupp.single 0 2 + Finsupp.single 1 1
        else Finsupp.single 0 1 + Finsupp.single 1 2 := fun b ↦ by
    let f : ℕ → ℕ → ℕ := fun i j ↦
      if (i, j) = (0, 0) then 0 else if (i, j) = (0, 1) then b.val
      else if (i, j) = (1, 0) then 1 else 0
    have hbd : ∀ i j, (i, j) ∈ μ → f i j < 2 := fun i j hij ↦ by
      have hm : (i, j) ∈ μ.cells := hij; rw [hcells] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [f] <;> omega
    let T0 : SemistandardYoungTableau μ :=
      { entry := f
        row_weak' := fun {i j₁ j₂} hj h₂ ↦ by
          have hm : (i, j₂) ∈ μ.cells := h₂; rw [hcells] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> try omega
          obtain rfl : j₁ = 0 := by omega
          dsimp [f]; omega
        col_strict' := fun {i₁ i₂ j} hi h₂ ↦ by
          have hm : (i₂, j) ∈ μ.cells := h₂; rw [hcells] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> try omega
          obtain rfl : i₁ = 0 := by omega
          dsimp [f]; omega
        zeros' := fun {i j} hn ↦ by
          have hm : (i, j) ∉ μ.cells := hn; rw [hcells] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hm
          dsimp [f]; split_ifs <;> simp_all }
    have hT0 : ∀ i j, T0 i j = f i j := fun _ _ ↦ rfl
    refine ⟨⟨T0, hbd⟩, rfl, ?_⟩
    ext a
    fin_cases a <;>
    · rw [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply, hcells]
      simp only [Finset.card_filter, Finset.sum_insert (by decide : (0, 0) ∉ ({(0, 1), (1, 0)} :
        Finset (ℕ × ℕ))), Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)), hT0]
      fin_cases b <;> simp [f, Finsupp.add_apply]
  obtain ⟨T₀, hT₀v, hT₀w⟩ := hmk 0
  obtain ⟨T₁, hT₁v, hT₁w⟩ := hmk 1
  have hne : T₀ ≠ T₁ := fun h ↦ by
    have := congrArg (fun T : TauCeti.BoundedSSYT 2 μ ↦ T.1 0 1) h
    rw [hT₀v, hT₁v] at this; simp at this
  have huniv : (Finset.univ : Finset (TauCeti.BoundedSSYT 2 μ)) = {T₀, T₁} := by
    have heq_of : ∀ T S : TauCeti.BoundedSSYT 2 μ, T.1 0 1 = S.1 0 1 → T = S := fun T S h01 ↦ by
      refine Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ ?_)
      by_cases hm : (i, j) ∈ μ
      · rw [← YoungDiagram.mem_cells, hcells] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hfix T).1.trans (hfix S).1.symm
        · exact h01
        · exact (hfix T).2.trans (hfix S).2.symm
      · rw [T.1.zeros hm, S.1.zeros hm]
    ext T
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h01_lt : T.1 0 1 < 2 := T.2 0 1 (by rw [← YoungDiagram.mem_cells, hcells]; simp)
    rcases (by omega : T.1 0 1 = 0 ∨ T.1 0 1 = 1) with h01 | h01
    · exact Or.inl (heq_of T T₀ (h01.trans hT₀v.symm))
    · exact Or.inr (heq_of T T₁ (h01.trans hT₁v.symm))
  have hmon : ∀ a b : ℕ, MvPolynomial.rename Fin.val
      (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) (1 : ℤ)) =
      MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := fun a b ↦ by
    have heq : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ a * MvPolynomial.X 1 ^ b =
        MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
    rw [← heq, map_mul, map_pow, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_X]; rfl
  rw [TauCeti.diagramSchurPoly_eq_sum, huniv, Finset.sum_pair hne, hT₀w, hT₁w, ite_eq_left rfl,
    ite_eq_right (by decide : (1 : Fin 2) ≠ 0), map_add, hmon 2 1, hmon 1 2, pow_one, pow_one]

/-- Boundary sharpness witness: when $m < \mu'_0$ (here $\mu = (2, 1)$ and $m = 1$), the Schur
polynomial $s_\mu(x_0)$ vanishes while $\mathfrak{S}_{w_{\mu; 1}}(x)$ remains nonzero. -/
theorem diagramSchurPoly_one_two_one_ne_schubertPoly :
    MvPolynomial.rename Fin.val
        (TauCeti.diagramSchurPoly 1 ℤ (YoungDiagram.ofRowLens [2, 1] (by decide))) ≠
      schubertPoly ℤ (grassmannianPerm (YoungDiagram.ofRowLens [2, 1] (by decide)) 1) := by
  rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (by rw [colLen_zero_twoOne]; omega), map_zero]
  exact (schubertPoly_ne_zero (grassmannianPerm (YoungDiagram.ofRowLens [2, 1] (by decide)) 1)).symm

/-- Non-Grassmannian 5-term witness for $t_{1, 3}$ (`1432`):
$\mathfrak{S}_{t_{1, 3}}(x) = x_0^2 x_1 + x_0^2 x_2 + x_0 x_1^2 + x_0 x_1 x_2 + x_1^2 x_2$. -/
theorem schubertPoly_swapPerm_one_three :
    schubertPoly ℤ (swapPerm 1 3) =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 +
        MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 := by
  have hu : swapPerm 1 3 ∈ symmSubgroup 4 :=
    swapPerm_mem_symmSubgroup (by decide) (by decide)
  have hcyc : elemCyclePerm 3 3 = wordProd [0, 1, 2] := by
    rw [elemCyclePerm_of_le le_rfl, show List.Ico (3 - 3) 3 = [0, 1, 2] by decide]
  have hmul : (swapPerm 1 3)⁻¹ * longestPerm 3 = wordProd [0, 1, 2] := by
    rw [swapPerm_inv]
    ext x
    simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, coe_swapPerm,
      wordProd_cons, wordProd_nil, mul_one, coe_simpleReflection]
    rcases x with _ | _ | _ | _ | x
    · rw [longestPerm_apply_of_le (by decide)]; decide
    · rw [longestPerm_apply_of_le (by decide)]; decide
    · rw [longestPerm_apply_of_le (by decide)]; decide
    · rw [longestPerm_apply_of_le (by decide)]; decide
    · rw [longestPerm_apply_of_gt (by omega)]
      simp only [Equiv.swap_apply_of_ne_of_ne (by omega : x + 4 ≠ 2) (by omega : x + 4 ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by omega : x + 4 ≠ 1) (by omega : x + 4 ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by omega : x + 4 ≠ 0) (by omega : x + 4 ≠ 1),
        Equiv.swap_apply_of_ne_of_ne (by omega : x + 4 ≠ 1) (by omega : x + 4 ≠ 3)]
  have hlen : ([0, 1, 2] : List ℕ).length = coxeterLength (wordProd [0, 1, 2]) := by
    rw [← hcyc, coxeterLength_elemCyclePerm le_rfl]; rfl
  have htop : schubertPoly ℤ (longestPerm 3) =
      MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 := by
    rw [schubertPoly_longestPerm 3, MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_of_support_subset _ (s := Finset.range 3)
        (fun i hi ↦ Finset.mem_range.mpr <| by
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
          · exact (Finsupp.mem_support_iff.mp hi)
              (by rw [lehmerCode_longestPerm_of_le le_rfl, Nat.sub_self])
          · exact (Finsupp.mem_support_iff.mp hi) (lehmerCode_longestPerm_of_gt hgt))
        _ (fun _ _ ↦ pow_zero _)]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [lehmerCode_longestPerm_of_le (by decide : 0 ≤ 3),
      lehmerCode_longestPerm_of_le (by decide : 1 ≤ 3),
      lehmerCode_longestPerm_of_le (by decide : 2 ≤ 3)]
    norm_num
  have h2 : adjNatDivDiff ℤ 2 (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2) =
      MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 :=
    (adjNatDivDiff_eq_iff 2).mpr <| by
      simp only [map_mul, map_pow, MvPolynomial.rename_X, Equiv.swap_apply_def]
      norm_num; ring
  have h1 : adjNatDivDiff ℤ 1 (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2) =
      MvPolynomial.X 0 ^ 3 * (MvPolynomial.X 1 + MvPolynomial.X 2) :=
    (adjNatDivDiff_eq_iff 1).mpr <| by
      simp only [map_mul, map_pow, MvPolynomial.rename_X, Equiv.swap_apply_def]
      norm_num; ring
  have h0 : adjNatDivDiff ℤ 0 (MvPolynomial.X 0 ^ 3 * (MvPolynomial.X 1 + MvPolynomial.X 2)) =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 +
        MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 :=
    (adjNatDivDiff_eq_iff 0).mpr <| by
      simp only [map_mul, map_add, map_pow, MvPolynomial.rename_X, Equiv.swap_apply_def]
      norm_num; ring
  rw [schubertPoly_eq_divDiff_longestPerm hu, hmul, divDiff_eq_prod_of_reduced rfl hlen, htop]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    mul_apply_eq_comp]
  rw [h2, h1, h0]

end Witnesses

end PaperLib.Combinatorics.DoubleSchubert
