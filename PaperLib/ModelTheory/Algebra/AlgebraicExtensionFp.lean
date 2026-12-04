module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gessica Alecci, Ihsane Hadeg, Franziska
   Jahnke, Margarete Ketelsen, Isabella Negrini, "Definability via the tilting correspondence",
   arXiv:2605.23466, https://arxiv.org/abs/2605.23466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
-/

public import PaperLib.ModelTheory.Algebra.ValuedFieldUltrapower

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneCurveBound
import PaperLib.RingTheory.HahnSeries.Henselian
import PaperLib.RingTheory.Henselian.Valuation
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion

/-!
# Algebraic Extensions of $\mathbb{F}_p$: $t$-Henselianity and Absence of Embedded Residues

This module proves two foundational model-theoretic theorems on algebraic extensions $F$ of
$\mathbb{F}_p$ under standard Lean axioms, via Eisenstein absolute irreducibility of an
Artin–Schreier reciprocal plane curve combined with the Lang–Weil / Cafure–Matera plane-curve
bound (`MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_of_isAbsolutelyIrreducible`):

1. **Absence of embedded residue (`Field.not_hasEmbeddedResidue_of_isAlgebraic_zmod`):** if $F$ is
   an algebraic extension of $\mathbb{F}_p$ that is not algebraically closed, then $F$ does not have
   embedded residue (`¬ Field.HasEmbeddedResidue F`).
2. **$t$-Henselianity characterization (`Field.isAlgClosed_of_isAlgebraic_zmod_of_isTHenselian`):**
   if $F$ is an algebraic extension of $\mathbb{F}_p$, then $F$ is $t$-Henselian if and only if $F$
   is algebraically closed.

## Main declarations

- `Field.exists_monic_irreducible_zmod_no_root`: any non-algebraically-closed algebraic extension
  $F / \mathbb{F}_p$ admits a monic irreducible polynomial $Q \in \mathbb{F}_p[X]$ of degree
  $m \ge 2$ with $Q(0) \neq 0$ and no root in $F$.
- `Field.not_hasEmbeddedResidue_of_isAlgebraic_zmod`: `¬ Field.HasEmbeddedResidue F` for every
  algebraic extension $F / \mathbb{F}_p$ with `¬ IsAlgClosed F`.
- `Field.isAlgClosed_of_isAlgebraic_zmod_of_isTHenselian`: `Field.IsTHenselian F → IsAlgClosed F`
  for every algebraic extension $F / \mathbb{F}_p$.
- `Field.isTHenselian_iff_isAlgClosed_of_isAlgebraic_zmod`: equivalence
  `Field.IsTHenselian F ↔ IsAlgClosed F` for algebraic extensions $F / \mathbb{F}_p$.
-/

public section

universe u

open FirstOrder FirstOrder.Language Polynomial
open scoped Polynomial.Bivariate

namespace Field

open PaperLib.Field

section CurveMachinery

private lemma charP_of_injective_ringHom {R S : Type*} [Semiring R] [Semiring S] (p : ℕ)
    [CharP R p] (f : R →+* S) (hf : Function.Injective f) : CharP S p :=
  ⟨fun n ↦ by rw [← map_natCast f, map_eq_zero_iff f hf, CharP.cast_eq_zero_iff R p]⟩

/-- Every valuation subring of a finite field is `⊤`. -/
private theorem eq_top_of_finite_field {K : Type*} [_root_.Field K] [Finite K]
    (B : ValuationSubring K) : B = ⊤ := by
  ext x
  simp only [ValuationSubring.mem_top, iff_true]
  by_cases hx0 : x = 0
  · exact hx0 ▸ B.zero_mem
  · rcases B.mem_or_inv_mem x with hx | hxi
    · exact hx
    · let u : Kˣ := Units.mk0 x hx0
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite u)
      have hpowx : x ^ n = 1 := congrArg Units.val hpow
      have hxeq : x = (x⁻¹) ^ (n - 1) := by
        have h1 : x * x ^ (n - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hn, hpowx]
        have h2 : (x⁻¹) ^ (n - 1) * x ^ (n - 1) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
        exact mul_right_cancel₀ (pow_ne_zero (n - 1) hx0) (h1.trans h2.symm)
      rw [hxeq]
      exact pow_mem hxi (n - 1)

/-- Any algebraic extension `F` of `ZMod p` that is not algebraically closed admits a monic
irreducible polynomial `Q : (ZMod p)[X]` of degree `m ≥ 2` with `Q.coeff 0 ≠ 0` and no root in
`F`. -/
theorem exists_monic_irreducible_zmod_no_root {p : ℕ} [Fact p.Prime] {F : Type u} [_root_.Field F]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F] (hnotAlg : ¬ IsAlgClosed F) :
    ∃ Q : (ZMod p)[X],
      Q.Monic ∧ Irreducible Q ∧ 2 ≤ Q.natDegree ∧ Q.coeff 0 ≠ 0 ∧
        ∀ x : F, (Q.map (algebraMap (ZMod p) F)).eval x ≠ 0 := by
  classical
  have hnot_ex : ¬ ∀ g : F[X], g.Monic → Irreducible g → ∃ x : F, g.eval x = 0 :=
    fun hall ↦ hnotAlg (IsAlgClosed.of_exists_root F fun g hmon hirr ↦ hall g hmon hirr)
  push Not at hnot_ex
  obtain ⟨g, hg_mon, hg_irr, hg_no⟩ := hnot_ex
  let Ω := AlgebraicClosure F
  have _ : Algebra.IsAlgebraic (ZMod p) Ω := Algebra.IsAlgebraic.trans (ZMod p) F Ω
  have hgΩ_deg_ne : (g.map (algebraMap F Ω)).degree ≠ 0 := by
    rw [hg_mon.degree_map, Polynomial.degree_eq_natDegree hg_mon.ne_zero]
    exact ne_of_gt (Nat.cast_pos.mpr
      (Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hg_irr)))
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (g.map (algebraMap F Ω)) hgΩ_deg_ne
  rw [Polynomial.IsRoot.def] at hα
  have hα_not_F : ∀ x : F, algebraMap F Ω x ≠ α := fun x hx ↦ by
    have hev := Polynomial.eval_map_apply (f := algebraMap F Ω) x (p := g)
    rw [hx, hα] at hev
    exact hg_no x ((algebraMap F Ω).injective (hev.symm.trans (map_zero _).symm))
  have hα_int : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  let Q : (ZMod p)[X] := minpoly (ZMod p) α
  have hQ_mon : Q.Monic := minpoly.monic hα_int
  have hQ_irr : Irreducible Q := minpoly.irreducible hα_int
  have hQ_no_root : ∀ x : F, (Q.map (algebraMap (ZMod p) F)).eval x ≠ 0 := by
    intro x hx0
    have haev_x : Polynomial.aeval x Q = 0 := by
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
    have hx_int : IsIntegral (ZMod p) x := Algebra.IsIntegral.isIntegral x
    have hmp_x : minpoly (ZMod p) x = Q :=
      (minpoly.eq_of_irreducible_of_monic hQ_irr haev_x hQ_mon).symm
    let m : ℕ := Q.natDegree
    have hm_pos : 0 < m := minpoly.natDegree_pos hα_int
    let Ex : IntermediateField (ZMod p) F := IntermediateField.adjoin (ZMod p) ({x} : Set F)
    let Eα : IntermediateField (ZMod p) Ω := IntermediateField.adjoin (ZMod p) ({α} : Set Ω)
    have hfd_x : FiniteDimensional (ZMod p) Ex :=
      IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
        rcases Set.mem_singleton_iff.mp hz with rfl; exact hx_int
    have hfd_α : FiniteDimensional (ZMod p) Eα :=
      IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
        rcases Set.mem_singleton_iff.mp hz with rfl; exact hα_int
    have hfin_x : Finite Ex :=
      Finite.of_equiv _ (Module.Basis.ofVectorSpace (ZMod p) Ex).equivFun.toEquiv.symm
    have hfin_α : Finite Eα :=
      Finite.of_equiv _ (Module.Basis.ofVectorSpace (ZMod p) Eα).equivFun.toEquiv.symm
    let _ : Fintype Ex := Fintype.ofFinite Ex
    let _ : Fintype Eα := Fintype.ofFinite Eα
    have hcard_x : Fintype.card Ex = p ^ m := by
      rw [Module.card_eq_pow_finrank (K := ZMod p) (V := Ex), ZMod.card p,
        IntermediateField.adjoin.finrank hx_int, hmp_x]
    have hcard_α : Fintype.card Eα = p ^ m := by
      rw [Module.card_eq_pow_finrank (K := ZMod p) (V := Eα), ZMod.card p,
        IntermediateField.adjoin.finrank hα_int]
    let H : Polynomial Ω := Polynomial.X ^ (p ^ m) - Polynomial.X
    have hpm_gt1 : 1 < p ^ m := one_lt_pow₀ (Nat.Prime.one_lt Fact.out) hm_pos.ne'
    have hH_deg : H.natDegree = p ^ m := by
      dsimp [H]
      have hlt : (Polynomial.X : Polynomial Ω).degree <
          (Polynomial.X ^ (p ^ m) : Polynomial Ω).degree := by
        rw [Polynomial.degree_X, Polynomial.degree_X_pow]
        exact Nat.cast_lt.mpr hpm_gt1
      have hd := Polynomial.degree_sub_eq_left_of_degree_lt hlt
      rw [Polynomial.degree_X_pow] at hd
      exact Polynomial.natDegree_eq_of_degree_eq_some hd
    have hH_ne : H ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hH_deg; omega
    let ι : Ex →+* Ω := (algebraMap F Ω).comp Ex.val
    have hι_inj : Function.Injective ι := (algebraMap F Ω).injective.comp Subtype.val_injective
    let img : Finset Ω := Finset.univ.image ι
    have himg_sub : img ⊆ H.roots.toFinset := by
      intro z hz
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hH_ne, Polynomial.IsRoot.def]
      have hy_pow : y ^ (p ^ m) = y := by
        rw [← hcard_x]
        exact FiniteField.pow_card y
      have hι_pow : (ι y) ^ (p ^ m) = ι y := by rw [← map_pow, hy_pow]
      simp [H, hι_pow]
    have himg_card : img.card = p ^ m := by
      rw [Finset.card_image_of_injective _ hι_inj, Finset.card_univ, hcard_x]
    have hroots_le : H.roots.toFinset.card ≤ p ^ m :=
      (Multiset.toFinset_card_le H.roots).trans ((Polynomial.card_roots' H).trans hH_deg.le)
    have himg_eq : img = H.roots.toFinset :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hα_in_roots : α ∈ H.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hH_ne, Polynomial.IsRoot.def]
      let αE : Eα := ⟨α, IntermediateField.subset_adjoin (ZMod p) ({α} : Set Ω) rfl⟩
      have hαE_pow : αE ^ (p ^ m) = αE := by rw [← hcard_α]; exact FiniteField.pow_card αE
      have hα_pow : α ^ (p ^ m) = α := congrArg Subtype.val hαE_pow
      simp [H, hα_pow]
    rw [← himg_eq, Finset.mem_image] at hα_in_roots
    obtain ⟨y, _, hyα⟩ := hα_in_roots
    exact hα_not_F y.1 hyα
  have hm_ge2 : 2 ≤ Q.natDegree := by
    have hm_pos : 0 < Q.natDegree := minpoly.natDegree_pos hα_int
    by_contra hlt2
    have hm1 : Q.natDegree = 1 := by omega
    let Qf : F[X] := Q.map (algebraMap (ZMod p) F)
    have hQf_deg : Qf.degree = 1 := by
      rw [Polynomial.degree_eq_natDegree (hQ_mon.map _).ne_zero, hQ_mon.natDegree_map, hm1]
      rfl
    obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one hQf_deg
    exact hQ_no_root x hx
  have hQ0 : Q.coeff 0 ≠ 0 := by
    intro h0
    apply hQ_no_root 0
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, h0, map_zero]
  exact ⟨Q, hQ_mon, hQ_irr, hm_ge2, hQ0, hQ_no_root⟩

/-- In any ring `R` of characteristic `p`, `algebraMap (ZMod p) R c = (c.val : R)`. -/
private lemma zmod_algebraMap_eq_natCast {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra (ZMod p) R] (c : ZMod p) :
    algebraMap (ZMod p) R c = (c.val : R) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  exact map_natCast (algebraMap (ZMod p) R) c.val

/-- Evaluate `Q : (ZMod p)[X]` in an arbitrary `CommRing` via natural-number representatives. -/
private def evalZModPolyNat {p : ℕ} (Q : (ZMod p)[X]) {R : Type*} [CommRing R] (x : R) : R :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), ((Q.coeff i).val : R) * x ^ i

private def evalZModRecipNat {p : ℕ} (Q : (ZMod p)[X]) {R : Type*} [CommRing R] (z : R) : R :=
  ∑ j ∈ Finset.range (Q.natDegree + 1), ((Q.coeff (Q.natDegree - j)).val : R) * z ^ j

private lemma evalZModPolyNat_eq_eval_map {p : ℕ} [Fact p.Prime] (Q : (ZMod p)[X])
    {R : Type*} [CommRing R] [Algebra (ZMod p) R] (x : R) :
    evalZModPolyNat Q x = (Q.map (algebraMap (ZMod p) R)).eval x := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zmod_algebraMap_eq_natCast]

private lemma ringHom_evalZModPolyNat {p : ℕ} (Q : (ZMod p)[X]) {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f (evalZModPolyNat Q x) = evalZModPolyNat Q (f x) := by
  simp [evalZModPolyNat, map_sum, map_mul, map_pow]

private lemma ringHom_evalZModRecipNat {p : ℕ} (Q : (ZMod p)[X]) {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (z : R) :
    f (evalZModRecipNat Q z) = evalZModRecipNat Q (f z) := by
  simp [evalZModRecipNat, map_sum, map_mul, map_pow]

private lemma evalZModRecipNat_eq_pow_mul_inv {p : ℕ} [Fact p.Prime] (Q : (ZMod p)[X])
    {K : Type*} [_root_.Field K] {z : K} (hz : z ≠ 0) :
    evalZModRecipNat Q z = z ^ Q.natDegree * evalZModPolyNat Q z⁻¹ := by
  dsimp [evalZModRecipNat, evalZModPolyNat]
  rw [Finset.mul_sum]
  let m := Q.natDegree
  have hbij : ∑ j ∈ Finset.range (m + 1), ((Q.coeff (m - j)).val : K) * z ^ j =
      ∑ i ∈ Finset.range (m + 1), ((Q.coeff i).val : K) * z ^ (m - i) := by
    refine Finset.sum_bij (fun j _ ↦ m - j)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have h1 := Finset.mem_range.mp hj₁
        have h2 := Finset.mem_range.mp hj₂
        omega)
      (fun i hi ↦ ⟨m - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
        by have := Finset.mem_range.mp hi; omega⟩)
      (fun j hj ↦ by
        have h := Finset.mem_range.mp hj
        have hsub : m - (m - j) = j := by omega
        rw [hsub])
  rw [hbij]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : z ^ m * (z⁻¹) ^ i = z ^ (m - i) := by
    have hm_split : m = (m - i) + i := (Nat.sub_add_cancel hi_le).symm
    conv_lhs => rw [hm_split, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
  calc
    ((Q.coeff i).val : K) * z ^ (m - i) = ((Q.coeff i).val : K) * (z ^ m * (z⁻¹) ^ i) := by
      rw [hpow]
    _ = z ^ m * (((Q.coeff i).val : K) * (z⁻¹) ^ i) := by ring

/-- Artin–Schreier reciprocal bivariate polynomial over a field `E` of characteristic `p`:
`((t * Q(X₀))^p - X₀) * Q*(X₁) - X₁^m * Q(X₀)`. -/
private noncomputable def artinSchreierRecipCurve {p : ℕ} (Q : (ZMod p)[X])
    {E : Type*} [CommRing E] (t : E) : MvPolynomial (Fin 2) E :=
  ((MvPolynomial.C t * evalZModPolyNat Q (MvPolynomial.X 0)) ^ p - MvPolynomial.X 0) *
    evalZModRecipNat Q (MvPolynomial.X 1) -
    (MvPolynomial.X 1) ^ Q.natDegree * evalZModPolyNat Q (MvPolynomial.X 0)

private lemma eval_artinSchreierRecipCurve {p : ℕ} (Q : (ZMod p)[X])
    {E : Type*} [CommRing E] (t x₀ z : E) :
    MvPolynomial.eval ![x₀, z] (artinSchreierRecipCurve Q t) =
      ((t * evalZModPolyNat Q x₀) ^ p - x₀) * evalZModRecipNat Q z -
        z ^ Q.natDegree * evalZModPolyNat Q x₀ := by
  have hX0 : MvPolynomial.eval ![x₀, z] (MvPolynomial.X 0) = x₀ := by simp
  have hX1 : MvPolynomial.eval ![x₀, z] (MvPolynomial.X 1) = z := by simp
  dsimp [artinSchreierRecipCurve]
  simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C,
    ringHom_evalZModPolyNat Q (MvPolynomial.eval ![x₀, z]),
    ringHom_evalZModRecipNat Q (MvPolynomial.eval ![x₀, z]), hX0, hX1]

private lemma totalDegree_evalZModPolyNat_X0_le {p : ℕ} (Q : (ZMod p)[X])
    {E : Type*} [CommRing E] [Nontrivial E] :
    (evalZModPolyNat Q (MvPolynomial.X 0 : MvPolynomial (Fin 2) E)).totalDegree ≤ Q.natDegree := by
  dsimp [evalZModPolyNat]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro i hi
  have hi_le : i ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcast_C : (((Q.coeff i).val : MvPolynomial (Fin 2) E)) =
      MvPolynomial.C ((Q.coeff i).val : E) := by simp
  rw [hcast_C]
  refine MvPolynomial.totalDegree_mul _ _ |>.trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]; omega)

private lemma totalDegree_evalZModRecipNat_X1_le {p : ℕ} (Q : (ZMod p)[X])
    {E : Type*} [CommRing E] [Nontrivial E] :
    (evalZModRecipNat Q (MvPolynomial.X 1 : MvPolynomial (Fin 2) E)).totalDegree ≤ Q.natDegree := by
  dsimp [evalZModRecipNat]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro j hj
  have hj_le : j ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcast_C : (((Q.coeff (Q.natDegree - j)).val : MvPolynomial (Fin 2) E)) =
      MvPolynomial.C ((Q.coeff (Q.natDegree - j)).val : E) := by simp
  rw [hcast_C]
  refine MvPolynomial.totalDegree_mul _ _ |>.trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]; omega)

private lemma totalDegree_artinSchreierRecipCurve_le {p : ℕ} (Q : (ZMod p)[X])
    {E : Type*} [CommRing E] [Nontrivial E] (t : E) (hm : 1 ≤ Q.natDegree) (hp : 1 ≤ p) :
    (artinSchreierRecipCurve Q t).totalDegree ≤ p * Q.natDegree + Q.natDegree := by
  dsimp [artinSchreierRecipCurve]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_
      (totalDegree_evalZModRecipNat_X1_le Q))
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have hmul :
          (MvPolynomial.C t *
            evalZModPolyNat Q (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) E)).totalDegree ≤
          Q.natDegree := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact totalDegree_evalZModPolyNat_X0_le Q
      exact Nat.mul_le_mul_left p hmul
    · rw [MvPolynomial.totalDegree_X]
      exact hm.trans (Nat.le_mul_of_pos_left _ hp)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hX1 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) E) ^
        Q.natDegree).totalDegree ≤ Q.natDegree :=
      (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]; omega)
    have hQ0 := totalDegree_evalZModPolyNat_X0_le (E := E) Q
    have hpm : Q.natDegree ≤ p * Q.natDegree := Nat.le_mul_of_pos_left _ hp
    omega

/-- Absolute irreducibility of `artinSchreierRecipCurve Q t` for `t ≠ 0` in characteristic `p`,
proved via Eisenstein's criterion in `Ω[X₀][Y]` at any root `τ` of `(t Q(X₀))^p - X₀`. -/
private theorem isAbsolutelyIrreducible_artinSchreierRecipCurve {p : ℕ} [Fact p.Prime]
    {Q : (ZMod p)[X]} (hQ_mon : Q.Monic) (hm : 2 ≤ Q.natDegree) (hQ0 : Q.coeff 0 ≠ 0)
    {E : Type*} [_root_.Field E] [CharP E p] {t : E} (ht : t ≠ 0) :
    (artinSchreierRecipCurve Q t).IsAbsolutelyIrreducible := by
  rw [MvPolynomial.isAbsolutelyIrreducible_iff]
  let Ω := AlgebraicClosure E
  have _ : CharP Ω p := charP_of_injective_ringHom p (algebraMap E Ω) (algebraMap E Ω).injective
  let _ : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  let m := Q.natDegree
  have hp_ge2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  let tΩ : Ω := algebraMap E Ω t
  have htΩ : tΩ ≠ 0 := (map_ne_zero_iff (algebraMap E Ω) (algebraMap E Ω).injective).mpr ht
  let QΩ : Polynomial Ω := Q.map (algebraMap (ZMod p) Ω)
  have hQΩ_mon : QΩ.Monic := hQ_mon.map _
  have hQΩ_deg : QΩ.natDegree = m := hQ_mon.natDegree_map _
  have hQΩ_0 : QΩ.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]
    exact (map_ne_zero_iff (algebraMap (ZMod p) Ω) (algebraMap (ZMod p) Ω).injective).mpr hQ0
  let D : Polynomial Ω := (Polynomial.C tΩ * QΩ) ^ p - Polynomial.X
  have hD_deg_top : (Polynomial.X : Polynomial Ω).degree < ((Polynomial.C tΩ * QΩ) ^ p).degree := by
    have hCt_ne : (Polynomial.C tΩ * QΩ) ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr htΩ) hQΩ_mon.ne_zero
    rw [Polynomial.degree_X, Polynomial.degree_pow,
      Polynomial.degree_eq_natDegree hCt_ne, Polynomial.natDegree_C_mul htΩ, hQΩ_deg]
    change (1 : WithBot ℕ) < (p • (m : WithBot ℕ))
    rw [nsmul_eq_mul, ← Nat.cast_mul]
    have hm2 : 2 ≤ m := hm
    exact Nat.cast_lt.mpr (by change 1 < p * m; nlinarith)
  have hD_deg : D.degree = ((p * m : ℕ) : WithBot ℕ) := by
    dsimp [D]
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hD_deg_top, Polynomial.degree_pow,
      Polynomial.degree_eq_natDegree (mul_ne_zero (Polynomial.C_ne_zero.mpr htΩ) hQΩ_mon.ne_zero),
      Polynomial.natDegree_C_mul htΩ, hQΩ_deg, nsmul_eq_mul, ← Nat.cast_mul]
  have hD_deg_ne : D.degree ≠ 0 := by
    rw [hD_deg]
    exact ne_of_gt (Nat.cast_pos.mpr (by positivity))
  obtain ⟨τ, hτ_root⟩ := IsAlgClosed.exists_root D hD_deg_ne
  rw [Polynomial.IsRoot.def] at hτ_root
  have hQΩ_τ_ne : QΩ.eval τ ≠ 0 := by
    intro h0
    have hτ0 : τ = 0 := by
      dsimp [D] at hτ_root
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, h0, mul_zero, zero_pow (by positivity), zero_sub, neg_eq_zero] at hτ_root
      exact hτ_root
    rw [hτ0] at h0
    dsimp [QΩ] at h0
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero] at h0
    exact hQ0 ((algebraMap (ZMod p) Ω).injective (h0.trans (map_zero _).symm))
  have hD_deriv : D.derivative = -1 := by
    have hpΩ : (p : Ω) = 0 := CharP.cast_eq_zero Ω p
    dsimp [D]
    rw [Polynomial.derivative_sub, Polynomial.derivative_pow, hpΩ, map_zero, zero_mul, zero_mul,
      Polynomial.derivative_X, zero_sub]
  let π : Polynomial Ω := Polynomial.X - Polynomial.C τ
  let P : Ideal (Polynomial Ω) := Ideal.span {π}
  have hπ_prime : Prime π := Polynomial.prime_X_sub_C τ
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hπ_prime.ne_zero).mpr hπ_prime
  have hπ_dvd_D : π ∣ D := Polynomial.dvd_iff_isRoot.mpr hτ_root
  have hD_not_P2 : D ∉ P ^ 2 := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨r, hr⟩
    have hfac : D = π * (π * r) := by rw [hr]; ring
    have hder := congrArg (fun f : Polynomial Ω ↦ f.derivative.eval τ) hfac
    rw [hD_deriv, Polynomial.derivative_mul] at hder
    have hπ_τ : π.eval τ = 0 := by simp [π]
    simp only [Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_add,
      Polynomial.eval_mul, hπ_τ, mul_zero, zero_mul, add_zero] at hder
    exact neg_ne_zero.mpr one_ne_zero hder
  let Biv : Polynomial (Polynomial Ω) :=
    Polynomial.C D *
      (∑ j ∈ Finset.range (m + 1),
        Polynomial.C (Polynomial.C ((Q.coeff (m - j)).val : Ω)) * Y ^ j) -
      Y ^ m * Polynomial.C QΩ
  have hQΩ_sum : QΩ = ∑ i ∈ Finset.range (m + 1),
      Polynomial.C ((Q.coeff i).val : Ω) * Polynomial.X ^ i := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k < m + 1
    · rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [Ne.symm hik])
        (fun h ↦ absurd (Finset.mem_range.mpr hk) h)]
      simp [QΩ, Polynomial.coeff_map, zmod_algebraMap_eq_natCast]
    · rw [Finset.sum_eq_zero (fun i hi ↦ by
        have hik : k ≠ i := ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hi) (not_lt.mp hk))
        simp [hik])]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQΩ_deg]; omega)
  have heq_mv : (artinSchreierRecipCurve Q t).map (algebraMap E Ω) =
      Polynomial.Bivariate.equivMvPolynomial Ω Biv := by
    have hmap_Q0 : Polynomial.Bivariate.equivMvPolynomial Ω (Polynomial.C QΩ) =
        evalZModPolyNat Q (MvPolynomial.X 0 : MvPolynomial (Fin 2) Ω) := by
      conv_lhs => rw [hQΩ_sum, map_sum]
      simp only [map_sum, map_mul, map_pow, Polynomial.Bivariate.equivMvPolynomial_C_C,
        Polynomial.Bivariate.equivMvPolynomial_C_X]
      dsimp [evalZModPolyNat]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_natCast MvPolynomial.C]
    have hmap_D : Polynomial.Bivariate.equivMvPolynomial Ω (Polynomial.C D) =
        (MvPolynomial.C tΩ * evalZModPolyNat Q (MvPolynomial.X 0)) ^ p - MvPolynomial.X 0 := by
      dsimp [D]
      simp only [map_sub, map_pow, map_mul, Polynomial.Bivariate.equivMvPolynomial_C_C,
        Polynomial.Bivariate.equivMvPolynomial_C_X, hmap_Q0]
    have hmap_Biv : Polynomial.Bivariate.equivMvPolynomial Ω Biv =
        artinSchreierRecipCurve Q tΩ := by
      dsimp [Biv, artinSchreierRecipCurve, evalZModRecipNat]
      simp only [map_sub, map_mul, map_sum, map_pow, hmap_D, hmap_Q0,
        Polynomial.Bivariate.equivMvPolynomial_C_C, Polynomial.Bivariate.equivMvPolynomial_X]
      congr 2
    rw [hmap_Biv]
    dsimp [artinSchreierRecipCurve]
    simp only [map_sub, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
      ringHom_evalZModPolyNat Q (MvPolynomial.map (algebraMap E Ω)),
      ringHom_evalZModRecipNat Q (MvPolynomial.map (algebraMap E Ω))]
    rfl
  rw [heq_mv]
  refine (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial Ω).toMulEquiv).mpr ?_
  have hBiv_coeff : ∀ k : ℕ, Biv.coeff k =
      (if k < m + 1 then D * Polynomial.C ((Q.coeff (m - k)).val : Ω) else 0) -
        if k = m then QΩ else 0 := fun k ↦ by
    dsimp [Biv]
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
      mul_comm (Y ^ m : Polynomial (Polynomial Ω)) (Polynomial.C QΩ),
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    congr 1
    · by_cases hk : k < m + 1
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Ne.symm hjk])
          (fun h ↦ absurd (Finset.mem_range.mpr hk) h)]
        simp
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_zero (fun j hj ↦ by
          have hjk : k ≠ j := ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hk))
          simp [hjk])]
        rw [mul_zero]
    · split_ifs <;> simp
  have hlead_ne : D * Polynomial.C ((Q.coeff 0).val : Ω) - QΩ ≠ 0 := by
    intro h0
    have hev := congrArg (fun f : Polynomial Ω ↦ f.eval τ) h0
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hτ_root,
      zero_mul, zero_sub, Polynomial.eval_zero, neg_eq_zero] at hev
    exact hQΩ_τ_ne hev
  have hBiv_deg : Biv.degree = (m : WithBot ℕ) := by
    refine Polynomial.degree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · rw [Polynomial.degree_le_iff_coeff_zero]
      intro k hk
      have hkm : m < k := WithBot.coe_lt_coe.mp hk
      have hk1 : ¬ (k < m + 1) := by omega
      have hk2 : k ≠ m := by omega
      simp [hBiv_coeff k, hk1, hk2]
    · have hm1 : m < m + 1 := by omega
      simp only [hBiv_coeff m, hm1, ↓reduceIte, Nat.sub_self]
      exact hlead_ne
  have hBiv_ndeg : Biv.natDegree = m := Polynomial.natDegree_eq_of_degree_eq_some hBiv_deg
  have hBiv_lead : Biv.leadingCoeff = D * Polynomial.C ((Q.coeff 0).val : Ω) - QΩ := by
    have hm1 : m < m + 1 := by omega
    rw [← Polynomial.coeff_natDegree, hBiv_ndeg, hBiv_coeff m]
    simp [hm1]
  have hBiv_0 : Biv.coeff 0 = D := by
    have hQm1 : (Q.coeff m).val = 1 := by
      have hm1 : Q.coeff m = 1 := hQ_mon.coeff_natDegree
      rw [hm1]
      exact ZMod.val_one p
    have h0lt : 0 < m + 1 := by omega
    have h0ne : (0 : ℕ) ≠ m := by omega
    simp [hBiv_coeff 0, h0lt, h0ne, hQm1]
  have hBiv_prim : Biv.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have hdvd_coeff : ∀ j : ℕ, r ∣ Biv.coeff j := fun j ↦ by
      rcases hr with ⟨g, hg⟩
      refine ⟨g.coeff j, ?_⟩
      rw [hg, Polynomial.coeff_C_mul]
    have hdvd0 : r ∣ Biv.coeff 0 := hdvd_coeff 0
    have hdvd_m : r ∣ Biv.coeff m := hdvd_coeff m
    rw [hBiv_0] at hdvd0
    rw [← hBiv_ndeg, Polynomial.coeff_natDegree, hBiv_lead] at hdvd_m
    have hdvd_Q : r ∣ QΩ := by
      have hsub :=
        dvd_sub (dvd_mul_of_dvd_left hdvd0 (Polynomial.C ((Q.coeff 0).val : Ω))) hdvd_m
      simpa using hsub
    have hdvd_pow : r ∣ (Polynomial.C tΩ * QΩ) ^ p :=
      dvd_pow (dvd_mul_of_dvd_right hdvd_Q _) (by positivity)
    have hdvd_X : r ∣ Polynomial.X := by
      have hsub := dvd_sub hdvd_pow hdvd0
      simpa [D] using hsub
    rcases (Polynomial.irreducible_X (R := Ω)).dvd_iff.mp hdvd_X with hu | hassoc
    · exact hu
    · exfalso
      obtain ⟨u, hu⟩ := hassoc
      have hX_dvd_r : Polynomial.X ∣ r := ⟨(u : Polynomial Ω), hu.symm⟩
      have hX_dvd_Q : Polynomial.X ∣ QΩ := hX_dvd_r.trans hdvd_Q
      obtain ⟨q₀, hq₀⟩ := hX_dvd_Q
      have h0coeff : QΩ.coeff 0 = 0 := by
        rw [hq₀, Polynomial.coeff_X_mul_zero]
      exact hQΩ_0 h0coeff
  refine Polynomial.irreducible_of_eisenstein_criterion hP_prime ?_ ?_ ?_ ?_ hBiv_prim
  · rw [hBiv_lead, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp [hτ_root, hQΩ_τ_ne]
  · intro k hk
    rw [hBiv_deg] at hk
    have hkm : k < m := WithBot.coe_lt_coe.mp hk
    have hk1 : k < m + 1 := by omega
    have hk2 : k ≠ m := hkm.ne
    simp only [hBiv_coeff k, hk1, hk2, ↓reduceIte, sub_zero]
    dsimp [P]
    rw [Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_left hπ_dvd_D _
  · rw [hBiv_deg]
    exact Nat.cast_pos.mpr (by omega)
  · rw [hBiv_0]
    exact hD_not_P2

/-- In any infinite algebraic extension `F` of `ZMod p`, `artinSchreierRecipCurve Q t` has an
`F`-rational point `(x₀, z)` for every `t ≠ 0`. -/
private theorem exists_point_artinSchreierRecipCurve_of_infinite {p : ℕ} [Fact p.Prime]
    {Q : (ZMod p)[X]} (hQ_mon : Q.Monic) (hm : 2 ≤ Q.natDegree) (hQ0 : Q.coeff 0 ≠ 0)
    {F : Type u} [_root_.Field F] [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    [Infinite F] {t : F} (ht : t ≠ 0) :
    ∃ x₀ z : F,
      ((t * evalZModPolyNat Q x₀) ^ p - x₀) * evalZModRecipNat Q z -
        z ^ Q.natDegree * evalZModPolyNat Q x₀ = 0 := by
  classical
  let D_bound : ℕ := p * Q.natDegree + Q.natDegree + 2
  let N : ℕ := D_bound ^ 6
  obtain ⟨S₀, hS₀_card⟩ := Infinite.exists_subset_card_eq F N
  let S : Set F := insert t (S₀ : Set F)
  have hS_fin : S.Finite := (S₀.finite_toSet).insert t
  let E₁ : IntermediateField (ZMod p) F := IntermediateField.adjoin (ZMod p) S
  have hfd : FiniteDimensional (ZMod p) E₁ := by
    have _ : Finite S := hS_fin.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y
  have hfin : Finite E₁ :=
    Finite.of_equiv _ (Module.Basis.ofVectorSpace (ZMod p) E₁).equivFun.toEquiv.symm
  let _ : Fintype E₁ := Fintype.ofFinite E₁
  have hcard_ge : N ≤ Fintype.card E₁ := by
    rw [← hS₀_card]
    let emb : S₀ ↪ E₁ :=
      ⟨fun y ↦ ⟨y.1, IntermediateField.subset_adjoin (ZMod p) S (Set.mem_insert_of_mem t y.2)⟩,
        fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)⟩
    simpa using Fintype.card_le_of_injective emb emb.injective
  have _ : CharP E₁ p :=
    charP_of_injective_ringHom p (algebraMap (ZMod p) E₁) (algebraMap (ZMod p) E₁).injective
  let t₁ : E₁ := ⟨t, IntermediateField.subset_adjoin (ZMod p) S (Set.mem_insert t _)⟩
  have ht₁ : t₁ ≠ 0 := fun h0 ↦ ht (congrArg Subtype.val h0)
  let f₁ : MvPolynomial (Fin 2) E₁ := artinSchreierRecipCurve Q t₁
  have hf₁_abs : f₁.IsAbsolutelyIrreducible :=
    isAbsolutelyIrreducible_artinSchreierRecipCurve hQ_mon hm hQ0 ht₁
  have hf₁_deg : f₁.totalDegree ≤ p * Q.natDegree + Q.natDegree :=
    totalDegree_artinSchreierRecipCurve_le Q t₁ (by omega) (Nat.Prime.pos Fact.out)
  have hlw := MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_of_isAbsolutelyIrreducible hf₁_abs
  have hcard_pos : 0 < MvPolynomial.affineHypersurfaceCard E₁ f₁ := by
    by_contra h0
    have hc0 : MvPolynomial.affineHypersurfaceCard E₁ f₁ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hc0, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (Fintype.card E₁))] at hlw
    set q : ℝ := (Fintype.card E₁ : ℝ)
    set D : ℝ := (D_bound : ℝ)
    have hD_ge3 : (3 : ℝ) ≤ D := by
      have hnat : 3 ≤ D_bound := by dsimp [D_bound]; omega
      exact (Nat.cast_le (α := ℝ)).mpr hnat
    have hd_le_D : (f₁.totalDegree : ℝ) ≤ D := by
      have hnat : f₁.totalDegree ≤ D_bound := by dsimp [D_bound]; omega
      exact (Nat.cast_le (α := ℝ)).mpr hnat
    have hd1 : ((f₁.totalDegree : ℝ) - 1) * ((f₁.totalDegree : ℝ) - 2) ≤ D ^ 2 := by
      have hd_nn : (0 : ℝ) ≤ (f₁.totalDegree : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hd3 : (f₁.totalDegree : ℝ) ^ 3 ≤ D ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le_D 3
    have hsqrt_nonneg : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
    have hrhs_le : ((f₁.totalDegree : ℝ) - 1) * ((f₁.totalDegree : ℝ) - 2) * Real.sqrt q +
        (f₁.totalDegree : ℝ) ^ 3 ≤ D ^ 2 * Real.sqrt q + D ^ 3 := by
      nlinarith
    have hq_ge : D ^ 6 ≤ q := by
      change (D_bound : ℝ) ^ 6 ≤ (Fintype.card E₁ : ℝ)
      rw [← Nat.cast_pow]
      exact (Nat.cast_le (α := ℝ)).mpr hcard_ge
    have hq_nonneg : 0 ≤ q := Nat.cast_nonneg _
    have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq_nonneg
    have hsqrt_ge : D ^ 3 ≤ Real.sqrt q := by
      have hpow6 : (D ^ 3) ^ 2 = D ^ 6 := by ring
      nlinarith [Real.sqrt_nonneg q]
    have hcontra : D ^ 2 * Real.sqrt q + D ^ 3 < q := by
      have hD2_lt : D ^ 2 + 1 < D ^ 3 := by nlinarith
      calc
        D ^ 2 * Real.sqrt q + D ^ 3 ≤ D ^ 2 * Real.sqrt q + Real.sqrt q := by linarith
        _ = (D ^ 2 + 1) * Real.sqrt q := by ring
        _ < D ^ 3 * Real.sqrt q := mul_lt_mul_of_pos_right hD2_lt (by positivity)
        _ ≤ Real.sqrt q * Real.sqrt q :=
            mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg q)
        _ = q := by nlinarith [hsq]
    linarith
  rw [MvPolynomial.affineHypersurfaceCard_eq_natCard, Nat.card_pos_iff] at hcard_pos
  obtain ⟨⟨pt, hpt⟩⟩ := hcard_pos
  refine ⟨(pt 0 : F), (pt 1 : F), ?_⟩
  have hpt_eq : pt = ![pt 0, pt 1] := by ext i; fin_cases i <;> rfl
  rw [hpt_eq, eval_artinSchreierRecipCurve] at hpt
  have hval := congrArg (E₁.val : E₁ →+* F) hpt
  simpa [map_sub, map_mul, map_pow, ringHom_evalZModPolyNat, ringHom_evalZModRecipNat, t₁]
    using hval

open scoped FirstOrder.Language.BoundedFormula in
/-- First-order $\mathcal{L}_{\mathrm{ring}}$-sentence asserting `∀ x, Q(x) ≠ 0`. -/
private noncomputable def zmodNoRootSentence {p : ℕ} (Q : (ZMod p)[X]) :
    Language.ring.Sentence :=
  let qTerm : Language.ring.Term (Empty ⊕ Fin 1) :=
    (FirstOrder.Ring.termOfFreeCommRing
      (evalZModPolyNat Q (FreeCommRing.of (0 : Fin 1)))).relabel Sum.inr
  ∀' ∼(qTerm =' 0)

open scoped FirstOrder.Language.BoundedFormula in
/-- First-order $\mathcal{L}_{\mathrm{ring}}$-sentence asserting
`∀ t, t ≠ 0 → ∃ x₀ z, ((t Q(x₀))^p - x₀) Q*(z) - z^m Q(x₀) = 0`. -/
private noncomputable def artinSchreierCurveSentence {p : ℕ} (Q : (ZMod p)[X]) :
    Language.ring.Sentence :=
  let cFree : FreeCommRing (Fin 3) :=
    ((FreeCommRing.of 0 * evalZModPolyNat Q (FreeCommRing.of 1)) ^ p - FreeCommRing.of 1) *
      evalZModRecipNat Q (FreeCommRing.of 2) -
      (FreeCommRing.of 2) ^ Q.natDegree * evalZModPolyNat Q (FreeCommRing.of 1)
  let cTerm : Language.ring.Term (Empty ⊕ Fin 3) :=
    (FirstOrder.Ring.termOfFreeCommRing cFree).relabel Sum.inr
  ∀' (∼((&0 : Language.ring.Term (Empty ⊕ Fin 1)) =' 0) ⟹ ∃' ∃' (cTerm =' 0))

private lemma realize_zmodNoRootSentence_iff {p : ℕ} (Q : (ZMod p)[X])
    {K : Type*} [_root_.Field K] :
    @Language.Sentence.Realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure
        (zmodNoRootSentence Q) ↔
      ∀ x : K, evalZModPolyNat Q x ≠ 0 := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  simp only [zmodNoRootSentence, Language.Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    Term.realize_relabel, FirstOrder.Ring.realize_termOfFreeCommRing,
    FirstOrder.Ring.realize_zero]
  refine forall_congr' fun x ↦ not_congr ?_
  rw [ringHom_evalZModPolyNat Q (FreeCommRing.lift _), FreeCommRing.lift_of]
  simp [Fin.snoc]

private lemma realize_artinSchreierCurveSentence_iff {p : ℕ} (Q : (ZMod p)[X])
    {K : Type*} [_root_.Field K] :
    @Language.Sentence.Realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure
        (artinSchreierCurveSentence Q) ↔
      ∀ t : K, t ≠ 0 → ∃ x₀ z : K,
        ((t * evalZModPolyNat Q x₀) ^ p - x₀) * evalZModRecipNat Q z -
          z ^ Q.natDegree * evalZModPolyNat Q x₀ = 0 := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  simp only [artinSchreierCurveSentence, Language.Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, Term.realize_relabel,
    FirstOrder.Ring.realize_termOfFreeCommRing, FirstOrder.Ring.realize_zero]
  refine forall_congr' fun t ↦ imp_congr ?_ (exists_congr fun x₀ ↦ exists_congr fun z ↦ ?_)
  · simp [Fin.snoc]
  · simp only [map_sub, map_mul, map_pow, ringHom_evalZModPolyNat, ringHom_evalZModRecipNat,
      FreeCommRing.lift_of, Function.comp_apply]
    have h0 : Sum.elim (default : Empty → K)
        (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → K) t) x₀) z) (Sum.inr 0) = t := by
      simp [Fin.snoc]
    have h1 : Sum.elim (default : Empty → K)
        (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → K) t) x₀) z) (Sum.inr 1) = x₀ := by
      simp [Fin.snoc]
    have h2 : Sum.elim (default : Empty → K)
        (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → K) t) x₀) z) (Sum.inr 2) = z := by
      simp [Fin.snoc]
    rw [h0, h1, h2]

/-- Ultrametric obstruction: if `B ≠ ⊤` is a nontrivial valuation subring of a field `K'` of
characteristic `p` and `Q` has no root in `ResidueField B`, then `K'` cannot satisfy
`artinSchreierCurveSentence Q`. -/
private theorem not_realize_artinSchreierCurveSentence_of_no_residue_root {p : ℕ} [Fact p.Prime]
    {Q : (ZMod p)[X]} (hQ_mon : Q.Monic) (hm : 2 ≤ Q.natDegree)
    {K' : Type*} [_root_.Field K'] [CharP K' p] {B : ValuationSubring K'} (hB_ne : B ≠ ⊤)
    (hres_no_root : ∀ r : IsLocalRing.ResidueField B, evalZModPolyNat Q r ≠ 0) :
    ¬ @Language.Sentence.Realize _ K' (FirstOrder.Ring.compatibleRingOfRing K').toStructure
        (artinSchreierCurveSentence Q) := by
  rw [realize_artinSchreierCurveSentence_iff]
  push Not
  let _ : Algebra (ZMod p) K' := ZMod.algebra K' p
  let m := Q.natDegree
  have hp_ge2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  -- Step A: `B.valuation (evalZModPolyNat Q x) = max 1 (B.valuation x) ^ m` for every `x : K'`.
  have hval_Q : ∀ x : K', B.valuation (evalZModPolyNat Q x) = max 1 (B.valuation x) ^ m := by
    intro x
    by_cases hxB : x ∈ B
    · have hle1 : B.valuation x ≤ 1 := (B.valuation_le_one_iff x).mpr hxB
      rw [max_eq_left hle1, one_pow]
      let qB : B := evalZModPolyNat Q (⟨x, hxB⟩ : B)
      have hqB_val : (qB : K') = evalZModPolyNat Q x :=
        ringHom_evalZModPolyNat Q B.subtype ⟨x, hxB⟩
      have hqB_res :
          IsLocalRing.residue B qB = evalZModPolyNat Q (IsLocalRing.residue B ⟨x, hxB⟩) :=
        ringHom_evalZModPolyNat Q (IsLocalRing.residue B) ⟨x, hxB⟩
      have hres_ne : IsLocalRing.residue B qB ≠ 0 := by
        rw [hqB_res]
        exact hres_no_root _
      have hu : IsUnit qB := (IsLocalRing.residue_ne_zero_iff_isUnit qB).mp hres_ne
      rw [← hqB_val]
      exact (B.valuation_eq_one_iff qB).mp hu
    · have hgt1 : 1 < B.valuation x := not_le.mp (mt (B.valuation_le_one_iff x).mp hxB)
      have hx_pos : 0 < B.valuation x := zero_lt_one.trans hgt1
      rw [max_eq_right hgt1.le]
      have hsplit : evalZModPolyNat Q x =
          x ^ m + ∑ i ∈ Finset.range m, ((Q.coeff i).val : K') * x ^ i := by
        dsimp [evalZModPolyNat]
        rw [Finset.sum_range_succ, add_comm]
        have hQm1 : (Q.coeff m).val = 1 := by
          rw [hQ_mon.coeff_natDegree]
          exact ZMod.val_one p
        rw [hQm1, Nat.cast_one, one_mul]
      have hsum_lt : B.valuation (∑ i ∈ Finset.range m, ((Q.coeff i).val : K') * x ^ i) <
          B.valuation (x ^ m) := by
        rw [map_pow]
        have hm_pos : 0 < m := by omega
        have hle_m1 : B.valuation (∑ i ∈ Finset.range m, ((Q.coeff i).val : K') * x ^ i) ≤
            B.valuation x ^ (m - 1) := by
          have hind : ∀ k : ℕ, k ≤ m →
              B.valuation (∑ i ∈ Finset.range k, ((Q.coeff i).val : K') * x ^ i) ≤
                B.valuation x ^ (m - 1) := by
            intro k hk
            induction k with
            | zero => simp [zero_le]
            | succ l ih =>
              rw [Finset.sum_range_succ]
              refine (B.valuation.map_add _ _).trans (max_le (ih (by omega)) ?_)
              rw [map_mul, map_pow]
              have hnat_le : B.valuation (((Q.coeff l).val : K')) ≤ 1 :=
                (B.valuation_le_one_iff _).mpr (natCast_mem B.toSubring _)
              refine (mul_le_of_le_one_left zero_le hnat_le).trans ?_
              exact pow_le_pow_right' hgt1.le (by omega)
          exact hind m le_rfl
        exact hle_m1.trans_lt (pow_lt_pow_right₀ hgt1 (by omega))
      rw [hsplit, B.valuation.map_add_eq_of_lt_left hsum_lt, map_pow]
  -- Step B: `B.valuation (evalZModRecipNat Q z) = max 1 (B.valuation z) ^ m` for every `z : K'`.
  have hval_Qstar : ∀ z : K', B.valuation (evalZModRecipNat Q z) = max 1 (B.valuation z) ^ m := by
    intro z
    by_cases hz0 : z = 0
    · subst hz0
      have h0 : evalZModRecipNat Q (0 : K') = 1 := by
        dsimp [evalZModRecipNat]
        rw [Finset.sum_eq_single 0]
        · have hQm1 : (Q.coeff Q.natDegree).val = 1 := by
            rw [hQ_mon.coeff_natDegree]; exact ZMod.val_one p
          rw [Nat.sub_zero, hQm1, Nat.cast_one, pow_zero, mul_one]
        · intro j _ hj0
          rw [zero_pow hj0, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [h0, map_zero, map_one, max_eq_left zero_le_one, one_pow]
    · rw [evalZModRecipNat_eq_pow_mul_inv Q hz0, map_mul, map_pow, hval_Q z⁻¹, map_inv₀]
      have hvz_pos : 0 < B.valuation z := zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hz0)
      rcases le_total (B.valuation z) 1 with hle | hge
      · have hinv_ge : 1 ≤ (B.valuation z)⁻¹ := (one_le_inv₀ hvz_pos).mpr hle
        rw [max_eq_right hinv_ge, max_eq_left hle, one_pow, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero m hvz_pos.ne')]
      · have hinv_le : (B.valuation z)⁻¹ ≤ 1 := (inv_le_one₀ hvz_pos).mpr hge
        rw [max_eq_left hinv_le, max_eq_right hge, one_pow, mul_one]
  -- Step C: Pick `t ∉ B` (`B.valuation t > 1`) and show no `(x₀, z)` solves the curve.
  have hex_notB : ∃ t : K', t ∉ B := by
    by_contra! hall
    exact hB_ne (ValuationSubring.ext B ⊤ fun x ↦
      ⟨fun _ ↦ ValuationSubring.mem_top x, fun _ ↦ hall x⟩)
  obtain ⟨t, ht_notB⟩ := hex_notB
  have ht0 : t ≠ 0 := fun h0 ↦ ht_notB (h0 ▸ B.zero_mem)
  have hvt_gt1 : 1 < B.valuation t := not_le.mp (mt (B.valuation_le_one_iff t).mp ht_notB)
  refine ⟨t, ht0, fun x₀ z hzero ↦ ?_⟩
  have heq_sides : ((t * evalZModPolyNat Q x₀) ^ p - x₀) * evalZModRecipNat Q z =
      z ^ m * evalZModPolyNat Q x₀ := sub_eq_zero.mp hzero
  have hvQ_ge1 : 1 ≤ B.valuation (evalZModPolyNat Q x₀) := by
    rw [hval_Q x₀]
    exact one_le_pow₀ (le_max_left 1 _)
  have hvQ_pos : 0 < B.valuation (evalZModPolyNat Q x₀) := zero_lt_one.trans_le hvQ_ge1
  have hvQ_ge_x₀ : B.valuation x₀ ≤ B.valuation (evalZModPolyNat Q x₀) := by
    rw [hval_Q x₀]
    exact (le_max_right 1 (B.valuation x₀)).trans
      (le_self_pow₀ (le_max_left 1 _) (by omega : m ≠ 0))
  have hv_tp_gt : B.valuation (evalZModPolyNat Q x₀) <
      B.valuation ((t * evalZModPolyNat Q x₀) ^ p) := by
    rw [map_pow, map_mul, mul_pow]
    have htp_gt1 : 1 < B.valuation t ^ p := one_lt_pow₀ hvt_gt1 (by omega)
    have hQp_ge : B.valuation (evalZModPolyNat Q x₀) ≤
        B.valuation (evalZModPolyNat Q x₀) ^ p :=
      le_self_pow₀ hvQ_ge1 (by omega)
    calc
      B.valuation (evalZModPolyNat Q x₀) ≤ 1 * B.valuation (evalZModPolyNat Q x₀) ^ p := by
        rw [one_mul]; exact hQp_ge
      _ < B.valuation t ^ p * B.valuation (evalZModPolyNat Q x₀) ^ p :=
        mul_lt_mul_of_pos_right htp_gt1 (pow_pos hvQ_pos p)
  have hv_D_eq : B.valuation ((t * evalZModPolyNat Q x₀) ^ p - x₀) =
      B.valuation ((t * evalZModPolyNat Q x₀) ^ p) := by
    rw [sub_eq_add_neg]
    refine B.valuation.map_add_eq_of_lt_left ?_
    rw [Valuation.map_neg]
    exact hvQ_ge_x₀.trans_lt hv_tp_gt
  have hvQstar_ge1 : 1 ≤ B.valuation (evalZModRecipNat Q z) := by
    rw [hval_Qstar z]
    exact one_le_pow₀ (le_max_left 1 _)
  have hvQstar_pos : 0 < B.valuation (evalZModRecipNat Q z) := zero_lt_one.trans_le hvQstar_ge1
  have hvQstar_ge_zm : B.valuation (z ^ m) ≤ B.valuation (evalZModRecipNat Q z) := by
    rw [map_pow, hval_Qstar z]
    exact pow_le_pow_left' (le_max_right 1 _) m
  have hlhs_gt_rhs : B.valuation (z ^ m * evalZModPolyNat Q x₀) <
      B.valuation (((t * evalZModPolyNat Q x₀) ^ p - x₀) * evalZModRecipNat Q z) := by
    rw [map_mul, map_mul, hv_D_eq]
    calc
      B.valuation (z ^ m) * B.valuation (evalZModPolyNat Q x₀)
        ≤ B.valuation (evalZModRecipNat Q z) * B.valuation (evalZModPolyNat Q x₀) :=
          mul_le_mul_left hvQstar_ge_zm _
      _ = B.valuation (evalZModPolyNat Q x₀) * B.valuation (evalZModRecipNat Q z) :=
          mul_comm _ _
      _ < B.valuation ((t * evalZModPolyNat Q x₀) ^ p) * B.valuation (evalZModRecipNat Q z) :=
          mul_lt_mul_of_pos_right hv_tp_gt hvQstar_pos
  exact ne_of_gt hlhs_gt_rhs (congrArg B.valuation heq_sides)

end CurveMachinery

/-- **Absence of embedded residue for algebraic extensions of $\mathbb{F}_p$.**
If `F` is an algebraic extension of `ZMod p` and `¬ IsAlgClosed F`, then
`¬ HasEmbeddedResidue F`. -/
theorem not_hasEmbeddedResidue_of_isAlgebraic_zmod (p : ℕ) [Fact p.Prime]
    {F : Type u} [_root_.Field F] [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (hnotAlg : ¬ IsAlgClosed F) : ¬ HasEmbeddedResidue F := by
  rintro ⟨K', hK', B, hFK', hB_ne, ⟨ι⟩⟩
  let _ : _root_.Field K' := hK'
  have _ : CharP F p :=
    charP_of_injective_ringHom p (algebraMap (ZMod p) F) (algebraMap (ZMod p) F).injective
  have _ : CharP K' p := (hFK'.charP_iff p).mp ‹CharP F p›
  by_cases hfin : Finite F
  · have _ : Finite K' := hFK'.finite_iff.mp hfin
    exact hB_ne (eq_top_of_finite_field B)
  · have _ : Infinite F := not_finite_iff_infinite.mp hfin
    obtain ⟨Q, hQ_mon, _, hm, hQ0, hQ_no_F⟩ :=
      exists_monic_irreducible_zmod_no_root (p := p) hnotAlg
    have hF_noRoot : @Language.Sentence.Realize _ F
        (FirstOrder.Ring.compatibleRingOfRing F).toStructure (zmodNoRootSentence Q) := by
      rw [realize_zmodNoRootSentence_iff]
      intro x
      rw [evalZModPolyNat_eq_eval_map]
      exact hQ_no_F x
    have hK'_noRoot : ∀ x : K', evalZModPolyNat Q x ≠ 0 :=
      (realize_zmodNoRootSentence_iff Q).mp
        ((FirstOrder.ValuedField.ringElemEquiv_iff.mp hFK' (zmodNoRootSentence Q)).mp hF_noRoot)
    have hres_noRoot : ∀ r : IsLocalRing.ResidueField B, evalZModPolyNat Q r ≠ 0 := by
      intro r hr0
      have hι0 : evalZModPolyNat Q (ι r) = 0 := by
        rw [← ringHom_evalZModPolyNat Q ι, hr0, map_zero]
      exact hK'_noRoot (ι r) hι0
    have hF_curve : @Language.Sentence.Realize _ F
        (FirstOrder.Ring.compatibleRingOfRing F).toStructure (artinSchreierCurveSentence Q) := by
      rw [realize_artinSchreierCurveSentence_iff]
      intro t ht
      exact exists_point_artinSchreierRecipCurve_of_infinite hQ_mon hm hQ0 ht
    have hK'_curve : @Language.Sentence.Realize _ K'
        (FirstOrder.Ring.compatibleRingOfRing K').toStructure (artinSchreierCurveSentence Q) :=
      (FirstOrder.ValuedField.ringElemEquiv_iff.mp hFK' (artinSchreierCurveSentence Q)).mp hF_curve
    exact not_realize_artinSchreierCurveSentence_of_no_residue_root hQ_mon hm hB_ne
      hres_noRoot hK'_curve

/-- **$t$-Henselian algebraic extensions of $\mathbb{F}_p$ are algebraically closed.**
If `F` is an algebraic extension of `ZMod p` and `IsTHenselian F`, then `IsAlgClosed F`. -/
theorem isAlgClosed_of_isAlgebraic_zmod_of_isTHenselian (p : ℕ) [Fact p.Prime]
    {F : Type u} [_root_.Field F] [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (hTH : IsTHenselian F) : IsAlgClosed F := by
  by_contra hnotAlg
  by_cases hfin : Finite F
  · obtain ⟨L, hL, B, hFL, hB_ne, _⟩ := hTH
    let _ : _root_.Field L := hL
    have _ : Finite L := hFL.finite_iff.mp hfin
    exact hB_ne (eq_top_of_finite_field B)
  · have _ : Infinite F := not_finite_iff_infinite.mp hfin
    obtain ⟨L, hL, B, hFL, hB_ne, hHensB⟩ := hTH
    let _ : _root_.Field L := hL
    let _ : HenselianLocalRing B := hHensB
    have _ : CharP F p :=
      charP_of_injective_ringHom p (algebraMap (ZMod p) F) (algebraMap (ZMod p) F).injective
    have _ : CharP L p := (hFL.charP_iff p).mp ‹CharP F p›
    obtain ⟨Q, hQ_mon, hQ_irr, hm, hQ0, hQ_no_F⟩ :=
      exists_monic_irreducible_zmod_no_root (p := p) hnotAlg
    have hQ_sep : Q.Separable := PerfectField.separable_of_irreducible hQ_irr
    have hF_noRoot : @Language.Sentence.Realize _ F
        (FirstOrder.Ring.compatibleRingOfRing F).toStructure (zmodNoRootSentence Q) := by
      rw [realize_zmodNoRootSentence_iff]
      intro x
      rw [evalZModPolyNat_eq_eval_map]
      exact hQ_no_F x
    have hL_noRoot : ∀ x : L, evalZModPolyNat Q x ≠ 0 :=
      (realize_zmodNoRootSentence_iff Q).mp
        ((FirstOrder.ValuedField.ringElemEquiv_iff.mp hFL (zmodNoRootSentence Q)).mp hF_noRoot)
    -- Hensel's lemma transfers `hL_noRoot` to `ResidueField B`.
    have _ : CharP B p :=
      ⟨fun n ↦ by
        rw [← map_eq_zero_iff B.subtype Subtype.val_injective, map_natCast,
          CharP.cast_eq_zero_iff L p]⟩
    have _ : CharP (IsLocalRing.ResidueField B) p := by
      refine ⟨fun n ↦ ?_⟩
      constructor
      · intro hn
        rw [← map_natCast (IsLocalRing.residue B), IsLocalRing.residue_eq_zero_iff,
          B.valuation_lt_one_iff] at hn
        by_contra hnp
        have hn0 : (n : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
        let m_inv : ℕ := ((n : ZMod p)⁻¹).val
        have hmod : ((n * m_inv : ℕ) : ZMod p) = 1 := by
          dsimp [m_inv]
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
          exact mul_inv_cancel₀ hn0
        have h1B : ((n * m_inv : ℕ) : B) = 1 := by
          let _ : Algebra (ZMod p) B := ZMod.algebra B p
          have hm := congrArg (algebraMap (ZMod p) B) hmod
          rwa [map_natCast, map_one] at hm
        have huB : IsUnit (n : B) :=
          IsUnit.of_mul_eq_one (m_inv : B) (by rw [← Nat.cast_mul, h1B])
        have hv1 : B.valuation ((n : B) : L) = 1 := (B.valuation_eq_one_iff (n : B)).mp huB
        have hcoe : ((n : B) : L) = (n : L) := map_natCast B.subtype n
        rw [hcoe] at hv1
        exact not_lt_of_ge hv1.ge hn
      · rintro ⟨k, rfl⟩
        have hpB : (p : B) = 0 := CharP.cast_eq_zero B p
        have hpR : (p : IsLocalRing.ResidueField B) = 0 := by
          rw [← map_natCast (IsLocalRing.residue B), hpB, map_zero]
        rw [Nat.cast_mul, hpR, zero_mul]
    let _ : Algebra (ZMod p) B := ZMod.algebra B p
    let _ : Algebra (ZMod p) (IsLocalRing.ResidueField B) :=
      ZMod.algebra (IsLocalRing.ResidueField B) p
    let _ : Algebra (ZMod p) L := ZMod.algebra L p
    have hres_noRoot : ∀ r : IsLocalRing.ResidueField B, evalZModPolyNat Q r ≠ 0 := by
      intro r hr0
      obtain ⟨a₀, rfl⟩ := IsLocalRing.residue_surjective r
      let QB : B[X] := Q.map (algebraMap (ZMod p) B)
      have hQB_mon : QB.Monic := hQ_mon.map _
      have hQB_res : QB.map (IsLocalRing.residue B) =
          Q.map (algebraMap (ZMod p) (IsLocalRing.ResidueField B)) := by
        rw [Polynomial.map_map]
        congr 1
        exact Subsingleton.elim _ _
      have hQB_L : QB.map B.subtype = Q.map (algebraMap (ZMod p) L) := by
        rw [Polynomial.map_map]
        congr 1
        exact Subsingleton.elim _ _
      have ha₀_mem : QB.eval a₀ ∈ IsLocalRing.maximalIdeal B := by
        rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.eval_map_apply, hQB_res,
          ← evalZModPolyNat_eq_eval_map]
        exact hr0
      have hsep_res : (QB.map (IsLocalRing.residue B)).Separable := by
        rw [hQB_res]
        exact hQ_sep.map
      obtain ⟨u, v, huv⟩ := hsep_res
      have hderiv_ne : (IsLocalRing.residue B) (QB.derivative.eval a₀) ≠ 0 := by
        intro hd0
        have hev := congrArg (fun f : (IsLocalRing.ResidueField B)[X] ↦
          f.eval (IsLocalRing.residue B a₀)) huv
        have hroot_res : (QB.map (IsLocalRing.residue B)).eval (IsLocalRing.residue B a₀) = 0 := by
          rw [Polynomial.eval_map_apply, IsLocalRing.residue_eq_zero_iff]
          exact ha₀_mem
        have hd_res : (QB.map (IsLocalRing.residue B)).derivative.eval
            (IsLocalRing.residue B a₀) = 0 := by
          rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
          exact hd0
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
          hroot_res, hd_res, mul_zero, add_zero] at hev
        exact zero_ne_one hev
      have ha₀_deriv_unit : IsUnit (QB.derivative.eval a₀) :=
        (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hderiv_ne
      obtain ⟨a, ha_root, _⟩ :=
        HenselianLocalRing.is_henselian QB hQB_mon a₀ ha₀_mem ha₀_deriv_unit
      rw [Polynomial.IsRoot.def] at ha_root
      have haL_root : evalZModPolyNat Q (a : L) = 0 := by
        rw [evalZModPolyNat_eq_eval_map, ← hQB_L]
        change (QB.map B.subtype).eval (B.subtype a) = 0
        rw [Polynomial.eval_map, Polynomial.eval₂_hom, ha_root, map_zero]
      exact hL_noRoot (a : L) haL_root
    have hF_curve : @Language.Sentence.Realize _ F
        (FirstOrder.Ring.compatibleRingOfRing F).toStructure (artinSchreierCurveSentence Q) := by
      rw [realize_artinSchreierCurveSentence_iff]
      intro t ht
      exact exists_point_artinSchreierRecipCurve_of_infinite hQ_mon hm hQ0 ht
    have hL_curve : @Language.Sentence.Realize _ L
        (FirstOrder.Ring.compatibleRingOfRing L).toStructure (artinSchreierCurveSentence Q) :=
      (FirstOrder.ValuedField.ringElemEquiv_iff.mp hFL (artinSchreierCurveSentence Q)).mp hF_curve
    exact not_realize_artinSchreierCurveSentence_of_no_residue_root hQ_mon hm hB_ne
      hres_noRoot hL_curve

/-- Every valuation subring of an algebraically closed field is Henselian. -/
theorem henselianLocalRing_of_isAlgClosed {K : Type u} [_root_.Field K] [IsAlgClosed K]
    (A : ValuationSubring K) : HenselianLocalRing A := by
  refine ⟨fun f hf_mon a₀ ha₀_mem _ ↦ ?_⟩
  let fK : Polynomial K := f.map A.subtype
  have hfK_mon : fK.Monic := hf_mon.map A.subtype
  have hfK_splits : fK.Splits := IsAlgClosed.splits fK
  have hmemA : ∀ x ∈ fK.roots, x ∈ A := by
    intro x hx
    have hroot : fK.eval x = 0 := (Polynomial.mem_roots hfK_mon.ne_zero).mp hx
    have hx_int : IsIntegral A x := ⟨f, hf_mon, by rwa [← Polynomial.eval_map]⟩
    by_contra hxnot
    have hgt : 1 < A.valuation x := not_le.mp (mt (A.valuation_le_one_iff x).mp hxnot)
    have hx0 : x ≠ 0 := fun h0 ↦ hxnot (h0 ▸ A.zero_mem)
    have hxiO : x⁻¹ ∈ A :=
      (A.valuation_le_one_iff _).mp ((inv_lt_one₀ (zero_lt_one.trans hgt)).mpr hgt).le
    let d := f.natDegree
    have hd_pos : 0 < d := by
      by_contra hd0
      have hroot' : (f.map A.subtype).eval x = 0 := hroot
      rw [Polynomial.eq_one_of_monic_natDegree_zero hf_mon (Nat.eq_zero_of_not_pos hd0),
        Polynomial.map_one, Polynomial.eval_one] at hroot'
      exact one_ne_zero hroot'
    have hsum : x ^ d + ∑ i ∈ Finset.range d, (f.coeff i : K) * x ^ i = 0 := by
      have hev : f.eval₂ A.subtype x = 0 := by rwa [← Polynomial.eval_map]
      have hfd : A.subtype (f.coeff f.natDegree) = 1 :=
        congrArg Subtype.val hf_mon.coeff_natDegree
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm, hfd, one_mul] at hev
      exact hev
    have hmul := congrArg (· * (x⁻¹) ^ (d - 1)) hsum
    rw [zero_mul, add_mul, Finset.sum_mul] at hmul
    have hxd : x ^ d * (x⁻¹) ^ (d - 1) = x := by
      have hd1 : (d - 1) + 1 = d := by omega
      calc
        x ^ d * (x⁻¹) ^ (d - 1) = (x ^ (d - 1) * x) * (x⁻¹) ^ (d - 1) := by
          rw [← pow_succ, hd1]
        _ = (x * x⁻¹) ^ (d - 1) * x := by rw [mul_pow, mul_right_comm]
        _ = x := by rw [mul_inv_cancel₀ hx0, one_pow, one_mul]
    have hterm : ∀ i ∈ Finset.range d,
        (f.coeff i : K) * x ^ i * (x⁻¹) ^ (d - 1) =
          (f.coeff i : K) * (x⁻¹) ^ (d - 1 - i) := fun i hi ↦ by
      have hid : i + (d - 1 - i) = d - 1 := by have := Finset.mem_range.mp hi; omega
      conv_lhs => rw [← hid, pow_add]
      have hxi_pow : x ^ i * (x⁻¹) ^ i = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
      calc
        (f.coeff i : K) * x ^ i * ((x⁻¹) ^ i * (x⁻¹) ^ (d - 1 - i))
            = (f.coeff i : K) * (x ^ i * (x⁻¹) ^ i) * (x⁻¹) ^ (d - 1 - i) := by ring
        _ = (f.coeff i : K) * (x⁻¹) ^ (d - 1 - i) := by rw [hxi_pow, mul_one]
    rw [hxd, Finset.sum_congr rfl hterm] at hmul
    have hx_eq : x = -∑ i ∈ Finset.range d, (f.coeff i : K) * (x⁻¹) ^ (d - 1 - i) :=
      eq_neg_of_add_eq_zero_left hmul
    have hrhsA : (-∑ i ∈ Finset.range d, (f.coeff i : K) * (x⁻¹) ^ (d - 1 - i)) ∈ A :=
      A.toSubring.neg_mem (A.toSubring.sum_mem fun i _ ↦
        A.toSubring.mul_mem (f.coeff i).2 (A.toSubring.pow_mem hxiO _))
    exact hxnot (hx_eq ▸ hrhsA)
  let rootsA : Multiset A := fK.roots.pmap (fun x hx ↦ ⟨x, hx⟩) hmemA
  have hfacK : f.map A.subtype = (rootsA.map (fun r : A ↦ (Polynomial.X - Polynomial.C r).map
      A.subtype)).prod := by
    have h1 := Polynomial.Splits.eq_prod_roots_of_monic hfK_splits hfK_mon
    change fK = _
    rw [h1]
    congr 1
    dsimp [rootsA]
    have hpmap : ∀ (s : Multiset K) (hs : ∀ x ∈ s, x ∈ A),
        s.map (fun x : K ↦ Polynomial.X - Polynomial.C x) =
          (s.pmap (fun x hx ↦ (⟨x, hx⟩ : A)) hs).map
            (fun r : A ↦ (Polynomial.X - Polynomial.C r).map A.subtype) := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; rfl
      | cons a s ih =>
        intro hs
        rw [Multiset.map_cons, Multiset.pmap_cons, Multiset.map_cons]
        congr 1
        · simp
        · exact ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    exact hpmap fK.roots hmemA
  have hfacA : f = (rootsA.map (fun r : A ↦ Polynomial.X - Polynomial.C r)).prod := by
    apply Polynomial.map_injective A.subtype Subtype.val_injective
    rw [hfacK, Polynomial.map_multiset_prod, Multiset.map_map]
    rfl
  have hres0 : IsLocalRing.residue A (f.eval a₀) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr ha₀_mem
  have hprod_res : (rootsA.map (fun r : A ↦
      IsLocalRing.residue A a₀ - IsLocalRing.residue A r)).prod = 0 := by
    rw [← hres0]
    conv_rhs =>
      rw [hfacA, Polynomial.eval_multiset_prod, map_multiset_prod, Multiset.map_map,
        Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    simp
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod_res
  obtain ⟨r, hr_mem, hr_eq⟩ := hprod_res
  refine ⟨r, ?_, ?_⟩
  · rw [Polynomial.IsRoot.def, hfacA, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff,
      Multiset.mem_map]
    exact ⟨Polynomial.X - Polynomial.C r,
      Multiset.mem_map.mpr ⟨r, hr_mem, rfl⟩, by simp⟩
  · rw [← IsLocalRing.residue_eq_zero_iff, map_sub]
    exact sub_eq_zero.mpr (sub_eq_zero.mp hr_eq).symm

private lemma henselianLocalRing_of_ringEquiv_local {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing S] [HenselianLocalRing R] (e : R ≃+* S) :
    HenselianLocalRing S := by
  refine ⟨fun f hmon a₀ hfev hderiv ↦ ?_⟩
  let fR : Polynomial R := f.map e.symm.toRingHom
  have hmonR : fR.Monic := hmon.map e.symm.toRingHom
  have hfevR : fR.eval (e.symm.toRingHom a₀) ∈ IsLocalRing.maximalIdeal R := by
    dsimp only [fR]
    rw [Polynomial.eval_map_apply, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (IsLocalRing.mem_maximalIdeal _).mp hfev (by simpa using hu.map e.toRingHom)
  have hderivR : IsUnit (fR.derivative.eval (e.symm.toRingHom a₀)) := by
    dsimp only [fR]
    rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
    exact hderiv.map e.symm.toRingHom
  obtain ⟨a, ha_root, ha_diff⟩ :=
    HenselianLocalRing.is_henselian fR hmonR (e.symm.toRingHom a₀) hfevR hderivR
  refine ⟨e a, ?_, ?_⟩
  · change f.eval (e a) = 0
    have h1 : e (fR.eval a) = f.eval (e a) := by
      dsimp only [fR]
      rw [Polynomial.eval_map]
      simpa using (Polynomial.hom_eval₂ f e.symm.toRingHom e.toRingHom a)
    rw [← h1, ha_root, map_zero]
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (IsLocalRing.mem_maximalIdeal _).mp ha_diff (by simpa using hu.map e.symm.toRingHom)

/-- Every algebraically closed field is $t$-Henselian. -/
theorem isTHenselian_of_isAlgClosed {K : Type u} [_root_.Field K] [IsAlgClosed K] :
    IsTHenselian K := by
  let p := ringChar K
  have _ : CharP K p := ringChar.charP K
  let L₀ : Type u := HahnSeries ℤ K
  let L : Type u := AlgebraicClosure L₀
  have _ : CharP L₀ p :=
    charP_of_injective_ringHom p (HahnSeries.C : K →+* L₀) HahnSeries.C_injective
  have _ : CharP L p :=
    charP_of_injective_ringHom p (algebraMap L₀ L) (algebraMap L₀ L).injective
  let O₀ : ValuationSubring L₀ := (HahnSeries.valuation ℤ K).valuationSubring
  have _ : HenselianLocalRing O₀ :=
    henselianLocalRing_of_ringEquiv_local
      (HahnSeries.nonnegSubringRingEquivValuationSubring ℤ K)
  have hO₀_ne : O₀ ≠ ⊤ := by
    intro htop
    have hX : HahnSeries.single (-1 : ℤ) (1 : K) ∈ O₀ := htop ▸ ValuationSubring.mem_top _
    have hnonneg : HahnSeries.single (-1 : ℤ) (1 : K) ∈ HahnSeries.nonnegSubring ℤ K :=
      ((HahnSeries.nonnegSubringRingEquivValuationSubring ℤ K).symm
        ⟨HahnSeries.single (-1 : ℤ) (1 : K), hX⟩).2
    have hge : (0 : ℤ) ≤ -1 :=
      (HahnSeries.single_mem_nonnegSubring_iff (one_ne_zero : (1 : K) ≠ 0)).mp hnonneg
    omega
  let B : ValuationSubring L := O₀.algebraicExtension L
  have hB_comap : B.comap (algebraMap L₀ L) = O₀ := O₀.comap_algebraicExtension (L := L)
  have hB_ne : B ≠ ⊤ := by
    intro htop
    apply hO₀_ne
    rw [← hB_comap, htop]
    ext x
    simp
  exact ⟨L, inferInstance, B,
    FirstOrder.ValuedField.RingElemEquiv.of_isAlgClosed_same_char p,
    hB_ne, henselianLocalRing_of_isAlgClosed B⟩

/-- **Characterization of $t$-Henselian algebraic extensions of $\mathbb{F}_p$.**
An algebraic extension `F` of `ZMod p` is $t$-Henselian if and only if `F` is algebraically
closed. -/
theorem isTHenselian_iff_isAlgClosed_of_isAlgebraic_zmod (p : ℕ) [Fact p.Prime]
    {F : Type u} [_root_.Field F] [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F] :
    IsTHenselian F ↔ IsAlgClosed F :=
  ⟨isAlgClosed_of_isAlgebraic_zmod_of_isTHenselian p, fun _ ↦ isTHenselian_of_isAlgClosed⟩

end Field
