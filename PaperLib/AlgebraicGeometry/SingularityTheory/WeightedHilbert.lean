/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.WeightedJacobian
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Regular.RegularSequence

import PaperLib.AlgebraicGeometry.SingularityTheory.DeRham
import PaperLib.AlgebraicGeometry.SingularityTheory.FiniteDeterminacy
import PaperLib.RingTheory.KrullDimension.PowerSeries
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.DirectSum.FiniteSupport
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Weighted Hilbert Series, Milnor--Orlik Formula, Gorenstein Symmetry, and Steenbrink Parity

This module develops the weighted Hilbert series theory of polynomial Milnor algebras
$M_{\mathrm{poly}}(f) = k[X_i : i \in \sigma] / J_f$ for weighted-homogeneous polynomials
$f$ of degree $d$ with positive weights $w : \sigma \to \mathbb{N}$ and finite Milnor number:

1. **Weighted Hilbert series and regular-sequence product formula**:
   `MvPolynomial.milnorHilbertSeries`, `MvPolynomial.mvPolynomial_hilbertSeries_mul_prod`,
   `MvPolynomial.weight_lt_degree_of_hasFiniteMilnorNumber_nontrivial`, weak regularity of
   $(\partial_{X_i} f)$ via formal power series lifting and weighted-homogeneous reflection,
   `MvPolynomial.milnorHilbertSeries_mul_prod`, and the truncated Hilbert polynomial
   `MvPolynomial.milnorHilbertPoly` with degree cutoff at $D = |\sigma| d - 2 \sum_i w_i$.
2. **Milnor--Orlik dimension formula and Gorenstein palindromic symmetry**:
   internal direct-sum finiteness
   (`MvPolynomial.finrank_milnorAlgebra_eq_sum_weightedJacobianPiece`), the Milnor--Orlik formula
   `MvPolynomial.finrank_milnorAlgebra_eq_prod_div_sub_one`, palindromic symmetry
   `MvPolynomial.finrank_weightedJacobianPiece_sub`, and the Calabi--Yau five-variable top piece
   `MvPolynomial.finrank_weightedJacobianPiece_calabiYau_top`.
3. **Steenbrink spectral parity in five variables**:
   `MvPolynomial.steenbrinkSpectralDeg`, `MvPolynomial.steenbrinkMuPlus`,
   `MvPolynomial.steenbrinkMuMinus`, `MvPolynomial.steenbrinkMuZero`,
   `MvPolynomial.algebraicCNFormula`, `MvPolynomial.even_steenbrinkMuZero`, and
   `MvPolynomial.odd_algebraicCNFormula`.

## Main declarations

- `MvPolynomial.milnorHilbertSeries`, `MvPolynomial.mvPolynomial_hilbertSeries_mul_prod`,
  `MvPolynomial.weight_lt_degree_of_hasFiniteMilnorNumber_nontrivial`,
  `MvPolynomial.isWeaklyRegular_pderiv_of_equiv`, `MvPolynomial.isWeaklyRegular_pderiv`,
  `MvPolynomial.milnorHilbertSeries_mul_prod`,
  `MvPolynomial.finrank_weightedJacobianPiece_eq_zero_of_gt`,
  `MvPolynomial.milnorHilbertPoly`, `MvPolynomial.milnorHilbertPoly_mul_prod`.
- `MvPolynomial.isInternal_weightedJacobianPiece`,
  `MvPolynomial.finrank_milnorAlgebra_eq_sum_weightedJacobianPiece`,
  `MvPolynomial.finrank_milnorAlgebra_eq_prod_div_sub_one`,
  `MvPolynomial.finrank_weightedJacobianPiece_sub`,
  `MvPolynomial.finrank_weightedJacobianPiece_calabiYau_top`.
- `MvPolynomial.steenbrinkSpectralDeg`, `MvPolynomial.steenbrinkMuPlus`,
  `MvPolynomial.steenbrinkMuMinus`, `MvPolynomial.steenbrinkMuZero`,
  `MvPolynomial.algebraicCNFormula`, `MvPolynomial.even_steenbrinkMuZero`,
  `MvPolynomial.odd_algebraicCNFormula`.
-/

@[expose] public section

open scoped DirectSum

namespace MvPolynomial

/-! ### 1. Weighted Hilbert series of `k[X]` and `MilnorAlgebra f` -/

section HilbertSeriesDef

/-- The weighted Hilbert series of `MilnorAlgebra f` with respect to weights `w : σ → ℕ`. -/
noncomputable def milnorHilbertSeries (k : Type*) [Field k] {σ : Type*} (w : σ → ℕ)
    (f : MvPolynomial σ k) : PowerSeries ℤ :=
  PowerSeries.mk (fun m ↦ (Module.finrank k (weightedJacobianPiece w f m) : ℤ))

/-- Definitional unfolding of `milnorHilbertSeries`. -/
theorem milnorHilbertSeries_def (k : Type*) [Field k] {σ : Type*} (w : σ → ℕ)
    (f : MvPolynomial σ k) :
    milnorHilbertSeries k w f =
      PowerSeries.mk (fun m ↦ (Module.finrank k (weightedJacobianPiece w f m) : ℤ)) :=
  rfl

@[simp, grind =]
theorem coeff_milnorHilbertSeries (k : Type*) [Field k] {σ : Type*} (w : σ → ℕ)
    (f : MvPolynomial σ k) (m : ℕ) :
    PowerSeries.coeff m (milnorHilbertSeries k w f) =
      (Module.finrank k (weightedJacobianPiece w f m) : ℤ) :=
  PowerSeries.coeff_mk m _

end HilbertSeriesDef

section PolyHilbertSeries

private lemma eq_C_coeff_zero_of_isWeightedHomogeneous {k σ : Type*} [CommSemiring k] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {p : MvPolynomial σ k} (hp : p.IsWeightedHomogeneous w 0) :
    p = C (p.coeff 0) :=
  (weightedHomogeneousComponent_eq_self hp).symm.trans
    (weightedHomogeneousComponent_zero p fun i ↦ (hw i).ne')

private lemma finrank_quotientPiece_span_X (k : Type*) [Field k] {σ : Type*}
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) (n : ℕ) :
    Module.finrank k (TauCeti.GradedAlgebra.quotientPiece (weightedHomogeneousSubmodule k w)
      (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) n) = if n = 0 then 1 else 0 := by
  let I : Ideal (MvPolynomial σ k) := Ideal.span (Set.range (X : σ → MvPolynomial σ k))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte]
    let oneQ : TauCeti.GradedAlgebra.quotientPiece (weightedHomogeneousSubmodule k w) I 0 :=
      ⟨Ideal.Quotient.mk I 1,
        TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I (isWeightedHomogeneous_one k w)⟩
    have h1_not : (1 : MvPolynomial σ k) ∉ I := fun hmem ↦ by
      have hle : I ≤ RingHom.ker (aeval (0 : σ → k)).toRingHom :=
        Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp)
      have h0 := hle hmem; simp at h0
    have honeQ_ne : oneQ ≠ 0 :=
      fun h0 ↦ h1_not (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h0))
    have hspan : Submodule.span k {oneQ} = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      obtain ⟨p, hp, rfl⟩ :=
        (TauCeti.GradedAlgebra.mem_quotientPiece_iff (weightedHomogeneousSubmodule k w) I).mp hx
      have hp0 := eq_C_coeff_zero_of_isWeightedHomogeneous hw
        ((mem_weightedHomogeneousSubmodule k w 0 p).mp hp)
      refine Submodule.mem_span_singleton.mpr ⟨p.coeff 0, Subtype.ext ?_⟩
      change p.coeff 0 • Ideal.Quotient.mkₐ k I (1 : MvPolynomial σ k) = Ideal.Quotient.mkₐ k I p
      rw [← map_smul, ← Algebra.algebraMap_eq_smul_one, algebraMap_eq, ← hp0]
    rw [← finrank_top k, ← hspan, finrank_span_singleton honeQ_ne]
  · simp only [hn.ne', ↓reduceIte]
    have hbot : TauCeti.GradedAlgebra.quotientPiece (weightedHomogeneousSubmodule k w) I n = ⊥ := by
      rw [TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff]
      intro p hp
      have hp_hom := (mem_weightedHomogeneousSubmodule k w n p).mp hp
      rw [p.as_sum]
      refine Ideal.sum_mem _ fun d hd ↦ ?_
      have hwt := hp_hom (mem_support_iff.mp hd)
      have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hwt; omega
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hd0
      have hle : Finsupp.single i 1 ≤ d := fun j ↦ by
        by_cases hij : j = i
        · subst hij; simpa using Nat.one_le_iff_ne_zero.mpr hi
        · simp [Finsupp.single_eq_of_ne hij]
      rw [show monomial d (p.coeff d) = monomial (d - Finsupp.single i 1) (p.coeff d) * X i by
        rw [X, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    rw [hbot, finrank_bot]

/-- **Weighted Hilbert series of `k[X]`**: for `[Fintype σ]` and positive integer weights `w`,
`(∑ m, dim_k k[X]_m t^m) * ∏ i, (1 - t^(w i)) = 1` in `PowerSeries ℤ`. -/
theorem mvPolynomial_hilbertSeries_mul_prod (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) :
    PowerSeries.mk (fun m ↦ (Module.finrank k (weightedHomogeneousSubmodule k w m) : ℤ)) *
        ∏ i : σ, (1 - PowerSeries.X ^ w i) = 1 := by
  classical
  let := MvPolynomial.weightedGradedAlgebra k w
  have : ∀ n, Module.Finite k (weightedHomogeneousSubmodule k w n) := fun n ↦
    Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg k w (fun i ↦ (hw i).ne') n)
  let l : List σ := Finset.univ.toList
  let fs : List (MvPolynomial σ k × ℕ) := l.map (fun i ↦ (X i, w i))
  have hhom : ∀ p ∈ fs, p.1 ∈ weightedHomogeneousSubmodule k w p.2 := fun p hp ↦ by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp; exact isWeightedHomogeneous_X k w i
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ k) (fs.map Prod.fst) := by
    rw [List.map_map]; exact MvPolynomial.isWeaklyRegular_map_X l (Finset.nodup_toList Finset.univ)
  have hI : Ideal.ofList (fs.map Prod.fst) =
      Ideal.span (Set.range (X : σ → MvPolynomial σ k)) := by
    rw [List.map_map, Ideal.ofList]; congr 1; ext p
    simp only [Set.mem_ofPred_eq, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
      Set.mem_range, Function.comp_apply, l]
  have hhilb := TauCeti.GradedAlgebra.mk_finrank_quotientPiece_of_isWeaklyRegular
    (S := ℤ) (weightedHomogeneousSubmodule k w) fs hhom hreg
  have hprod : (fs.map (fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ))).prod =
      ∏ i : σ, (1 - PowerSeries.X ^ w i) := by
    rw [List.map_map, ← List.prod_toFinset _ (Finset.nodup_toList Finset.univ)]
    congr 1; ext i; simp only [List.mem_toFinset, Finset.mem_toList, Finset.mem_univ]
  have hlhs : PowerSeries.mk (fun n ↦ (Module.finrank k (TauCeti.GradedAlgebra.quotientPiece
      (weightedHomogeneousSubmodule k w) (Ideal.ofList (fs.map Prod.fst)) n) : ℤ)) = 1 := by
    ext n; rw [PowerSeries.coeff_mk, hI, finrank_quotientPiece_span_X k hw n, PowerSeries.coeff_one]
    split_ifs <;> simp
  rw [hlhs, hprod] at hhilb
  exact hhilb.symm

end PolyHilbertSeries

section RegularityAndHilbert

private noncomputable def milnorEquivQuotient {k σ : Type*} [CommRing k] (f : MvPolynomial σ k) :
    MilnorAlgebra f ≃ₐ[k] MvPolynomial σ k ⧸ jacobianIdeal f :=
  let fwd : MilnorAlgebra f →ₐ[k] MvPolynomial σ k ⧸ jacobianIdeal f :=
    RingTheory.liftMilnor (MvPolynomial.pderiv (R := k)) f (Ideal.Quotient.mkₐ k (jacobianIdeal f))
      fun i ↦ by rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
                 exact RingTheory.derivation_mem_jacobianIdeal _ f i
  let bwd : MvPolynomial σ k ⧸ jacobianIdeal f →ₐ[k] MilnorAlgebra f :=
    Ideal.Quotient.liftₐ (jacobianIdeal f) (mkMilnor f) fun _ ha ↦
      RingTheory.mkMilnor_eq_zero_iff.mpr ha
  AlgEquiv.ofAlgHom fwd bwd
    (AlgHom.ext fun x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change fwd (bwd (Ideal.Quotient.mkₐ k (jacobianIdeal f) a)) = _
      rw [Ideal.Quotient.liftₐ_apply, Ideal.Quotient.mkₐ_eq_mk]
      exact RingTheory.liftMilnor_mkMilnor _ _ _ _ a)
    (RingTheory.milnorAlgebra_algHom_ext (AlgHom.ext fun a ↦ by
      change bwd (fwd (mkMilnor f a)) = mkMilnor f a
      rw [RingTheory.liftMilnor_mkMilnor]; exact Ideal.Quotient.liftₐ_apply _ _ _ _))

private lemma map_weightedJacobianPiece_milnorEquivQuotient {k σ : Type*} [CommRing k]
    (w : σ → ℕ) (f : MvPolynomial σ k) (n : ℕ) :
    (weightedJacobianPiece w f n).map (milnorEquivQuotient f).toLinearMap =
      TauCeti.GradedAlgebra.quotientPiece
        (weightedHomogeneousSubmodule k w) (jacobianIdeal f) n := by
  rw [weightedJacobianPiece_def, TauCeti.GradedAlgebra.quotientPiece_def, ← Submodule.map_comp]
  congr 1; exact LinearMap.ext fun p ↦ by
    change milnorEquivQuotient f (mkMilnor f p) = Ideal.Quotient.mk (jacobianIdeal f) p
    simp [milnorEquivQuotient]

private lemma constantCoeff_pderiv_eq_zero_of_nontrivial {k σ : Type*} [Field k] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d)
    (hnontriv : Nontrivial (MilnorAlgebra f)) (j : σ) : constantCoeff (pderiv j f) = 0 := by
  by_contra hc
  have hpj := hf.pderiv_nat j
  have hc' : (pderiv j f).coeff 0 ≠ 0 := by simpa [constantCoeff_eq] using hc
  have hdeg0 : d - w j = 0 := by have := hpj hc'; rw [map_zero] at this; exact this.symm
  have hpj_eq := eq_C_coeff_zero_of_isWeightedHomogeneous hw (hdeg0 ▸ hpj)
  have htop : jacobianIdeal f = ⊤ := Ideal.eq_top_of_isUnit_mem _
    (RingTheory.derivation_mem_jacobianIdeal _ f j) (hpj_eq ▸ (IsUnit.mk0 _ hc').map C)
  have hsub : Subsingleton (MilnorAlgebra f) :=
    (milnorEquivQuotient f).toEquiv.subsingleton_congr.mpr
      (Ideal.Quotient.subsingleton_iff.mpr htop)
  exact false_of_nontrivial_of_subsingleton (MilnorAlgebra f)

private lemma coeff_eq_zero_of_le_weight_of_nontrivial {k σ : Type*} [Field k] [Finite σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hnontriv : Nontrivial (MilnorAlgebra f)) {i : σ}
    (hle : d ≤ w i) (m : σ →₀ ℕ) (hm : m ∈ f.support) : m i = 0 := by
  classical
  cases nonempty_fintype σ
  by_contra hmi
  have hwt : Finsupp.weight w m = d := hf (mem_support_iff.mp hm)
  have hm_le : m i * w i ≤ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simpa [smul_eq_mul] using Finset.single_le_sum (f := fun j ↦ m j * w j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hwi_eq : w i = d := le_antisymm
    ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hmi)).trans (hm_le.trans hwt.le)) hle
  have hmi_eq : m i = 1 :=
    Nat.le_antisymm (Nat.le_of_mul_le_mul_right (by omega) (hw i)) (Nat.pos_of_ne_zero hmi)
  have hm_other : ∀ j, j ≠ i → m j = 0 := fun j hji ↦ by
    by_contra hmj
    have hmj_pos : 0 < m j * w j := Nat.mul_pos (Nat.pos_of_ne_zero hmj) (hw j)
    have hsum_ge : m i * w i + m j * w j ≤ d := by
      rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [smul_eq_mul]
      rw [← Finset.sum_pair (f := fun x ↦ m x * w x) hji.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ ↦ Nat.zero_le _)
    rw [hwi_eq, hmi_eq] at hsum_ge; omega
  have hm_eq : m = Finsupp.single i 1 := by
    ext j; by_cases hij : j = i <;> simp [hij, hmi_eq, hm_other j]
  have hc0 := constantCoeff_pderiv_eq_zero_of_nontrivial hw hf hnontriv i
  rw [constantCoeff_eq, coeff_pderiv, zero_add, ← hm_eq] at hc0
  simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one] at hc0
  exact (mem_support_iff.mp hm) hc0

/-- If `f` is weighted homogeneous with positive weights `w`, finite Milnor number, and a nontrivial
Milnor algebra, then every weight satisfies `w i < d`. -/
theorem weight_lt_degree_of_hasFiniteMilnorNumber_nontrivial {k σ : Type*} [Field k] [Finite σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f)
    (hnontriv : Nontrivial (MilnorAlgebra f)) (i : σ) : w i < d := by
  classical
  by_contra hnot
  have hm_zero := coeff_eq_zero_of_le_weight_of_nontrivial hw hf hnontriv (Nat.le_of_not_lt hnot)
  let ev : MvPolynomial σ k →ₐ[k] Polynomial k := aeval (Pi.single i Polynomial.X)
  have hev_pderiv : ∀ j, ev (pderiv j f) = 0 := fun j ↦ by
    have hc0 : (pderiv j f).coeff 0 = 0 := by
      simpa [constantCoeff_eq] using constantCoeff_pderiv_eq_zero_of_nontrivial hw hf hnontriv j
    rw [(pderiv j f).as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_ne : m ≠ 0 := fun h0 ↦ (mem_support_iff.mp hm) (h0 ▸ hc0)
    have hmi : m i = 0 := by
      have hf_mem : m + Finsupp.single j 1 ∈ f.support := by
        rw [mem_support_iff, coeff_pderiv] at hm; exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
      have h0 := hm_zero _ hf_mem
      simp only [Finsupp.coe_add, Pi.add_apply] at h0; omega
    obtain ⟨r, hr⟩ := Finsupp.ne_iff.mp hm_ne
    have hri : r ≠ i := fun h ↦ hr (h ▸ hmi)
    rw [aeval_monomial, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hr)]
    · rw [mul_zero]
    · simp [hri, zero_pow hr]
  let desc := RingTheory.liftMilnor (MvPolynomial.pderiv (R := k)) f ev hev_pderiv
  have hsurj : Function.Surjective desc := fun P ↦ ⟨mkMilnor f (Polynomial.aeval (X i) P), by
    rw [RingTheory.liftMilnor_mkMilnor]
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c => simp [ev, Polynomial.C_mul_X_pow_eq_monomial]⟩
  have hfinM : Module.Finite k (MilnorAlgebra f) :=
    (RingTheory.hasFiniteMilnorNumber_iff_finite _ f).mp hfin
  have hfinP : Module.Finite k (Polynomial k) := Module.Finite.of_surjective desc.toLinearMap hsurj
  exact Infinite.not_finite (Module.Finite.finite_basis (Polynomial.basisMonomials k))

/-- If `f` is weighted homogeneous with positive weights and finite Milnor number, then for every
variable `i : σ` some power `(X i) ^ N` lies in `jacobianIdeal f`. -/
theorem exists_X_pow_mem_jacobianIdeal_of_hasFiniteMilnorNumber {k σ : Type*} [Field k]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f) (i : σ) :
    ∃ N : ℕ, (X i : MvPolynomial σ k) ^ N ∈ jacobianIdeal f := by
  have hfinM : Module.Finite k (MilnorAlgebra f) :=
    (RingTheory.hasFiniteMilnorNumber_iff_finite _ f).mp hfin
  let μ := Module.finrank k (MilnorAlgebra f)
  have hnot :
      ¬ LinearIndependent k (fun m : Fin (μ + 1) ↦ mkMilnor f (X i ^ (m : ℕ))) := fun hli ↦ by
    have hcard := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at hcard; omega
  obtain ⟨c, hsum, m₀, hm₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
  let P : MvPolynomial σ k := ∑ m : Fin (μ + 1), C (c m) * X i ^ (m : ℕ)
  have hP_mem : P ∈ jacobianIdeal f := by
    rw [← RingTheory.mkMilnor_eq_zero_iff]
    simpa [P, map_sum, map_mul, map_pow, Algebra.smul_def, algebraMap_eq] using hsum
  have hcomp := weightedHomogeneousComponent_mem_jacobianIdeal_of_mem hf hP_mem ((m₀ : ℕ) * w i)
  have hcomp_eq : weightedHomogeneousComponent w ((m₀ : ℕ) * w i) P =
      C (c m₀) * X i ^ (m₀ : ℕ) := by
    rw [map_sum, Finset.sum_eq_single m₀]
    · exact weightedHomogeneousComponent_eq_self
        (by simpa [smul_eq_mul] using ((isWeightedHomogeneous_X k w i).pow (m₀ : ℕ)).C_mul (c m₀))
    · intro m _ hm
      have hhom : (C (c m) * X i ^ (m : ℕ)).IsWeightedHomogeneous w ((m : ℕ) * w i) := by
        simpa [smul_eq_mul] using ((isWeightedHomogeneous_X k w i).pow (m : ℕ)).C_mul (c m)
      exact hhom.weightedHomogeneousComponent_ne ((m₀ : ℕ) * w i) fun heq ↦
        hm (Fin.ext (Nat.mul_right_cancel (hw i) heq.symm))
    · exact fun hmem ↦ absurd (Finset.mem_univ m₀) hmem
  rw [hcomp_eq] at hcomp
  refine ⟨m₀, ?_⟩
  have hmul := Ideal.mul_mem_left _ (C (c m₀)⁻¹) hcomp
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hm₀, map_one, one_mul] at hmul

/-- Weighted-homogeneous reflection of weak regularity from `MvPowerSeries σ k` back to
`MvPolynomial σ k` when all weights are positive. -/
theorem isWeaklyRegular_of_coe_mvPowerSeries {k σ : Type*} [Field k] [Finite σ] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {gs : List (MvPolynomial σ k)}
    (hhom : ∀ g ∈ gs, ∃ m : ℕ, g.IsWeightedHomogeneous w m)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries σ k)
      (gs.map MvPolynomial.coeToMvPowerSeries.ringHom)) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ k) gs := by
  classical
  cases nonempty_fintype σ
  let := MvPolynomial.weightedGradedAlgebra k w
  rw [RingTheory.Sequence.isWeaklyRegular_iff] at hreg ⊢
  intro i hi
  have hreg_i := hreg i (by simpa using hi)
  rw [Ideal.smul_eq_mul, Ideal.mul_top, List.getElem_map, ← List.map_take, ← Ideal.map_ofList]
    at hreg_i
  rw [Ideal.smul_eq_mul, Ideal.mul_top, isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro p hp
  have hp_ps : (gs[i] : MvPowerSeries σ k) • (p : MvPowerSeries σ k) ∈
      Ideal.map MvPolynomial.coeToMvPowerSeries.ringHom (Ideal.ofList (gs.take i)) := by
    rw [smul_eq_mul, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, ← map_mul]
    exact Ideal.mem_map_of_mem _ (by simpa [smul_eq_mul] using hp)
  have hp_mem_ps := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hreg_i _ hp_ps
  let rs := gs.take i
  choose deg hdeg using fun j : Fin rs.length ↦ hhom _ (List.mem_of_mem_take (List.getElem_mem j.2))
  have hI_eq : Ideal.ofList rs = Ideal.span (Set.range fun j : Fin rs.length ↦ rs[j]) :=
    Ideal.ofList_eq_span_range_getElem rs
  have hI_hom : (Ideal.ofList rs).IsHomogeneous (weightedHomogeneousSubmodule k w) :=
    hI_eq ▸ Ideal.homogeneous_span _ _ (by rintro _ ⟨j, rfl⟩; exact ⟨deg j, hdeg j⟩)
  rw [MvPolynomial.mem_iff_weightedHomogeneousComponent_mem k w hI_hom]
  intro n
  have hspan_ps : Ideal.map MvPolynomial.coeToMvPowerSeries.ringHom (Ideal.ofList rs) =
      Ideal.span (Set.range fun j : Fin rs.length ↦ (rs[j] : MvPowerSeries σ k)) := by
    rw [hI_eq, Ideal.map_span]; congr 1; ext q; simp
  rw [hspan_ps, Finsupp.mem_ideal_span_range_iff_exists_finsupp] at hp_mem_ps
  obtain ⟨Q, hQ⟩ := hp_mem_ps
  let N : ℕ := n + Finset.univ.sup (fun j : Fin rs.length ↦ (rs[j]).weightedTotalDegree w)
  let sN := (Finsupp.finite_of_nat_weight_le w (fun s ↦ (hw s).ne') N).toFinset
  have hsN_lower : IsLowerSet (sN : Set (σ →₀ ℕ)) := fun a b hab ha ↦ by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at ha ⊢
    have hle : Finsupp.weight w b ≤ Finsupp.weight w a := by
      rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
      exact Finset.sum_le_sum fun s _ ↦ Nat.mul_le_mul_right (w s) (hab s)
    exact hle.trans ha
  have hrs_sub : ∀ j : Fin rs.length, (rs[j]).support ⊆ sN := fun j d hd ↦
    (Set.Finite.mem_toFinset _).mpr ((le_weightedTotalDegree w hd).trans
      ((Finset.le_sup (f := fun r : Fin rs.length ↦ (rs[r]).weightedTotalDegree w)
        (Finset.mem_univ j)).trans (Nat.le_add_left _ n)))
  let Ppoly : MvPolynomial σ k := Q.sum fun j q ↦ MvPowerSeries.truncFinset k sN q * rs[j]
  have hPpoly_mem : Ppoly ∈ Ideal.ofList rs :=
    hI_eq ▸ Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hcomp_eq : weightedHomogeneousComponent w n p =
      weightedHomogeneousComponent w n Ppoly := by
    ext d
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    split_ifs with hwd
    · have hd_sN : d ∈ sN := (Set.Finite.mem_toFinset _).mpr (hwd.le.trans (Nat.le_add_right n _))
      have hcoeff_ps : MvPowerSeries.coeff d (p : MvPowerSeries σ k) =
          MvPowerSeries.coeff d (Q.sum fun j q ↦ q * (rs[j] : MvPowerSeries σ k)) := by rw [hQ]
      rw [← MvPolynomial.coeff_coe, hcoeff_ps]
      simp only [Ppoly, Finsupp.sum, map_sum, coeff_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul_c := MvPowerSeries.coeff_truncFinset_mul_truncFinset_eq_coeff_mul hsN_lower
        (Q j) (rs[j] : MvPowerSeries σ k) hd_sN
      rw [(MvPowerSeries.truncFinset_coe_eq_self_iff (rs[j])).mpr (hrs_sub j)] at hmul_c
      simpa [smul_eq_mul] using hmul_c.symm
    · rfl
  exact hcomp_eq ▸ MvPolynomial.weightedHomogeneousComponent_mem_of_mem k w hI_hom hPpoly_mem n

/-- Under positive weights `w`, weighted homogeneity, finite Milnor number, and nontriviality of
`MilnorAlgebra f`, the partial derivatives `(pderiv (e i) f)` form a weakly regular sequence in
`MvPolynomial σ k` for any ordering `e : Fin (Fintype.card σ) ≃ σ`. -/
theorem isWeaklyRegular_pderiv_of_equiv {k σ : Type*} [Field k] [Fintype σ] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d)
    (hfin : HasFiniteMilnorNumber f) (hnontriv : Nontrivial (MilnorAlgebra f))
    (e : Fin (Fintype.card σ) ≃ σ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ k)
      (List.ofFn fun i : Fin (Fintype.card σ) ↦ pderiv (e i) f) := by
  classical
  let gs : List (MvPolynomial σ k) := List.ofFn fun i : Fin (Fintype.card σ) ↦ pderiv (e i) f
  have hhom : ∀ g ∈ gs, ∃ m : ℕ, g.IsWeightedHomogeneous w m := fun g hg ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg; exact ⟨d - w (e i), hf.pderiv_nat (e i)⟩
  refine isWeaklyRegular_of_coe_mvPowerSeries hw hhom ?_
  let g_ps : Fin (Fintype.card σ) → MvPowerSeries σ k := fun i ↦ (pderiv (e i) f : MvPolynomial σ k)
  rw [show gs.map MvPolynomial.coeToMvPowerSeries.ringHom = List.ofFn g_ps by
    simp [gs, g_ps, List.map_ofFn, Function.comp_def]]
  have hmem_max : ∀ i, g_ps i ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) := fun i ↦ by
    rw [MvPowerSeries.maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change MvPowerSeries.coeff 0 ((pderiv (e i) f : MvPolynomial σ k) : MvPowerSeries σ k) = 0
    rw [MvPolynomial.coeff_coe, ← constantCoeff_eq]
    exact constantCoeff_pderiv_eq_zero_of_nontrivial hw hf hnontriv (e i)
  have hrad : IsLocalRing.maximalIdeal (MvPowerSeries σ k) ≤
      (Ideal.span (Set.range g_ps)).radical := by
    rw [MvPowerSeries.maximalIdeal_eq_span_X, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨Nj, hNj⟩ := exists_X_pow_mem_jacobianIdeal_of_hasFiniteMilnorNumber hw hf hfin j
    refine ⟨Nj, ?_⟩
    have hmap_j : Ideal.map MvPolynomial.coeToMvPowerSeries.ringHom (jacobianIdeal f) =
        Ideal.span (Set.range g_ps) := by
      change Ideal.map MvPolynomial.coeToMvPowerSeries.ringHom
        (RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := k)) f) = _
      rw [RingTheory.jacobianIdeal_def, Ideal.map_span]
      congr 1; ext q
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      exact ⟨fun ⟨s, hs⟩ ↦ ⟨e.symm s, by simpa [g_ps] using hs⟩,
        fun ⟨r, hr⟩ ↦ ⟨e r, by simpa [g_ps] using hr⟩⟩
    rw [← hmap_j, show (MvPowerSeries.X j : MvPowerSeries σ k) ^ Nj =
      MvPolynomial.coeToMvPowerSeries.ringHom ((X j : MvPolynomial σ k) ^ Nj) by simp]
    exact Ideal.mem_map_of_mem _ hNj
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  exact (RingTheory.Sequence.isRegular_ofFn_of_maximalIdeal_pow_le
    TauCeti.IsRegularLocalRing.isCohenMacaulay (by simp [Nat.card_eq_fintype_card])
    hmem_max hN).toIsWeaklyRegular

/-- Under positive weights `w`, weighted homogeneity, finite Milnor number, and nontriviality of
`MilnorAlgebra f`, the partial derivatives `(pderiv i f)` in `Fin n` form a weakly regular
sequence in `MvPolynomial (Fin n) k`. -/
theorem isWeaklyRegular_pderiv {k : Type*} [Field k] {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 0 < w i)
    {d : ℕ} {f : MvPolynomial (Fin n) k} (hf : f.IsWeightedHomogeneous w d)
    (hfin : HasFiniteMilnorNumber f) (hnontriv : Nontrivial (MilnorAlgebra f)) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) k)
      (List.ofFn fun i : Fin n ↦ pderiv i f) := by
  let he : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  have hlist : (List.ofFn fun i : Fin (Fintype.card (Fin n)) ↦ pderiv (he i) f) =
      List.ofFn fun i : Fin n ↦ pderiv i f :=
    List.ext_getElem (by simp) fun j _ _ ↦ by
      simp only [List.getElem_ofFn]
      exact congrArg (fun x ↦ pderiv x f) (Fin.ext (by simp [he]))
  exact hlist ▸ isWeaklyRegular_pderiv_of_equiv hw hf hfin hnontriv he

private lemma isWeaklyRegular_map_pderiv {k σ : Type*} [Field k] [Finite σ] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d)
    (hfin : HasFiniteMilnorNumber f) (hnontriv : Nontrivial (MilnorAlgebra f))
    (l : List σ) (hl : l.Nodup) (hmem : ∀ i : σ, i ∈ l) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ k) (l.map fun i ↦ pderiv i f) := by
  classical
  cases nonempty_fintype σ
  have hlen : l.length = Fintype.card σ := by
    rw [← List.toFinset_card_of_nodup hl]; congr 1; ext i; simp [hmem i]
  let e : Fin (Fintype.card σ) ≃ σ :=
    { toFun := fun j ↦ l[j.1]'(by omega)
      invFun := fun i ↦ ⟨l.idxOf i, by rw [← hlen]; exact List.idxOf_lt_length_of_mem (hmem i)⟩
      left_inv := fun j ↦ Fin.ext (hl.idxOf_getElem j.1 (by omega))
      right_inv := fun i ↦ List.getElem_idxOf _ }
  have hlist : (List.ofFn fun j : Fin (Fintype.card σ) ↦ pderiv (e j) f) =
      l.map fun i ↦ pderiv i f := List.ext_getElem (by simp [hlen]) fun j _ _ ↦ by simp [e]
  exact hlist ▸ isWeaklyRegular_pderiv_of_equiv hw hf hfin hnontriv e

private lemma exists_weight_eq_deg_of_subsingleton {k σ : Type*} [Field k] {w : σ → ℕ}
    {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d)
    (hsub : Subsingleton (MilnorAlgebra f)) : ∃ i : σ, d ≤ w i := by
  have h1 : (1 : MvPolynomial σ k) ∈ RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := k)) f :=
    RingTheory.mkMilnor_eq_zero_iff.mp (Subsingleton.elim _ _)
  rw [RingTheory.jacobianIdeal_def] at h1
  obtain ⟨h, hsum, hh_wt⟩ := exists_finsupp_sum_mul_eq_weightedHomogeneousComponent
    (r := fun i ↦ pderiv i f) (e := fun i ↦ d - w i) hf.pderiv_nat h1 0
  rw [weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_one k w)] at hsum
  have hne : h ≠ 0 := fun h0 ↦
    one_ne_zero (by rw [h0, Finsupp.sum_zero_index] at hsum; exact hsum.symm)
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hne
  obtain ⟨x₀, hx₀⟩ := support_nonempty.mpr hi₀
  have hwt0 := hh_wt i₀ x₀ hx₀
  exact ⟨i₀, by omega⟩

/-- **Weighted Hilbert series identity for finite-Milnor weighted-homogeneous polynomials**:
`milnorHilbertSeries k w f * ∏ i, (1 - X ^ w i) = ∏ i, (1 - X ^ (d - w i))` in `PowerSeries ℤ`. -/
theorem milnorHilbertSeries_mul_prod (k : Type*) [Field k] {σ : Type*} [Fintype σ] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {d : ℕ} (_hwd : ∀ i, w i ≤ d) {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f) :
    milnorHilbertSeries k w f * ∏ i : σ, (1 - PowerSeries.X ^ w i) =
      ∏ i : σ, (1 - PowerSeries.X ^ (d - w i)) := by
  classical
  rcases subsingleton_or_nontrivial (MilnorAlgebra f) with hsub | hnontriv
  · have hm0 : milnorHilbertSeries k w f = 0 := by
      ext m; rw [coeff_milnorHilbertSeries, map_zero]
      have : Subsingleton (weightedJacobianPiece w f m) :=
        ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
      simp [Module.finrank_zero_of_subsingleton]
    obtain ⟨i₀, hi₀⟩ := exists_weight_eq_deg_of_subsingleton hf hsub
    have hdwi : d - w i₀ = 0 := by omega
    rw [hm0, zero_mul, eq_comm]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hdwi])
  · let := MvPolynomial.weightedGradedAlgebra k w
    have : ∀ n, Module.Finite k (weightedHomogeneousSubmodule k w n) := fun n ↦
      Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg k w (fun i ↦ (hw i).ne') n)
    let l : List σ := Finset.univ.toList
    let fs : List (MvPolynomial σ k × ℕ) := l.map (fun i ↦ (pderiv i f, d - w i))
    have hhom : ∀ p ∈ fs, p.1 ∈ weightedHomogeneousSubmodule k w p.2 := fun p hp ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp; exact hf.pderiv_nat i
    have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ k) (fs.map Prod.fst) := by
      rw [List.map_map]
      exact isWeaklyRegular_map_pderiv hw hf hfin hnontriv l (Finset.nodup_toList Finset.univ)
        fun i ↦ Finset.mem_toList.mpr (Finset.mem_univ i)
    have hI : Ideal.ofList (fs.map Prod.fst) = jacobianIdeal f := by
      change _ = RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := k)) f
      rw [List.map_map, RingTheory.jacobianIdeal_def, Ideal.ofList]; congr 1; ext p
      simp only [Set.mem_ofPred_eq, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
        Set.mem_range, Function.comp_apply, l]
    have hhilb := TauCeti.GradedAlgebra.mk_finrank_quotientPiece_of_isWeaklyRegular
      (S := ℤ) (weightedHomogeneousSubmodule k w) fs hhom hreg
    have hpiece : PowerSeries.mk (fun n ↦ (Module.finrank k (TauCeti.GradedAlgebra.quotientPiece
        (weightedHomogeneousSubmodule k w) (Ideal.ofList (fs.map Prod.fst)) n) : ℤ)) =
        milnorHilbertSeries k w f := by
      ext n
      rw [PowerSeries.coeff_mk, coeff_milnorHilbertSeries, hI,
        ← map_weightedJacobianPiece_milnorEquivQuotient w f n,
        (milnorEquivQuotient f).toLinearEquiv.finrank_map_eq]
    have hprod : (fs.map (fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ))).prod =
        ∏ i : σ, (1 - PowerSeries.X ^ (d - w i)) := by
      rw [List.map_map, ← List.prod_toFinset _ (Finset.nodup_toList Finset.univ)]
      congr 1; ext i; simp only [List.mem_toFinset, Finset.mem_toList, Finset.mem_univ]
    rw [hpiece, hprod] at hhilb
    calc
      milnorHilbertSeries k w f * ∏ i : σ, (1 - PowerSeries.X ^ w i)
          = (PowerSeries.mk (fun n ↦ (Module.finrank k (weightedHomogeneousSubmodule k w n) : ℤ)) *
              ∏ i : σ, (1 - PowerSeries.X ^ w i)) * ∏ i : σ, (1 - PowerSeries.X ^ (d - w i)) := by
            rw [hhilb]; ring
      _ = ∏ i : σ, (1 - PowerSeries.X ^ (d - w i)) := by
          rw [mvPolynomial_hilbertSeries_mul_prod k hw, one_mul]

private noncomputable def geomSumPoly (r : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range r, Polynomial.X ^ j

private lemma coeff_geomSumPoly (r m : ℕ) : (geomSumPoly r).coeff m = if m < r then 1 else 0 := by
  simp only [geomSumPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  by_cases hm : m < r
  · rw [ite_eq_left hm, Finset.sum_eq_single m (fun j _ hj ↦ ite_eq_right hj.symm)
      (fun hnot ↦ absurd (Finset.mem_range.mpr hm) hnot), ite_eq_left rfl]
  · rw [ite_eq_right hm]
    exact Finset.sum_eq_zero fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ Finset.mem_range.mp hj) hm

private lemma natDegree_geomSumPoly {r : ℕ} (hr : 1 ≤ r) : (geomSumPoly r).natDegree = r - 1 := by
  refine le_antisymm (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
    (Polynomial.natDegree_X_pow_le j).trans (Nat.le_pred_of_lt (Finset.mem_range.mp hj)))
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_geomSumPoly, ite_eq_left (Nat.sub_lt hr Nat.zero_lt_one)]
  exact one_ne_zero

private lemma monic_geomSumPoly {r : ℕ} (hr : 1 ≤ r) : (geomSumPoly r).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_geomSumPoly hr, coeff_geomSumPoly,
    ite_eq_left (Nat.sub_lt hr Nat.zero_lt_one)]

private lemma reverse_geomSumPoly (r : ℕ) : (geomSumPoly r).reverse = geomSumPoly r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [geomSumPoly]
  · ext m; rw [Polynomial.coeff_reverse, natDegree_geomSumPoly hr, coeff_geomSumPoly]
    by_cases hm : m ≤ r - 1
    · rw [Polynomial.revAt_le hm, coeff_geomSumPoly, ite_eq_left (by omega), ite_eq_left (by omega)]
    · rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hm), coeff_geomSumPoly]

private lemma natDegree_prod_geomSumPoly {σ : Type*} [Fintype σ] {g : σ → ℕ}
    (hg : ∀ i, 1 ≤ g i) : (∏ i : σ, geomSumPoly (g i)).natDegree = ∑ i : σ, (g i - 1) := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ monic_geomSumPoly (hg i)]
  exact Finset.sum_congr rfl fun i _ ↦ natDegree_geomSumPoly (hg i)

private lemma milnorHilbertSeries_mul_geom_prod (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} (hwd : ∀ i, w i ≤ d) {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f) :
    milnorHilbertSeries k w f *
        ((∏ i : σ, geomSumPoly (w i) : Polynomial ℤ) : PowerSeries ℤ) =
      ((∏ i : σ, geomSumPoly (d - w i) : Polynomial ℤ) : PowerSeries ℤ) := by
  have hunit : IsUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ Fintype.card σ) :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).pow _
  refine hunit.mul_left_cancel ?_
  have h1 : ∀ r : ℕ, (1 - PowerSeries.X ^ r : PowerSeries ℤ) =
      (1 - PowerSeries.X) * ((geomSumPoly r : Polynomial ℤ) : PowerSeries ℤ) := fun r ↦ by
    have hpoly := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ))
      (show geomSumPoly r * (1 - Polynomial.X) = 1 - Polynomial.X ^ r by
        simpa [geomSumPoly] using geom_sum_mul_neg (Polynomial.X : Polynomial ℤ) r)
    simp only [map_mul, map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X] at hpoly
    rw [mul_comm] at hpoly; exact hpoly.symm
  have hprod_eq : ∀ (g : σ → ℕ), (1 - PowerSeries.X : PowerSeries ℤ) ^ Fintype.card σ *
      ((∏ i : σ, geomSumPoly (g i) : Polynomial ℤ) : PowerSeries ℤ) =
      ∏ i : σ, (1 - PowerSeries.X ^ g i) := fun g ↦ by
    rw [← Finset.card_univ, ← Finset.prod_const,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (h1 (g i)).symm
  rw [← mul_assoc, mul_comm ((1 - PowerSeries.X : PowerSeries ℤ) ^ Fintype.card σ), mul_assoc,
    hprod_eq w, milnorHilbertSeries_mul_prod k hw hwd hf hfin, hprod_eq (fun i ↦ d - w i)]

private lemma coeff_prod_nonneg {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℤ)
    (hg : ∀ i ∈ s, ∀ m, 0 ≤ (g i).coeff m) (m : ℕ) : 0 ≤ (∏ i ∈ s, g i).coeff m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => rw [Finset.prod_empty, Polynomial.coeff_one]; split_ifs <;> norm_num
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hg i (Finset.mem_insert_self i s) x.1)
      (ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)) x.2)

private lemma coeff_milnorHilbertSeries_le_coeff_prod {k σ : Type*} [Field k] [Fintype σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} (hwd : ∀ i, w i ≤ d) {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f) (m : ℕ) :
    (Module.finrank k (weightedJacobianPiece w f m) : ℤ) ≤
      (∏ i : σ, geomSumPoly (d - w i)).coeff (m + ∑ i : σ, (w i - 1)) := by
  classical
  let Q : Polynomial ℤ := ∏ i : σ, geomSumPoly (w i)
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ monic_geomSumPoly (hw i)
  have hQ_lead : Q.coeff (∑ i : σ, (w i - 1)) = 1 :=
    natDegree_prod_geomSumPoly hw ▸ hQ_monic.leadingCoeff
  have hQ_nonneg : ∀ j, 0 ≤ Q.coeff j :=
    coeff_prod_nonneg _ _ fun i _ j ↦ by rw [coeff_geomSumPoly]; split_ifs <;> norm_num
  have hid := congrArg (PowerSeries.coeff (m + ∑ i : σ, (w i - 1)))
    (milnorHilbertSeries_mul_geom_prod k hw hwd hf hfin)
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at hid
  rw [← hid]
  let p₀ : ℕ × ℕ := (m, ∑ i : σ, (w i - 1))
  have hle := Finset.single_le_sum (f := fun x : ℕ × ℕ ↦
      PowerSeries.coeff x.1 (milnorHilbertSeries k w f) * PowerSeries.coeff x.2 (Q : PowerSeries ℤ))
    (fun x _ ↦ mul_nonneg (by rw [coeff_milnorHilbertSeries]; exact Nat.cast_nonneg _)
      (by rw [Polynomial.coeff_coe]; exact hQ_nonneg x.2))
    (Finset.mem_antidiagonal.mpr (rfl : p₀.1 + p₀.2 = m + ∑ i : σ, (w i - 1)))
  simpa [p₀, coeff_milnorHilbertSeries, Polynomial.coeff_coe, hQ_lead] using hle

private lemma finrank_weightedJacobianPiece_zero_of_nontrivial_aux {k σ : Type*} [Field k]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {f : MvPolynomial σ k}
    (hnontriv : Nontrivial (MilnorAlgebra f)) :
    Module.finrank k (weightedJacobianPiece w f 0) = 1 := by
  let oneM : weightedJacobianPiece w f 0 :=
    ⟨mkMilnor f 1, mkMilnor_mem_weightedJacobianPiece (isWeightedHomogeneous_one k w)⟩
  have honeM_ne : oneM ≠ 0 := fun h0 ↦ by
    have hq := congrArg Subtype.val h0
    simp only [oneM, ZeroMemClass.coe_zero, map_one] at hq
    exact one_ne_zero hq
  have hspan : Submodule.span k {oneM} = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    obtain ⟨p, hp, rfl⟩ := mem_weightedJacobianPiece_iff.mp hx
    have hp0 := eq_C_coeff_zero_of_isWeightedHomogeneous hw hp
    refine Submodule.mem_span_singleton.mpr ⟨p.coeff 0, Subtype.ext ?_⟩
    change p.coeff 0 • mkMilnor f (1 : MvPolynomial σ k) = mkMilnor f p
    conv_rhs => rw [hp0, ← algebraMap_eq, Algebra.algebraMap_eq_smul_one, map_smul]
  rw [← finrank_top k, ← hspan, finrank_span_singleton honeM_ne]

private lemma sum_deg_sub_weight_eq {σ : Type*} [Fintype σ] {w : σ → ℕ} (hw : ∀ i, 0 < w i)
    {d : ℕ} (hlt : ∀ i, w i < d) :
    ∑ i : σ, (d - w i - 1) + Fintype.card σ + ∑ i : σ, w i = Fintype.card σ * d ∧
      ∑ i : σ, (w i - 1) + Fintype.card σ = ∑ i : σ, w i := by
  have hc1 : Fintype.card σ = ∑ _i : σ, 1 := by simp
  have hcd : Fintype.card σ * d = ∑ _i : σ, d := by simp
  refine ⟨?_, ?_⟩
  · rw [hcd, hc1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by have := hw i; have := hlt i; omega
  · rw [hc1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hw i)

/-- Under positive weights `w`, weighted homogeneity, finite Milnor number, and nontriviality of
`MilnorAlgebra f`, `2 * ∑ i, w i ≤ Fintype.card σ * d`. -/
theorem two_mul_sum_weights_le_of_hasFiniteMilnorNumber_nontrivial {k σ : Type*} [Field k]
    [Fintype σ] {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f)
    (hnontriv : Nontrivial (MilnorAlgebra f)) :
    2 * ∑ i : σ, w i ≤ Fintype.card σ * d := by
  have hlt := weight_lt_degree_of_hasFiniteMilnorNumber_nontrivial hw hf hfin hnontriv
  have h0_le := coeff_milnorHilbertSeries_le_coeff_prod hw (fun i ↦ (hlt i).le) hf hfin 0
  rw [finrank_weightedJacobianPiece_zero_of_nontrivial_aux hw hnontriv, zero_add] at h0_le
  have hcoeff_ne : (∏ i : σ, geomSumPoly (d - w i)).coeff (∑ i : σ, (w i - 1)) ≠ 0 := by omega
  have hdeg_le := (Polynomial.le_natDegree_of_ne_zero hcoeff_ne).trans_eq
    (natDegree_prod_geomSumPoly fun i ↦ Nat.sub_pos_of_lt (hlt i))
  obtain ⟨h1, h2⟩ := sum_deg_sub_weight_eq hw hlt
  omega

/-- Above the Gorenstein top degree `D = Fintype.card σ * d - 2 * ∑ i, w i`, every weighted graded
piece `weightedJacobianPiece w f m` has dimension `0`. -/
theorem finrank_weightedJacobianPiece_eq_zero_of_gt {k σ : Type*} [Field k] [Fintype σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} (hwd : ∀ i, w i ≤ d) {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f) {m : ℕ}
    (hm : Fintype.card σ * d - 2 * ∑ i : σ, w i < m) :
    Module.finrank k (weightedJacobianPiece w f m) = 0 := by
  rcases subsingleton_or_nontrivial (MilnorAlgebra f) with hsub | hnontriv
  · have : Subsingleton (weightedJacobianPiece w f m) :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    exact Module.finrank_zero_of_subsingleton
  · have hlt := weight_lt_degree_of_hasFiniteMilnorNumber_nontrivial hw hf hfin hnontriv
    have hR_deg := natDegree_prod_geomSumPoly fun i ↦ Nat.sub_pos_of_lt (hlt i)
    have h2w := two_mul_sum_weights_le_of_hasFiniteMilnorNumber_nontrivial hw hf hfin hnontriv
    obtain ⟨h1, h2⟩ := sum_deg_sub_weight_eq hw hlt
    have hcoeff_lt : (∏ i : σ, geomSumPoly (d - w i)).natDegree < m + ∑ i : σ, (w i - 1) := by
      rw [hR_deg]; omega
    have hle := coeff_milnorHilbertSeries_le_coeff_prod hw hwd hf hfin m
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hcoeff_lt] at hle
    omega

/-- The truncated weighted Hilbert polynomial of `MilnorAlgebra f`, keeping all weighted degrees up
to `Fintype.card σ * d - 2 * ∑ i, w i`. -/
noncomputable def milnorHilbertPoly (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    (w : σ → ℕ) (d : ℕ) (f : MvPolynomial σ k) : Polynomial ℤ :=
  PowerSeries.trunc (Fintype.card σ * d - 2 * ∑ i : σ, w i + 1) (milnorHilbertSeries k w f)

/-- Definitional unfolding of `milnorHilbertPoly`. -/
theorem milnorHilbertPoly_def (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    (w : σ → ℕ) (d : ℕ) (f : MvPolynomial σ k) :
    milnorHilbertPoly k w d f =
      PowerSeries.trunc (Fintype.card σ * d - 2 * ∑ i : σ, w i + 1) (milnorHilbertSeries k w f) :=
  rfl

@[simp, grind =]
theorem coeff_milnorHilbertPoly (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    (w : σ → ℕ) (d : ℕ) (f : MvPolynomial σ k) (m : ℕ) :
    (milnorHilbertPoly k w d f).coeff m =
      if m < Fintype.card σ * d - 2 * ∑ i : σ, w i + 1 then
        (Module.finrank k (weightedJacobianPiece w f m) : ℤ)
      else 0 := by
  rw [milnorHilbertPoly_def, PowerSeries.coeff_trunc, coeff_milnorHilbertSeries]

/-- When `f` is weighted homogeneous with positive weights `w i ≤ d` and finite Milnor number,
every coefficient of `milnorHilbertPoly k w d f` equals `dim_k R(f)_m`. -/
theorem coeff_milnorHilbertPoly_of_finite (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} (hwd : ∀ i, w i ≤ d) {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f) (m : ℕ) :
    (milnorHilbertPoly k w d f).coeff m = (Module.finrank k (weightedJacobianPiece w f m) : ℤ) := by
  rw [coeff_milnorHilbertPoly]
  split_ifs with hm
  · rfl
  · rw [finrank_weightedJacobianPiece_eq_zero_of_gt hw hwd hf hfin (by omega), Nat.cast_zero]

/-- Under positive weights `w i ≤ d`, weighted homogeneity, and finite Milnor number, the power
series coercion of `milnorHilbertPoly` equals `milnorHilbertSeries`. -/
theorem coe_milnorHilbertPoly_eq_milnorHilbertSeries (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} (hwd : ∀ i, w i ≤ d) {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f) :
    ((milnorHilbertPoly k w d f : Polynomial ℤ) : PowerSeries ℤ) = milnorHilbertSeries k w f := by
  rw [milnorHilbertPoly_def]
  refine PowerSeries.coe_trunc_eq_self_of_coeff_eq_zero fun m hm ↦ ?_
  rw [coeff_milnorHilbertSeries,
    finrank_weightedJacobianPiece_eq_zero_of_gt hw hwd hf hfin (by omega), Nat.cast_zero]

/-- **Polynomial Hilbert series identity**: in `Polynomial ℤ`,
`milnorHilbertPoly k w d f * ∏ i, (∑ j < w i, X^j) = ∏ i, (∑ j < d - w i, X^j)`. -/
theorem milnorHilbertPoly_mul_prod (k : Type*) [Field k] {σ : Type*} [Fintype σ] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {d : ℕ} (hwd : ∀ i, w i ≤ d) {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f) :
    milnorHilbertPoly k w d f * ∏ i : σ, (∑ j ∈ Finset.range (w i), Polynomial.X ^ j) =
      ∏ i : σ, (∑ j ∈ Finset.range (d - w i), Polynomial.X ^ j) := by
  refine Polynomial.coe_injective ℤ ?_
  push_cast
  rw [coe_milnorHilbertPoly_eq_milnorHilbertSeries k hw hwd hf hfin]
  simpa [geomSumPoly] using milnorHilbertSeries_mul_geom_prod k hw hwd hf hfin

end RegularityAndHilbert

/-! ### 2. Milnor--Orlik dimension formula and Gorenstein palindromic symmetry -/

section MilnorOrlikAndPalindromic

/-- When `f` is weighted homogeneous, `MilnorAlgebra f` is the internal direct sum of its weighted
graded pieces `weightedJacobianPiece w f m`. -/
theorem isInternal_weightedJacobianPiece {k σ : Type*} [CommRing k] (w : σ → ℕ) {d : ℕ}
    {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d) :
    DirectSum.IsInternal (weightedJacobianPiece w f) := by
  let := MvPolynomial.weightedGradedAlgebra k w
  have hhom : (jacobianIdeal f).IsHomogeneous (weightedHomogeneousSubmodule k w) := by
    change (RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := k)) f).IsHomogeneous _
    rw [RingTheory.jacobianIdeal_def]
    exact Ideal.homogeneous_span _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨d - w i, hf.pderiv_nat i⟩)
  have hint := TauCeti.GradedAlgebra.isInternal_quotientPiece
    (weightedHomogeneousSubmodule k w) (jacobianIdeal f) hhom
  let e := (milnorEquivQuotient f).symm.toLinearEquiv
  have hmap : (fun m ↦ (TauCeti.GradedAlgebra.quotientPiece (weightedHomogeneousSubmodule k w)
      (jacobianIdeal f) m).map e.toLinearMap) = weightedJacobianPiece w f := by
    ext1 m
    rw [← map_weightedJacobianPiece_milnorEquivQuotient w f m, ← Submodule.map_comp]
    have hc : e.toLinearMap.comp (milnorEquivQuotient f).toLinearMap = LinearMap.id := by
      ext x; simp [e]
    rw [hc, Submodule.map_id]
  exact hmap ▸ hint.map_linearEquiv e

/-- Under positive weights `w i ≤ d`, weighted homogeneity, and finite Milnor number, the
dimension of `MilnorAlgebra f` is the sum of the dimensions of `weightedJacobianPiece w f m`
for `m ≤ Fintype.card σ * d - 2 * ∑ i, w i`. -/
theorem finrank_milnorAlgebra_eq_sum_weightedJacobianPiece {k σ : Type*} [Field k] [Fintype σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} (hwd : ∀ i, w i ≤ d) {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f) :
    Module.finrank k (MilnorAlgebra f) =
      ∑ m ∈ Finset.range (Fintype.card σ * d - 2 * ∑ i : σ, w i + 1),
        Module.finrank k (weightedJacobianPiece w f m) := by
  let e :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (isInternal_weightedJacobianPiece w hf)
  have : ∀ m : ℕ, Module.Finite k (weightedJacobianPiece w f m) :=
    fun m ↦ finite_weightedJacobianPiece (fun i ↦ (hw i).ne') f m
  have hs : ∀ m ∉ Finset.range (Fintype.card σ * d - 2 * ∑ i : σ, w i + 1),
      Subsingleton (weightedJacobianPiece w f m) := fun m hm ↦ by
    rw [Finset.mem_range, not_lt] at hm
    have hbot : weightedJacobianPiece w f m = ⊥ := Submodule.finrank_eq_zero.mp
      (finrank_weightedJacobianPiece_eq_zero_of_gt hw hwd hf hfin (by omega))
    rw [hbot]; infer_instance
  rw [← e.finrank_eq, TauCeti.finrank_directSum_eq_sum _
    (Finset.range (Fintype.card σ * d - 2 * ∑ i : σ, w i + 1)) hs]

/-- Evaluating `milnorHilbertPoly` at `1` yields `Module.finrank k (MilnorAlgebra f)` in `ℤ`. -/
theorem eval_one_milnorHilbertPoly (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} (hwd : ∀ i, w i ≤ d) {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f) :
    (milnorHilbertPoly k w d f).eval 1 = (Module.finrank k (MilnorAlgebra f) : ℤ) := by
  rw [milnorHilbertPoly_def, ← Polynomial.eval₂_id, PowerSeries.eval₂_trunc_eq_sum_range,
    finrank_milnorAlgebra_eq_sum_weightedJacobianPiece hw hwd hf hfin, Nat.cast_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [coeff_milnorHilbertSeries]

/-- **Milnor--Orlik dimension formula**: for a weighted-homogeneous polynomial `f` of degree `d`
with positive weights `w i ≤ d` and finite Milnor number,
`dim_k M_poly(f) = ∏ i, (d / w i - 1)` in `ℚ`. -/
theorem finrank_milnorAlgebra_eq_prod_div_sub_one (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} (hwd : ∀ i, w i ≤ d) {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f) :
    ((Module.finrank k (MilnorAlgebra f) : ℤ) : ℚ) = ∏ i : σ, ((d : ℚ) / (w i : ℚ) - 1) := by
  have hev_geom (r : ℕ) : (∑ j ∈ Finset.range r, (Polynomial.X : Polynomial ℤ) ^ j).eval 1 = r := by
    rw [← Polynomial.coe_evalRingHom, map_sum]; simp
  have hev := congrArg (Polynomial.eval (1 : ℤ)) (milnorHilbertPoly_mul_prod k hw hwd hf hfin)
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, hev_geom,
    eval_one_milnorHilbertPoly k hw hwd hf hfin] at hev
  have hevQ := congrArg (Int.castRingHom ℚ) hev
  simp only [eq_intCast, Int.cast_mul, Int.cast_prod, Int.cast_natCast] at hevQ
  have hprod_ne : (∏ i : σ, (w i : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hw i).ne'
  rw [Int.cast_natCast, ((eq_div_iff hprod_ne).mpr hevQ), ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Nat.cast_sub (hwd i), sub_div, div_self (Nat.cast_ne_zero.mpr (hw i).ne')]

private lemma reverse_prod_geomSumPoly {σ : Type*} [Fintype σ] (g : σ → ℕ) :
    (∏ i : σ, geomSumPoly (g i)).reverse = ∏ i : σ, geomSumPoly (g i) := by
  classical
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => rw [Finset.prod_empty, ← Polynomial.C_1, Polynomial.reverse_C]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Polynomial.reverse_mul_of_domain, reverse_geomSumPoly, ih]

/-- **Gorenstein palindromic reversal** of `milnorHilbertPoly`. -/
theorem reverse_milnorHilbertPoly (k : Type*) [Field k] {σ : Type*} [Fintype σ] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {d : ℕ} (hwd : ∀ i, w i ≤ d) {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f) :
    (milnorHilbertPoly k w d f).reverse = milnorHilbertPoly k w d f := by
  let Q : Polynomial ℤ := ∏ i : σ, geomSumPoly (w i)
  have hQ_ne : Q ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ monic_geomSumPoly (hw i)).ne_zero
  have hid : milnorHilbertPoly k w d f * Q = ∏ i : σ, geomSumPoly (d - w i) := by
    simpa [Q, geomSumPoly] using milnorHilbertPoly_mul_prod k hw hwd hf hfin
  have hrev := congrArg Polynomial.reverse hid
  rw [Polynomial.reverse_mul_of_domain, reverse_prod_geomSumPoly w,
    reverse_prod_geomSumPoly (fun i ↦ d - w i), ← hid] at hrev
  exact mul_right_cancel₀ hQ_ne hrev

/-- Under positive weights, weighted homogeneity, finite Milnor number, and nontriviality of
`MilnorAlgebra f`, `milnorHilbertPoly` has degree `Fintype.card σ * d - 2 * ∑ i, w i` and
leading coefficient `1`. -/
theorem natDegree_and_leadingCoeff_milnorHilbertPoly (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f)
    (hnontriv : Nontrivial (MilnorAlgebra f)) :
    (milnorHilbertPoly k w d f).natDegree = Fintype.card σ * d - 2 * ∑ i : σ, w i ∧
      (milnorHilbertPoly k w d f).leadingCoeff = 1 := by
  have hlt := weight_lt_degree_of_hasFiniteMilnorNumber_nontrivial hw hf hfin hnontriv
  let Q : Polynomial ℤ := ∏ i : σ, geomSumPoly (w i)
  let R : Polynomial ℤ := ∏ i : σ, geomSumPoly (d - w i)
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ monic_geomSumPoly (hw i)
  have hR_monic : R.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ monic_geomSumPoly (Nat.sub_pos_of_lt (hlt i))
  have hid : milnorHilbertPoly k w d f * Q = R := by
    simpa [Q, R, geomSumPoly] using milnorHilbertPoly_mul_prod k hw (fun i ↦ (hlt i).le) hf hfin
  have hP_ne : milnorHilbertPoly k w d f ≠ 0 :=
    fun h0 ↦ hR_monic.ne_zero (by rw [h0, zero_mul] at hid; exact hid.symm)
  have hdeg_mul := hid ▸ Polynomial.natDegree_mul hP_ne hQ_monic.ne_zero
  have hQ_deg := natDegree_prod_geomSumPoly hw
  have hR_deg := natDegree_prod_geomSumPoly fun i ↦ Nat.sub_pos_of_lt (hlt i)
  have h2w := two_mul_sum_weights_le_of_hasFiniteMilnorNumber_nontrivial hw hf hfin hnontriv
  obtain ⟨h1, h2⟩ := sum_deg_sub_weight_eq hw hlt
  have hlead := congrArg Polynomial.leadingCoeff hid
  rw [Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, mul_one, hR_monic.leadingCoeff] at hlead
  exact ⟨by change R.natDegree = (milnorHilbertPoly k w d f).natDegree + Q.natDegree at hdeg_mul
            rw [hQ_deg, hR_deg] at hdeg_mul; omega, hlead⟩

/-- **Gorenstein palindromic symmetry**: for `D = Fintype.card σ * d - 2 * ∑ i, w i`,
`dim_k R(f)_m = dim_k R(f)_{D - m}` for all `m ≤ D`. -/
theorem finrank_weightedJacobianPiece_sub {k σ : Type*} [Field k] [Fintype σ] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {d : ℕ} (hwd : ∀ i, w i ≤ d) {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f) {m : ℕ}
    (hm : m ≤ Fintype.card σ * d - 2 * ∑ i : σ, w i) :
    Module.finrank k (weightedJacobianPiece w f m) =
      Module.finrank k (weightedJacobianPiece w f (Fintype.card σ * d - 2 * ∑ i : σ, w i - m)) := by
  rcases subsingleton_or_nontrivial (MilnorAlgebra f) with hsub | hnontriv
  · have h1 : Subsingleton (weightedJacobianPiece w f m) :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    have h2 : Subsingleton (weightedJacobianPiece w f
        (Fintype.card σ * d - 2 * ∑ i : σ, w i - m)) :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    simp [Module.finrank_zero_of_subsingleton]
  · obtain ⟨hdeg, _⟩ := natDegree_and_leadingCoeff_milnorHilbertPoly k hw hf hfin hnontriv
    have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff m)
      (reverse_milnorHilbertPoly k hw hwd hf hfin)
    rw [Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le hm,
      coeff_milnorHilbertPoly_of_finite k hw hwd hf hfin m,
      coeff_milnorHilbertPoly_of_finite k hw hwd hf hfin _] at hcoeff
    exact Int.ofNat.inj hcoeff.symm

/-- **Gorenstein top degree dimension**: for `D = Fintype.card σ * d - 2 * ∑ i, w i`, when
`MilnorAlgebra f` is nontrivial we have `dim_k R(f)_D = 1`. -/
theorem finrank_weightedJacobianPiece_top {k σ : Type*} [Field k] [Fintype σ] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {d : ℕ} (hwd : ∀ i, w i ≤ d) {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f)
    (hnontriv : Nontrivial (MilnorAlgebra f)) :
    Module.finrank k (weightedJacobianPiece w f (Fintype.card σ * d - 2 * ∑ i : σ, w i)) = 1 := by
  rw [finrank_weightedJacobianPiece_sub hw hwd hf hfin le_rfl, Nat.sub_self]
  exact finrank_weightedJacobianPiece_zero_of_nontrivial_aux hw hnontriv

/-- **Calabi--Yau top piece**: in five variables (`Fintype.card σ = 5`) with positive weights
and `d = ∑ i, w i`, any weighted-homogeneous polynomial `f` of degree `d` with finite Milnor
number satisfies `dim_k R(f)_{3d} = 1`. -/
theorem finrank_weightedJacobianPiece_calabiYau_top {k σ : Type*} [Field k] [Fintype σ]
    (hcard : Fintype.card σ = 5) {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ}
    (hd : d = ∑ i : σ, w i) {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d)
    (hfin : HasFiniteMilnorNumber f) :
    Module.finrank k (weightedJacobianPiece w f (3 * d)) = 1 := by
  classical
  have hlt : ∀ i : σ, w i < d := fun i ↦ by
    have hsplit : ∑ j : σ, w j = w i + ∑ j ∈ Finset.univ.erase i, w j :=
      (Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)).symm
    have hne_erase : (Finset.univ.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hcard]
      decide
    obtain ⟨j, hj⟩ := hne_erase
    have hpos : 0 < ∑ r ∈ Finset.univ.erase i, w r :=
      lt_of_lt_of_le (hw j) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj)
    omega
  have hnontriv : Nontrivial (MilnorAlgebra f) := by
    by_contra hnot
    obtain ⟨i₀, hi₀⟩ := exists_weight_eq_deg_of_subsingleton hf
      (not_nontrivial_iff_subsingleton.mp hnot)
    exact (hlt i₀).not_ge hi₀
  have htop : Fintype.card σ * d - 2 * ∑ i : σ, w i = 3 * d := by rw [hcard, ← hd]; omega
  rw [← htop]
  exact finrank_weightedJacobianPiece_top hw (fun i ↦ (hlt i).le) hf hfin hnontriv

end MilnorOrlikAndPalindromic

/-! ### 3. Steenbrink spectral parity in five variables -/

section SteenbrinkParity

/-- The Steenbrink spectral degree `(m + ∑ i, w i) / d` in `ℚ` associated to graded degree `m`. -/
def steenbrinkSpectralDeg {σ : Type*} [Fintype σ] (w : σ → ℕ) (d m : ℕ) : ℚ :=
  ((m : ℚ) + ∑ i : σ, (w i : ℚ)) / (d : ℚ)

/-- Definitional unfolding of `steenbrinkSpectralDeg`. -/
theorem steenbrinkSpectralDeg_def {σ : Type*} [Fintype σ] (w : σ → ℕ) (d m : ℕ) :
    steenbrinkSpectralDeg w d m = ((m : ℚ) + ∑ i : σ, (w i : ℚ)) / (d : ℚ) :=
  rfl

/-- Positive signature count `μ₊`: sum of `dim_k R(f)_m` over degrees `m ≤ D` whose Steenbrink
spectral degree is non-integral with even floor. -/
noncomputable def steenbrinkMuPlus (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    (w : σ → ℕ) (d : ℕ) (f : MvPolynomial σ k) : ℕ :=
  ∑ m ∈ Finset.range (Fintype.card σ * d - 2 * ∑ i : σ, w i + 1),
    if (steenbrinkSpectralDeg w d m).den ≠ 1 ∧ Even (steenbrinkSpectralDeg w d m).floor then
      Module.finrank k (weightedJacobianPiece w f m)
    else 0

/-- Definitional unfolding of `steenbrinkMuPlus`. -/
theorem steenbrinkMuPlus_def (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    (w : σ → ℕ) (d : ℕ) (f : MvPolynomial σ k) :
    steenbrinkMuPlus k w d f =
      ∑ m ∈ Finset.range (Fintype.card σ * d - 2 * ∑ i : σ, w i + 1),
        if (steenbrinkSpectralDeg w d m).den ≠ 1 ∧ Even (steenbrinkSpectralDeg w d m).floor then
          Module.finrank k (weightedJacobianPiece w f m)
        else 0 :=
  rfl

/-- Negative signature count `μ₋`: sum of `dim_k R(f)_m` over degrees `m ≤ D` whose Steenbrink
spectral degree is non-integral with odd floor. -/
noncomputable def steenbrinkMuMinus (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    (w : σ → ℕ) (d : ℕ) (f : MvPolynomial σ k) : ℕ :=
  ∑ m ∈ Finset.range (Fintype.card σ * d - 2 * ∑ i : σ, w i + 1),
    if (steenbrinkSpectralDeg w d m).den ≠ 1 ∧ ¬ Even (steenbrinkSpectralDeg w d m).floor then
      Module.finrank k (weightedJacobianPiece w f m)
    else 0

/-- Definitional unfolding of `steenbrinkMuMinus`. -/
theorem steenbrinkMuMinus_def (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    (w : σ → ℕ) (d : ℕ) (f : MvPolynomial σ k) :
    steenbrinkMuMinus k w d f =
      ∑ m ∈ Finset.range (Fintype.card σ * d - 2 * ∑ i : σ, w i + 1),
        if (steenbrinkSpectralDeg w d m).den ≠ 1 ∧ ¬ Even (steenbrinkSpectralDeg w d m).floor then
          Module.finrank k (weightedJacobianPiece w f m)
        else 0 :=
  rfl

/-- Nullity count `μ₀`: sum of `dim_k R(f)_m` over degrees `m ≤ D` whose Steenbrink spectral
degree is an integer. -/
noncomputable def steenbrinkMuZero (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    (w : σ → ℕ) (d : ℕ) (f : MvPolynomial σ k) : ℕ :=
  ∑ m ∈ Finset.range (Fintype.card σ * d - 2 * ∑ i : σ, w i + 1),
    if (steenbrinkSpectralDeg w d m).den = 1 then
      Module.finrank k (weightedJacobianPiece w f m)
    else 0

/-- Definitional unfolding of `steenbrinkMuZero`. -/
theorem steenbrinkMuZero_def (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    (w : σ → ℕ) (d : ℕ) (f : MvPolynomial σ k) :
    steenbrinkMuZero k w d f =
      ∑ m ∈ Finset.range (Fintype.card σ * d - 2 * ∑ i : σ, w i + 1),
        if (steenbrinkSpectralDeg w d m).den = 1 then
          Module.finrank k (weightedJacobianPiece w f m)
        else 0 :=
  rfl

/-- The algebraic Crowley--Nordstrom invariant formula
`μ - 3 * (μ₊ - μ₋) + 1 : ℤ` computed from the Milnor algebra. -/
noncomputable def algebraicCNFormula (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    (w : σ → ℕ) (d : ℕ) (f : MvPolynomial σ k) : ℤ :=
  (Module.finrank k (MilnorAlgebra f) : ℤ) -
    3 * ((steenbrinkMuPlus k w d f : ℤ) - (steenbrinkMuMinus k w d f : ℤ)) + 1

/-- Definitional unfolding of `algebraicCNFormula`. -/
theorem algebraicCNFormula_def (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    (w : σ → ℕ) (d : ℕ) (f : MvPolynomial σ k) :
    algebraicCNFormula k w d f =
      (Module.finrank k (MilnorAlgebra f) : ℤ) -
        3 * ((steenbrinkMuPlus k w d f : ℤ) - (steenbrinkMuMinus k w d f : ℤ)) + 1 :=
  rfl

/-- Partition of the Milnor number: `μ₊ + μ₋ + μ₀ = dim_k M_poly(f)`. -/
theorem steenbrinkMuPlus_add_steenbrinkMuMinus_add_steenbrinkMuZero (k : Type*) [Field k]
    {σ : Type*} [Fintype σ] {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} (hwd : ∀ i, w i ≤ d)
    {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d) (hfin : HasFiniteMilnorNumber f) :
    steenbrinkMuPlus k w d f + steenbrinkMuMinus k w d f + steenbrinkMuZero k w d f =
      Module.finrank k (MilnorAlgebra f) := by
  rw [steenbrinkMuPlus_def, steenbrinkMuMinus_def, steenbrinkMuZero_def,
    finrank_milnorAlgebra_eq_sum_weightedJacobianPiece hw hwd hf hfin,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h1 : (steenbrinkSpectralDeg w d m).den = 1
  · simp [h1]
  · by_cases hev : Even (steenbrinkSpectralDeg w d m).floor <;> simp [h1, hev]

/-- Exact divisibility characterization of integral Steenbrink spectral degree. -/
theorem steenbrinkSpectralDeg_den_eq_one_iff {σ : Type*} [Fintype σ] (w : σ → ℕ)
    {d : ℕ} (hd : 0 < d) (m : ℕ) :
    (steenbrinkSpectralDeg w d m).den = 1 ↔ d ∣ (m + ∑ i : σ, w i) := by
  rw [Rat.den_eq_one_iff, steenbrinkSpectralDeg_def]
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  constructor
  · intro h
    let q := steenbrinkSpectralDeg w d m
    have hnum_nonneg : 0 ≤ q.num :=
      Rat.num_nonneg.mpr (by dsimp [q, steenbrinkSpectralDeg]; positivity)
    have hcast : ((q.num.toNat : ℕ) : ℚ) = ((m + ∑ i : σ, w i : ℕ) : ℚ) / (d : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum_nonneg]
      simpa [q, steenbrinkSpectralDeg] using h
    have hmul : q.num.toNat * d = m + ∑ i : σ, w i := by
      exact_mod_cast (eq_div_iff hdQ).mp hcast
    exact ⟨q.num.toNat, by linarith⟩
  · rintro ⟨q, hq⟩
    have hval : ((m : ℚ) + ∑ i : σ, (w i : ℚ)) / (d : ℚ) = (q : ℚ) := by
      rw [div_eq_iff hdQ, mul_comm (q : ℚ) (d : ℚ)]; exact_mod_cast hq
    rw [hval]; simp

/-- **Steenbrink nullity parity in five variables**: when `Fintype.card σ = 5`, `0 < w i ≤ d`,
`0 < d`, `f` is `w`-homogeneous of degree `d`, and `HasFiniteMilnorNumber f`, `μ₀` is even. -/
theorem even_steenbrinkMuZero (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    (hcard : Fintype.card σ = 5) {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d) {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d)
    (hfin : HasFiniteMilnorNumber f) :
    Even (steenbrinkMuZero k w d f) := by
  rcases subsingleton_or_nontrivial (MilnorAlgebra f) with hsub | hnontriv
  · have hzero : steenbrinkMuZero k w d f = 0 := by
      rw [steenbrinkMuZero_def]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      split_ifs
      · have : Subsingleton (weightedJacobianPiece w f m) :=
          ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
        exact Module.finrank_zero_of_subsingleton
      · rfl
    exact hzero ▸ Even.zero
  · have h2w := two_mul_sum_weights_le_of_hasFiniteMilnorNumber_nontrivial hw hf hfin hnontriv
    rw [hcard] at h2w
    let D := 5 * d - 2 * ∑ i : σ, w i
    let g : ℕ → ℕ := fun m ↦
      if (steenbrinkSpectralDeg w d m).den = 1 then
        Module.finrank k (weightedJacobianPiece w f m)
      else 0
    have hg_sym : ∀ m ≤ D, g m = g (D - m) := fun m hm ↦ by
      dsimp [g]
      have hsum : (m + ∑ i : σ, w i) + (D - m + ∑ i : σ, w i) = 5 * d := by dsimp [D]; omega
      have hdiv_iff : d ∣ (m + ∑ i : σ, w i) ↔ d ∣ (D - m + ∑ i : σ, w i) :=
        ⟨fun h ↦ (Nat.dvd_add_right h).mp (hsum ▸ dvd_mul_left d 5),
         fun h ↦ (Nat.dvd_add_left h).mp (hsum ▸ dvd_mul_left d 5)⟩
      simp only [steenbrinkSpectralDeg_den_eq_one_iff w hd, hdiv_iff]
      split_ifs
      · refine (finrank_weightedJacobianPiece_sub hw hwd hf hfin
          (by simpa [D, hcard] using hm)).trans ?_
        rw [hcard]
      · rfl
    have hg_mid : ∀ m ≤ D, 2 * m = D → g m = 0 := fun m _ hmid ↦ by
      dsimp [g]
      simp only [steenbrinkSpectralDeg_den_eq_one_iff w hd]
      split_ifs with hdvd
      · obtain ⟨q, hq⟩ := hdvd
        have hsum : 2 * (m + ∑ i : σ, w i) = 5 * d := by dsimp [D] at hmid; omega
        rw [hq] at hsum
        have h2q := Nat.mul_left_cancel hd (show d * (2 * q) = d * 5 by linarith)
        omega
      · rfl
    rw [steenbrinkMuZero_def, hcard]
    change Even (∑ m ∈ Finset.range (D + 1), g m)
    let S₁ := (Finset.range (D + 1)).filter fun m ↦ 2 * m < D
    let S₂ := (Finset.range (D + 1)).filter fun m ↦ D < 2 * m
    let S₀ := (Finset.range (D + 1)).filter fun m ↦ 2 * m = D
    have hsplit1 : ∑ m ∈ Finset.range (D + 1), g m =
        ∑ m ∈ S₁, g m + ∑ m ∈ (Finset.range (D + 1)).filter (fun m ↦ ¬ 2 * m < D), g m :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range (D + 1)) (fun m ↦ 2 * m < D) g).symm
    have hfilt_eq : (Finset.range (D + 1)).filter (fun m ↦ ¬ 2 * m < D) = S₂ ∪ S₀ := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, S₂, S₀]; omega
    have hdisj : Disjoint S₂ S₀ := Finset.disjoint_left.mpr fun m h2 h0 ↦ by
      simp only [Finset.mem_filter, S₂, S₀] at h2 h0; omega
    have hS₀_zero : ∑ m ∈ S₀, g m = 0 := Finset.sum_eq_zero fun m hm ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, S₀] at hm
      exact hg_mid m (Nat.lt_succ_iff.mp hm.1) hm.2
    have hS₁_eq_S₂ : ∑ m ∈ S₂, g m = ∑ m ∈ S₁, g m := by
      refine Finset.sum_nbij' (fun m ↦ D - m) (fun m ↦ D - m) ?_ ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_range, S₂, S₁] at hm ⊢; omega
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_range, S₁, S₂] at hm ⊢; omega
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_range, S₂] at hm; omega
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_range, S₁] at hm; omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range, S₂] at hm
        exact ((hg_sym (D - m) (by omega)).trans (by rw [Nat.sub_sub_self (by omega)])).symm
    rw [hsplit1, hfilt_eq, Finset.sum_union hdisj, hS₀_zero, add_zero, hS₁_eq_S₂, ← two_mul]
    exact even_two_mul _

/-- **Parity of the algebraic Crowley--Nordstrom invariant**: in five variables
(`Fintype.card σ = 5`) with `0 < w i ≤ d`, `0 < d`, `f` `w`-homogeneous of degree `d`, and
`HasFiniteMilnorNumber f`, `algebraicCNFormula k w d f` is odd. -/
theorem odd_algebraicCNFormula (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    (hcard : Fintype.card σ = 5) {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d) {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d)
    (hfin : HasFiniteMilnorNumber f) :
    Odd (algebraicCNFormula k w d f) := by
  obtain ⟨r, hr⟩ := even_steenbrinkMuZero k hcard hw hd hwd hf hfin
  have hpartZ : (Module.finrank k (MilnorAlgebra f) : ℤ) =
      (steenbrinkMuPlus k w d f : ℤ) + (steenbrinkMuMinus k w d f : ℤ) +
        (steenbrinkMuZero k w d f : ℤ) := by
    exact_mod_cast (steenbrinkMuPlus_add_steenbrinkMuMinus_add_steenbrinkMuZero
      k hw hwd hf hfin).symm
  rw [algebraicCNFormula_def, hpartZ, hr]
  refine ⟨(r : ℤ) - (steenbrinkMuPlus k w d f : ℤ) + 2 * (steenbrinkMuMinus k w d f : ℤ), ?_⟩
  push_cast; ring

end SteenbrinkParity

end MvPolynomial
