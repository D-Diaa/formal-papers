/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import PaperLib.AlgebraicGeometry.Arakelov.AmpleAsymptotics.StirlingHarmonic
public import PaperLib.Analysis.InnerProductSpace.ExteriorPower.Complex
public import PaperLib.Analysis.MvPolynomial.TorusGelfond.Gelfond
public import TauCeti.Analysis.ExteriorPower.Plucker
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker
public import TauCeti.NumberTheory.Height.Arakelov.Subspace.Basic
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
public import TauCeti.RingTheory.MvPolynomial.MultiHomogeneous

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Polynomial.GaussNorm
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.NumberTheory.Height.Arakelov.Subspace.Bounds
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.RingTheory.MvPolynomial.Abv.Coeff
import TauCeti.RingTheory.MvPolynomial.Abv.Eval
import TauCeti.RingTheory.MvPolynomial.Rescale
import TauCeti.RingTheory.Polynomial.GaussNorm

/-!
# Projective Chow Forms, Primitive Integral Models, and Adelic Fubini–Study Height

Projective Chow forms in $\mathbb{P}^n_K$, primitive integral models over $\mathcal{O}_K$, Stiefel
norms on $\bigwedge^{d+1}\mathbb{C}^{n+1}$, and adelic Fubini–Study height $h_{\mathrm{FS}}(Z)$
(Bost–Gillet–Soulé 1994, §3.2 & §4.1; Philippon 1986, 1991).
-/

public section

open AddCircle AlgebraicGeometry.Arakelov AmpleAsymptotics Filter IsDedekindDomain MeasureTheory
open Metric MvPolynomial NumberField ProbabilityTheory Real Set Submodule TauCeti
open TauCeti.Probability UnitAddTorus
open Module hiding mem_support_iff
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix NNReal
open scoped nonZeroDivisors Topology
namespace PaperLib.AlgebraicGeometry.Arithmetic.Arakelov

/-! ### Section 1: Projective Chow Forms, Plücker Factorization, and Cycle Operations -/
/-- Data of a Chow form of a `d`-dimensional cycle of degree `deg` in $\mathbb{P}^n_K$. -/
@[ext] structure ChowForm (K : Type*) [CommSemiring K] (n d : ℕ) where
  /-- Cycle degree $D = \deg(Z)$. -/
  deg : ℕ
  /-- Underlying polynomial $F_Z(U^{(0)}, \dots, U^{(d)})$ in $(d + 1)(n + 1)$ variables. -/
  poly : MvPolynomial (Fin (d + 1) × Fin (n + 1)) K

/-- Universal Plücker minor polynomial $\det(U^{(i)}_{s_j})$ at a `(d + 1)`-subset `s`. -/
@[expose] noncomputable def pluckerPoly (K : Type*) [CommRing K] (n d : ℕ) (s : powersetCard (Fin (n
    + 1)) (d + 1)) : MvPolynomial (Fin (d + 1) × Fin (n + 1)) K := plucker (fun i k ↦ X (i, k)) s
namespace ChowForm
/-- Scalar multiplication $c \cdot F$ on Chow forms, preserving cycle degree. -/
@[expose] noncomputable def smul {K : Type*} [CommSemiring K] {n d : ℕ} (c : K)
    (F : ChowForm K n d) : ChowForm K n d := ⟨F.deg, C c * F.poly⟩

/-- Sum of projective cycles $Z_1 + Z_2$ realized by multiplying Chow forms. -/
@[expose] noncomputable def cycleAdd {K : Type*} [CommSemiring K] {n d : ℕ}
    (F₁ F₂ : ChowForm K n d) : ChowForm K n d := ⟨F₁.deg + F₂.deg, F₁.poly * F₂.poly⟩

/-- Base-change of a Chow form along a ring homomorphism `φ : K →+* L`. -/
@[expose] noncomputable def map {K L : Type*} [CommSemiring K] [CommSemiring L] {n d : ℕ}
    (φ : K →+* L) (F : ChowForm K n d) : ChowForm L n d := ⟨F.deg, MvPolynomial.map φ F.poly⟩

/-- Evaluation of a Chow form at a `(d + 1)`-tuple of hyperplane covectors. -/
@[expose] noncomputable def eval {K : Type*} [CommSemiring K] {n d : ℕ} (F : ChowForm K n d)
    (u : Fin (d + 1) → Fin (n + 1) → K) : K := MvPolynomial.eval (Function.uncurry u) F.poly

/-- Chow form of a projective point $P = [x_0 : \dots : x_n] \in \mathbb{P}^n_K$ ($d = 0$). -/
@[expose] noncomputable def ofPoint {K : Type*} [CommSemiring K] {n : ℕ}
    (x : Fin (n + 1) → K) : ChowForm K n 0 := ⟨1, ∑ k, C (x k) * X (0, k)⟩

/-- Chow form of the projective `d`-plane spanned by `v : Fin (d + 1) → Fin (n + 1) → K`. -/
@[expose] noncomputable def ofLinearSubspace {K : Type*} [CommRing K] {n d : ℕ}
    (v : Fin (d + 1) → Fin (n + 1) → K) : ChowForm K n d :=
  ⟨1, (Matrix.of (fun i k ↦ X (i, k)) * (Matrix.of (fun j k ↦ C (v j k))).transpose).det⟩

/-- Chow form of the coordinate `d`-plane $\mathbb{P}^d \subset \mathbb{P}^n_K$ ($d \le n$). -/
@[expose] noncomputable def coordSubspace (K : Type*) [CommRing K] (n d : ℕ) (hd : d ≤ n) :
    ChowForm K n d :=
  ofLinearSubspace fun i k ↦ if Fin.castLE (Nat.succ_le_succ hd) i = k then (1 : K) else 0

/-- Multihomogeneity: `F.poly` is multihomogeneous of multidegree `(F.deg, ..., F.deg)`. -/
@[expose] def IsMultihomogeneous {K : Type*} [CommSemiring K] {n d : ℕ} (F : ChowForm K n d) :
    Prop := MvPolynomial.IsMultiHomogeneous (fun _ : Fin (d + 1) ↦ F.deg) F.poly

/-- Plücker factorization: `F.poly` pulls back a degree-`F.deg` homogeneous Plücker form. -/
@[expose] def IsPluckerForm {K : Type*} [CommRing K] {n d : ℕ} (F : ChowForm K n d) : Prop :=
  ∃ G : MvPolynomial (powersetCard (Fin (n + 1)) (d + 1)) K,
    IsHomogeneous G F.deg ∧ F.poly = aeval (pluckerPoly K n d) G

/-- Nondegenerate projective Chow form predicate: nonzero and Plücker-factoring. -/
@[expose] def IsProjectiveChowForm {K : Type*} [CommRing K] {n d : ℕ} (F : ChowForm K n d) :
    Prop := F.poly ≠ 0 ∧ F.IsPluckerForm

/-- Cauchy–Binet Plücker expansion and evaluation identities for linear subspaces and points. -/
theorem ofLinearSubspace_basic {K : Type*} [CommRing K] {n d : ℕ} (hd : d ≤ n) (v u : Fin (d + 1) →
    Fin (n + 1) → K) (x : Fin (n + 1) → K) : (ofLinearSubspace v).poly = (∑ s : powersetCard (Fin (n
    + 1)) (d + 1), C (plucker v s) * pluckerPoly K n d s) ∧ (ofLinearSubspace v).eval u = (Matrix.of
    u * (Matrix.of v).transpose).det ∧ ofLinearSubspace (d := 0) (fun _ ↦ x) = ofPoint x ∧
    (coordSubspace K n d hd).eval u = (Matrix.of fun i j : Fin (d + 1) ↦ u i (Fin.castLE
    (Nat.succ_le_succ hd) j)).det := by
  have hev : ∀ w, (ofLinearSubspace w).eval u = (Matrix.of u * (Matrix.of w).transpose).det :=
    fun w ↦ by rw [ofLinearSubspace, eval, RingHom.map_det]; congr 1; ext i j
               simp [Matrix.mul_apply, map_sum, Function.uncurry]
  refine ⟨by rw [ofLinearSubspace, det_mul_transpose_eq_sum_plucker_mul]
             exact Finset.sum_congr rfl fun s _ ↦ by rw [plucker_map C v s, mul_comm, pluckerPoly],
    hev v, ChowForm.ext rfl (by simp [ofLinearSubspace, ofPoint, Matrix.mul_apply, mul_comm]),
    by rw [coordSubspace, hev]; congr 1; ext i j; simp [Matrix.mul_apply]⟩

private lemma eval_ofLinearSubspace_indicator {K : Type*} [CommRing K] {n d : ℕ} (v : Fin (d + 1) →
    Fin (n + 1) → K) (s : powersetCard (Fin (n + 1)) (d + 1)) : (ofLinearSubspace v).eval (fun i k ↦
    if k = powersetCard.ofFinEmbEquiv.symm s i then (1 : K) else 0) = plucker v s := by
  rw [ofLinearSubspace, eval, RingHom.map_det, plucker_apply, ← Matrix.det_transpose]
  congr 1; ext i j; simp [Matrix.mul_apply, Function.uncurry]

/-- Every Plücker Chow form is multihomogeneous of multidegree `(F.deg, ..., F.deg)` and homogeneous
of total degree `(d + 1) * F.deg`. -/
theorem isMultihomogeneous_of_isPluckerForm {K : Type*} [CommRing K] {n d : ℕ} {F : ChowForm K n d}
    (hF : F.IsPluckerForm) : F.IsMultihomogeneous ∧ IsHomogeneous F.poly ((d + 1) * F.deg) := by
  rcases hF with ⟨G, hG, hpoly⟩
  have hpl : ∀ s, MvPolynomial.IsMultiHomogeneous (fun _ : Fin (d + 1) ↦ 1) (pluckerPoly K n d s) :=
    fun s ↦ by
      rw [pluckerPoly, plucker_apply, Matrix.det_apply]
      refine MvPolynomial.IsMultiHomogeneous.sum _ _ fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C (R := K) (σ := _))]
      have hs : (∑ j : Fin (d + 1), Pi.single (σ j) (1 : ℕ)) = fun _ ↦ 1 := funext fun i ↦ by
        rw [Finset.sum_apply, Finset.sum_eq_single (σ⁻¹ i) (fun j _ hj ↦ by
          simp [show i ≠ σ j from fun h ↦ hj (by simp [h])]) (by simp)]; simp
      exact (hs ▸ MvPolynomial.IsMultiHomogeneous.prod Finset.univ _ (fun j ↦ Pi.single (σ j) 1)
        fun j _ ↦ isMultiHomogeneous_X _ _).C_mul _
  have hmh : F.IsMultihomogeneous := by
    rw [IsMultihomogeneous, hpoly, G.as_sum, map_sum]
    refine MvPolynomial.IsMultiHomogeneous.sum _ _ fun β hβ ↦ ?_
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    have hd : (∑ s ∈ β.support, β s • (fun _ : Fin (d + 1) ↦ 1)) = fun _ ↦ F.deg :=
      funext fun _ ↦ by simpa [Finsupp.weight_apply, Finsupp.sum] using hG (mem_support_iff.mp hβ)
    exact (hd ▸ MvPolynomial.IsMultiHomogeneous.prod β.support _ (fun s ↦ β s • fun _ ↦ 1)
      fun s _ ↦ (hpl s).pow (β s)).C_mul (G.coeff β)
  exact ⟨hmh, by simpa [Finset.sum_const, smul_eq_mul] using hmh.isHomogeneous⟩

/-- Projective Chow form criteria over a domain for linear subspaces, points, and $\mathbb{P}^d$. -/
theorem isProjectiveChowForm_linear_iff {K : Type*} [CommRing K] [IsDomain K] {n d : ℕ} (hd : d ≤ n)
    (v : Fin (d + 1) → Fin (n + 1) → K) (x : Fin (n + 1) → K) :
    ((ofLinearSubspace v).IsProjectiveChowForm ↔ LinearIndependent K v) ∧
    ((ofPoint x).IsProjectiveChowForm ↔ x ≠ 0) ∧ (coordSubspace K n d hd).IsProjectiveChowForm := by
  have hlin : ∀ {d' : ℕ} (w : Fin (d' + 1) → Fin (n + 1) → K),
      (ofLinearSubspace w).IsProjectiveChowForm ↔ LinearIndependent K w := fun {d'} w ↦
    ⟨fun h ↦ (plucker_ne_zero_iff w).mp fun hpl ↦ h.1 (by
        rw [ofLinearSubspace, det_mul_transpose_eq_sum_plucker_mul]
        exact Finset.sum_eq_zero fun s _ ↦ by rw [plucker_map C w s, congrFun hpl s]; simp),
      fun h ↦ ⟨fun hz ↦ let ⟨s, hs⟩ := Function.ne_iff.mp ((plucker_ne_zero_iff w).mpr h)
        hs (by have hev := eval_ofLinearSubspace_indicator w s; rw [eval, hz, map_zero] at hev
               exact hev.symm),
        ⟨∑ s, C (plucker w s) * X s, IsHomogeneous.sum _ _ _ fun s _ ↦ by
            simpa [ofLinearSubspace] using (isHomogeneous_C _ _).mul (isHomogeneous_X _ s),
          by rw [ofLinearSubspace, det_mul_transpose_eq_sum_plucker_mul, map_sum]
             exact Finset.sum_congr rfl fun s _ ↦ by
               simp [plucker_map C w s, mul_comm, pluckerPoly]⟩⟩⟩
  refine ⟨hlin v, ?_, ?_⟩
  · rw [← (ofLinearSubspace_basic hd v v x).2.2.1, hlin, Fintype.linearIndependent_iff]
    exact ⟨fun h hx ↦ one_ne_zero (h (fun _ ↦ 1) (by subst hx; ext k; simp) 0), fun hx g hg i ↦
      Fin.eq_zero i ▸ (smul_eq_zero.mp (by simpa [Finset.univ_unique] using hg)).resolve_right hx⟩
  · rw [coordSubspace, hlin, Fintype.linearIndependent_iff]; intro g hg i
    have hi := congrFun hg (Fin.castLE (Nat.succ_le_succ hd) i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by
      simp [(Fin.castLE_injective _).ne hj]) (by simp)] at hi; simpa using hi

/-! ### Section 2: Non-Archimedean Gauss Norms, Gauss's Lemma, and Primitive Integral Models -/
section NonArchimedean
variable {K : Type*} [Field K] [NumberField K] {n d : ℕ}
private noncomputable def supAbv {σ R : Type*} [CommRing R] (v : AbsoluteValue R ℝ) (P :
    MvPolynomial σ R) : ℝ := ((P.support.sup fun α ↦ (⟨v (P.coeff α), v.nonneg _⟩ : ℝ≥0) : ℝ≥0) : ℝ)

private lemma supAbv_spec {σ R : Type*} [CommRing R] (v : AbsoluteValue R ℝ)
    (P : MvPolynomial σ R) : 0 ≤ supAbv v P ∧ (∀ α, v (P.coeff α) ≤ supAbv v P) ∧
    ∀ M, 0 ≤ M → (supAbv v P ≤ M ↔ ∀ α, v (P.coeff α) ≤ M) := by
  have hle : ∀ α, v (P.coeff α) ≤ supAbv v P := fun α ↦ by
    by_cases hα : α ∈ P.support
    · exact_mod_cast Finset.le_sup (f := fun β ↦ (⟨v (P.coeff β), v.nonneg _⟩ : ℝ≥0)) hα
    · rw [notMem_support_iff.mp hα, map_zero]; exact NNReal.coe_nonneg _
  exact ⟨NNReal.coe_nonneg _, hle, fun M hM ↦ ⟨fun h α ↦ (hle α).trans h, fun h ↦ by
    rw [supAbv]; exact_mod_cast (Finset.sup_le fun α _ ↦ Subtype.mk_le_mk.mpr (h α) :
      _ ≤ (⟨M, hM⟩ : ℝ≥0))⟩⟩

/-- Non-archimedean Gauss (coefficient supremum) norm $\|F\|_v = \max_\alpha |c_\alpha|_v$. -/
@[expose] noncomputable def finitePlaceNorm (v : FinitePlace K) (F : ChowForm K n d) : ℝ :=
  ((F.poly.support.sup (fun α ↦ (⟨v (F.poly.coeff α), v.1.nonneg _⟩ : ℝ≥0)) : ℝ≥0) : ℝ)

/-- Integrality over $\mathcal{O}_K$: every coefficient of `F.poly` lies in $\mathcal{O}_K$. -/
@[expose] def IsIntegral (F : ChowForm K n d) : Prop :=
  ∀ α, F.poly.coeff α ∈ range (algebraMap (𝓞 K) K)

/-- Unit-content predicate: `F.finitePlaceNorm v = 1` at every finite place `v` of `K`. -/
@[expose] def IsUnitContent (F : ChowForm K n d) : Prop :=
  ∀ v : FinitePlace K, F.finitePlaceNorm v = 1

/-- Content ideal of an integral Chow form in $\mathcal{O}_K$. -/
@[expose] noncomputable def contentIdeal (F : ChowForm K n d) (hF : F.IsIntegral) : Ideal (𝓞 K) :=
  Ideal.span ((F.poly.support : Set ((Fin (d + 1) × Fin (n + 1)) →₀ ℕ)).image fun α ↦ (hF α).choose)

private lemma fpn_eq_coeff_and_iSup (v : FinitePlace K) {F : ChowForm K n d} (hF : F.poly ≠ 0) :
    (∃ α ∈ F.poly.support, F.finitePlaceNorm v = v (F.poly.coeff α)) ∧
    F.finitePlaceNorm v = ⨆ α : F.poly.support, v (F.poly.coeff α.1) := by
  obtain ⟨α, hα, hm⟩ := Finset.exists_mem_eq_sup F.poly.support (support_nonempty.mpr hF)
    (fun β ↦ (⟨v (F.poly.coeff β), v.1.nonneg _⟩ : ℝ≥0))
  have heq : F.finitePlaceNorm v = v (F.poly.coeff α) := congrArg ((↑) : ℝ≥0 → ℝ) hm
  have _ : Nonempty F.poly.support := ⟨⟨α, hα⟩⟩
  exact ⟨⟨α, hα, heq⟩, le_antisymm (heq ▸ le_ciSup (f := fun β : F.poly.support ↦ v (F.poly.coeff
    β.1)) (finite_range _).bddAbove ⟨α, hα⟩) (ciSup_le fun β ↦ (supAbv_spec v.1 F.poly).2.1 β.1)⟩

/-- Fundamental properties of `finitePlaceNorm`: nonnegativity, coefficient bound, supremum
characterization, strict positivity, scaling covariance, and finite multiplicative support. -/
theorem finitePlaceNorm_basic (v : FinitePlace K) (c : K) (F : ChowForm K n d) (α : (Fin (d + 1) ×
    Fin (n + 1)) →₀ ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ F.finitePlaceNorm v ∧ v (F.poly.coeff α) ≤
    F.finitePlaceNorm v ∧ (F.finitePlaceNorm v ≤ M ↔ ∀ β, v (F.poly.coeff β) ≤ M) ∧ (F.poly ≠ 0 → 0
    < F.finitePlaceNorm v) ∧ (F.smul c).finitePlaceNorm v = v c * F.finitePlaceNorm v ∧ (F.poly ≠ 0
    → Function.HasFiniteMulSupport fun w : FinitePlace K ↦ F.finitePlaceNorm w) := by
  have hs := supAbv_spec v.1 F.poly; refine ⟨hs.1, hs.2.1 α, hs.2.2 M hM, fun hF ↦
      let ⟨β, hβ, heq⟩ := (fpn_eq_coeff_and_iSup v hF).1; heq ▸ v.1.pos (mem_support_iff.mp hβ),
    by change supAbv v.1 (F.smul c).poly = v c * supAbv v.1 F.poly
       refine le_antisymm (((supAbv_spec v.1 _).2.2 _ (mul_nonneg (v.1.nonneg c) hs.1)).mpr fun γ ↦
         by rw [smul, coeff_C_mul, map_mul]
            exact mul_le_mul_of_nonneg_left (hs.2.1 γ) (v.1.nonneg c))
         (by rcases eq_or_ne F.poly 0 with hF | hF
             · rw [le_antisymm ((hs.2.2 0 le_rfl).mpr fun _ ↦ by simp [hF]) hs.1, mul_zero]
               exact (supAbv_spec v.1 _).1
             · obtain ⟨β, _, hβ⟩ := (fpn_eq_coeff_and_iSup v hF).1
               rw [show supAbv v.1 F.poly = v (F.poly.coeff β) from hβ, ← map_mul, ← coeff_C_mul]
               exact (supAbv_spec v.1 (F.smul c).poly).2.1 β),
    fun hF ↦ (funext fun w ↦ (fpn_eq_coeff_and_iSup w hF).2) ▸
      FinitePlace.hasFiniteMulSupport_iSup (y := fun β : F.poly.support ↦ F.poly.coeff β.1)
        fun h0 ↦ let ⟨β, hβ⟩ := support_nonempty.mpr hF
          mem_support_iff.mp hβ (congrFun h0 ⟨β, hβ⟩)⟩

private noncomputable def comapAbv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (v : AbsoluteValue S ℝ) : AbsoluteValue R ℝ :=
  ⟨⟨fun x ↦ v (e x), fun _ _ ↦ by rw [map_mul, map_mul]⟩, fun _ ↦ v.nonneg _,
    fun _ ↦ v.eq_zero.trans (map_eq_zero_iff e e.injective),
    fun _ _ ↦ by dsimp; rw [map_add]; exact v.add_le _ _⟩

private noncomputable def mvGaussAbv {R : Type*} [CommRing R] (v : AbsoluteValue R ℝ)
    (hna : IsNonarchimedean v) : ∀ N : ℕ, { w : AbsoluteValue (MvPolynomial (Fin N) R) ℝ //
      IsNonarchimedean w ∧ ∀ P, w P = supAbv v P }
  | 0 => let e0 := isEmptyRingEquiv R (Fin 0)
    ⟨comapAbv e0 v, fun _ _ ↦ by change v (e0 (_ + _)) ≤ max _ _; rw [map_add]; exact hna _ _,
     fun P ↦ by
       obtain ⟨a, rfl⟩ := C_surjective (Fin 0) P; change v (e0 (C a)) = _
       rw [show e0 (C a) = a by simp [e0]]
       exact le_antisymm (by simpa using (supAbv_spec v (C a)).2.1 0)
         (((supAbv_spec v (C a)).2.2 _ (v.nonneg _)).mpr fun α ↦ by
           rw [Subsingleton.elim α 0, coeff_zero_C])⟩
  | N + 1 => let ih := mvGaussAbv v hna N; let e := (finSuccEquiv R N).toRingEquiv
    let g := (Polynomial.gaussNorm_isAbsoluteValue (v := ih.1) ih.2.1 zero_lt_one).toAbsoluteValue
    ⟨comapAbv e g, fun P Q ↦ by
       change (e (P + Q)).gaussNorm ih.1 1 ≤ max _ _; rw [map_add]
       exact Polynomial.isNonarchimedean_gaussNorm ih.1 ih.2.1 zero_le_one _ _,
     fun P ↦ le_antisymm (by
       change (e P).gaussNorm ih.1 1 ≤ _; rw [Polynomial.gaussNorm_eq_iSup _ _ zero_le_one]
       refine ciSup_le fun k ↦ ?_; rw [one_pow, mul_one, ih.2.2]
       exact ((supAbv_spec v _).2.2 _ (supAbv_spec v P).1).mpr fun β ↦ by
         change v (((finSuccEquiv R N P).coeff k).coeff β) ≤ _
         rw [finSuccEquiv_coeff_coeff β P k]; exact (supAbv_spec v P).2.1 _)
       (((supAbv_spec v P).2.2 _ (g.nonneg _)).mpr fun α ↦ by
         have hc : P.coeff α = ((e P).coeff (α 0)).coeff α.tail := by
           simpa [e, Finsupp.cons_tail] using (finSuccEquiv_coeff_coeff α.tail P (α 0)).symm
         change v (P.coeff α) ≤ (e P).gaussNorm ih.1 1
         exact (hc ▸ ih.2.2 ((e P).coeff (α 0)) ▸ (supAbv_spec v _).2.1 α.tail).trans
           (by simpa using Polynomial.le_gaussNorm ih.1 (e P) zero_le_one (α 0)))⟩

/-- **Multivariate Gauss's Lemma**: `(F₁.cycleAdd F₂).finitePlaceNorm v = F₁.finitePlaceNorm v *
F₂.finitePlaceNorm v` at every finite place `v`. -/
theorem finitePlaceNorm_cycleAdd (v : FinitePlace K) (F₁ F₂ : ChowForm K n d) :
    (F₁.cycleAdd F₂).finitePlaceNorm v = F₁.finitePlaceNorm v * F₂.finitePlaceNorm v := by
  let e := finProdFinEquiv (m := d + 1) (n := n + 1)
  let G := mvGaussAbv v.1 (FinitePlace.add_le v) ((d + 1) * (n + 1))
  have heq : ∀ F : ChowForm K n d, F.finitePlaceNorm v = G.1 (rename e F.poly) := fun F ↦
    G.2.2 _ ▸ le_antisymm (((supAbv_spec v.1 F.poly).2.2 _ (supAbv_spec v.1 _).1).mpr fun α ↦
        coeff_rename_mapDomain e e.injective F.poly α ▸ (supAbv_spec v.1 _).2.1 _)
      (((supAbv_spec v.1 _).2.2 _ (supAbv_spec v.1 F.poly).1).mpr fun β ↦
        (show (rename e F.poly).coeff β = F.poly.coeff (β.mapDomain e.symm) by
          simpa [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id] using
            coeff_rename_mapDomain e e.injective F.poly (β.mapDomain e.symm)) ▸
          (supAbv_spec v.1 F.poly).2.1 _)
  rw [heq, heq, heq, cycleAdd, map_mul, map_mul]

/-- Local-to-global integrality criterion: `F` is integral iff `F.finitePlaceNorm v ≤ 1`. -/
theorem isIntegral_iff_forall_finitePlaceNorm_le_one (F : ChowForm K n d) :
    F.IsIntegral ↔ ∀ v : FinitePlace K, F.finitePlaceNorm v ≤ 1 :=
  ⟨fun hF v ↦ ((finitePlaceNorm_basic v 1 F 0 zero_le_one).2.2.1).mpr fun α ↦
      let ⟨a, ha⟩ := hF α; ha ▸ FinitePlace.apply_le_one v a,
    fun hv α ↦ HeightOneSpectrum.mem_integers_of_valuation_le_one K _ fun p ↦
      (FinitePlace.mk_apply_le_one_iff p (F.poly.coeff α)).mp
        ((finitePlaceNorm_basic (FinitePlace.mk p) 1 F α le_rfl).2.1.trans (hv (FinitePlace.mk p)))⟩

private lemma finprod_finitePlaceNorm_eq_inv_absNorm {F : ChowForm K n d} (hF : F.IsIntegral)
    (hne : F.poly ≠ 0) :
    (∏ᶠ v : FinitePlace K, F.finitePlaceNorm v) = ((F.contentIdeal hF).absNorm : ℝ)⁻¹ := by
  let y : F.poly.support → 𝓞 K := fun α ↦ (hF α.1).choose
  have hprod := absNorm_mul_finprod_finitePlace_eq_one (x := y) fun h0 ↦
    let ⟨α, hα⟩ := support_nonempty.mpr hne
    mem_support_iff.mp hα
      (by rw [← (hF α).choose_spec, show (hF α).choose = 0 from congrFun h0 ⟨α, hα⟩, map_zero])
  rw [show Ideal.span (range y) = F.contentIdeal hF by
    rw [contentIdeal]; congr 1; ext a; simp [y]; tauto] at hprod
  simp_rw [show ∀ v : FinitePlace K, (⨆ α : F.poly.support, v (y α : K)) = F.finitePlaceNorm v from
    fun v ↦ by rw [(fpn_eq_coeff_and_iSup v hne).2]; congr 1; ext α
               rw [RingOfIntegers.coe_eq_algebraMap, (hF α.1).choose_spec]] at hprod
  exact eq_inv_of_mul_eq_one_right hprod

/-- Exact finite-place Gauss norm of `ofLinearSubspace v`: equals `⨆ s, w (plucker v s)`. -/
theorem finitePlaceNorm_ofLinearSubspace (w : FinitePlace K) (v : Fin (d + 1) → Fin (n + 1) → K) :
    (ofLinearSubspace v).finitePlaceNorm w =
      ⨆ s : powersetCard (Fin (n + 1)) (d + 1), w (plucker v s) := by
  classical
  let ι := powersetCard (Fin (n + 1)) (d + 1); let P := (ofLinearSubspace v).poly
  have hsum : (ofLinearSubspace v).poly = ∑ s : ι, C (plucker v s) * pluckerPoly K n d s := by
    rw [ofLinearSubspace, det_mul_transpose_eq_sum_plucker_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [plucker_map C v s, mul_comm, pluckerPoly]
  have hna : IsNonarchimedean w.1 := FinitePlace.add_le w
  by_cases hemp : IsEmpty ι
  · have hp0 : (ofLinearSubspace v).poly = 0 :=
      hsum ▸ Finset.sum_eq_zero fun s _ ↦ (hemp.false s).elim
    rw [le_antisymm (((finitePlaceNorm_basic w 1 _ 0 le_rfl).2.2.1).mpr fun α ↦ by simp [hp0])
      (finitePlaceNorm_basic w 1 _ 0 le_rfl).1]; simp
  · have _ : Nonempty ι := not_isEmpty_iff.mp hemp; have hnn : 0 ≤ ⨆ s : ι, w (plucker v s) :=
      le_ciSup_of_le (finite_range _).bddAbove (Classical.arbitrary _) (w.1.nonneg _)
    refine le_antisymm (((finitePlaceNorm_basic w 1 _ 0 hnn).2.2.1).mpr fun α ↦ by
      rw [hsum, coeff_sum]
      refine (hna.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun s _ ↦ ?_)
      rw [coeff_C_mul, map_mul]
      refine (mul_le_mul_of_nonneg_left (by
        simpa [pluckerPoly, plucker_apply] using Matrix.abv_coeff_det_le_of_isNonarchimedean
          (v := w.1) (Matrix.of fun i j ↦ (X (i, powersetCard.ofFinEmbEquiv.symm s j) :
            MvPolynomial _ K)) hna (C := 1)
          (fun _ _ β ↦ by rw [Matrix.of_apply, coeff_X]; split_ifs <;> simp) α)
        (w.1.nonneg _)).trans ?_
      rw [mul_one]; exact le_ciSup (f := fun t : ι ↦ w (plucker v t)) (finite_range _).bddAbove s)
      (ciSup_le fun s ↦ by
        rw [← eval_ofLinearSubspace_indicator v s, eval]
        have hev := IsNonarchimedean.apply_eval_le (v := w.1) hna (P := P) (L := P.degreeOf)
          (fun _ ↦ le_rfl) (fun β ↦ (finitePlaceNorm_basic w 1 _ β le_rfl).2.1) (Function.uncurry
            fun i k ↦ if k = powersetCard.ofFinEmbEquiv.symm s i then (1 : K) else 0)
        rwa [Finset.prod_eq_one (fun p _ ↦ by
          change max (w (if p.2 = powersetCard.ofFinEmbEquiv.symm s p.1 then (1 : K) else 0)) 1 ^ _
            = 1; split_ifs <;> simp), mul_one] at hev)

/-- **Existence of Primitive Integral Models over $\mathcal{O}_K$**: every nonzero Chow form `F`
admits a nonzero integral scaling `G = F.smul c` preserving `IsPluckerForm`, maximizing $\prod_v
\|G\|_v \le 1$, and having unit content $\|G\|_v = 1$ whenever $\mathcal{O}_K$ is a PID. -/
theorem chowForm_integral_exists {F : ChowForm K n d} (hF : F.poly ≠ 0) : ∃ c : K, c ≠ 0 ∧ (F.smul
    c).poly ≠ 0 ∧ (F.IsPluckerForm → (F.smul c).IsPluckerForm) ∧ (F.smul c).IsIntegral ∧ (∀ c' : K,
    c' ≠ 0 → (F.smul c').IsIntegral → (∏ᶠ v : FinitePlace K, (F.smul c').finitePlaceNorm v) ≤ ∏ᶠ v :
    FinitePlace K, (F.smul c).finitePlaceNorm v) ∧ (IsPrincipalIdealRing (𝓞 K) → (F.smul
    c).IsUnitContent) := by
  classical
  let φ := algebraMap (𝓞 K) K; have hφ := FaithfulSMul.algebraMap_injective (𝓞 K) K
  have hex : ∃ m, ∃ c : K, c ≠ 0 ∧ ∃ hI : (F.smul c).IsIntegral,
      ((F.smul c).contentIdeal hI).absNorm = m := by
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ F.poly.support F.poly.coeff
    refine ⟨_, φ b.1, hφ.ne (nonZeroDivisors.ne_zero b.2), fun α ↦ ?_, rfl⟩
    by_cases hα : α ∈ F.poly.support
    · obtain ⟨a, ha⟩ := hb α hα; exact ⟨a, by rw [smul, coeff_C_mul, ← Algebra.smul_def, ha]⟩
    · exact ⟨0, by rw [smul, coeff_C_mul, notMem_support_iff.mp hα, mul_zero, map_zero]⟩
  obtain ⟨c, hc, hI, hm_eq⟩ := Nat.find_spec hex; let G := F.smul c; let I := G.contentIdeal hI
  have hG : G.poly ≠ 0 := mul_ne_zero (by simpa [C_eq_zero] using hc) hF
  have hIp : 0 < I.absNorm := Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := I)).not.mpr
    fun hbot ↦ let ⟨α, hα⟩ := support_nonempty.mpr hG
      have hm : (hI α).choose ∈ I := Ideal.subset_span ⟨α, hα, rfl⟩
      mem_support_iff.mp hα (by
        rw [hbot, Ideal.mem_bot] at hm; rw [← (hI α).choose_spec, hm]; simp))
  refine ⟨c, hc, hG, fun ⟨H, hH, hp⟩ ↦ ⟨C c * H,
      by simpa [smul, zero_add] using (isHomogeneous_C _ c).mul hH, by simp [smul, hp]⟩, hI,
    fun c' hc' hI' ↦ by
      rw [finprod_finitePlaceNorm_eq_inv_absNorm hI'
          (mul_ne_zero (by simpa [C_eq_zero] using hc') hF),
        finprod_finitePlaceNorm_eq_inv_absNorm hI hG]
      exact inv_anti₀ (by exact_mod_cast hIp)
        (by exact_mod_cast (hm_eq ▸ Nat.find_min' hex ⟨c', hc', hI', rfl⟩)), fun hpir ↦ ?_⟩
  obtain ⟨g, hg⟩ := hpir.principal I; have hg' : I = Ideal.span {g} := hg; have hgK : φ g ≠ 0 := by
    simpa [φ] using hφ.ne fun h0 ↦ hIp.ne'
      (by rw [hg', h0, Ideal.span_singleton_zero, Ideal.absNorm_bot])
  let c' : K := (φ g)⁻¹ * c
  have hsc : F.smul c' = G.smul (φ g)⁻¹ := ChowForm.ext rfl (by simp [G, c', smul, mul_assoc])
  have hI' : (F.smul c').IsIntegral := fun α ↦ by
    rw [hsc, smul, coeff_C_mul]; by_cases hα : α ∈ G.poly.support
    · obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp
        (hg' ▸ Ideal.subset_span ⟨α, hα, rfl⟩ : (hI α).choose ∈ Ideal.span {g})
      exact ⟨u, by rw [← (hI α).choose_spec, hu, map_mul, inv_mul_cancel_left₀ hgK]⟩
    · exact ⟨0, by rw [notMem_support_iff.mp hα, mul_zero, map_zero]⟩
  have hle : I ≤ Ideal.span {g} * (F.smul c').contentIdeal hI' := Ideal.span_le.mpr <| by
    rintro _ ⟨α, hα, rfl⟩; dsimp only; rw [show (hI α).choose = g * (hI' α).choose from hφ <| by
      rw [map_mul, (hI' α).choose_spec, hsc,
        show (G.smul (φ g)⁻¹).poly.coeff α = (φ g)⁻¹ * G.poly.coeff α by simp [smul, coeff_C_mul],
        mul_inv_cancel_left₀ hgK, (hI α).choose_spec]]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span ⟨α, mem_support_iff.mpr (by
      rw [hsc, smul, coeff_C_mul]
      exact mul_ne_zero (inv_ne_zero hgK) (mem_support_iff.mp hα)), rfl⟩)
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have htop : I = ⊤ := Ideal.absNorm_eq_one_iff.mp (le_antisymm ((Nat.eq_one_of_mul_eq_one_right
    (mul_left_cancel₀ hIp.ne' (by
      have h := congrArg Ideal.absNorm hJ; simp only [map_mul, ← hg', mul_assoc] at h
      linarith : I.absNorm * (((F.smul c').contentIdeal hI').absNorm * J.absNorm) = I.absNorm * 1)))
    ▸ hm_eq ▸ Nat.find_min' hex ⟨c', mul_ne_zero (inv_ne_zero hgK) hc, hI', rfl⟩) hIp)
  intro v; refine le_antisymm ((isIntegral_iff_forall_finitePlaceNorm_le_one G).mp hI v) ?_
  simpa using Submodule.span_induction (p := fun x _ ↦ v (φ x) ≤ G.finitePlaceNorm v)
    (by rintro _ ⟨α, _, rfl⟩; exact (hI α).choose_spec ▸ (finitePlaceNorm_basic v 1 G α le_rfl).2.1)
    (by simp [(finitePlaceNorm_basic v 1 G 0 le_rfl).1])
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact (FinitePlace.add_le v _ _).trans (max_le ha hb))
    (fun r _ _ hx ↦ by rw [smul_eq_mul, map_mul, map_mul]; exact (mul_le_mul_of_nonneg_right
      (FinitePlace.apply_le_one v r) (v.1.nonneg _)).trans (by rwa [one_mul]))
    (htop ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ I)
end NonArchimedean
end ChowForm

/-! ### Section 3: Stiefel Norm and Archimedean Spherical Mahler–Stiefel Integrals -/
section Archimedean
private abbrev Eℂ (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))

private noncomputable abbrev Sℂ (n : ℕ) := sphere (0 : Eℂ n) 1

private noncomputable abbrev μS (n : ℕ) := uniformSphereMeasure (Eℂ n)

private noncomputable abbrev ιM := exteriorPower.ιMulti ℂ

private lemma mp_int {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {f : α → β} {g : β → ℝ} (hf : MeasurePreserving f μ ν) (hg : Integrable g ν) :
    Integrable (fun x ↦ g (f x)) μ ∧ ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν :=
  have hm : AEStronglyMeasurable g (Measure.map f μ) := hf.map_eq.symm ▸ hg.aestronglyMeasurable
  ⟨show Integrable (g ∘ f) μ from
      (integrable_map_measure hm hf.measurable.aemeasurable).mp (hf.map_eq.symm ▸ hg),
    by rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hm]⟩

private lemma mp_pi_sphere {n d : ℕ} (f : Fin (d + 1) → Eℂ n ≃ₗᵢ[ℝ] Eℂ n) :
    MeasurePreserving (fun (u : Fin (d + 1) → Sℂ n) i ↦ (⟨f i (u i).1, by simp⟩ : Sℂ n))
      (Measure.pi fun _ ↦ μS n) (Measure.pi fun _ ↦ μS n) :=
  measurePreserving_pi _ _ fun i ↦ ⟨(by fun_prop), LinearIsometryEquiv.map_uniformSphereMeasure _⟩

private lemma int_const_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (c : ℝ) : ∫ _ : α, c ∂μ = c := by simp [integral_const]

private lemma prod_null_of_ae_slice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {S : Set (α × β)}
    (hS : MeasurableSet S) (h : ∀ᵐ b ∂ν, μ ((fun a ↦ (a, b)) ⁻¹' S) = 0) : (μ.prod ν) S = 0 := by
  rwa [Measure.prod_apply_symm hS, lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)]

private lemma tonelli_prod_integrable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ :
    Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : α × β → ℝ} {h
    B : β → ℝ} (hgm : Measurable g) (hgn : ∀ q, 0 ≤ g q) (hB : Integrable B ν) (hslice : ∀ᵐ b ∂ν,
    Integrable (fun a ↦ g (a, b)) μ ∧ ∫ a, g (a, b) ∂μ = h b) (hle : ∀ᵐ b ∂ν, h b ≤ B b) :
    Integrable g (μ.prod ν) ∧ Integrable h ν ∧ ∫ q, g q ∂(μ.prod ν) = ∫ b, h b ∂ν := by
  have hgi : Integrable g (μ.prod ν) := ⟨hgm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hgn)).mpr <| by
      rw [lintegral_prod_symm (fun q ↦ ENNReal.ofReal (g q))
        (ENNReal.measurable_ofReal.comp hgm).aemeasurable]
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) hB.2
      filter_upwards [hslice, hle] with b ⟨hbi, hbv⟩ hle'
      rw [← ofReal_integral_eq_lintegral_ofReal hbi (Eventually.of_forall fun a ↦ hgn (a, b)), hbv]
      exact (ENNReal.ofReal_le_ofReal (hle'.trans (le_abs_self _))).trans_eq
        (eNorm_eq_ofReal_abs _).symm⟩
  exact ⟨hgi, hgi.swap.integral_prod_left.congr (hslice.mono fun _ h ↦ h.2),
    (integral_prod_symm g hgi).trans (integral_congr_ae (hslice.mono fun _ h ↦ h.2))⟩

private lemma starProj_eq_of_mem_sub {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {K : Submodule 𝕜 E} [K.HasOrthogonalProjection] {x y : E}
    (hy : y ∈ K) (horth : x - y ∈ Kᗮ) : K.starProjection x = y := by
  have hz : K.starProjection (x - y) = 0 := add_right_cancel <| ((starProjection_eq_self_iff.mpr
    horth ▸ K.starProjection_add_starProjection_orthogonal (x - y)).trans (zero_add _).symm)
  have h1 := congrArg K.starProjection (sub_add_cancel x y)
  rw [map_add, hz, zero_add, starProjection_eq_self_iff.mpr hy] at h1; exact h1.symm

/-- Canonical Stiefel / Hermitian exterior norm on $\bigwedge^{d+1}\mathbb{C}^{n+1}$. -/
@[expose] noncomputable def stiefelNorm (n d : ℕ)
    (ω : ⋀[ℂ]^(d + 1) (EuclideanSpace ℂ (Fin (n + 1)))) : ℝ := ‖ω‖

/-- Fundamental properties of `stiefelNorm`: nonnegativity, faithfulness, homogeneity, Gram
determinant identity, Hadamard inequality, unitary invariance, and Plücker Parseval identity. -/
theorem stiefelNorm_basic (n d : ℕ) (ω : ⋀[ℂ]^(d + 1) (EuclideanSpace ℂ (Fin (n + 1)))) (c : ℂ) (v :
    Fin (d + 1) → Fin (n + 1) → ℂ) (U : EuclideanSpace ℂ (Fin (n + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin
    (n + 1))) : 0 ≤ stiefelNorm n d ω ∧ (stiefelNorm n d ω = 0 ↔ ω = 0) ∧ stiefelNorm n d (c • ω) =
    ‖c‖ * stiefelNorm n d ω ∧ stiefelNorm n d (exteriorPower.ιMulti ℂ (d + 1) fun j ↦ WithLp.toLp 2
    (v j)) ^ 2 = (Matrix.gram ℂ (fun j ↦ WithLp.toLp 2 (v j))).det.re ∧ stiefelNorm n d
    (exteriorPower.ιMulti ℂ (d + 1) fun j ↦ WithLp.toLp 2 (v j)) ≤ ∏ j, ‖(WithLp.toLp 2 (v j) :
    EuclideanSpace ℂ (Fin (n + 1)))‖ ∧ stiefelNorm n d (exteriorPower.map (d + 1) U.toLinearMap ω) =
    stiefelNorm n d ω ∧ stiefelNorm n d (exteriorPower.ιMulti ℂ (d + 1) fun j ↦ WithLp.toLp 2 (v j))
    = √(∑ s : powersetCard (Fin (n + 1)) (d + 1), ‖plucker v s‖ ^ 2) := ⟨norm_nonneg ω,
    norm_eq_zero, norm_smul c ω, exteriorPower.norm_ιMulti_sq_complex _,
    exteriorPower.norm_ιMulti_le_prod_norm_complex _, exteriorPower.norm_map_linearIsometry_complex
    U ω, by
      rw [stiefelNorm, sum_norm_plucker_sq_eq_re_det_gram]
      change ‖ιM (d + 1) fun j ↦ WithLp.toLp 2 (v j)‖ =
        √((Matrix.gram ℂ (fun j ↦ WithLp.toLp 2 (v j))).det.re)
      rw [← exteriorPower.norm_ιMulti_sq_complex, sqrt_sq (norm_nonneg _)]⟩

private lemma integrableOn_beta_log (m k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * (1 - t) ^ k * log t) (Ioo 0 1) volume := by
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    intervalIntegral.intervalIntegrable_log').norm.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1 := pow_nonneg ht.1.le m; have h2 := pow_nonneg (sub_nonneg.mpr ht.2.le) k
  rw [norm_eq_abs, abs_mul, abs_mul, norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2]
  exact mul_le_of_le_one_left (abs_nonneg _) (by
    nlinarith [pow_le_one₀ ht.1.le ht.2.le (n := m),
      pow_le_one₀ (sub_nonneg.mpr ht.2.le) (by linarith [ht.1]) (n := k)])

private lemma integral_pow_one_sub_log : ∀ (k m : ℕ), ∫ t in Ioo (0 : ℝ) 1, t ^ m * (1 - t) ^ k *
    log t = beta ((m + 1 : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) * (harmonicReal m - harmonicReal (m + k + 1))
  | 0, m => by
    let a : ℝ := (m + 1 : ℕ); have ha : a ≠ 0 := by positivity
    let F : ℝ → ℝ := fun t ↦ t ^ (m + 1) / a * log t - t ^ (m + 1) / a ^ 2
    have hF0 : Continuous F := (((by fun_prop : Continuous fun t : ℝ ↦ t ^ m / a).mul
      continuous_mul_log).sub (by fun_prop : Continuous fun t : ℝ ↦ t ^ (m + 1) / a ^ 2)).congr
      fun _ ↦ by simp only [F, Pi.sub_apply, Pi.mul_apply, pow_succ]; ring
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one (f := F)
      (f' := fun t ↦ t ^ m * log t) (fun t ht ↦ ((((hasDerivAt_pow (m + 1) t).div_const a).fun_mul
        (hasDerivAt_log ht.1.ne')).sub ((hasDerivAt_pow (m + 1) t).div_const (a ^ 2))).congr_deriv
        (by simp only [Nat.add_sub_cancel]; field_simp [ha, ht.1.ne']; rw [pow_succ]; ring))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        (by simpa using integrableOn_beta_log m 0))
      (by simpa [F] using (hF0.tendsto 0).mono_left nhdsWithin_le_nhds)
      (by simpa [F] using (hF0.tendsto 1).mono_left nhdsWithin_le_nhds)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hI
    simp only [pow_zero, mul_one, add_zero, zero_add, Nat.cast_one, harmonicReal_succ]
    rw [hI, show beta ((m + 1 : ℕ) : ℝ) 1 = beta a 1 from rfl,
      beta_one_right (by positivity : (0 : ℝ) < a)]; field_simp [ha]; ring
  | k + 1, m => by
    let a : ℝ := (m + 1 : ℕ); let b : ℝ := (k + 1 : ℕ)
    rw [show (fun t : ℝ ↦ t ^ m * (1 - t) ^ (k + 1) * log t) = fun t ↦
          t ^ m * (1 - t) ^ k * log t - t ^ (m + 1) * (1 - t) ^ k * log t from
        funext fun _ ↦ by rw [pow_succ (1 - _), pow_succ]; ring,
      integral_sub (integrableOn_beta_log m k) (integrableOn_beta_log (m + 1) k),
      integral_pow_one_sub_log k m, integral_pow_one_sub_log k (m + 1),
      show ((m + 1 + 1 : ℕ) : ℝ) = a + 1 by simp only [a]; push_cast; ring,
      show ((k + 1 + 1 : ℕ) : ℝ) = b + 1 by simp only [b]; push_cast; ring]
    change beta a b * _ - beta (a + 1) b * _ = beta a (b + 1) * _
    rw [beta_add_one_left (by positivity) (by positivity),
      beta_add_one_right (by positivity) (by positivity), harmonicReal_succ m,
      show m + 1 + k + 1 = (m + k + 1) + 1 by omega,
      show m + (k + 1) + 1 = (m + k + 1) + 1 by omega, harmonicReal_succ (m + k + 1),
      show ((m + k + 1 + 1 : ℕ) : ℝ) = a + b by simp only [a, b]; push_cast; ring]
    field_simp [show a ≠ 0 by positivity, show a + b ≠ 0 by positivity]; ring

private lemma complexSphere_proj_log_stats {n m : ℕ} (E : Submodule ℂ (Eℂ n)) (hE : finrank ℂ E = m)
    (hm : 1 ≤ m) : (∀ᵐ u : Sℂ n ∂μS n, E.starProjection u.1 ≠ 0) ∧ Integrable (fun u : Sℂ n ↦ log
    ‖E.starProjection u.1‖) (μS n) ∧ ∫ u : Sℂ n, log ‖E.starProjection u.1‖ ∂μS n = -((1 / 2 : ℝ) *
    (harmonicReal n - harmonicReal (m - 1))) := by
  have hm_le : m ≤ n + 1 := by simpa [hE] using Submodule.finrank_le E
  by_cases htop : m = n + 1
  · have hEt : E = ⊤ := eq_top_of_finrank_eq (by simpa [htop] using hE)
    have hn : ∀ u : Sℂ n, ‖E.starProjection u.1‖ = 1 := fun u ↦ by
      rw [hEt, starProjection_top, ContinuousLinearMap.id_apply, mem_sphere_zero_iff_norm.mp u.2]
    exact ⟨Eventually.of_forall fun u h0 ↦ by have := hn u; simp [h0] at this,
      by simp [hn], by simp [hn, htop]⟩
  · let Eℝ := E.restrictScalars ℝ; let p : ℕ := m - 1; let q : ℕ := n - m
    let a : ℝ := (p + 1 : ℕ); let b : ℝ := (q + 1 : ℕ); have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hEℝ : finrank ℝ Eℝ = 2 * m := by
      have := finrank_mul_finrank ℝ ℂ E; rw [Complex.finrank_real_complex, hE] at this
      exact this.symm
    have hEℝ' : finrank ℝ Eℝᗮ = 2 * (n + 1 - m) := by
      have := finrank_add_finrank_orthogonal Eℝ; have h2 := finrank_mul_finrank ℝ ℂ (Eℂ n)
      rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at h2; omega
    have hpeq : ∀ x : Eℂ n, Eℝ.starProjection x = E.starProjection x := fun x ↦
      starProj_eq_of_mem_sub (starProjection_apply_mem E x) fun y hy ↦ by
        rw [show ⟪y, x - E.starProjection x⟫_ℝ = (⟪y, x - E.starProjection x⟫_ℂ).re by
          simp [PiLp.inner_apply, Complex.inner, Complex.mul_re],
          inner_right_of_mem_orthogonal (K := E) hy (sub_starProjection_mem_orthogonal x),
          Complex.zero_re]
    let bE := stdOrthonormalBasis ℝ Eℝ; let bE' := stdOrthonormalBasis ℝ Eℝᗮ
    let Φ := Eℝ.orthogonalDecomposition.trans (bE.prod bE').repr
    let S : Finset (Fin (finrank ℝ Eℝ) ⊕ Fin (finrank ℝ Eℝᗮ)) := Finset.univ.image Sum.inl
    have hSc : S.card = 2 * m := by
      simp [S, Finset.card_image_of_injective _ Sum.inl_injective, hEℝ]
    have hScc : Sᶜ.card = 2 * (n + 1 - m) := by
      have := Finset.card_add_card_compl S; simp [hSc, hEℝ, hEℝ'] at this; omega
    let fS : Sℂ n → ℝ := fun u ↦ ‖E.starProjection u.1‖ ^ 2
    have hmap : Measure.map fS (μS n) = betaMeasure a b := by
      have hc : fS = (fun v : sphere (0 : EuclideanSpace ℝ _) 1 ↦ ∑ j ∈ S, (v.1 j) ^ 2) ∘
          Subtype.map Φ (fun x hx ↦ by simpa using hx) := funext fun u ↦ by
        simp only [fS, S, Function.comp_apply, Subtype.map_coe,
          Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h), ← hpeq u.1]
        rw [show ‖Eℝ.starProjection u.1‖ ^ 2 =
            ∑ i, (bE.repr (Eℝ.orthogonalProjectionOnto u.1) i) ^ 2
          by rw [← EuclideanSpace.real_norm_sq_eq, bE.repr.norm_map]; rfl]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [Φ, OrthonormalBasis.repr_apply_apply]
      rw [hc, ← Measure.map_map (by fun_prop) (by fun_prop),
        LinearIsometryEquiv.map_uniformSphereMeasure Φ,
        map_sum_sq_uniformSphereMeasure (Finset.card_pos.mp (by omega))
          (Finset.card_pos.mp (by omega)), hSc, hScc]
      congr 1 <;> [rw [show a = m by simp only [a]; rw [show p + 1 = m by omega]];
        rw [show b = (n + 1 - m : ℕ) by simp only [b]; rw [show q + 1 = n + 1 - m by omega]]] <;>
        push_cast <;> ring
    have hbi : Integrable log (betaMeasure a b) := (integrable_betaMeasure_iff ha hb).mpr <|
      ((integrable_indicator_iff measurableSet_Ioo).mpr ((integrableOn_beta_log p q).const_mul (1 /
      beta a b))).congr (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ Ioo (0 : ℝ) 1
          · simp only [indicator_of_mem hx, betaPDFReal, hx.1, hx.2, and_self, ↓reduceIte,
              smul_eq_mul, show a - 1 = p by simp [a], show b - 1 = q by simp [b], rpow_natCast]
            ring
          · simp [betaPDFReal, mem_Ioo.not.mp hx])
    have hlog : (fun u : Sℂ n ↦ log ‖E.starProjection u.1‖) = fun u ↦ (1 / 2 : ℝ) * log (fS u) :=
      funext fun u ↦ by simp only [fS, log_pow, Nat.cast_ofNat]; ring
    have hfm : AEMeasurable fS (μS n) := (by fun_prop : Continuous fS).aemeasurable
    refine ⟨by rw [ae_iff, show {u : Sℂ n | ¬E.starProjection u.1 ≠ 0} = fS ⁻¹' {0} from
          Set.ext fun u ↦ by simp [fS], ← Measure.map_apply (by fun_prop : Measurable fS)
          (measurableSet_singleton 0), hmap, betaMeasure_eq_withDensity_ofReal,
          withDensity_apply _ (measurableSet_singleton 0)]; simp,
      hlog ▸ ((integrable_map_measure (by fun_prop : AEStronglyMeasurable log _) hfm).mp
        (hmap.symm ▸ hbi)).const_mul _, ?_⟩
    rw [hlog, integral_const_mul, ← integral_map hfm (by fun_prop), hmap,
      integral_betaMeasure_eq_one_div_beta_smul ha hb, smul_eq_mul,
      show ∫ x in Ioo (0 : ℝ) 1, (x ^ (a - 1) * (1 - x) ^ (b - 1)) • log x =
        ∫ x in Ioo (0 : ℝ) 1, x ^ p * (1 - x) ^ q * log x from setIntegral_congr_fun
        measurableSet_Ioo fun _ _ ↦ by simp [a, b, rpow_natCast],
      integral_pow_one_sub_log q p, show p + q + 1 = n by omega]
    field_simp [(beta_pos ha hb).ne']; ring

private lemma complexSphere_coord_log_stats (n : ℕ) (k : Fin (n + 1)) :
    (∀ᵐ u : Sℂ n ∂μS n, u.1 k ≠ 0) ∧ Integrable (fun u : Sℂ n ↦ log ‖u.1 k‖) (μS n) ∧
      ∫ u : Sℂ n, log ‖u.1 k‖ ∂μS n = -((1 / 2 : ℝ) * harmonicReal n) := by
  let ek : Eℂ n := EuclideanSpace.single k 1; have hek : ‖ek‖ = 1 := by simp [ek]
  have hp : ∀ x : Eℂ n, ‖(ℂ ∙ ek).starProjection x‖ = ‖x k‖ := fun x ↦ by
    rw [starProjection_unit_singleton ℂ hek x, norm_smul, hek, mul_one,
      show ⟪ek, x⟫_ℂ = x k by simp [ek, EuclideanSpace.inner_single_left]]
  obtain ⟨hae, hint, hval⟩ := complexSphere_proj_log_stats (ℂ ∙ ek)
    (finrank_span_singleton fun h ↦ by rw [h, norm_zero] at hek; norm_num at hek) le_rfl
  exact ⟨hae.mono fun u hu h0 ↦ hu (norm_eq_zero.mp (by rw [hp, h0, norm_zero])),
    by simpa [hp] using hint, by simpa [hp, harmonicReal_zero] using hval⟩

/-! #### Part 3C: Lex-Leading Mahler Bound, Torus Averaging, and Spherical Mahler Integral -/

private noncomputable def lexMaxFin : ∀ {N : ℕ}, Finset (Fin N →₀ ℕ) → (Fin N →₀ ℕ)
  | 0, _ => 0
  | _ + 1, s => let k := s.sup fun α ↦ α 0
    Finsupp.cons k (lexMaxFin ((s.filter fun α ↦ α 0 = k).image Finsupp.tail))

private lemma lexMaxFin_spec : ∀ {N : ℕ} (P : MvPolynomial (Fin N) ℂ), P ≠ 0 →
    lexMaxFin P.support ∈ P.support ∧ log ‖P.coeff (lexMaxFin P.support)‖ ≤ P.logMahlerMeasure
  | 0, P, hP => by
    obtain ⟨c, rfl⟩ := C_surjective (Fin 0) P
    exact ⟨mem_support_iff.mpr (by simpa [lexMaxFin] using hP), by simp [lexMaxFin]⟩
  | N + 1, P, hP => by
    dsimp only [lexMaxFin]; set k := P.support.sup fun α ↦ α 0; set Q := finSuccEquiv ℂ N P
    have hk : k = Q.natDegree := by
      change P.support.sup (fun α ↦ α 0) = Q.natDegree
      rw [← degreeOf_eq_sup, ← natDegree_finSuccEquiv]
    set A := Q.coeff k; have hA : A ≠ 0 := by
      change Q.coeff k ≠ 0; rw [hk]
      exact Polynomial.leadingCoeff_ne_zero.mpr ((finSuccEquiv ℂ N).map_ne_zero_iff.mpr hP)
    have hsupp : (P.support.filter fun α ↦ α 0 = k).image Finsupp.tail = A.support := by
      ext β; simp only [Finset.mem_image, Finset.mem_filter, mem_support_iff, A]
      refine ⟨fun ⟨α, ⟨hα, h0⟩, h⟩ ↦ h ▸ ?_, fun hβ ↦ ⟨Finsupp.cons k β,
        ⟨by rwa [← finSuccEquiv_coeff_coeff β P k], Finsupp.cons_zero _ _⟩, Finsupp.tail_cons _ _⟩⟩
      have hc := finSuccEquiv_coeff_coeff α.tail P (α 0); rw [Finsupp.cons_tail, h0] at hc; rwa [hc]
    obtain ⟨hmem, hle⟩ := lexMaxFin_spec A hA; rw [hsupp]
    refine ⟨mem_support_iff.mpr (by rw [← finSuccEquiv_coeff_coeff]; exact mem_support_iff.mp hmem),
      by rw [(finSuccEquiv_coeff_coeff (lexMaxFin A.support) P k).symm]; refine hle.trans ?_
         rw [logMahlerMeasure_def, logMahlerMeasure_eq_integral_finSuccEquiv hP]
         refine integral_mono_ae (integrable_log_norm_toUnitAddTorus hA)
           (integrable_logMahlerMeasure_map_finSuccEquiv hP) ?_
         filter_upwards [compl_mem_ae_iff.mpr (volume_setOfPred_toUnitAddTorus_eq_zero hA)]
           with θ' hθ'
         simp only [mem_compl_iff, mem_ofPred_eq] at hθ'
         let q : Polynomial ℂ := Polynomial.map (MvPolynomial.eval fun j ↦ fourier 1 (θ' j)) Q
         have hqk : q.coeff k = toUnitAddTorus (Fin N) A θ' := by
           rw [toUnitAddTorus_apply, Polynomial.coeff_map]
         have hql : q.leadingCoeff = toUnitAddTorus (Fin N) A θ' := by
           rw [Polynomial.leadingCoeff, le_antisymm (hk ▸ Polynomial.natDegree_map_le)
             (Polynomial.le_natDegree_of_ne_zero (hqk ▸ hθ')), hqk]
         rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
         exact log_le_log (norm_pos_iff.mpr hθ') (hql ▸ Polynomial.leadingCoeff_le_mahlerMeasure q)⟩

private noncomputable def lexMaxSupport {n d : ℕ}
    (s : Finset ((Fin (d + 1) × Fin (n + 1)) →₀ ℕ)) : (Fin (d + 1) × Fin (n + 1)) →₀ ℕ :=
  (lexMaxFin (s.image (Finsupp.mapDomain finProdFinEquiv))).mapDomain finProdFinEquiv.symm

private lemma lexMaxSupport_spec {n d : ℕ} (P : MvPolynomial (Fin (d + 1) × Fin (n + 1)) ℂ)
    (hP : P ≠ 0) : lexMaxSupport P.support ∈ P.support ∧
      log ‖P.coeff (lexMaxSupport P.support)‖ ≤ P.logMahlerMeasure := by
  let e := finProdFinEquiv (m := d + 1) (n := n + 1)
  have hid : ∀ β : Fin ((d + 1) * (n + 1)) →₀ ℕ, (β.mapDomain e.symm).mapDomain e = β := fun β ↦ by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  have hsupp : (rename e P).support = P.support.image (Finsupp.mapDomain e) := by
    ext β; simp only [Finset.mem_image, mem_support_iff]; exact ⟨fun hβ ↦ ⟨β.mapDomain e.symm,
        by rwa [← coeff_rename_mapDomain e e.injective, hid], hid β⟩,
      fun ⟨_, hα, h⟩ ↦ h ▸ by rwa [coeff_rename_mapDomain e e.injective]⟩
  have hc : (rename e P).coeff (lexMaxFin (rename e P).support) = P.coeff (lexMaxSupport P.support)
    := (show (lexMaxSupport P.support).mapDomain e = lexMaxFin (rename e P).support by
      rw [lexMaxSupport, hid, hsupp]) ▸ coeff_rename_mapDomain e e.injective P _
  obtain ⟨hmem, hle⟩ := lexMaxFin_spec (rename e P)
    ((map_ne_zero_iff _ (rename_injective _ e.injective)).mpr hP)
  exact ⟨mem_support_iff.mpr (hc ▸ mem_support_iff.mp hmem),
    by rw [← logMahlerMeasure_renameEquiv e P, ← hc]; exact hle⟩

/-- Product probability measure $\sigma_n^{\otimes(d+1)}$ on $(S^{2n+1})^{d+1}$. -/
@[expose] noncomputable def chowSphereMeasure (n d : ℕ) :
    Measure (Fin (d + 1) → Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
  Measure.pi fun _ ↦ uniformSphereMeasure (EuclideanSpace ℂ (Fin (n + 1)))

private instance instIsProbabilityMeasure_chowSphereMeasure (n d : ℕ) :
    IsProbabilityMeasure (chowSphereMeasure n d) := by unfold chowSphereMeasure; infer_instance

/-- Evaluation of a complex Chow form on $(S^{2n+1})^{d+1}$. -/
@[expose] noncomputable def ChowForm.chowSphereEval {n d : ℕ} (F : ChowForm ℂ n d) (u : Fin (d + 1)
    → Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) : ℂ := F.eval fun i k ↦ (u i).1 k

/-- Archimedean spherical Mahler integral $\int_{(S^{2n+1})^{d+1}} \log|F(u)|\,d\sigma_n$. -/
@[expose] noncomputable def ChowForm.sphericalMahlerLog {n d : ℕ} (F : ChowForm ℂ n d) : ℝ :=
  ∫ u, log ‖F.chowSphereEval u‖ ∂chowSphereMeasure n d

/-- Local archimedean Fubini–Study height $m_{\mathrm{sph}}(F) + D\frac{d+1}{2}H_n$. -/
@[expose] noncomputable def ChowForm.localArchFubiniStudyHeight {n d : ℕ} (F : ChowForm ℂ n d) :
    ℝ := F.sphericalMahlerLog + (F.deg : ℝ) * (((d + 1 : ℕ) : ℝ) / 2) * harmonicReal n

private lemma fourier_mul_neg (t : AddCircle (1 : ℝ)) :
    (fourier 1 t : ℂ) * (fourier 1 (-t) : ℂ) = 1 := by
  rw [fourier_apply, fourier_apply, one_zsmul, one_zsmul, ← Circle.coe_mul, ← toCircle_add,
    add_neg_cancel, toCircle_zero, Circle.coe_one]

private noncomputable def rowRot {n d : ℕ} (θ : UnitAddTorus (Fin (d + 1) × Fin (n + 1)))
    (i : Fin (d + 1)) : Eℂ n ≃ₗᵢ[ℝ] Eℂ n :=
  ⟨⟨⟨⟨fun z ↦ WithLp.toLp 2 fun k ↦ (fourier 1 (θ (i, k)) : ℂ) * z k,
    fun _ _ ↦ by ext k; simp [mul_add]⟩, fun _ _ ↦ by ext k; simp [Complex.real_smul]; ring⟩,
    fun z ↦ WithLp.toLp 2 fun k ↦ (fourier 1 (-θ (i, k)) : ℂ) * z k,
    fun _ ↦ by ext k; change (fourier 1 (-θ (i, k)) : ℂ) * ((fourier 1 (θ (i, k)) : ℂ) * _) = _
               rw [← mul_assoc, mul_comm (fourier 1 (-θ (i, k)) : ℂ), fourier_mul_neg, one_mul],
    fun _ ↦ by ext k; change (fourier 1 (θ (i, k)) : ℂ) * ((fourier 1 (-θ (i, k)) : ℂ) * _) = _
               rw [← mul_assoc, fourier_mul_neg, one_mul]⟩,
    fun _ ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp [EuclideanSpace.norm_sq_eq, fourier_apply]⟩

private lemma torus_averaging_chowSphere {n d : ℕ} (F : ChowForm ℂ n d) (hF : F.poly ≠ 0) : (∀ᵐ u
    ∂chowSphereMeasure n d, F.chowSphereEval u ≠ 0) ∧ Integrable (fun u ↦ log ‖F.chowSphereEval u‖)
    (chowSphereMeasure n d) ∧ log ‖F.poly.coeff (lexMaxSupport F.poly.support)‖ + (∑ p : Fin (d + 1)
    × Fin (n + 1), (lexMaxSupport F.poly.support p : ℝ)) * (-((1 / 2 : ℝ) * harmonicReal n)) ≤
    F.sphericalMahlerLog := by
  let P := F.poly; let μ := chowSphereMeasure n d; let ι := Fin (d + 1) × Fin (n + 1)
  let Ω := Fin (d + 1) → Sℂ n; let T := UnitAddTorus ι; let ν : Measure T := volume
  let ev := F.chowSphereEval
  let Q : Ω → MvPolynomial ι ℂ := fun u ↦ rescale (fun p ↦ (u p.1).1 p.2) P
  let act : T → Ω → Ω := fun θ u i ↦ ⟨rowRot θ i (u i).1, by simp⟩
  have hmp : ∀ θ : T, MeasurePreserving (act θ) μ μ := fun θ ↦ mp_pi_sphere (rowRot θ)
  have htu : ∀ (u : Ω) (θ : T), toUnitAddTorus _ (Q u) θ = ev (act θ u) := fun u θ ↦ by
    dsimp only [Q, ev, act]; rw [toUnitAddTorus_apply, rescale_eq_aeval, aeval_def,
      ChowForm.chowSphereEval, ChowForm.eval, MvPolynomial.eval, hom_eval₂]
    congr 1; · ext c; simp [algebraMap_eq]
    · ext p; simp [rowRot, Function.uncurry, mul_comm]
  have hae_c : ∀ᵐ u : Ω ∂μ, ∀ i k, (u i).1 k ≠ 0 := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦
    (measurePreserving_eval (fun _ : Fin (d + 1) ↦ μS n) i).quasiMeasurePreserving.ae
      (complexSphere_coord_log_stats n k).1
  have hlog_c : ∀ i k, Integrable (fun u : Ω ↦ log ‖(u i).1 k‖) μ ∧
      ∫ u : Ω, log ‖(u i).1 k‖ ∂μ = -((1 / 2 : ℝ) * harmonicReal n) := fun i k ↦
    let ⟨_, hi, hv⟩ := complexSphere_coord_log_stats n k
    let h := mp_int (measurePreserving_eval (fun _ : Fin (d + 1) ↦ μS n) i) hi; ⟨h.1, h.2.trans hv⟩
  have hev_eq : ∀ u : Ω, ev u = ∑ α ∈ P.support, P.coeff α * ∏ p : ι, ((u p.1).1 p.2) ^ (α p) :=
    fun _ ↦ by simp only [ev, ChowForm.chowSphereEval, ChowForm.eval, eval_eq']; rfl
  have hca : Continuous fun q : T × Ω ↦ ev (act q.1 q.2) := (continuous_finsetSum P.support fun _ _
    ↦ continuous_const.mul (continuous_finsetProd (Finset.univ : Finset ι) fun p _ ↦ (((fourier
    1).continuous.comp ((continuous_apply p).comp continuous_fst)).mul ((EuclideanSpace.proj
    p.2).continuous.comp (continuous_subtype_val.comp ((continuous_apply p.1).comp
    continuous_snd)))).pow _)).congr fun q ↦ (hev_eq (act q.1 q.2)).symm
  have hss : ∀ᵐ u : Ω ∂μ, (Q u).support = P.support := hae_c.mono fun u hu ↦ by
    ext α; rw [mem_support_iff, show Q u = rescale _ P from rfl, coeff_rescale, mul_ne_zero_iff,
      mem_support_iff, Finsupp.prod]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ (hu _ _), h⟩⟩
  have hsn : ∀ᵐ u : Ω ∂μ, Q u ≠ 0 := hss.mono fun u hu h0 ↦
    hF (support_eq_empty.mp (hu.symm.trans (h0 ▸ support_zero)))
  have hae_nz : ∀ᵐ u : Ω ∂μ, ev u ≠ 0 := by
    let Z : Set (T × Ω) := {q | ev (act q.1 q.2) = 0}
    have hZm : MeasurableSet Z := (isClosed_eq hca continuous_const).measurableSet
    have hce : Continuous ev :=
      (hca.comp ((continuous_const (y := (0 : UnitAddTorus ι))).prodMk continuous_id)).congr fun u ↦
        congrArg ev (funext fun i ↦ Subtype.ext (by ext k; simp [act, rowRot]))
    have h1 : (ν.prod μ) Z = μ {u | ev u = 0} := by
      rw [Measure.prod_apply hZm]; simp_rw [show ∀ θ, μ (Prod.mk θ ⁻¹' Z) = μ {u | ev u = 0} from
        fun θ ↦ (hmp θ).measure_preimage
          (isClosed_eq hce continuous_const).measurableSet.nullMeasurableSet]; simp [ν]
    rw [ae_iff]; simpa [not_not] using h1.symm.trans (prod_null_of_ae_slice hZm (hsn.mono fun u hu ↦
      (show (fun θ ↦ (θ, u)) ⁻¹' Z = {θ | toUnitAddTorus _ (Q u) θ = 0} from Set.ext fun θ ↦ by
        change ev (act θ u) = 0 ↔ _; rw [← htu]; rfl) ▸ volume_setOfPred_toUnitAddTorus_eq_zero hu))
  have hev_le : ∀ u : Ω, ‖ev u‖ ≤ P.l1Norm := fun u ↦ by
    rw [hev_eq, l1Norm_def]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    rw [norm_mul, norm_prod]; exact mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun p _ ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (by
          simpa [mem_sphere_zero_iff_norm.mp (u p.1).2] using PiLp.norm_apply_le (u p.1).1 p.2))
  let M : ℝ := max 1 P.l1Norm; let g : T × Ω → ℝ := fun q ↦ log M - log ‖ev (act q.1 q.2)‖
  let α := lexMaxSupport P.support
  have hα : P.coeff α ≠ 0 := mem_support_iff.mp (lexMaxSupport_spec P hF).1
  have his : Integrable (fun u : Ω ↦ ∑ p : ι, (α p : ℝ) * log ‖(u p.1).1 p.2‖) μ :=
    integrable_finsetSum _ fun p _ ↦ (hlog_c p.1 p.2).1.const_mul _
  have hmg : ∀ᵐ u : Ω ∂μ, log ‖P.coeff α‖ + ∑ p : ι, (α p : ℝ) * log ‖(u p.1).1 p.2‖ ≤ (Q
    u).logMahlerMeasure := (hss.and (hsn.and hae_c)).mono fun u ⟨hsupp, hne, hu⟩ ↦ by
      have hpz : ∀ p : ι, ‖((u p.1).1 p.2) ^ (α p)‖ ≠ 0 := fun p ↦
        norm_ne_zero_iff.mpr (pow_ne_zero _ (hu p.1 p.2))
      have hlb := (lexMaxSupport_spec (Q u) hne).2; rw [hsupp] at hlb
      rwa [show Q u = rescale _ P from rfl, coeff_rescale,
        Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        norm_mul, norm_prod, log_mul (Finset.prod_ne_zero_iff.mpr fun p _ ↦ hpz p)
          (norm_ne_zero_iff.mpr hα), log_prod fun p _ ↦ hpz p, add_comm,
        show ∑ p : ι, log ‖((u p.1).1 p.2) ^ (α p)‖ =
          ∑ p : ι, (α p : ℝ) * log ‖(u p.1).1 p.2‖ from Finset.sum_congr rfl fun p _ ↦ by
            rw [norm_pow, log_pow]] at hlb
  obtain ⟨hgi, hsub_i, hprod_eq⟩ := tonelli_prod_integrable (μ := ν) (ν := μ) (g := g) (h := fun u ↦
    log M - (Q u).logMahlerMeasure) (B := fun u ↦ log M - (log ‖P.coeff α‖ + ∑ p : ι, (α p : ℝ) *
    log ‖(u p.1).1 p.2‖)) (measurable_const.sub (measurable_log.comp hca.norm.measurable)) (fun q ↦
    by
      dsimp only [g]; by_cases h0 : ev (act q.1 q.2) = 0
      · rw [h0, norm_zero, log_zero, sub_zero]; exact log_nonneg (le_max_left 1 _)
      · exact sub_nonneg.mpr (log_le_log (norm_pos_iff.mpr h0)
          ((hev_le _).trans (le_max_right _ _))))
    ((integrable_const _).sub ((integrable_const _).add his))
    (hsn.mono fun u hu ↦ by
      have h1 : (fun θ ↦ g (θ, u)) = fun θ ↦ log M - log ‖toUnitAddTorus _ (Q u) θ‖ :=
        funext fun θ ↦ by simp only [g, htu]
      exact ⟨h1 ▸ (integrable_const _).sub (integrable_log_norm_toUnitAddTorus hu), by
        rw [h1, integral_sub (integrable_const _) (integrable_log_norm_toUnitAddTorus hu),
          int_const_prob, ← logMahlerMeasure_def]⟩) (hmg.mono fun _ h ↦ sub_le_sub_left h _)
  have hli : Integrable (fun u : Ω ↦ log ‖ev u‖) μ := by
    obtain ⟨θ₀, hθ₀⟩ := hgi.prod_right_ae.exists
    have hd : Integrable (fun u : Ω ↦ log M - log ‖ev u‖) μ :=
      (mp_int (hmp (-θ₀)) hθ₀).1.congr (Eventually.of_forall fun u ↦ by
        dsimp only [g]; congr 4; exact funext fun i ↦ Subtype.ext (by
          ext k; change (fourier 1 (θ₀ (i, k)) : ℂ) * ((fourier 1 (-θ₀ (i, k)) : ℂ) * (u i).1 k) = _
          rw [← mul_assoc, fourier_mul_neg, one_mul]))
    exact ((integrable_const (log M)).sub hd).congr
      (Eventually.of_forall fun _ ↦ sub_sub_cancel _ _)
  have him : Integrable (fun u : Ω ↦ (Q u).logMahlerMeasure) μ :=
    ((integrable_const (log M)).sub hsub_i).congr (Eventually.of_forall fun _ ↦ sub_sub_cancel _ _)
  have hmeq : F.sphericalMahlerLog = ∫ u, (Q u).logMahlerMeasure ∂μ := by
    have hd : Integrable (fun w : Ω ↦ log M - log ‖ev w‖) μ := (integrable_const (log M)).sub hli
    rw [integral_prod g hgi, show (fun θ ↦ ∫ u, g (θ, u) ∂μ) = fun _ ↦
        log M - F.sphericalMahlerLog from funext fun θ ↦ by
        rw [(mp_int (hmp θ) hd).2, integral_sub (integrable_const _) hli, int_const_prob]; rfl,
      int_const_prob, integral_sub (integrable_const _) him, int_const_prob] at hprod_eq; linarith
  refine ⟨hae_nz, hli, hmeq ▸ le_trans ?_
    (integral_mono_ae ((integrable_const (log ‖P.coeff α‖)).add his) him hmg)⟩
  dsimp only [Pi.add_apply]
  rw [integral_add (f := fun _ ↦ log ‖P.coeff α‖) (integrable_const _) his, int_const_prob,
    integral_finsetSum _ fun p _ ↦ (hlog_c p.1 p.2).1.const_mul _, Finset.sum_mul]
  exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun p _ ↦ by
    rw [integral_const_mul, (hlog_c p.1 p.2).2]))
namespace ChowForm
/-- Archimedean properties of `localArchFubiniStudyHeight`: a.e. non-vanishing, log-integrability,
scaling covariance, and cycle-sum additivity. -/
theorem localArchFubiniStudyHeight_basic {n d : ℕ} (c : ℂ) (hc : c ≠ 0) {F F₁ F₂ : ChowForm ℂ n d}
    (hF : F.poly ≠ 0) (h₁ : F₁.poly ≠ 0) (h₂ : F₂.poly ≠ 0) : (∀ᵐ u ∂chowSphereMeasure n d,
    F.chowSphereEval u ≠ 0) ∧ Integrable (fun u ↦ log ‖F.chowSphereEval u‖) (chowSphereMeasure n d)
    ∧ (F.smul c).localArchFubiniStudyHeight = log ‖c‖ + F.localArchFubiniStudyHeight ∧ (F₁.cycleAdd
    F₂).localArchFubiniStudyHeight = F₁.localArchFubiniStudyHeight + F₂.localArchFubiniStudyHeight
    := by
  obtain ⟨hF_nz, hF_i, _⟩ := torus_averaging_chowSphere F hF
  obtain ⟨h1_nz, h1_i, _⟩ := torus_averaging_chowSphere F₁ h₁
  obtain ⟨h2_nz, h2_i, _⟩ := torus_averaging_chowSphere F₂ h₂; refine ⟨hF_nz, hF_i, ?_, ?_⟩
  · have hae : ∀ᵐ u ∂chowSphereMeasure n d,
        log ‖(F.smul c).chowSphereEval u‖ = log ‖c‖ + log ‖F.chowSphereEval u‖ :=
      hF_nz.mono fun u hu ↦ by
        rw [show (F.smul c).chowSphereEval u = c * F.chowSphereEval u by
          simp [chowSphereEval, smul, eval], norm_mul,
          log_mul (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hu)]
    simp only [localArchFubiniStudyHeight, sphericalMahlerLog]
    rw [integral_congr_ae hae, integral_add (integrable_const _) hF_i, int_const_prob]
    simp only [smul]; ring
  · have hae : ∀ᵐ u ∂chowSphereMeasure n d, log ‖(F₁.cycleAdd F₂).chowSphereEval u‖ =
        log ‖F₁.chowSphereEval u‖ + log ‖F₂.chowSphereEval u‖ :=
      (h1_nz.and h2_nz).mono fun u ⟨hu1, hu2⟩ ↦ by
        rw [show (F₁.cycleAdd F₂).chowSphereEval u = F₁.chowSphereEval u * F₂.chowSphereEval u by
          simp [chowSphereEval, cycleAdd, eval], norm_mul,
          log_mul (norm_ne_zero_iff.mpr hu1) (norm_ne_zero_iff.mpr hu2)]
    simp only [localArchFubiniStudyHeight, sphericalMahlerLog]
    rw [integral_congr_ae hae, integral_add h1_i h2_i]; simp only [cycleAdd, Nat.cast_add]; ring

/-! #### Part 3D: Gram Base-Times-Height & Exact Linear-Subspace / Coordinate-Subspace Height -/
private lemma norm_ιMulti_cons_eq {m k : ℕ} (w : EuclideanSpace ℂ (Fin m))
    (v : Fin k → EuclideanSpace ℂ (Fin m)) :
    ‖ιM (k + 1) (Fin.cons w v)‖ = ‖(span ℂ (range v))ᗮ.starProjection w‖ * ‖ιM k v‖ := by
  let E := span ℂ (range v); let wE := E.starProjection w; let wP := Eᗮ.starProjection w
  have hupd : ∀ x y : EuclideanSpace ℂ (Fin m),
      Function.update (Fin.cons x v : Fin (k + 1) → _) (0 : Fin (k + 1)) y = Fin.cons y v :=
    fun _ _ ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
  have hz : ιM (k + 1) (Fin.cons wE v) = 0 := Submodule.span_induction
    (p := fun x _ ↦ ιM (k + 1) (Fin.cons x v) = 0)
    (fun z hz ↦ by rcases hz with ⟨j, rfl⟩
                   exact (ιM (k + 1)).map_eq_zero_of_eq (i := 0) (j := j.succ)
                     (Fin.cons (v j) v : Fin (k + 1) → EuclideanSpace ℂ (Fin m)) (by simp)
                     (Fin.succ_ne_zero j).symm)
    (by rw [← hupd 0 0]; exact (ιM (k + 1)).map_coord_zero 0 (by simp))
    (fun a b _ _ ha hb ↦ by rw [← hupd a (a + b), (ιM (k + 1)).map_update_add, hupd, hupd, ha, hb,
      add_zero])
    (fun c a _ ha ↦ by rw [← hupd a (c • a), (ιM (k + 1)).map_update_smul, hupd, ha, smul_zero])
    (starProjection_apply_mem E w)
  rw [show ιM (k + 1) (Fin.cons w v) = ιM (k + 1) (Fin.cons wP v) by
    rw [← starProjection_add_starProjection_orthogonal (K := E) w, ← hupd wE (wE + wP),
      (ιM (k + 1)).map_update_add, hupd, hupd, hz, zero_add]]
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, exteriorPower.norm_ιMulti_sq_complex, exteriorPower.norm_ιMulti_sq_complex]
  let G := Matrix.gram ℂ (Fin.cons wP v)
  have hr0 : ∀ j : Fin (k + 1), G 0 j = if j = 0 then ((‖wP‖ ^ 2 : ℝ) : ℂ) else 0 := fun j ↦
    Fin.cases (by simp [G, Matrix.gram_apply, inner_self_eq_norm_sq_to_K]) (fun i ↦ by
      simp only [Fin.succ_ne_zero, ↓reduceIte, G, Matrix.gram_apply, Fin.cons_zero, Fin.cons_succ]
      exact inner_left_of_mem_orthogonal (subset_span (mem_range.mpr ⟨i, rfl⟩))
        (starProjection_apply_mem Eᗮ w)) j
  have hd : G.det = ((‖wP‖ ^ 2 : ℝ) : ℂ) * (Matrix.gram ℂ v).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (k + 1))
      (fun j _ hj ↦ by simp [hr0 j, hj]) (by simp)]
    simp only [Fin.val_zero, pow_zero, one_mul, hr0 0, ↓reduceIte, Fin.succAbove_zero]; congr 2
  change G.det.re = ‖wP‖ ^ 2 * (Matrix.gram ℂ v).det.re
  rw [hd, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma starProjection_inf_orthogonal {n : ℕ} {S W : Submodule ℂ (Eℂ n)} (hSW : S ≤ W)
    (x : Eℂ n) : Sᗮ.starProjection (W.starProjection x) = (W ⊓ Sᗮ).starProjection x := by
  have hy := eq_sub_of_add_eq' (S.starProjection_add_starProjection_orthogonal (W.starProjection x))
  refine (starProj_eq_of_mem_sub (K := W ⊓ Sᗮ) ⟨hy ▸ W.sub_mem (starProjection_apply_mem W x)
      (hSW (starProjection_apply_mem S _)), starProjection_apply_mem Sᗮ _⟩ ?_).symm
  rw [Submodule.mem_orthogonal]; intro z hz
  rw [hy, show x - (W.starProjection x - S.starProjection (W.starProjection x)) =
      (x - W.starProjection x) + S.starProjection (W.starProjection x) by abel, inner_add_right,
    inner_right_of_mem_orthogonal hz.1 (sub_starProjection_mem_orthogonal x),
    inner_left_of_mem_orthogonal (starProjection_apply_mem S _) hz.2, add_zero]

private lemma linearIndependent_of_ιMulti_ne_zero {m k : ℕ} {u : Fin k → EuclideanSpace ℂ (Fin m)}
    (hu : ιM k u ≠ 0) : LinearIndependent ℂ u :=
  ((plucker_ne_zero_iff (fun i j ↦ u i j)).mp fun h0 ↦ norm_ne_zero_iff.mpr hu <| by
    have h := exteriorPower.norm_ιMulti_sq_complex u
    change ‖ιM k u‖ ^ 2 = RCLike.re (Matrix.gram ℂ fun i ↦ WithLp.toLp 2 fun j ↦ u i j).det at h
    rw [← sum_norm_plucker_sq_eq_re_det_gram (fun i j ↦ u i j)] at h; simpa [h0] using h).map'
    (EuclideanSpace.equiv (Fin m) ℂ).symm.toLinearMap (LinearEquiv.ker _)

private lemma integral_log_norm_ιMulti_proj {n d : ℕ} (W : Submodule ℂ (Eℂ n)) (hW : finrank ℂ W = d
    + 1) : ∀ k : ℕ, k ≤ d + 1 → Integrable (fun u : Fin k → Sℂ n ↦ log ‖ιM k (fun i ↦
    W.starProjection (u i).1)‖) (Measure.pi fun _ : Fin k ↦ μS n) ∧ (∀ᵐ u ∂(Measure.pi fun _ : Fin k
    ↦ μS n), ιM k (fun i ↦ W.starProjection (u i).1) ≠ 0) ∧ ∫ u : Fin k → Sℂ n, log ‖ιM k (fun i ↦
    W.starProjection (u i).1)‖ ∂(Measure.pi fun _ : Fin k ↦ μS n) = -(1 / 2 : ℝ) * ∑ j ∈
    Finset.range k, (harmonicReal n - harmonicReal (d - j)) := by
  let pr := W.starProjection; let Ω (j : ℕ) := Fin j → Sℂ n
  let μ (j : ℕ) : Measure (Ω j) := Measure.pi fun _ ↦ μS n
  let P (j : ℕ) (u : Ω j) := ιM j (fun i ↦ pr (u i).1); intro k; induction k with
  | zero =>
    intro _; have hn : ∀ u : Fin 0 → Sℂ n, ‖ιM 0 (fun i ↦ W.starProjection (u i).1)‖ = 1 := fun _ ↦
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
        rw [exteriorPower.norm_ιMulti_sq_complex]; simp)
    exact ⟨by simp [hn], Eventually.of_forall fun u h0 ↦ by have := hn u; simp [h0] at this,
      by simp [hn]⟩
  | succ k ih =>
    intro hk; obtain ⟨ih_i, ih_nz, ih_v⟩ := ih (Nat.le_of_succ_le hk)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Sℂ n) 0).symm
    let Sv (v : Ω k) := span ℂ (range fun i ↦ pr (v i).1); let Ev (v : Ω k) := W ⊓ (Sv v)ᗮ
    have hSW : ∀ v, Sv v ≤ W := fun _ ↦ span_le.mpr (range_subset_iff.mpr fun _ ↦
      starProjection_apply_mem W _)
    have hmp : MeasurePreserving e ((μS n).prod (μ k)) (μ (k + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μS n) 0).symm
    have hrank : ∀ v : Ω k, P k v ≠ 0 → finrank ℂ (Ev v) = d + 1 - k := fun v hv ↦ by
      have hsup : Sv v ⊔ Ev v = W := le_antisymm (sup_le (hSW v) inf_le_left) fun w hw ↦ by
        rw [← (Sv v).starProjection_add_starProjection_orthogonal w]
        exact add_mem_sup (starProjection_apply_mem _ w)
          ⟨eq_sub_of_add_eq' ((Sv v).starProjection_add_starProjection_orthogonal w) ▸
            W.sub_mem hw (hSW v (starProjection_apply_mem _ w)), starProjection_apply_mem _ w⟩
      have hinf : Sv v ⊓ Ev v = ⊥ := eq_bot_iff.mpr fun x ⟨h1, _, h2⟩ ↦
        (Submodule.mem_bot ℂ).mpr (inner_self_eq_zero.mp (inner_left_of_mem_orthogonal h1 h2))
      have hs := finrank_sup_add_finrank_inf_eq (Sv v) (Ev v)
      rw [hsup, hinf, finrank_bot, add_zero, hW,
        finrank_span_eq_card (linearIndependent_of_ιMulti_ne_zero hv), Fintype.card_fin] at hs
      omega
    have hck : Continuous fun u : Ω (k + 1) ↦ ‖P (k + 1) u‖ := by
      rw [show (fun u : Ω (k + 1) ↦ ‖P (k + 1) u‖) = fun u ↦ √((Matrix.gram ℂ (fun i ↦
          pr (u i).1)).det.re) from funext fun u ↦ by
        rw [← exteriorPower.norm_ιMulti_sq_complex, sqrt_sq (norm_nonneg _)]]
      exact continuous_sqrt.comp (Complex.continuous_re.comp (Continuous.matrix_det
        (continuous_pi fun i ↦ continuous_pi fun j ↦ (pr.continuous.comp
          (continuous_subtype_val.comp (continuous_apply i))).inner
          (pr.continuous.comp (continuous_subtype_val.comp (continuous_apply j))))))
    let f : Sℂ n × Ω k → ℝ := fun q ↦ -log ‖P (k + 1) (e q)‖
    have hfac : ∀ q : Sℂ n × Ω k, ‖P (k + 1) (e q)‖ = ‖(Ev q.2).starProjection q.1.1‖ * ‖P k q.2‖ :=
      fun q ↦ by
        have he : (fun i : Fin (k + 1) ↦ pr ((e q) i).1) = Fin.cons (pr q.1.1)
            (fun i ↦ pr (q.2 i).1) := funext fun i ↦ Fin.cases (by simp [e, Fin.insertNthEquiv])
          (fun j ↦ by simp [e, Fin.insertNthEquiv]) i
        dsimp only [P, Ev, Sv]; rw [he, norm_ιMulti_cons_eq, starProjection_inf_orthogonal (hSW _)]
    have hnz : ∀ᵐ u ∂μ (k + 1), P (k + 1) u ≠ 0 := by
      let S0 : Set (Ω (k + 1)) := {u | P (k + 1) u = 0}; have hS : MeasurableSet S0 := by
        convert (isClosed_eq hck (continuous_const (y := (0 : ℝ)))).measurableSet using 1
        ext u; simp [S0]
      rw [ae_iff, show {u | ¬P (k + 1) u ≠ 0} = S0 from Set.ext fun _ ↦ by simp [S0],
        ← hmp.measure_preimage hS.nullMeasurableSet]
      exact prod_null_of_ae_slice (hS.preimage e.measurable) (ih_nz.mono fun v hv ↦
        measure_mono_null (fun w hw ↦ by
          simp only [mem_preimage, S0] at hw
          rcases mul_eq_zero.mp (by rw [← hfac (w, v), hw, norm_zero]) with h1 | h2
          · simp [norm_eq_zero.mp h1]
          · exact absurd (norm_eq_zero.mp h2) hv)
          (ae_iff.mp (complexSphere_proj_log_stats (Ev v) (hrank v hv) (by omega)).1))
    let Ck : ℝ := (1 / 2 : ℝ) * (harmonicReal n - harmonicReal (d - k))
    have ih_neg : Integrable (fun a : Ω k ↦ -log ‖P k a‖) (μ k) := ih_i.neg
    obtain ⟨hfi, _, hpeq⟩ := tonelli_prod_integrable (μ := μS n) (ν := μ k) (g := f) (h := fun v ↦
      Ck + (-log ‖P k v‖)) (B := fun v ↦ Ck + (-log ‖P k v‖)) (measurable_log.comp
      (hck.measurable.comp e.measurable)).neg (fun q ↦ by
        dsimp only [f]; by_cases h0 : P (k + 1) (e q) = 0; · simp [h0]
        exact neg_nonneg.mpr (log_nonpos (norm_nonneg _)
          ((exteriorPower.norm_ιMulti_le_prod_norm_complex _).trans (Finset.prod_le_one₀
            (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (norm_starProjection_apply_le W _).trans_eq
              (mem_sphere_zero_iff_norm.mp (e q i).2)))))
      ((integrable_const Ck).add ih_neg)
      (ih_nz.mono fun v hv ↦ by
        obtain ⟨hEz, hEi, hEv⟩ := complexSphere_proj_log_stats (Ev v) (hrank v hv) (by omega)
        have hae : ∀ᵐ w ∂μS n, f (w, v) = (-log ‖(Ev v).starProjection w.1‖) + (-log ‖P k v‖) :=
          hEz.mono fun w hw ↦ by dsimp only [f]; rw [hfac (w, v),
            log_mul (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hv)]; ring
        have hEn : Integrable (fun w : Sℂ n ↦ -log ‖(Ev v).starProjection w.1‖) (μS n) := hEi.neg
        refine ⟨(hEn.add (integrable_const _)).congr (hae.mono fun _ h ↦ h.symm), ?_⟩
        rw [integral_congr_ae hae, integral_add hEn (integrable_const _), integral_neg, hEv,
          int_const_prob, show d + 1 - k - 1 = d - k by omega]; ring)
      (Eventually.of_forall fun _ ↦ le_rfl)
    have hpull := mp_int hmp.symm hfi
    refine ⟨show Integrable (fun u : Ω (k + 1) ↦ log ‖P (k + 1) u‖) (μ (k + 1)) from
        hpull.1.neg.congr (Eventually.of_forall fun u ↦ by
          change -(-(log ‖P (k + 1) (e (e.symm u))‖)) = _; simp), hnz, ?_⟩
    have hneq : -(∫ u : Ω (k + 1), log ‖P (k + 1) u‖ ∂μ (k + 1)) =
        ∫ v : Ω k, (Ck + (-log ‖P k v‖)) ∂μ k := by
      rw [← integral_neg]; exact ((integral_congr_ae (Eventually.of_forall fun u ↦ by
        simp only [f, e.apply_symm_apply])).symm.trans hpull.2).trans hpeq
    rw [integral_add (integrable_const _) ih_neg, int_const_prob, integral_neg, ih_v] at hneq
    rw [Finset.sum_range_succ, mul_add]; dsimp only [Ck] at hneq; linarith

private noncomputable def conjEquiv (n : ℕ) : Eℂ n ≃ₗᵢ[ℝ] Eℂ n :=
  ⟨⟨⟨⟨fun z ↦ WithLp.toLp 2 fun r ↦ conj (z r), fun _ _ ↦ by ext r; simp⟩,
    fun _ _ ↦ by ext r; simp [Complex.real_smul]⟩,
    fun z ↦ WithLp.toLp 2 fun r ↦ conj (z r), fun _ ↦ by ext r; simp, fun _ ↦ by ext r; simp⟩,
    fun z ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by simp [EuclideanSpace.norm_sq_eq]⟩

/-- Exact archimedean height of $L = \mathrm{span}(v) \subset \mathbb{P}^n_{\mathbb{C}}$:
$h_{\mathrm{FS},\infty}(L) = \log \|v_0 \wedge \cdots \wedge v_d\| + \beta_{\mathrm{BGS}}(d)$. -/
theorem localArchFubiniStudyHeight_ofLinearSubspace {n d : ℕ} (v : Fin (d + 1) → Fin (n + 1) → ℂ)
    (hv : LinearIndependent ℂ v) : (ofLinearSubspace v).localArchFubiniStudyHeight = log
    (stiefelNorm n d (exteriorPower.ιMulti ℂ (d + 1) fun j ↦ WithLp.toLp 2 (v j))) +
    bgsSelfIntersection d := by
  let vE : Fin (d + 1) → Eℂ n := fun j ↦ WithLp.toLp 2 (v j); have hvE : LinearIndependent ℂ vE :=
    hv.map' (EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm.toLinearMap (LinearEquiv.ker _)
  let W : Submodule ℂ (Eℂ n) := span ℂ (range vE); let Ω := Fin (d + 1) → Sℂ n
  have hW : finrank ℂ W = d + 1 := by rw [finrank_span_eq_card hvE, Fintype.card_fin]
  have hd : d ≤ n := by have h := Submodule.finrank_le W; simp [hW] at h; omega
  let bW : Basis (Fin (d + 1)) ℂ W := Basis.span hvE
  have hF : (ιM (d + 1)).compLinearMap W.subtype = bW.det.smulRight (ιM (d + 1) vE) :=
    bW.ext_alternating fun σ hσ ↦ by
      let τ := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
      have hEq : W.subtype ∘ bW ∘ σ = vE ∘ τ := funext fun i ↦
        congrArg Subtype.val (Basis.span_apply hvE (τ i))
      change ιM (d + 1) (W.subtype ∘ bW ∘ σ) = bW.det (bW ∘ τ) • ιM (d + 1) vE
      rw [hEq, AlternatingMap.map_perm, AlternatingMap.map_perm, bW.det_self, Units.smul_def,
        Units.smul_def, zsmul_eq_mul, mul_one, Int.cast_smul_eq_zsmul ℂ]
  have hvpos : 0 < ‖ιM (d + 1) vE‖ := by
    rw [show ‖ιM (d + 1) vE‖ = stiefelNorm n d (ιM (d + 1) vE) from rfl,
      (stiefelNorm_basic n d 0 0 v LinearIsometry.id).2.2.2.2.2.2, sqrt_pos]
    obtain ⟨s, hs⟩ := Function.ne_iff.mp ((plucker_ne_zero_iff v).mpr hv)
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨s, Finset.mem_univ s,
      sq_pos_of_pos (norm_pos_iff.mpr hs)⟩
  let conjS : Ω → Ω := fun u i ↦ ⟨conjEquiv n (u i).1, by simp⟩
  have hcmp : MeasurePreserving conjS (chowSphereMeasure n d) (chowSphereMeasure n d) :=
    mp_pi_sphere fun _ ↦ conjEquiv n
  have hfac : ∀ u : Ω, ‖(ofLinearSubspace v).chowSphereEval u‖ =
      ‖ιM (d + 1) vE‖ * ‖ιM (d + 1) (fun i ↦ W.starProjection (conjS u i).1)‖ := fun u ↦ by
    let w : Fin (d + 1) → W := fun i ↦ W.orthogonalProjectionOnto (conjS u i).1
    have hsm : ιM (d + 1) (fun i ↦ W.starProjection (conjS u i).1) = bW.det w • ιM (d + 1) vE :=
      congrArg (fun f : W [⋀^Fin (d + 1)]→ₗ[ℂ] _ ↦ f w) hF
    have hmat : (ofLinearSubspace v).chowSphereEval u =
        ⟪ιM (d + 1) (fun i ↦ W.starProjection (conjS u i).1), ιM (d + 1) vE⟫_ℂ := by
      rw [chowSphereEval, (ofLinearSubspace_basic hd v (fun i k ↦ (u i).1 k) (fun _ ↦ 0)).2.1,
        exteriorPower.inner_ιMulti_ιMulti_complex, ← Matrix.det_transpose]; congr 1; ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
        inner_starProjection_left_eq_right]
      rw [starProjection_eq_self_iff.mpr (subset_span ⟨i, rfl⟩ : vE i ∈ W), PiLp.inner_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [conjS, conjEquiv, vE, RCLike.inner_apply, mul_comm]
    rw [hmat, hsm, inner_smul_left, inner_self_eq_norm_sq_to_K, norm_mul, RCLike.norm_conj,
      norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), norm_smul]; ring
  obtain ⟨hWi, hWnz, hWv⟩ := integral_log_norm_ιMulti_proj W hW (d + 1) le_rfl
  obtain ⟨hCi, hCeq⟩ := mp_int hcmp hWi
  have hsum : ∑ j ∈ Finset.range (d + 1), (harmonicReal n - harmonicReal (d - j)) =
      ((d + 1 : ℕ) : ℝ) * harmonicReal n - ∑ m ∈ Finset.range d, harmonicReal (m + 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; congr 1
    have hr := Finset.sum_range_reflect harmonicReal (d + 1); simp only [Nat.add_sub_cancel] at hr
    rw [hr, Finset.sum_range_succ', harmonicReal_zero, add_zero]
  rw [localArchFubiniStudyHeight, sphericalMahlerLog,
    integral_congr_ae ((hcmp.quasiMeasurePreserving.ae hWnz).mono fun u hu ↦ by
      rw [hfac u, log_mul hvpos.ne' (norm_ne_zero_iff.mpr hu)]),
    integral_add (integrable_const _) hCi, int_const_prob, hCeq, chowSphereMeasure, hWv, hsum,
    bgsSelfIntersection_def, ofLinearSubspace, stiefelNorm]; simp; ring
end ChowForm
end Archimedean

/-! ### Section 4: Adelic Fubini–Study / Mahler Chow Height -/
namespace ChowForm
section Adelic
/-- Adelic Fubini–Study / Mahler Chow height $h_{\mathrm{FS}}(F)$ over a number field `K`. -/
@[expose] noncomputable def fubiniStudyChowHeight {K : Type*} [Field K] [NumberField K] {n d : ℕ} (F
    : ChowForm K n d) : ℝ := ((finrank ℚ K : ℝ)⁻¹) * ((∑ w : InfinitePlace K, (w.mult : ℝ) * (F.map
    w.embedding).localArchFubiniStudyHeight) + ∑ᶠ v : FinitePlace K, log (F.finitePlaceNorm v))

private lemma log_finprod_eq_finsum {ι : Type*} {f : ι → ℝ} (hf : Function.HasFiniteMulSupport f)
    (hp : ∀ i, 0 < f i) : log (∏ᶠ i, f i) = ∑ᶠ i, log (f i) := by
  rw [finprod_eq_prod _ hf, finsum_eq_sum_of_support_subset _ (fun _ hi ↦ hf.mem_toFinset.mpr
    fun h1 ↦ hi (by simp [h1])), log_prod fun i _ ↦ (hp i).ne']

private lemma log_product_formula {K : Type*} [Field K] [NumberField K] {c : K} (hc : c ≠ 0) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * log ‖w.embedding c‖) +
      ∑ᶠ v : FinitePlace K, log (v c) = 0 := by
  have hpf := congrArg log (prod_abs_eq_one hc); have hfs := FinitePlace.hasFiniteMulSupport hc
  rw [log_mul (Finset.prod_pos fun w _ ↦ pow_pos (w.1.pos hc) _).ne'
      (by rw [finprod_eq_prod _ hfs]; exact (Finset.prod_pos fun v _ ↦ v.1.pos hc).ne'),
    log_prod fun w _ ↦ (pow_pos (w.1.pos hc) _).ne', log_finprod_eq_finsum hfs (fun v ↦ v.1.pos hc),
    log_one] at hpf; simpa [log_pow, InfinitePlace.norm_embedding_eq] using hpf

private lemma map_emb_ne_zero {K : Type*} [Field K] {n d : ℕ} (w : InfinitePlace K)
    {F : ChowForm K n d} (hF : F.poly ≠ 0) : (F.map w.embedding).poly ≠ 0 :=
  fun h0 ↦ hF <| map_injective _ w.embedding.injective (by simpa [map] using h0)
variable {K : Type*} [Field K] [NumberField K] {n d : ℕ}
private lemma hasFinSupp_log_fpn {F : ChowForm K n d} (hF : F.poly ≠ 0) :
    Function.HasFiniteSupport (fun v : FinitePlace K ↦ log (F.finitePlaceNorm v)) :=
  ((finitePlaceNorm_basic (Classical.arbitrary _) 1 F 0 le_rfl).2.2.2.2.2 hF).subset
    fun _ hv h1 ↦ hv (by simp [h1])

/-- **Product-Formula Scale Invariance**: `h_FS(c • F) = h_FS(F)` for `c ≠ 0`, `F.poly ≠ 0`. -/
theorem fubiniStudyChowHeight_smul {c : K} (hc : c ≠ 0) {F : ChowForm K n d} (hF : F.poly ≠ 0) :
    (F.smul c).fubiniStudyChowHeight = F.fubiniStudyChowHeight := by
  rw [fubiniStudyChowHeight, fubiniStudyChowHeight]; congr 1; have ha : ∑ w : InfinitePlace K,
      (w.mult : ℝ) * ((F.smul c).map w.embedding).localArchFubiniStudyHeight =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * log ‖w.embedding c‖) +
      ∑ w : InfinitePlace K, (w.mult : ℝ) * (F.map w.embedding).localArchFubiniStudyHeight := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by
      have hne := map_emb_ne_zero w hF
      rw [show (F.smul c).map w.embedding = (F.map w.embedding).smul (w.embedding c) from
          ChowForm.ext rfl (by simp [smul, map]), (localArchFubiniStudyHeight_basic (w.embedding c)
          ((map_ne_zero_iff _ w.embedding.injective).mpr hc) hne hne hne).2.2.1]; ring
  have hf : ∑ᶠ v : FinitePlace K, log ((F.smul c).finitePlaceNorm v) =
      (∑ᶠ v : FinitePlace K, log (v c)) + ∑ᶠ v : FinitePlace K, log (F.finitePlaceNorm v) := by
    rw [← finsum_add_distrib ((FinitePlace.hasFiniteMulSupport hc).subset fun _ hv h1 ↦
      hv (by simp [h1])) (hasFinSupp_log_fpn hF)]; exact finsum_congr fun v ↦ by
      have hvc : 0 < v c := v.1.pos hc; rw [(finitePlaceNorm_basic v c F 0 le_rfl).2.2.2.2.1,
        log_mul hvc.ne' ((finitePlaceNorm_basic v 1 F 0 le_rfl).2.2.2.1 hF).ne']
  rw [ha, hf]; linarith [log_product_formula hc]

/-- **Non-Negativity of Adelic Fubini–Study Height**: `0 ≤ h_FS(F)` for nonzero multihomogeneous. -/
theorem fubiniStudyChowHeight_nonneg {F : ChowForm K n d} (hF : F.poly ≠ 0)
    (hmh : F.IsMultihomogeneous) : 0 ≤ F.fubiniStudyChowHeight := by
  let α := lexMaxSupport F.poly.support
  have hsupp : ∀ w : InfinitePlace K, (F.map w.embedding).poly.support = F.poly.support :=
    fun w ↦ by ext β; simp [map, mem_support_iff, coeff_map]
  have hc : F.poly.coeff α ≠ 0 := mem_support_iff.mp <| by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have h1 := (lexMaxSupport_spec (F.map w.embedding).poly (map_emb_ne_zero w hF)).1
    rwa [hsupp w] at h1
  have ha : ∑ w : InfinitePlace K, (w.mult : ℝ) * log ‖w.embedding (F.poly.coeff α)‖ ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * (F.map w.embedding).localArchFubiniStudyHeight :=
    Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (by
      have hlb := (torus_averaging_chowSphere (F.map w.embedding) (map_emb_ne_zero w hF)).2.2
      have hdeg : (∑ p : Fin (d + 1) × Fin (n + 1), (α p : ℝ)) =
          (F.deg : ℝ) * ((d + 1 : ℕ) : ℝ) := by
        rw [Fintype.sum_prod_type]
        simp_rw [show ∀ i : Fin (d + 1), (∑ k : Fin (n + 1), (α (i, k) : ℝ)) = (F.deg : ℝ) from
          fun i ↦ by exact_mod_cast isMultiHomogeneous_iff.mp hmh α hc i]; simp [mul_comm]
      rw [hsupp w, show (F.map w.embedding).poly.coeff α = w.embedding (F.poly.coeff α) from
        coeff_map _ _ _, hdeg] at hlb
      rw [localArchFubiniStudyHeight, show (F.map w.embedding).deg = F.deg from rfl]; linarith)
      (Nat.cast_nonneg _)
  have hf : ∑ᶠ v : FinitePlace K, log (v (F.poly.coeff α)) ≤
      ∑ᶠ v : FinitePlace K, log (F.finitePlaceNorm v) := by
    have hfc : Function.HasFiniteSupport (fun v : FinitePlace K ↦ log (v (F.poly.coeff α))) :=
      (FinitePlace.hasFiniteMulSupport hc).subset fun _ hv h1 ↦ hv (by simp [h1])
    have hfF := hasFinSupp_log_fpn hF; classical
    rw [finsum_eq_sum_of_support_subset _ (s := hfc.toFinset ∪ hfF.toFinset) (fun _ hv ↦
      Finset.mem_union_left _ (hfc.mem_toFinset.mpr hv)), finsum_eq_sum_of_support_subset _ (s :=
      hfc.toFinset ∪ hfF.toFinset) (fun _ hv ↦ Finset.mem_union_right _ (hfF.mem_toFinset.mpr hv))]
    exact Finset.sum_le_sum fun v _ ↦ log_le_log (v.1.pos hc)
      (finitePlaceNorm_basic v 1 F α le_rfl).2.1
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (by linarith [log_product_formula hc])

/-- Purely archimedean height formula for unit-content primitive integral models. -/
theorem fubiniStudyChowHeight_of_isUnitContent {F : ChowForm K n d} (hU : F.IsUnitContent) :
    F.fubiniStudyChowHeight = ((finrank ℚ K : ℝ)⁻¹) *
      ∑ w : InfinitePlace K, (w.mult : ℝ) * (F.map w.embedding).localArchFubiniStudyHeight := by
  have h1 : ∀ v : FinitePlace K, F.finitePlaceNorm v = 1 := hU
  rw [fubiniStudyChowHeight]; simp_rw [h1, log_one]; rw [finsum_zero, add_zero]

/-- **Additivity on Cycle Sums**: `h_FS(F₁ + F₂) = h_FS(F₁) + h_FS(F₂)` for nonzero forms. -/
theorem fubiniStudyChowHeight_cycleAdd {F₁ F₂ : ChowForm K n d} (h₁ : F₁.poly ≠ 0) (h₂ : F₂.poly ≠
    0) : (F₁.cycleAdd F₂).fubiniStudyChowHeight = F₁.fubiniStudyChowHeight +
    F₂.fubiniStudyChowHeight := by
  rw [fubiniStudyChowHeight, fubiniStudyChowHeight, fubiniStudyChowHeight, ← mul_add]; congr 1
  have ha : ∑ w : InfinitePlace K,
      (w.mult : ℝ) * ((F₁.cycleAdd F₂).map w.embedding).localArchFubiniStudyHeight =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * (F₁.map w.embedding).localArchFubiniStudyHeight) +
      ∑ w : InfinitePlace K, (w.mult : ℝ) * (F₂.map w.embedding).localArchFubiniStudyHeight := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by
      have h1 := map_emb_ne_zero w h₁; have h2 := map_emb_ne_zero w h₂
      rw [show (F₁.cycleAdd F₂).map w.embedding = (F₁.map w.embedding).cycleAdd (F₂.map w.embedding)
          from ChowForm.ext rfl (by simp [cycleAdd, map]),
        (localArchFubiniStudyHeight_basic 1 one_ne_zero h1 h1 h2).2.2.2]; ring
  have hf : ∑ᶠ v : FinitePlace K, log ((F₁.cycleAdd F₂).finitePlaceNorm v) = (∑ᶠ v : FinitePlace K,
    log (F₁.finitePlaceNorm v)) + ∑ᶠ v : FinitePlace K, log (F₂.finitePlaceNorm v) := by
    rw [← finsum_add_distrib (hasFinSupp_log_fpn h₁) (hasFinSupp_log_fpn h₂)]
    exact finsum_congr fun v ↦ by rw [finitePlaceNorm_cycleAdd, log_mul
      ((finitePlaceNorm_basic v 1 F₁ 0 le_rfl).2.2.2.1 h₁).ne'
      ((finitePlaceNorm_basic v 1 F₂ 0 le_rfl).2.2.2.1 h₂).ne']
  rw [ha, hf]; ring

private lemma log_arakelovMulHeight_eq {ι : Type*} [Fintype ι] {y : ι → K} (hy : y ≠ 0) :
    arakelovLogHeight y = (∑ w : InfinitePlace K, (w.mult : ℝ) * log √(∑ i, ‖w.embedding (y i)‖ ^
    2)) + ∑ᶠ v : FinitePlace K, log (⨆ i, v (y i)) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have hi : ∀ w : InfinitePlace K, 0 < ∑ i, ‖w.embedding (y i)‖ ^ 2 := fun w ↦ Finset.sum_pos'
    (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _,
      sq_pos_of_pos (norm_pos_iff.mpr ((map_ne_zero_iff _ w.embedding.injective).mpr hi₀))⟩
  have hf : ∀ v : FinitePlace K, 0 < ⨆ i, v (y i) := fun v ↦
    lt_of_lt_of_le (v.1.pos hi₀) (le_ciSup (f := fun i ↦ v (y i)) (finite_range _).bddAbove i₀)
  have hfs := FinitePlace.hasFiniteMulSupport_iSup hy
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, show arakelovMulHeight y = (∏ w : InfinitePlace K,
    (∑ i, ‖w.embedding (y i)‖ ^ 2) ^ ((w.mult : ℝ) / 2)) * ∏ᶠ v : FinitePlace K, ⨆ i, v (y i) by
      rw [arakelovMulHeight_eq hy]; congr 1
      exact Finset.prod_congr rfl fun _ _ ↦ by congr 1; convert rfl,
    log_mul (Finset.prod_pos fun w _ ↦ rpow_pos_of_pos (hi w) _).ne'
      (by rw [finprod_eq_prod _ hfs]; exact (Finset.prod_pos fun v _ ↦ hf v).ne'),
    log_prod fun w _ ↦ (rpow_pos_of_pos (hi w) _).ne', log_finprod_eq_finsum hfs hf]
  congr 1; exact Finset.sum_congr rfl fun w _ ↦ by rw [log_rpow (hi w), log_sqrt (hi w).le]; ring

/-- **Exact Linear-Subspace Height and BGS Lower Bound (BGS 1994, Prop. 3.2.2)**: `h_FS(span(v)) =
h_Arakelov(span(v)) + bgsSelfIntersection d` and `bgsSelfIntersection d ≤ h_FS`. -/
theorem fubiniStudyChowHeight_ofLinearSubspace {v : Fin (d + 1) → Fin (n + 1) → K} (hv :
    LinearIndependent K v) : (ofLinearSubspace v).fubiniStudyChowHeight = subspaceLogHeight (span K
    (range v)) + bgsSelfIntersection d ∧ bgsSelfIntersection d ≤ (ofLinearSubspace
    v).fubiniStudyChowHeight := by
  have heq : (ofLinearSubspace v).fubiniStudyChowHeight =
      subspaceLogHeight (span K (range v)) + bgsSelfIntersection d := by
    have hD : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
    have ha : ∑ w : InfinitePlace K, (w.mult : ℝ) * ((ofLinearSubspace v).map
      w.embedding).localArchFubiniStudyHeight = (∑ w : InfinitePlace K, (w.mult : ℝ) * log √(∑ s :
      powersetCard (Fin (n + 1)) (d + 1), ‖w.embedding (plucker v s)‖ ^ 2)) + (finrank ℚ K : ℝ) *
      bgsSelfIntersection d := by
      rw [← show (∑ w : InfinitePlace K, (w.mult : ℝ)) = (finrank ℚ K : ℝ) by
          exact_mod_cast InfinitePlace.sum_mult_eq (K := K), Finset.sum_mul,
        ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by
        have hli : LinearIndependent ℂ (fun j k ↦ w.embedding (v j k)) := (plucker_ne_zero_iff _).mp
          fun h0 ↦ (plucker_ne_zero_iff v).mpr hv (funext fun s ↦ w.embedding.injective (by
            rw [Pi.zero_apply, map_zero, ← plucker_map w.embedding v s]; exact congrFun h0 s))
        rw [show (ofLinearSubspace v).map w.embedding =
            ofLinearSubspace (fun j k ↦ w.embedding (v j k)) from ChowForm.ext rfl (by
              simp only [map, ofLinearSubspace, RingHom.map_det]; congr 1; ext i j
              simp [Matrix.mul_apply, map_sum]), localArchFubiniStudyHeight_ofLinearSubspace _ hli,
          (stiefelNorm_basic n d 0 0 _ LinearIsometry.id).2.2.2.2.2.2]
        simp_rw [plucker_map w.embedding v]; ring
    rw [fubiniStudyChowHeight, ha, subspaceLogHeight_eq_relativeSubspaceArakelovLogHeight_div,
      relativeSubspaceArakelovLogHeight_span_range hv,
      log_arakelovMulHeight_eq ((plucker_ne_zero_iff v).mpr hv)]
    simp_rw [finitePlaceNorm_ofLinearSubspace]; field_simp [hD]; ring
  exact ⟨heq, by linarith [subspaceLogHeight_nonneg (span K (range v))]⟩

/-- **Exact Point Height**: `h_FS([x]) = log (TauCeti.height2 x)` for any nonzero `x`. -/
theorem fubiniStudyChowHeight_ofPoint {x : Fin (n + 1) → K} (hx : x ≠ 0) :
    (ofPoint x).fubiniStudyChowHeight = log (height2 x) := by
  have hli := (isProjectiveChowForm_linear_iff (Nat.zero_le n) (fun _ ↦ x) x).1.mp
    ((ofLinearSubspace_basic (Nat.zero_le n) (fun _ ↦ x) (fun _ ↦ x) x).2.2.1 ▸
      (isProjectiveChowForm_linear_iff (Nat.zero_le n) (fun _ ↦ x) x).2.1.mpr hx)
  rw [← (ofLinearSubspace_basic (Nat.zero_le n) (fun _ ↦ x) (fun _ ↦ x) x).2.2.1,
    (fubiniStudyChowHeight_ofLinearSubspace hli).1, bgsSelfIntersection_zero, add_zero,
    show range (fun _ : Fin 1 ↦ x) = {x} from range_const, subspaceLogHeight_eq_log_subspaceHeight,
    subspaceHeight_span_singleton hx]

/-- **Exact Coordinate Subspace Height (BGS 1994, §4.1)**: `h_FS(ℙ^d) = bgsSelfIntersection d`. -/
theorem fubiniStudyChowHeight_coordSubspace (hd : d ≤ n) :
    (coordSubspace K n d hd).fubiniStudyChowHeight = bgsSelfIntersection d := by
  let v0 : Fin (d + 1) → Fin (n + 1) → K :=
    fun i k ↦ if Fin.castLE (Nat.succ_le_succ hd) i = k then (1 : K) else 0
  have hv0 : LinearIndependent K v0 := (isProjectiveChowForm_linear_iff hd v0 0).1.mp
    (isProjectiveChowForm_linear_iff hd (fun _ _ ↦ 0) 0).2.2
  have hsh : subspaceHeight (span K (range v0)) = 1 := le_antisymm
    ((subspaceHeight_le_prod hv0).trans (by
      refine (Finset.prod_eq_one fun i _ ↦ ?_).le
      rw [height2_eq, Subsingleton.elim (Fintype.ofFinite (Fin (n + 1))) inferInstance]
      have ha : ∀ w : InfinitePlace K, ∑ k, ‖w.embedding (v0 i k)‖ ^ 2 = 1 :=
        fun w ↦ by simp [v0, apply_ite]
      have hf : ∀ v : FinitePlace K, ⨆ k, v (v0 i k) = 1 := fun v ↦ le_antisymm
        (ciSup_le fun k ↦ by simp only [v0]; split_ifs <;> simp)
        (by simpa [v0] using le_ciSup (f := fun k ↦ v (v0 i k)) (finite_range _).bddAbove
              (Fin.castLE (Nat.succ_le_succ hd) i))
      simp [ha, hf])) (one_le_subspaceHeight _)
  rw [coordSubspace, (fubiniStudyChowHeight_ofLinearSubspace hv0).1,
    subspaceLogHeight_eq_log_subspaceHeight, hsh, log_one, zero_add]
end Adelic

/-! ### Section 5: Concrete Closed `0`-Binder Realizations and Sharpness Bounds -/
private lemma height_ofPoint_rat2 (x : Fin 2 → ℤ) (q : Fin 2 → ℚ) (r : ℝ) (hq : ∀ i, q i = (x i :
    ℚ)) (hr : 0 ≤ r) (hg : Finset.univ.gcd x = 1) (hs : ∑ i, (x i : ℝ) ^ 2 = r ^ 2) : (ofPoint
    q).IsProjectiveChowForm ∧ (ofPoint q).fubiniStudyChowHeight = log r := by
  have hqe : q = ((↑) : ℤ → ℚ) ∘ x := funext hq; subst hqe
  have hne : ((↑) : ℤ → ℚ) ∘ x ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have hx0 : x = 0 := funext fun i ↦ by have : (x i : ℚ) = 0 := congrFun h0 i; exact_mod_cast this
    have h0g : Finset.univ.gcd (0 : Fin 2 → ℤ) = 0 := Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
    rwa [hx0, h0g] at hg
  exact ⟨(isProjectiveChowForm_linear_iff (Nat.zero_le 1)
      (fun _ ↦ ((↑) : ℤ → ℚ) ∘ x) _).2.1.mpr hne,
    by rw [fubiniStudyChowHeight_ofPoint hne, height2_intCast_eq_sqrt_of_gcd_eq_one hg, hs,
      sqrt_sq hr]⟩

/-- Closed `0`-binder point realizations in $\mathbb{P}^1_{\mathbb{Q}}$. -/
theorem chowFormHeight_point_realizations : (ofPoint ![(1 : ℚ), 0]).IsProjectiveChowForm ∧ (ofPoint
    ![(1 : ℚ), 0]).fubiniStudyChowHeight = 0 ∧ (ofPoint ![(3 : ℚ), 4]).IsProjectiveChowForm ∧
    (ofPoint ![(3 : ℚ), 4]).fubiniStudyChowHeight = log 5 ∧ (ofPoint ![(6 : ℚ),
    8]).fubiniStudyChowHeight = log 5 ∧ ((ofPoint ![(3 : ℚ), 4]).cycleAdd (ofPoint ![(5 : ℚ),
    12])).fubiniStudyChowHeight = log 5 + log 13 := by
  have h10 := height_ofPoint_rat2 ![1, 0] ![(1 : ℚ), 0] 1 (fun i ↦ by fin_cases i <;> rfl)
    zero_le_one (by decide) (by simp [Fin.sum_univ_two])
  have h34 := height_ofPoint_rat2 ![3, 4] ![(3 : ℚ), 4] 5 (fun i ↦ by fin_cases i <;> rfl)
    (by norm_num) (by decide) (by simp [Fin.sum_univ_two]; norm_num)
  have h512 := height_ofPoint_rat2 ![5, 12] ![(5 : ℚ), 12] 13 (fun i ↦ by fin_cases i <;> rfl)
    (by norm_num) (by decide) (by simp [Fin.sum_univ_two]; norm_num)
  have h68 : ofPoint ![(6 : ℚ), 8] = (ofPoint ![(3 : ℚ), 4]).smul 2 := ChowForm.ext rfl (by
    change ∑ k : Fin 2, C (![(6 : ℚ), 8] k) * X (0, k) =
      C 2 * ∑ k : Fin 2, C (![(3 : ℚ), 4] k) * X (0, k)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, ← mul_assoc,
      ← map_mul]; norm_num); exact ⟨h10.1, by simpa using h10.2, h34.1, h34.2,
    by rw [h68, fubiniStudyChowHeight_smul (by norm_num) h34.1.1, h34.2],
    by rw [fubiniStudyChowHeight_cycleAdd h34.1.1 h512.1.1, h34.2, h512.2]⟩

/-- Closed `0`-binder linear-subspace realizations in $\mathbb{P}^2$ and $\mathbb{P}^3$. -/
theorem chowFormHeight_linearSubspace_realizations :
    (coordSubspace ℚ 2 1 (by omega)).IsProjectiveChowForm ∧
    (coordSubspace ℚ 2 1 (by omega)).fubiniStudyChowHeight = (1 / 2 : ℝ) ∧
    (coordSubspace ℚ 3 2 (by omega)).IsProjectiveChowForm ∧
    (coordSubspace ℚ 3 2 (by omega)).fubiniStudyChowHeight = (5 / 4 : ℝ) ∧
    (let L := ofLinearSubspace ![![(1 : ℚ), 0, 0], ![(0 : ℚ), 3, 4]];
      L.IsProjectiveChowForm ∧ L.fubiniStudyChowHeight = log 5 + (1 / 2 : ℝ) ∧
      ((coordSubspace ℚ 2 1 (by omega)).cycleAdd L).fubiniStudyChowHeight = log 5 + 1) := by
  have hP1 := (isProjectiveChowForm_linear_iff (K := ℚ) (n := 2) (d := 1) (by omega) 0 0).2.2
  have h1 : (coordSubspace ℚ 2 1 (by omega)).fubiniStudyChowHeight = (1 / 2 : ℝ) := by
    rw [fubiniStudyChowHeight_coordSubspace, bgsSelfIntersection_one]
  refine ⟨hP1, h1, (isProjectiveChowForm_linear_iff (K := ℚ) (n := 3) (d := 2) (by omega) 0 0).2.2,
    by rw [fubiniStudyChowHeight_coordSubspace, bgsSelfIntersection_two], ?_⟩
  let v : Fin 2 → Fin 3 → ℚ := ![![(1 : ℚ), 0, 0], ![(0 : ℚ), 3, 4]]
  let w : Fin 3 → ℚ := ![0, 4, -3]
  have hv : LinearIndependent ℚ v := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    have h0 := congrFun hg 0; have h1' := congrFun hg 1
    simp [v, Fin.sum_univ_two] at h0 h1'; fin_cases i <;> simp_all
  have hLv := (isProjectiveChowForm_linear_iff (by omega : 1 ≤ 2) v 0).1.mpr hv
  have hdual : (span ℚ (range v)).euclideanDual = ℚ ∙ w := le_antisymm (fun x hx ↦ by
    have hx0 := mem_euclideanDual.1 hx (v 0) (subset_span ⟨0, rfl⟩)
    have hx1 := mem_euclideanDual.1 hx (v 1) (subset_span ⟨1, rfl⟩)
    simp [dotProduct, Fin.sum_univ_three, v] at hx0 hx1
    exact mem_span_singleton.mpr ⟨x 1 / 4, funext fun i ↦ by fin_cases i <;> simp [w] <;> linarith⟩)
    (span_le.mpr (singleton_subset_iff.mpr (mem_euclideanDual.2 fun _ hu ↦
      Submodule.span_induction (p := fun y _ ↦ dotProduct y w = 0)
        (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, v, w]
            norm_num)
        (by simp) (fun _ _ _ _ ha hb ↦ by simp [add_dotProduct, ha, hb])
        (fun _ _ _ ha ↦ by simp [smul_dotProduct, ha]) hu)))
  have hLh : (ofLinearSubspace v).fubiniStudyChowHeight = log 5 + (1 / 2 : ℝ) := by
    rw [(fubiniStudyChowHeight_ofLinearSubspace hv).1, ← subspaceLogHeight_euclideanDual, hdual,
      subspaceLogHeight_eq_log_subspaceHeight, subspaceHeight_span_singleton (fun h0 ↦ by
        have := congrFun h0 1; norm_num [w] at this),
      show w = ((↑) : ℤ → ℚ) ∘ ![0, 4, -3] by ext i; fin_cases i <;> rfl,
      height2_intCast_eq_sqrt_of_gcd_eq_one (by decide),
      show ∑ i : Fin 3, ((![(0 : ℤ), 4, -3] i : ℝ) ^ 2) = 5 ^ 2 by
        simp [Fin.sum_univ_three]; norm_num, sqrt_sq (by norm_num), bgsSelfIntersection_one]
  exact ⟨hLv, hLh, by rw [fubiniStudyChowHeight_cycleAdd hP1.1 hLv.1, h1, hLh]; ring⟩

/-- Closed `0`-binder sharpness and drop-one counterexamples over `ℚ`. -/
theorem chowFormHeight_drop_one_sharpness : (ofPoint ![(1 : ℚ), 0]).fubiniStudyChowHeight = 0 ∧
    (coordSubspace ℚ 2 1 (by omega)).fubiniStudyChowHeight = bgsSelfIntersection 1 ∧
    (let F_bad : ChowForm ℚ 1 0 := ⟨0, X (0, 0)⟩; F_bad.poly ≠ 0 ∧ ¬F_bad.IsMultihomogeneous ∧
      F_bad.fubiniStudyChowHeight = -(1 / 2 : ℝ) ∧ F_bad.fubiniStudyChowHeight < 0) ∧
    (let F_frac : ChowForm ℚ 1 0 := (ofPoint ![(1 : ℚ), 1]).smul ((2 : ℚ)⁻¹);
      ¬F_frac.IsIntegral ∧ (F_frac.smul 2).IsIntegral ∧ (F_frac.smul 2).IsUnitContent ∧
      F_frac.fubiniStudyChowHeight = log √2 ∧ (F_frac.smul 2).fubiniStudyChowHeight = log √2) := by
  refine ⟨chowFormHeight_point_realizations.2.1, fubiniStudyChowHeight_coordSubspace (by omega),
    ?_, ?_⟩
  · let F_bad : ChowForm ℚ 1 0 := ⟨0, X (0, 0)⟩
    have hval : F_bad.fubiniStudyChowHeight = -(1 / 2 : ℝ) := by
      have hp : F_bad.poly = (ofPoint ![(1 : ℚ), 0]).poly := by
        simp [F_bad, ofPoint, Fin.sum_univ_two]
      have h10 := chowFormHeight_point_realizations.2.1
      have hm : ∑ w : InfinitePlace ℚ, (w.mult : ℝ) = 1 := by
        exact_mod_cast (InfinitePlace.sum_mult_eq (K := ℚ)).trans (finrank_self ℚ)
      simp only [fubiniStudyChowHeight, localArchFubiniStudyHeight, sphericalMahlerLog,
        chowSphereEval, eval, map, finitePlaceNorm, hp] at h10 ⊢
      simp only [F_bad, ofPoint, finrank_self, Nat.cast_one, inv_one, one_mul, Nat.cast_zero,
        zero_mul, add_zero, harmonicReal_one, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        hm] at h10 ⊢; linarith
    exact ⟨X_ne_zero _, fun h ↦ by
      have h1 := isMultiHomogeneous_iff.mp h (Finsupp.single (0, 0) 1) (by simp) 0
      simp [Fin.sum_univ_two] at h1, hval, by linarith⟩
  · have h11 := height_ofPoint_rat2 ![1, 1] ![(1 : ℚ), 1] √2 (fun i ↦ by fin_cases i <;> rfl)
      (sqrt_nonneg _) (by decide) (by simp [Fin.sum_univ_two]; norm_num)
    have hback : ((ofPoint ![(1 : ℚ), 1]).smul (2 : ℚ)⁻¹).smul 2 = ofPoint ![(1 : ℚ), 1] :=
      ChowForm.ext rfl (by simp [smul, ← mul_assoc, ← map_mul])
    have hc0 : (ofPoint ![(1 : ℚ), 1]).poly.coeff (Finsupp.single (0, 0) 1) = 1 := by
      simp [ofPoint, Fin.sum_univ_two, coeff_X, Finsupp.single_eq_single_iff]
    have hI : (ofPoint ![(1 : ℚ), 1]).IsIntegral := fun α ↦ ⟨_, ((show (ofPoint ![(1 : ℚ), 1]).poly
      = MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (X (0, 0) + X (0, 1)) by
        simp [ofPoint, Fin.sum_univ_two]) ▸ coeff_map (algebraMap (𝓞 ℚ) ℚ) _ α).symm⟩
    refine ⟨fun h ↦ by
        obtain ⟨a, ha⟩ := h (Finsupp.single (0, 0) 1)
        have : (2 : ℤ) * Rat.ringOfIntegersEquiv a = 1 := by exact_mod_cast
          (show (2 : ℚ) * (Rat.ringOfIntegersEquiv a : ℚ) = 1 by
            rw [show ((Rat.ringOfIntegersEquiv a : ℤ) : ℚ) = a by simp,
              RingOfIntegers.coe_eq_algebraMap, ha]; simp [smul, coeff_C_mul, hc0])
        omega, by rw [hback]; exact hI, by
        rw [hback]; exact fun v ↦ le_antisymm
          ((isIntegral_iff_forall_finitePlaceNorm_le_one _).mp hI v) (by
            simpa [hc0] using (finitePlaceNorm_basic v 1 (ofPoint ![(1 : ℚ), 1])
              (Finsupp.single (0, 0) 1) le_rfl).2.1),
      by rw [fubiniStudyChowHeight_smul (by norm_num) h11.1.1, h11.2], by rw [hback]; exact h11.2⟩
end ChowForm
end PaperLib.AlgebraicGeometry.Arithmetic.Arakelov
