module

public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.PachSharir
public import PaperLib.AlgebraicGeometry.Variety.AffineBezout
public import PaperLib.AlgebraicGeometry.Variety.AffineDimension
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import PaperLib.Geometry.RealAlgebraic.Dimension
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Algebra.MvPolynomial.Monad
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Complex
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Projection
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.Topology.ConnectedComponents

/-!
# Complex Plane Curves in Real Four-Space

Develops the realification of complex plane curves in $\mathbb{R}^4$, the complexification
$\mathbb{R}^4 \to \mathbb{C}^4$ in coordinates $(z_0, z_1, \bar{z}_0, \bar{z}_1)$, irreducibility
and real-trace dimension bounds for complex algebraic varieties, and the linear incidence bound for
complex plane curves contained in a real hypersurface under standard Lean axioms.
-/

public section
open AlgebraicGeometry Filter Finset MvPolynomial Set Topology
namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

/-! ### 1. Embedding `ℂ²` into `ℝ⁴` and Complexification `ℝ⁴ → ℂ⁴` -/
section RealificationAndComplexification
private lemma fin2_eta {α : Type*} (z : Fin 2 → α) : ![z 0, z 1] = z := by
  ext i; fin_cases i <;> rfl

private lemma comp_01 {α : Type*} (x : Fin 4 → α) : x ∘ (![0, 1] : Fin 2 → Fin 4) = ![x 0, x 1] :=
  _root_.funext fun i ↦ by fin_cases i <;> rfl

private lemma comp_23 {α : Type*} (x : Fin 4 → α) : x ∘ (![2, 3] : Fin 2 → Fin 4) = ![x 2, x 3] :=
  _root_.funext fun i ↦ by fin_cases i <;> rfl

private lemma star_comp_star {σ : Type*} (z : σ → ℂ) : star ∘ (star ∘ z) = z :=
  _root_.funext fun _ ↦ star_star _

private lemma eval_of_mem_zl {σ K : Type*} [Field K] {g : MvPolynomial σ K} {z : σ → K}
    (hz : z ∈ zeroLocus K (Ideal.span {g})) : eval z g = 0 := by
  rw [zeroLocus_span] at hz; simpa [aeval_eq_eval] using hz

private lemma mem_zl_of_eval {σ K : Type*} [Field K] {g : MvPolynomial σ K} {z : σ → K}
    (hz : eval z g = 0) : z ∈ zeroLocus K (Ideal.span {g}) := by
  rw [zeroLocus_span]; simpa [aeval_eq_eval] using hz

private lemma isPrime_span_sing {σ K : Type*} [Field K] {g : MvPolynomial σ K}
    (hg : Irreducible g) : (Ideal.span {g}).IsPrime :=
  (Ideal.span_singleton_prime hg.ne_zero).mpr (irreducible_iff_prime.mp hg)

private lemma isAff_zl {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) :
    IsAffineVariety ℂ (zeroLocus ℂ I) :=
  (isAffineVariety_def _).mpr (isClosed_affineZariski_zeroLocus _)

private lemma isIrred_zl {n : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} (hI : I.IsPrime) :
    @IsIrreducible (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) (zeroLocus ℂ I) := by
  rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal, IsPrime.vanishingIdeal_zeroLocus]
  exact hI

/-- Canonical equivalence identifying `ℂ²` with `ℝ⁴` via `(Re z₀, Im z₀, Re z₁, Im z₁)`. -/
@[expose] def c2ToR4 : (Fin 2 → ℂ) ≃ (Fin 4 → ℝ) where
  toFun z := ![(z 0).re, (z 0).im, (z 1).re, (z 1).im]
  invFun x := ![⟨x 0, x 1⟩, ⟨x 2, x 3⟩]
  left_inv z := by ext i; fin_cases i <;> exact Complex.ext rfl rfl
  right_inv x := by ext i; fin_cases i <;> rfl

/-- Definitional formula for `c2ToR4`. -/
theorem c2ToR4_def (z : Fin 2 → ℂ) :
    c2ToR4 z = ![(z 0).re, (z 0).im, (z 1).re, (z 1).im] := rfl

/-- Coordinatewise evaluation of `c2ToR4`. -/
@[simp, grind =] theorem c2ToR4_apply (z : Fin 2 → ℂ) :
    c2ToR4 z = ![(z 0).re, (z 0).im, (z 1).re, (z 1).im] := rfl

/-- Inverse equivalence `r4ToC2 : ℝ⁴ ≃ ℂ²`. -/
@[expose] def r4ToC2 : (Fin 4 → ℝ) ≃ (Fin 2 → ℂ) := c2ToR4.symm

/-- Definitional formula for `r4ToC2`. -/
theorem r4ToC2_def (x : Fin 4 → ℝ) : r4ToC2 x = ![⟨x 0, x 1⟩, ⟨x 2, x 3⟩] := rfl

/-- Coordinatewise evaluation of `r4ToC2`. -/
@[simp, grind =] theorem r4ToC2_apply (x : Fin 4 → ℝ) :
    r4ToC2 x = ![⟨x 0, x 1⟩, ⟨x 2, x 3⟩] := rfl

/-- Symm simplification between `c2ToR4` and `r4ToC2`. -/
@[simp] theorem c2ToR4_symm : c2ToR4.symm = r4ToC2 := rfl

/-- Symm simplification between `r4ToC2` and `c2ToR4`. -/
@[simp] theorem r4ToC2_symm : r4ToC2.symm = c2ToR4 := rfl

/-- Continuity of `c2ToR4`. -/
theorem continuous_c2ToR4 : Continuous c2ToR4 := continuous_pi fun i ↦ by
  fin_cases i <;> [exact Complex.continuous_re.comp (continuous_apply 0);
    exact Complex.continuous_im.comp (continuous_apply 0);
    exact Complex.continuous_re.comp (continuous_apply 1);
    exact Complex.continuous_im.comp (continuous_apply 1)]

/-- Continuity of `r4ToC2`. -/
theorem continuous_r4ToC2 : Continuous r4ToC2 := by
  rw [show (r4ToC2 : (Fin 4 → ℝ) → (Fin 2 → ℂ)) = fun x ↦
      ![(x 0 : ℂ) + (x 1 : ℂ) * Complex.I, (x 2 : ℂ) + (x 3 : ℂ) * Complex.I] from
    _root_.funext fun x ↦ _root_.funext fun i ↦ by
      fin_cases i <;> exact Complex.ext (by simp) (by simp)]
  refine continuous_pi fun i ↦ ?_; fin_cases i <;>
    exact (Complex.continuous_ofReal.comp (continuous_apply _)).add
      ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const)

/-- Homeomorphism identifying `ℂ²` with `ℝ⁴`. -/
def c2ToR4Homeomorph : (Fin 2 → ℂ) ≃ₜ (Fin 4 → ℝ) where
  toEquiv := c2ToR4; continuous_toFun := continuous_c2ToR4; continuous_invFun := continuous_r4ToC2

/-- Underlying equivalence of `c2ToR4Homeomorph`. -/
theorem c2ToR4Homeomorph_toEquiv : c2ToR4Homeomorph.toEquiv = c2ToR4 := by
  unfold c2ToR4Homeomorph; rfl

/-- Evaluation of `c2ToR4Homeomorph`. -/
@[simp, grind =] theorem c2ToR4Homeomorph_apply (z : Fin 2 → ℂ) :
    c2ToR4Homeomorph z = c2ToR4 z := by unfold c2ToR4Homeomorph; rfl

/-- Coefficientwise complex conjugation on multivariate complex polynomials. -/
noncomputable def conjPoly {σ : Type*} (g : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  g.map (starRingEnd ℂ)

/-- Definitional formula for `conjPoly`. -/
theorem conjPoly_def {σ : Type*} (g : MvPolynomial σ ℂ) :
    conjPoly g = g.map (starRingEnd ℂ) := by unfold conjPoly; rfl

/-- `conjPoly` is an involution. -/
@[simp] theorem conjPoly_conjPoly {σ : Type*} (g : MvPolynomial σ ℂ) :
    conjPoly (conjPoly g) = g := by
  rw [conjPoly_def, conjPoly_def, MvPolynomial.map_map,
    show (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ from by ext x; simp,
    MvPolynomial.map_id]

/-- `conjPoly` preserves multiplication. -/
@[simp] theorem conjPoly_mul {σ : Type*} (a b : MvPolynomial σ ℂ) :
    conjPoly (a * b) = conjPoly a * conjPoly b := by simp only [conjPoly_def, map_mul]

private noncomputable def conjPolyEquiv {σ : Type*} : MvPolynomial σ ℂ ≃+* MvPolynomial σ ℂ where
  toFun := conjPoly; invFun := conjPoly; left_inv := conjPoly_conjPoly
  right_inv := conjPoly_conjPoly; map_mul' := conjPoly_mul
  map_add' a b := by simp only [conjPoly_def, map_add]

/-- Evaluation of `conjPoly g` at `z` equals the conjugate of `eval (star ∘ z) g`. -/
@[simp, grind =] theorem eval_conjPoly {σ : Type*} (g : MvPolynomial σ ℂ) (z : σ → ℂ) :
    eval z (conjPoly g) = star (eval (star ∘ z) g) := by
  rw [conjPoly_def, eval_map]
  have h := hom_eval₂ g (RingHom.id ℂ) (starRingEnd ℂ) (star ∘ z)
  rw [show (fun x ↦ (starRingEnd ℂ) ((star ∘ z) x)) = z from _root_.funext fun x ↦ by simp] at h
  simpa using h.symm

private lemma eval_conjPoly_star {g : MvPolynomial (Fin 2) ℂ} {z : Fin 2 → ℂ}
    (hz : eval z g = 0) : eval ![star (z 0), star (z 1)] (conjPoly g) = 0 := by
  rw [show (![star (z 0), star (z 1)] : Fin 2 → ℂ) = star ∘ z from
    _root_.funext fun i ↦ by fin_cases i <;> rfl, eval_conjPoly, star_comp_star, hz, star_zero]

/-- `conjPoly` preserves total degree. -/
@[simp] theorem totalDegree_conjPoly {σ : Type*} (g : MvPolynomial σ ℂ) :
    (conjPoly g).totalDegree = g.totalDegree := by
  rw [conjPoly_def, totalDegree, support_map_of_injective g (starRingEnd ℂ).injective, totalDegree]

/-- `conjPoly` preserves units. -/
@[simp] theorem isUnit_conjPoly_iff {σ : Type*} {g : MvPolynomial σ ℂ} :
    IsUnit (conjPoly g) ↔ IsUnit g :=
  MulEquiv.isUnit_map (conjPolyEquiv (σ := σ))

/-- `conjPoly` preserves irreducibility. -/
theorem irreducible_conjPoly_iff {σ : Type*} {g : MvPolynomial σ ℂ} :
    Irreducible (conjPoly g) ↔ Irreducible g :=
  let h : ∀ p : MvPolynomial σ ℂ, Irreducible p → Irreducible (conjPoly p) := fun p hp ↦
    ⟨fun hu ↦ hp.not_isUnit (isUnit_conjPoly_iff.mp hu), fun a b hab ↦
      (hp.isUnit_or_isUnit (by rw [← conjPoly_conjPoly p, hab, conjPoly_mul])).imp
        isUnit_conjPoly_iff.mp isUnit_conjPoly_iff.mp⟩
  ⟨fun hg ↦ by have h' := h (conjPoly g) hg; rwa [conjPoly_conjPoly] at h', h g⟩

private noncomputable def mapCR {σ : Type*} (φ : ℂ → ℝ) (f : MvPolynomial σ ℂ) :
    MvPolynomial σ ℝ :=
  ∑ s ∈ f.support, monomial s (φ (f.coeff s))

private lemma coeff_mapCR {σ : Type*} {φ : ℂ → ℝ} (h0 : φ 0 = 0) (f : MvPolynomial σ ℂ)
    (m : σ →₀ ℕ) : (mapCR φ f).coeff m = φ (f.coeff m) := by
  classical
  rw [mapCR, coeff_sum]; simp only [coeff_monomial, sum_ite_eq']
  split_ifs with hm <;> [rfl; rw [notMem_support_iff.mp hm, h0]]

private lemma totalDegree_mapCR_le {σ : Type*} (φ : ℂ → ℝ) (f : MvPolynomial σ ℂ) :
    (mapCR φ f).totalDegree ≤ f.totalDegree :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ hs ↦
    (totalDegree_monomial_le _ _).trans (le_totalDegree hs))

private lemma eval_mapCR_re_im {σ : Type*} (f : MvPolynomial σ ℂ) (x : σ → ℝ) :
    eval x (mapCR Complex.re f) = (eval (fun i ↦ (x i : ℂ)) f).re ∧
      eval x (mapCR Complex.im f) = (eval (fun i ↦ (x i : ℂ)) f).im := by
  have hdec : f = (mapCR Complex.re f).map (algebraMap ℝ ℂ) +
      C Complex.I * (mapCR Complex.im f).map (algebraMap ℝ ℂ) := by
    ext m; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_map, coeff_C_mul,
      coeff_mapCR Complex.zero_re, coeff_mapCR Complex.zero_im]
    exact Complex.ext (by simp) (by simp)
  have hhom (p : MvPolynomial σ ℝ) :
      eval (fun i ↦ (x i : ℂ)) (p.map (algebraMap ℝ ℂ)) = ((eval x p : ℝ) : ℂ) := by
    rw [eval_map]; exact (hom_eval₂ p (RingHom.id ℝ) _ x).symm
  have hev : eval (fun i ↦ (x i : ℂ)) f = ((eval x (mapCR Complex.re f) : ℝ) : ℂ) +
      Complex.I * ((eval x (mapCR Complex.im f) : ℝ) : ℂ) := by
    conv_lhs => rw [hdec]; simp only [map_add, map_mul, eval_C, hhom]
  rw [hev]; exact ⟨by simp, by simp⟩

private noncomputable def substC2ToR4 : Fin 2 → MvPolynomial (Fin 4) ℂ :=
  ![X 0 + C Complex.I * X 1, X 2 + C Complex.I * X 3]

/-- Real algebraic pair `(rePoly, imPoly)` in `ℝ⁴` cutting out `c2ToR4 '' zeroLocus ℂ {g}`. -/
noncomputable def complexCurveToR4Variety (g : MvPolynomial (Fin 2) ℂ) :
    Fin 2 → MvPolynomial (Fin 4) ℝ :=
  let G := bind₁ substC2ToR4 g; ![mapCR Complex.re G, mapCR Complex.im G]

private lemma eval_complexCurveToR4Variety_aux (g : MvPolynomial (Fin 2) ℂ) (x : Fin 4 → ℝ) :
    eval x (complexCurveToR4Variety g 0) = (eval (r4ToC2 x) g).re ∧
      eval x (complexCurveToR4Variety g 1) = (eval (r4ToC2 x) g).im := by
  have hev : eval (fun j ↦ (x j : ℂ)) (bind₁ substC2ToR4 g) = eval (r4ToC2 x) g := by
    rw [← aeval_eq_eval, aeval_bind₁,
      show (fun i ↦ aeval (fun j ↦ (x j : ℂ)) (substC2ToR4 i)) = r4ToC2 x from
        _root_.funext fun i ↦ by fin_cases i <;> simp [substC2ToR4, r4ToC2_apply, Complex.ext_iff],
      aeval_eq_eval]
  simpa only [hev, complexCurveToR4Variety, Matrix.cons_val_zero, Matrix.cons_val_one] using
    eval_mapCR_re_im (bind₁ substC2ToR4 g) x

/-- Evaluation of coordinate `0` of `complexCurveToR4Variety g` gives the real part of `g`. -/
@[simp, grind =] theorem eval_complexCurveToR4Variety_zero (g : MvPolynomial (Fin 2) ℂ)
    (x : Fin 4 → ℝ) : eval x (complexCurveToR4Variety g 0) = (eval (r4ToC2 x) g).re :=
  (eval_complexCurveToR4Variety_aux g x).1

/-- Evaluation of coordinate `1` of `complexCurveToR4Variety g` gives the imaginary part of `g`. -/
@[simp, grind =] theorem eval_complexCurveToR4Variety_one (g : MvPolynomial (Fin 2) ℂ)
    (x : Fin 4 → ℝ) : eval x (complexCurveToR4Variety g 1) = (eval (r4ToC2 x) g).im :=
  (eval_complexCurveToR4Variety_aux g x).2

/-- Each defining real polynomial of `complexCurveToR4Variety g` has total degree at most
`g.totalDegree`. -/
theorem totalDegree_complexCurveToR4Variety_le (g : MvPolynomial (Fin 2) ℂ) (i : Fin 2) :
    (complexCurveToR4Variety g i).totalDegree ≤ g.totalDegree := by
  have hsub : ∀ j : Fin 2, (substC2ToR4 j).totalDegree ≤ 1 := fun j ↦ by
    fin_cases j <;> exact (totalDegree_add _ _).trans (max_le (totalDegree_X _).le
      ((totalDegree_mul _ _).trans (by simp only [totalDegree_C, totalDegree_X, zero_add,
        le_refl])))
  have hG : (bind₁ substC2ToR4 g).totalDegree ≤ g.totalDegree := by
    simpa only [mul_one] using totalDegree_bind₁_le hsub g
  rw [complexCurveToR4Variety]; fin_cases i <;> exact (totalDegree_mapCR_le _ _).trans hG

/-- A point `x : ℝ⁴` belongs to `c2ToR4 '' zeroLocus ℂ {g}` if and only if it lies in the real
affine zero locus of `complexCurveToR4Variety g`. -/
theorem mem_zeroLocus_c2ToR4_iff (g : MvPolynomial (Fin 2) ℂ) (x : Fin 4 → ℝ) :
    x ∈ c2ToR4 '' zeroLocus ℂ (Ideal.span {g}) ↔
      x ∈ TauCeti.affineZeroLocus (complexCurveToR4Variety g) := by
  have hleft : x ∈ c2ToR4 '' zeroLocus ℂ (Ideal.span {g}) ↔ eval (r4ToC2 x) g = 0 :=
    ⟨fun ⟨z, hz, hzx⟩ ↦ by
      rw [← hzx, ← c2ToR4_symm, c2ToR4.symm_apply_apply]; exact eval_of_mem_zl hz,
     fun h0 ↦ ⟨r4ToC2 x, mem_zl_of_eval h0, c2ToR4.apply_symm_apply x⟩⟩
  rw [hleft, TauCeti.mem_affineZeroLocus, Fin.forall_fin_two,
    eval_complexCurveToR4Variety_zero, eval_complexCurveToR4Variety_one]
  exact ⟨fun h0 ↦ ⟨by rw [h0]; rfl, by rw [h0]; rfl⟩, fun ⟨hre, him⟩ ↦ Complex.ext hre him⟩

private noncomputable def substR4ToC4 : Fin 4 → MvPolynomial (Fin 4) ℂ :=
  ![C (1 / 2 : ℂ) * (X 0 + X 2), C (-(Complex.I / 2)) * (X 0 - X 2),
    C (1 / 2 : ℂ) * (X 1 + X 3), C (-(Complex.I / 2)) * (X 1 - X 3)]

private noncomputable def substC4ToR4 : Fin 4 → MvPolynomial (Fin 4) ℂ :=
  ![X 0 + C Complex.I * X 1, X 2 + C Complex.I * X 3,
    X 0 - C Complex.I * X 1, X 2 - C Complex.I * X 3]

/-- Complexification of a real polynomial `Q ∈ ℝ[X₀, X₁, X₂, X₃]` into `ℂ[U₀, U₁, V₀, V₁]`. -/
noncomputable def r4PolyToC4Poly (Q : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℂ :=
  bind₁ substR4ToC4 (Q.map (algebraMap ℝ ℂ))

/-- Definitional formula for `r4PolyToC4Poly`. -/
theorem r4PolyToC4Poly_def (Q : MvPolynomial (Fin 4) ℝ) :
    r4PolyToC4Poly Q = bind₁
      ![C (1 / 2 : ℂ) * (X 0 + X 2), C (-(Complex.I / 2)) * (X 0 - X 2),
        C (1 / 2 : ℂ) * (X 1 + X 3), C (-(Complex.I / 2)) * (X 1 - X 3)]
      (Q.map (algebraMap ℝ ℂ)) := by unfold r4PolyToC4Poly substR4ToC4; rfl

/-- Complexification does not increase total degree. -/
theorem totalDegree_r4PolyToC4Poly_le (Q : MvPolynomial (Fin 4) ℝ) :
    (r4PolyToC4Poly Q).totalDegree ≤ Q.totalDegree := by
  have hsub : ∀ i : Fin 4, (substR4ToC4 i).totalDegree ≤ 1 := fun i ↦ by
    fin_cases i <;> exact (totalDegree_mul _ _).trans (by
      simp [(totalDegree_add _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le),
        (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)])
  have hdeg : (Q.map (algebraMap ℝ ℂ)).totalDegree = Q.totalDegree := by
    rw [totalDegree, support_map_of_injective Q (algebraMap ℝ ℂ).injective, totalDegree]
  rw [r4PolyToC4Poly]
  have hbind := totalDegree_bind₁_le hsub (Q.map (algebraMap ℝ ℂ))
  rwa [hdeg, mul_one] at hbind

private noncomputable def c4ToR4AlgEquiv : MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  AlgEquiv.ofAlgHom (aeval substR4ToC4) (aeval substC4ToR4)
    (algHom_ext fun i ↦ MvPolynomial.funext fun x ↦ by
      simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, AlgHom.id_apply, ← aeval_eq_eval]
      fin_cases i <;> (apply Complex.ext <;> simp [substC4ToR4, substR4ToC4] <;> ring))
    (algHom_ext fun i ↦ MvPolynomial.funext fun x ↦ by
      simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, AlgHom.id_apply, ← aeval_eq_eval]
      fin_cases i <;> (apply Complex.ext <;> simp [substC4ToR4, substR4ToC4] <;> ring))

private lemma r4PolyToC4Poly_eq_algEquiv (Q : MvPolynomial (Fin 4) ℝ) :
    r4PolyToC4Poly Q = c4ToR4AlgEquiv (Q.map (algebraMap ℝ ℂ)) := by
  rw [r4PolyToC4Poly, c4ToR4AlgEquiv]; change bind₁ substR4ToC4 _ = aeval substR4ToC4 _
  rw [aeval_eq_bind₁]

/-- Complexification sends nonzero real polynomials to nonzero complex polynomials. -/
theorem r4PolyToC4Poly_ne_zero {Q : MvPolynomial (Fin 4) ℝ} (hQ : Q ≠ 0) :
    r4PolyToC4Poly Q ≠ 0 := by
  have hmap : Q.map (algebraMap ℝ ℂ) ≠ 0 :=
    fun h0 ↦ hQ (map_injective _ (algebraMap ℝ ℂ).injective (by simpa using h0))
  rw [r4PolyToC4Poly_eq_algEquiv]
  exact fun h0 ↦ hmap (c4ToR4AlgEquiv.injective (by simpa using h0))

/-- Evaluation of `r4PolyToC4Poly Q` at `(z₀, z₁, star z₀, star z₁)` equals
`eval (c2ToR4 ![z₀, z₁]) Q`. -/
theorem eval_r4PolyToC4Poly (Q : MvPolynomial (Fin 4) ℝ) (z₀ z₁ : ℂ) :
    eval ![z₀, z₁, star z₀, star z₁] (r4PolyToC4Poly Q) = (eval (c2ToR4 ![z₀, z₁]) Q : ℂ) := by
  have hsub : (fun i : Fin 4 ↦ aeval ![z₀, z₁, star z₀, star z₁] (substR4ToC4 i)) =
      fun i : Fin 4 ↦ (c2ToR4 ![z₀, z₁] i : ℂ) := by
    ext i; fin_cases i <;> apply Complex.ext <;> simp [substR4ToC4, c2ToR4_apply] <;> ring
  rw [r4PolyToC4Poly, ← aeval_eq_eval]
  change (aeval ![z₀, z₁, star z₀, star z₁]) (bind₁ substR4ToC4 (Q.map (algebraMap ℝ ℂ))) = _
  rw [aeval_bind₁, hsub, aeval_eq_eval, eval_map]
  exact (hom_eval₂ Q (RingHom.id ℝ) (algebraMap ℝ ℂ) (c2ToR4 ![z₀, z₁])).symm

/-- The image of a complex plane curve `zeroLocus ℂ {g}` under `c2ToR4` is semialgebraic in
`ℝ⁴`. -/
theorem isSemialgebraic_c2ToR4_zeroLocus (g : MvPolynomial (Fin 2) ℂ) :
    TauCeti.IsSemialgebraic (c2ToR4 '' zeroLocus ℂ (Ideal.span {g})) := by
  rw [show c2ToR4 '' zeroLocus ℂ (Ideal.span {g}) =
    {x : Fin 4 → ℝ | eval x (complexCurveToR4Variety g 0) = 0} ∩
      {x : Fin 4 → ℝ | eval x (complexCurveToR4Variety g 1) = 0} from by
    ext x; rw [mem_zeroLocus_c2ToR4_iff, TauCeti.mem_affineZeroLocus, Fin.forall_fin_two]; rfl]
  exact (TauCeti.isSemialgebraic_eval_eq_zero _).inter (TauCeti.isSemialgebraic_eval_eq_zero _)
end RealificationAndComplexification

/-! ### 2. Real-Trace Dimension Bounds and Complex Curves in a Real Hypersurface -/
section RealTraceAndCurvesInHypersurface
private lemma mvPolynomial_eq_zero_of_eval_ofReal_eq_zero_open {k : ℕ} {U : Set (Fin k → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) {f : MvPolynomial (Fin k) ℂ}
    (hf : ∀ y ∈ U, eval (fun j ↦ (y j : ℂ)) f = 0) : f = 0 := by
  obtain ⟨y₀, hy₀⟩ := hne; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y₀ hy₀
  refine funext_set (fun i ↦ Complex.ofReal '' Ioo (y₀ i - r) (y₀ i + r))
    (fun i ↦ (Ioo_infinite (by linarith)).image Complex.ofReal_injective.injOn) fun z hz ↦ ?_
  choose y hy_mem hy_eq using fun i ↦ hz i (mem_univ i)
  have hyU : y ∈ U := hball ((dist_pi_lt_iff hr).mpr fun i ↦ by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hy_mem i).1], by linarith [(hy_mem i).2]⟩)
  rw [show z = fun i ↦ (y i : ℂ) from funext fun i ↦ (hy_eq i).symm, hf y hyU, map_zero]

private lemma isSemialgebraic_realTrace {n : ℕ} {V : Set (Fin n → ℂ)} (hV : IsAffineVariety ℂ V) :
    TauCeti.IsSemialgebraic {x : Fin n → ℝ | (fun i ↦ (x i : ℂ)) ∈ V} := by
  classical
  obtain ⟨S, rfl⟩ := isAffineVariety_iff_exists_finset_zeroLocus.mp hV
  clear hV
  rw [show {x : Fin n → ℝ | (fun i ↦ (x i : ℂ)) ∈
      zeroLocus ℂ (Ideal.span (S : Set (MvPolynomial (Fin n) ℂ)))} =
      ⋂ p ∈ S, {x : Fin n → ℝ | eval (fun i ↦ (x i : ℂ)) p = 0} from by
    ext x; simp [zeroLocus_span, aeval_eq_eval]]
  induction S using Finset.induction_on with
  | empty => simp [TauCeti.isSemialgebraic_univ]
  | insert p s _ ih =>
    rw [set_biInter_insert]; exact (TauCeti.isSemialgebraic_setOf_eval_ofReal_eq_zero p).inter ih

private lemma semialgebraicDim_realTrace_le_varietyDim_of_isIrreducible {n : ℕ}
    {W : Set (Fin n → ℂ)} (hW : IsAffineVariety ℂ W)
    (hW_irr : @IsIrreducible (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) W) :
    TauCeti.semialgebraicDim {x : Fin n → ℝ | (fun i ↦ (x i : ℂ)) ∈ W} ≤
      (varietyDim ℂ W : WithBot ℕ∞) := by
  let R_W : Set (Fin n → ℝ) := {x : Fin n → ℝ | (fun i ↦ (x i : ℂ)) ∈ W}
  rcases R_W.eq_empty_or_nonempty with hemp | hne
  · change TauCeti.semialgebraicDim R_W ≤ _; rw [hemp, TauCeti.semialgebraicDim_empty]; exact bot_le
  obtain ⟨k, _, hdim_k⟩ := TauCeti.exists_natCast_eq_semialgebraicDim hne
  obtain ⟨ι, _, y₀, hy₀⟩ := (isSemialgebraic_realTrace hW).natCast_le_semialgebraicDim_iff.mp
    (hdim_k ▸ le_rfl : ((k : ℕ) : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim R_W)
  let I := vanishingIdeal ℂ W
  have _ : I.IsPrime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.mp hW_irr
  let A := MvPolynomial (Fin n) ℂ ⧸ I
  have _ : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I).mpr ‹I.IsPrime›
  let φ : MvPolynomial (Fin k) ℂ →ₐ[ℂ] A := (Ideal.Quotient.mkₐ ℂ I).comp (rename (R := ℂ) ι)
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun f hf ↦ by
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hf
    refine mvPolynomial_eq_zero_of_eval_ofReal_eq_zero_open isOpen_interior ⟨y₀, hy₀⟩ fun y hy ↦ ?_
    obtain ⟨x, hxW, rfl⟩ := interior_subset hy
    change eval ((fun i ↦ (x i : ℂ)) ∘ ι) f = 0; rw [← eval_rename]
    simpa [aeval_eq_eval] using hf _ hxW
  have _ := Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ I)
  have hkrull_le : ringKrullDim (MvPolynomial (Fin k) ℂ) ≤ ringKrullDim A := by
    rw [TauCeti.ringKrullDim_eq_toNat_trdeg ℂ (MvPolynomial (Fin k) ℂ),
      TauCeti.ringKrullDim_eq_toNat_trdeg ℂ A]
    exact_mod_cast Cardinal.toNat_le_toNat (trdeg_le_of_injective φ hφ_inj)
      (trdeg_lt_aleph0_of_finiteType (R := ℂ) (S := A))
  rw [ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_fin, ringKrullDim_quotient_eq_idealDim ‹I.IsPrime›.ne_top, ← varietyDim_def]
    at hkrull_le
  exact hdim_k ▸ hkrull_le

private lemma semialgebraicDim_realTrace_le_of_finset_cover {n k : ℕ} {V : Set (Fin n → ℂ)}
    (hV : IsAffineVariety ℂ V)
    (hcomp_dim : ∀ W ∈ affineZariskiIrreducibleComponents V, varietyDim ℂ W ≤ k) :
    TauCeti.semialgebraicDim {x : Fin n → ℝ | (fun i ↦ (x i : ℂ)) ∈ V} ≤ (k : WithBot ℕ∞) := by
  classical
  obtain ⟨hfin, hcomp, hcov⟩ := finite_affineZariskiIrreducibleComponents_of_isAffineVariety hV
  rw [show {x : Fin n → ℝ | (fun i ↦ (x i : ℂ)) ∈ V} =
      ⋃ W ∈ hfin.toFinset, {x : Fin n → ℝ | (fun i ↦ (x i : ℂ)) ∈ W} from by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, hfin.mem_toFinset]
    conv_lhs => rw [hcov]; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨W, hW, hx⟩ ↦ ⟨W, hW, hx⟩, fun ⟨W, hW, hx⟩ ↦ ⟨W, hW, hx⟩⟩]
  suffices h : ∀ s : Finset (Set (Fin n → ℂ)), s ⊆ hfin.toFinset →
      TauCeti.IsSemialgebraic (⋃ W ∈ s, {x : Fin n → ℝ | (fun i ↦ (x i : ℂ)) ∈ W}) ∧
        TauCeti.semialgebraicDim (⋃ W ∈ s, {x : Fin n → ℝ | (fun i ↦ (x i : ℂ)) ∈ W}) ≤
          (k : WithBot ℕ∞) from (h hfin.toFinset Finset.Subset.rfl).2
  intro s hs; induction s using Finset.induction_on with
  | empty => simp [TauCeti.isSemialgebraic_empty, TauCeti.semialgebraicDim_empty]
  | @insert W s _ ih =>
    have hW_mem := hfin.mem_toFinset.mp (hs (mem_insert_self W s))
    obtain ⟨hW_aff, hW_irr⟩ := hcomp W hW_mem
    obtain ⟨ih_sa, ih_dim⟩ := ih fun U hU ↦ hs (mem_insert_of_mem hU)
    have hW_sa := isSemialgebraic_realTrace hW_aff; rw [set_biUnion_insert]
    exact ⟨hW_sa.union ih_sa, (hW_sa.semialgebraicDim_union _).symm ▸ max_le
      ((semialgebraicDim_realTrace_le_varietyDim_of_isIrreducible hW_aff hW_irr).trans
        (Nat.cast_le.mpr (hcomp_dim W hW_mem))) ih_dim⟩

/-- For any `ℂ`-affine variety `V ⊆ ℂⁿ`, the real trace `{x : ℝⁿ | (x : ℂⁿ) ∈ V}` has
semialgebraic dimension at most `varietyDim ℂ V`. -/
theorem semialgebraicDim_realTrace_le_varietyDim {n : ℕ} {V : Set (Fin n → ℂ)}
    (hV : IsAffineVariety ℂ V) :
    TauCeti.semialgebraicDim {x : Fin n → ℝ | (fun i ↦ (x i : ℂ)) ∈ V} ≤
      (varietyDim ℂ V : WithBot ℕ∞) := by
  obtain ⟨_, hcomp, hcov⟩ := finite_affineZariskiIrreducibleComponents_of_isAffineVariety hV
  refine semialgebraicDim_realTrace_le_of_finset_cover hV fun W hW ↦ ?_
  obtain ⟨hW_aff, hW_irr⟩ := hcomp W hW
  have hW_sub : W ⊆ V := hcov ▸ subset_biUnion_of_mem (u := id) hW
  exact Nat.cast_le.mp <| by
    rw [← topologicalKrullDim_subspace_eq_varietyDim hW_aff hW_irr.1,
      ← topologicalKrullDim_subspace_eq_varietyDim hV (hW_irr.1.mono hW_sub)]
    exact @topologicalKrullDim_subspace_mono _ (affineZariskiTopology ℂ (Fin n)) W V hW_sub

private lemma isPrime_span_map_of_irreducible {D : Type*} [CommRing D] [IsDomain D] [Algebra ℂ D]
    {σ : Type*} {g : MvPolynomial σ ℂ} (hg : Irreducible g) :
    (Ideal.span {g.map (algebraMap ℂ D)}).IsPrime := by
  classical
  let L := FractionRing D
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap D L : D →ₗ[ℂ] L)
    (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective D L))
  let ret : MvPolynomial σ L → MvPolynomial σ D :=
    fun w ↦ ∑ m ∈ w.support, monomial m (π (w.coeff m))
  have hc_ret (w : MvPolynomial σ L) m : (ret w).coeff m = π (w.coeff m) := by
    dsimp only [ret]; rw [coeff_sum]; simp only [coeff_monomial, sum_ite_eq']
    split_ifs with hm <;> [rfl; rw [notMem_support_iff.mp hm, map_zero]]
  have hret_map (q : MvPolynomial σ D) : ret (q.map (algebraMap D L)) = q := by
    ext m; rw [hc_ret, coeff_map]; exact congrArg (fun f : D →ₗ[ℂ] D ↦ f (q.coeff m)) hπ
  have hret_mul (w : MvPolynomial σ L) :
      ret (g.map (algebraMap ℂ L) * w) = g.map (algebraMap ℂ D) * ret w := by
    ext m; rw [hc_ret, coeff_mul, coeff_mul, map_sum]; refine sum_congr rfl fun ab _ ↦ ?_
    rw [coeff_map, hc_ret, coeff_map, ← Algebra.smul_def (g.coeff ab.1), π.map_smul,
      Algebra.smul_def (g.coeff ab.1)]
  have hgL := irreducible_map_of_isAlgClosed (E := L) hg
  have ht : g.map (algebraMap ℂ L) = (g.map (algebraMap ℂ D)).map (algebraMap D L) := by
    rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq ℂ D L]
  have hne : g.map (algebraMap ℂ D) ≠ 0 := fun h0 ↦ hgL.ne_zero (by rw [ht, h0, map_zero])
  refine (Ideal.span_singleton_prime hne).mpr ⟨hne, fun hu ↦ hgL.not_isUnit (ht ▸
    hu.map (MvPolynomial.map (algebraMap D L))), fun a b ⟨q, hq⟩ ↦ ?_⟩
  have hdvdL : g.map (algebraMap ℂ L) ∣ a.map (algebraMap D L) * b.map (algebraMap D L) :=
    ⟨q.map (algebraMap D L), by
      simpa only [map_mul, MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq ℂ D L] using
        congrArg (MvPolynomial.map (algebraMap D L)) hq⟩
  have pull {x : MvPolynomial σ D} (hx : g.map (algebraMap ℂ L) ∣ x.map (algebraMap D L)) :
      g.map (algebraMap ℂ D) ∣ x :=
    let ⟨w, hw⟩ := hx; ⟨ret w, by have h := congrArg ret hw; rwa [hret_map, hret_mul] at h⟩
  exact ((irreducible_iff_prime.mp hgL).dvd_or_dvd hdvdL).imp pull pull

private noncomputable def eSum22 : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim ![0, 1] ![2, 3]; invFun := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private noncomputable def eUV :
    MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℂ) :=
  (renameEquiv ℂ eSum22.symm).trans (sumAlgEquiv ℂ (Fin 2) (Fin 2))

private lemma eUV_rename_fst (g : MvPolynomial (Fin 2) ℂ) :
    eUV (rename (![0, 1] : Fin 2 → Fin 4) g) = g.map C := by
  rw [eUV, AlgEquiv.trans_apply, renameEquiv_apply, rename_rename,
    show eSum22.symm ∘ (![0, 1] : Fin 2 → Fin 4) = Sum.inl from
      _root_.funext fun i ↦ by fin_cases i <;> rfl]
  exact DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl (R := ℂ) _ _) g

private lemma eUV_rename_snd (h : MvPolynomial (Fin 2) ℂ) :
    eUV (rename (![2, 3] : Fin 2 → Fin 4) h) = C h := by
  rw [eUV, AlgEquiv.trans_apply, renameEquiv_apply, rename_rename,
    show eSum22.symm ∘ (![2, 3] : Fin 2 → Fin 4) = Sum.inr from
      _root_.funext fun i ↦ by fin_cases i <;> rfl]
  exact DFunLike.congr_fun
    (sumAlgEquiv_comp_rename_inr (R := ℂ) (S₁ := Fin 2) (S₂ := Fin 2)) h

private lemma exists_root_of_irreducible {g : MvPolynomial (Fin 2) ℂ} (hg : Irreducible g) :
    ∃ z : Fin 2 → ℂ, eval z g = 0 := by
  have hp := isPrime_span_sing hg; by_contra hno; push Not at hno
  exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr <| by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (Ideal.span {g}),
      show zeroLocus ℂ (Ideal.span {g}) = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hno z (eval_of_mem_zl hz)]
    intro _ hx; exact False.elim hx)

private lemma isPrime_rename_fst_of_irreducible {g : MvPolynomial (Fin 2) ℂ} (hg : Irreducible g) :
    (Ideal.span {rename (![0, 1] : Fin 2 → Fin 4) g}).IsPrime := by
  have hpC := isPrime_span_map_of_irreducible (D := MvPolynomial (Fin 2) ℂ) hg
  rw [show Ideal.span {rename (![0, 1] : Fin 2 → Fin 4) g} =
      (Ideal.span {g.map C}).comap eUV.toAlgHom.toRingHom from le_antisymm
    (Ideal.span_le.mpr (singleton_subset_iff.mpr <| by
      change eUV (rename (![0, 1] : Fin 2 → Fin 4) g) ∈ Ideal.span {g.map C}
      rw [eUV_rename_fst]; exact Ideal.subset_span rfl))
    fun x hx ↦ let ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hx : eUV x ∈ Ideal.span {g.map C})
      Ideal.mem_span_singleton.mpr ⟨eUV.symm w, eUV.injective
        (by rw [map_mul, eUV.apply_symm_apply, eUV_rename_fst]; exact hw)⟩]
  exact Ideal.IsPrime.comap (K := Ideal.span {g.map C}) (hK := hpC) _

private lemma varietyDim_slice_singleton {n : ℕ} {V Z : Set (Fin n → ℂ)} (hV : IsAffineVariety ℂ V)
    (hVi : @IsIrreducible (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) V)
    (hd : 1 ≤ varietyDim ℂ V) {f : MvPolynomial (Fin n) ℂ}
    (hZi : @IsIrreducible (Fin n → ℂ) (affineZariskiTopology ℂ (Fin n)) Z)
    (hZ_eq : {x : Fin n → ℂ | aeval x f = 0} ∩ V = Z)
    (hne : Z.Nonempty) (hprop : {x : Fin n → ℂ | aeval x f = 0} ∩ V ≠ V) :
    varietyDim ℂ Z = varietyDim ℂ V - 1 := by
  have hs := variety_hypersurface_slice hV hVi hd (D := f.totalDegree) le_rfl (hZ_eq.symm ▸ hne)
    hprop
  have hm : Z ∈ affineZariskiIrreducibleComponents ({x : Fin n → ℂ | aeval x f = 0} ∩ V) := by
    rw [hZ_eq, affineZariskiIrreducibleComponents_of_isIrreducible hZi]; exact mem_singleton Z
  exact (hs.2.1 Z hm).2.2

/-- For any irreducible `g : MvPolynomial (Fin 2) ℂ`, the anti-diagonal complex surface
`Z = {(u₀, u₁, v₀, v₁) : g(u₀, u₁) = 0 ∧ (conjPoly g)(v₀, v₁) = 0} ⊆ ℂ⁴` is an irreducible
`ℂ`-affine variety of `varietyDim ℂ Z = 2`. -/
theorem complexCurve_antiDiag_isIrreducible {g : MvPolynomial (Fin 2) ℂ} (hg : Irreducible g) :
    let Z : Set (Fin 4 → ℂ) :=
      {uv : Fin 4 → ℂ | eval ![uv 0, uv 1] g = 0 ∧ eval ![uv 2, uv 3] (conjPoly g) = 0}
    IsAffineVariety ℂ Z ∧ @IsIrreducible (Fin 4 → ℂ) (affineZariskiTopology ℂ (Fin 4)) Z ∧
      varietyDim ℂ Z = 2 := by
  intro Z; let gU := rename (![0, 1] : Fin 2 → Fin 4) g
  let gV := rename (![2, 3] : Fin 2 → Fin 4) (conjPoly g)
  have hevU (uv : Fin 4 → ℂ) : aeval uv gU = eval ![uv 0, uv 1] g := by
    rw [aeval_eq_eval, eval_rename, comp_01]
  have hevV (uv : Fin 4 → ℂ) : aeval uv gV = eval ![uv 2, uv 3] (conjPoly g) := by
    rw [aeval_eq_eval, eval_rename, comp_23]
  have hZ_eq : Z = zeroLocus ℂ (Ideal.span {gU, gV}) := by
    ext uv
    simp only [Z, mem_ofPred_eq, mem_zeroLocus_iff, Ideal.mem_span_pair, forall_exists_index]
    refine ⟨fun ⟨hu, hv⟩ p a b hp ↦ ?_, fun hz ↦
      ⟨by simpa [hevU] using hz gU 1 0 (by simp), by simpa [hevV] using hz gV 0 1 (by simp)⟩⟩
    rw [← hp, map_add, map_mul, map_mul, hevU, hevV, hu, hv, mul_zero, mul_zero, add_zero]
  have hcg_irr := irreducible_conjPoly_iff.mpr hg
  let B := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {conjPoly g}
  have _ := isPrime_span_sing hcg_irr
  have _ : IsDomain B := (Ideal.Quotient.isDomain_iff_prime _).mpr ‹_›
  let mkB := Ideal.Quotient.mk (Ideal.span {conjPoly g})
  have _ := isPrime_span_map_of_irreducible (D := B) hg
  let φ : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℂ) →+* MvPolynomial (Fin 2) B :=
    MvPolynomial.map mkB
  have hφg : φ (g.map C) = g.map (algebraMap ℂ B) := by
    change (g.map C).map mkB = g.map (algebraMap ℂ B); rw [MvPolynomial.map_map]; rfl
  have hI0_prime : (Ideal.span {gU, gV}).IsPrime := by
    have hcomap_uv : (Ideal.span {g.map (algebraMap ℂ B)}).comap φ =
        Ideal.span {g.map C, C (conjPoly g)} := by
      refine le_antisymm (fun h hh ↦ ?_) (Ideal.span_le.mpr <| pair_subset_iff.mpr
        ⟨Ideal.mem_comap.mpr (by rw [hφg]; exact Ideal.subset_span rfl), Ideal.mem_comap.mpr <| by
          change (C (conjPoly g)).map mkB ∈ _
          rw [map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
          exact Submodule.zero_mem _⟩)
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hh : φ h ∈ Ideal.span {g.map (algebraMap ℂ B)})
      obtain ⟨w₀, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective w
      have hker : RingHom.ker φ = Ideal.span {C (conjPoly g)} := by
        change RingHom.ker (MvPolynomial.map mkB) = _; rw [ker_map mkB, RingHom.ker_eq_comap_bot]
        change Ideal.map C (RingHom.ker mkB) = _; rw [Ideal.mk_ker, Ideal.map_span, image_singleton]
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hker ▸ (RingHom.mem_ker.mpr
        (by rw [map_sub, map_mul, hw, hφg, sub_self]) : h - g.map C * w₀ ∈ RingHom.ker φ))
      exact Ideal.mem_span_pair.mpr ⟨w₀, q, by rw [← sub_add_cancel h (g.map C * w₀), hq]; ring⟩
    have hpull : Ideal.span {gU, gV} =
        ((Ideal.span {g.map (algebraMap ℂ B)}).comap φ).comap eUV.toAlgHom.toRingHom := by
      rw [hcomap_uv]; refine le_antisymm (Ideal.span_le.mpr <| pair_subset_iff.mpr
        ⟨Ideal.mem_comap.mpr (by
          dsimp [gU]; rw [eUV_rename_fst]; exact Ideal.subset_span (Or.inl rfl)),
         Ideal.mem_comap.mpr (by
          dsimp [gV]; rw [eUV_rename_snd]; exact Ideal.subset_span (Or.inr rfl))⟩)
        fun x hx ↦ ?_
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp
        (hx : eUV x ∈ Ideal.span {g.map C, C (conjPoly g)})
      exact Ideal.mem_span_pair.mpr ⟨eUV.symm a, eUV.symm b, eUV.injective (by
        dsimp only [gU, gV]; rw [map_add, map_mul, map_mul, eUV.apply_symm_apply,
          eUV.apply_symm_apply, eUV_rename_fst, eUV_rename_snd]; exact hab)⟩
    rw [hpull]
    have _ : ((Ideal.span {g.map (algebraMap ℂ B)}).comap φ).IsPrime := Ideal.IsPrime.comap φ
    exact Ideal.IsPrime.comap _
  let _ : TopologicalSpace (Fin 4 → ℂ) := affineZariskiTopology ℂ (Fin 4)
  have hZ_aff := hZ_eq ▸ isAff_zl (Ideal.span {gU, gV})
  have hZ_irr := hZ_eq ▸ isIrred_zl hI0_prime
  refine ⟨hZ_aff, hZ_irr, ?_⟩
  let V₁ := zeroLocus ℂ (Ideal.span {gU}); have hV1_aff := isAff_zl (Ideal.span {gU})
  have _ := isPrime_rename_fst_of_irreducible hg; have hV1_irr := isIrred_zl (I :=
    Ideal.span {gU}) ‹_›
  obtain ⟨z₀, hz₀⟩ := exists_root_of_irreducible hg
  have hz0_V1 (v : Fin 2 → ℂ) : ![z₀ 0, z₀ 1, v 0, v 1] ∈ V₁ := by
    dsimp only [V₁]; rw [zeroLocus_span]; intro p hp; rw [mem_singleton_iff.mp hp, hevU]
    change eval ![z₀ 0, z₀ 1] g = 0; rwa [fin2_eta]
  have hV1_dim : varietyDim ℂ V₁ = 3 := by
    have hdim4 : varietyDim ℂ (univ : Set (Fin 4 → ℂ)) = 4 := by simp
    have h1 := varietyDim_slice_singleton (Z := V₁) (f := gU)
      ((isAffineVariety_def _).mpr isClosed_univ)
      (by simpa using @isIrreducible_affineZariski_submodule ℂ (Fin 4) _ _ ⊤)
      (by omega) hV1_irr (by dsimp only [V₁]; ext x; simp [zeroLocus_span])
      ⟨![z₀ 0, z₀ 1, 0, 0], hz0_V1 0⟩ (fun heq ↦ hg.ne_zero <| MvPolynomial.funext fun z ↦ by
        have hm := (heq.symm ▸ mem_univ ![z 0, z 1, 0, 0]).1
        dsimp only [mem_ofPred_eq] at hm; rw [hevU] at hm
        change eval ![z 0, z 1] g = 0 at hm; rwa [fin2_eta] at hm)
    rw [hdim4] at h1; exact h1
  have hZ_ne_V1 : {x : Fin 4 → ℂ | aeval x gV = 0} ∩ V₁ ≠ V₁ := fun heq ↦ by
    obtain ⟨v, hv⟩ : ∃ v : Fin 2 → ℂ, eval v (conjPoly g) ≠ 0 := by
      by_contra hno; push Not at hno; exact hcg_irr.ne_zero (MvPolynomial.funext hno)
    have hm := (heq.symm ▸ hz0_V1 v).1; dsimp only [mem_ofPred_eq] at hm; rw [hevV] at hm
    change eval ![v 0, v 1] (conjPoly g) = 0 at hm; rw [fin2_eta] at hm; exact hv hm
  have hdim_eq := varietyDim_slice_singleton (V := V₁) (Z := Z) (f := gV) hV1_aff hV1_irr
    (by rw [hV1_dim]; omega) hZ_irr (by
      dsimp only [V₁]; ext uv
      simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, forall_eq,
        zeroLocus_span, hevU, hevV, Z, and_comm])
    ⟨![z₀ 0, z₀ 1, star (z₀ 0), star (z₀ 1)],
      by change eval ![z₀ 0, z₀ 1] g = 0; rwa [fin2_eta], eval_conjPoly_star hz₀⟩ hZ_ne_V1
  rw [hV1_dim] at hdim_eq; exact hdim_eq

private noncomputable def c4Ψ (w : Fin 4 → ℂ) (j : Fin 4) : ℂ := eval w (substC4ToR4 j)

private noncomputable def c4Φ (uv : Fin 4 → ℂ) (j : Fin 4) : ℂ := eval uv (substR4ToC4 j)

private lemma eval_c4ToR4_symm (p : MvPolynomial (Fin 4) ℂ) (w : Fin 4 → ℂ) :
    eval w (c4ToR4AlgEquiv.symm p) = eval (c4Ψ w) p := by
  change eval w (aeval substC4ToR4 p) = _; rw [← aeval_eq_eval]
  exact congrArg (fun φ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] ℂ ↦ φ p) (comp_aeval substC4ToR4 (aeval w))

private lemma eval_c4ToR4 (p : MvPolynomial (Fin 4) ℂ) (uv : Fin 4 → ℂ) :
    eval uv (c4ToR4AlgEquiv p) = eval (c4Φ uv) p := by
  change eval uv (aeval substR4ToC4 p) = _; rw [← aeval_eq_eval]
  exact congrArg (fun φ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] ℂ ↦ φ p) (comp_aeval substR4ToC4 (aeval uv))

private lemma c4Ψ_c4Φ (uv : Fin 4 → ℂ) : c4Ψ (c4Φ uv) = uv := _root_.funext fun j ↦ by
  have h1 := eval_c4ToR4 (c4ToR4AlgEquiv.symm (X j)) uv
  rw [c4ToR4AlgEquiv.apply_symm_apply, eval_c4ToR4_symm, eval_X, eval_X] at h1; exact h1.symm

private lemma antiDiag_realTrace_sub_and_dim {g : MvPolynomial (Fin 2) ℂ} (hg : Irreducible g) :
    let Z : Set (Fin 4 → ℂ) :=
      {uv : Fin 4 → ℂ | eval ![uv 0, uv 1] g = 0 ∧ eval ![uv 2, uv 3] (conjPoly g) = 0}
    let Z' : Set (Fin 4 → ℂ) := c4Ψ ⁻¹' Z
    IsAffineVariety ℂ Z' ∧ @IsIrreducible (Fin 4 → ℂ) (affineZariskiTopology ℂ (Fin 4)) Z' ∧
      varietyDim ℂ Z' = 2 ∧
      c2ToR4 '' zeroLocus ℂ (Ideal.span {g}) ⊆ {x : Fin 4 → ℝ | (fun i ↦ (x i : ℂ)) ∈ Z'} := by
  intro Z Z'; obtain ⟨hZ_aff, hZ_irr, hZ_dim⟩ := complexCurve_antiDiag_isIrreducible hg
  let I := vanishingIdeal ℂ Z
  have hI_prime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.mp hZ_irr
  have hZ_eq_I : zeroLocus ℂ I = Z := by
    have h := isClosed_affineZariski_iff_zariskiClosure.mp ((isAffineVariety_def Z).mp hZ_aff)
    rwa [zariskiClosure_apply] at h
  let I' := I.map c4ToR4AlgEquiv.symm.toRingEquiv.toRingHom
  have hcomap : I' = I.comap c4ToR4AlgEquiv.toRingEquiv.toRingHom := le_antisymm
    (fun p hp ↦ by
      rcases (Ideal.mem_map_iff_of_surjective _ c4ToR4AlgEquiv.symm.surjective).mp hp with
        ⟨q, hq, rfl⟩
      change c4ToR4AlgEquiv (c4ToR4AlgEquiv.symm q) ∈ I; simpa using hq)
    fun p hp ↦ (c4ToR4AlgEquiv.symm_apply_apply p) ▸ Ideal.mem_map_of_mem _ hp
  have hI'_prime : I'.IsPrime := hcomap ▸ Ideal.IsPrime.comap _
  have hZ'_eq : Z' = zeroLocus ℂ I' := by
    ext w; change c4Ψ w ∈ Z ↔ _; rw [← hZ_eq_I]; refine ⟨fun hw p hp ↦ ?_, fun hw p hp ↦ ?_⟩
    · rcases (Ideal.mem_map_iff_of_surjective _ c4ToR4AlgEquiv.symm.surjective).mp hp with
        ⟨q, hq, rfl⟩
      simpa [aeval_eq_eval, eval_c4ToR4_symm] using hw q hq
    · simpa [aeval_eq_eval, eval_c4ToR4_symm] using
        hw (c4ToR4AlgEquiv.symm p) (Ideal.mem_map_of_mem _ hp)
  let _ : TopologicalSpace (Fin 4 → ℂ) := affineZariskiTopology ℂ (Fin 4)
  let eQ : (MvPolynomial (Fin 4) ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial (Fin 4) ℂ ⧸ I') :=
    AlgEquiv.ofRingEquiv (f := Ideal.quotientEquiv I I' c4ToR4AlgEquiv.symm.toRingEquiv rfl)
      fun c ↦ by
        change Ideal.Quotient.mk I' (c4ToR4AlgEquiv.symm (C c)) = Ideal.Quotient.mk I' (C c)
        rw [← algebraMap_eq, c4ToR4AlgEquiv.symm.commutes]
  have _ : IsDomain (MvPolynomial (Fin 4) ℂ ⧸ I) :=
    (Ideal.Quotient.isDomain_iff_prime I).mpr hI_prime
  have _ : IsDomain (MvPolynomial (Fin 4) ℂ ⧸ I') :=
    (Ideal.Quotient.isDomain_iff_prime I').mpr hI'_prime
  have _ := Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ I)
  have _ := Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ I')
  refine ⟨hZ'_eq ▸ isAff_zl I', hZ'_eq ▸ isIrred_zl hI'_prime, ?_, ?_⟩
  · have hdim_eq : (varietyDim ℂ Z' : WithBot ℕ∞) = (varietyDim ℂ Z : WithBot ℕ∞) := by
      rw [varietyDim_def, varietyDim_def, hZ'_eq, ← hZ_eq_I,
        IsPrime.vanishingIdeal_zeroLocus (K := ℂ) I', IsPrime.vanishingIdeal_zeroLocus (K := ℂ) I,
        ← ringKrullDim_quotient_eq_idealDim hI'_prime.ne_top,
        ← ringKrullDim_quotient_eq_idealDim hI_prime.ne_top,
        TauCeti.ringKrullDim_eq_toNat_trdeg ℂ (MvPolynomial (Fin 4) ℂ ⧸ I'),
        TauCeti.ringKrullDim_eq_toNat_trdeg ℂ (MvPolynomial (Fin 4) ℂ ⧸ I), eQ.symm.trdeg_eq]
    rw [Nat.cast_injective hdim_eq, hZ_dim]
  · rintro _ ⟨z, hz, rfl⟩; change c4Ψ (fun i ↦ (c2ToR4 z i : ℂ)) ∈ Z
    rw [show c4Ψ (fun i ↦ (c2ToR4 z i : ℂ)) = ![z 0, z 1, star (z 0), star (z 1)] from
      _root_.funext fun j ↦ by
        fin_cases j <;> apply Complex.ext <;> simp [c4Ψ, substC4ToR4, c2ToR4_apply]]
    exact ⟨by change eval ![z 0, z 1] g = 0; rw [fin2_eta]; exact eval_of_mem_zl hz,
      eval_conjPoly_star (eval_of_mem_zl hz)⟩

/-- Every irreducible complex algebraic plane curve `γ ⊆ ℂ²` embeds via `c2ToR4` into `ℝ⁴` as a
semialgebraic set of dimension at most `2`. -/
theorem semialgebraicDim_complexCurve_le_two {d : ℕ} {γ : Set (Fin 2 → ℂ)}
    (hγ : IsIrredAlgebraicPlaneCurve ℂ d γ) : TauCeti.semialgebraicDim (c2ToR4 '' γ) ≤ 2 := by
  obtain ⟨g, hg_irr, _, rfl⟩ := hγ
  obtain ⟨hZ'_aff, _, hZ'_dim, hsub⟩ := antiDiag_realTrace_sub_and_dim hg_irr
  exact (TauCeti.semialgebraicDim_mono hsub).trans
    ((semialgebraicDim_realTrace_le_varietyDim hZ'_aff).trans_eq (by rw [hZ'_dim]; rfl))

private lemma two_le_semialgebraicDim_c2ToR4_zeroLocus {g : MvPolynomial (Fin 2) ℂ}
    (hg : Irreducible g) :
    (2 : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim (c2ToR4 '' zeroLocus ℂ (Ideal.span {g})) := by
  obtain ⟨k₀, hk₀_deg⟩ : ∃ k₀ : Fin 2, g.degreeOf k₀ ≠ 0 := by
    by_contra hno; push Not at hno
    refine hg.not_isUnit ((isUnit_iff_totalDegree_eq_zero hg.ne_zero).mpr <|
      Nat.eq_zero_of_le_zero <| Finset.sup_le fun m hm ↦ ?_)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    have h0 := (monomial_le_degreeOf 0 hm).trans_eq (hno 0)
    have h1 := (monomial_le_degreeOf 1 hm).trans_eq (hno 1); omega
  let e : Fin 2 ≃ Fin 2 := if k₀ = 0 then Equiv.refl _ else Equiv.swap 0 1
  have he0 : e 0 = k₀ := by fin_cases k₀ <;> rfl
  let g' := rename e.symm g; let P := finSuccEquiv ℂ 1 g'
  have hP_deg : P.natDegree ≠ 0 := by
    rw [natDegree_finSuccEquiv, show g'.degreeOf 0 = g.degreeOf k₀ by
      simpa [g', e.symm_apply_eq.mpr he0.symm] using
        degreeOf_rename_of_injective (p := g) e.symm.injective k₀]
    exact hk₀_deg
  let c := P.leadingCoeff
  have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ hP_deg (by simp [h0])
  let k₁ : Fin 2 := e 1; let ι : Fin 2 → Fin 4 := if k₁ = 0 then ![0, 1] else ![2, 3]
  have hι_inj : Function.Injective ι := by
    fin_cases k₀ <;> intro a b h <;> fin_cases a <;> fin_cases b <;> simp_all [ι, k₁, e]
  let U : Set (Fin 2 → ℝ) :=
    {u : Fin 2 → ℝ | eval (fun _ : Fin 1 ↦ (u 0 : ℂ) + (u 1 : ℂ) * Complex.I) c ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage <| (continuous_eval (p := c)).comp <|
    continuous_pi fun _ ↦ (Complex.continuous_ofReal.comp (continuous_apply 0)).add
      ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const)
  obtain ⟨a, ha⟩ : ∃ a : Fin 1 → ℂ, eval a c ≠ 0 := by
    by_contra hno; push Not at hno; exact hc_ne (MvPolynomial.funext hno)
  have hU_ne : U.Nonempty := ⟨![(a 0).re, (a 0).im], by
    have ha_eq : (fun _ : Fin 1 ↦ ((![(a 0).re, (a 0).im] 0 : ℝ) : ℂ) +
        ((![(a 0).re, (a 0).im] 1 : ℝ) : ℂ) * Complex.I) = a := by
      ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; exact Complex.ext (by simp) (by simp)
    change eval (fun _ : Fin 1 ↦ _) c ≠ 0; simpa only [ha_eq] using ha⟩
  have hU_sub : U ⊆ (fun x ↦ x ∘ ι) '' (c2ToR4 '' zeroLocus ℂ (Ideal.span {g})) := fun u hu ↦ by
    dsimp only [U, mem_ofPred_eq] at hu; let w : ℂ := (u 0 : ℂ) + (u 1 : ℂ) * Complex.I
    let Pw : Polynomial ℂ := P.map (eval (fun _ : Fin 1 ↦ w))
    have hPw_deg : Pw.degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_leadingCoeff_ne_zero (eval (fun _ : Fin 1 ↦ w))
        (by simpa [c] using hu)]
      intro h0; exact hP_deg (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le)
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_root Pw hPw_deg
    let z : Fin 2 → ℂ := fun j ↦ if j = k₀ then v else w
    have hgz : eval z g = 0 := by
      have hg'z : eval (Fin.cons v (fun _ : Fin 1 ↦ w)) g' = 0 := by
        rw [eval_eq_eval_mv_eval']; simpa [Pw, P, Polynomial.IsRoot] using hv
      rwa [show Fin.cons v (fun _ : Fin 1 ↦ w) = z ∘ e from _root_.funext fun j ↦ by
        fin_cases k₀ <;> fin_cases j <;> simp [e, z], ← eval_rename,
        show rename e g' = g by simp [g', rename_rename, Equiv.self_comp_symm]] at hg'z
    refine ⟨c2ToR4 z, ⟨z, mem_zl_of_eval hgz, rfl⟩, ?_⟩
    ext a; fin_cases k₀ <;> fin_cases a <;> simp [ι, k₁, e, c2ToR4_apply, z, w]
  obtain ⟨u, hu⟩ := hU_ne
  exact (isSemialgebraic_c2ToR4_zeroLocus g).natCast_le_semialgebraicDim_iff.mpr
    ⟨ι, hι_inj, u, interior_mono hU_sub (hU_open.interior_eq.symm ▸ hu)⟩

/-- Connected-component cell-crossing bound for any semialgebraic real affine zero locus
`TauCeti.affineZeroLocus f ⊆ ℝ^d` of dimension at most `k ≤ d`. -/
theorem ncard_connectedComponents_inter_ne_zero_le {d r e k D₁ : ℕ} (hk : k ≤ d)
    (f : Fin r → MvPolynomial (Fin d) ℝ) (hf : ∀ i, (f i).totalDegree ≤ e)
    (hdim : TauCeti.semialgebraicDim (TauCeti.affineZeroLocus f) ≤ (k : WithBot ℕ∞))
    (hD₁ : 1 ≤ D₁) (R : MvPolynomial (Fin d) ℝ) (hR : R.totalDegree ≤ D₁) :
    ({c : ConnectedComponents {y : Fin d → ℝ | eval y R ≠ 0} |
      ∃ y ∈ TauCeti.affineZeroLocus f, ∃ hy : eval y R ≠ 0,
        ConnectedComponents.mk ⟨y, hy⟩ = c}).ncard ≤
      2 * PaperLib.MvPolynomial.varietyPosComponentConst d e * D₁ ^ k := by
  have hsa : TauCeti.IsSemialgebraic (TauCeti.affineZeroLocus f) := by
    rw [show TauCeti.affineZeroLocus f = ⋂ i, {x : Fin d → ℝ | eval x (f i) = 0} from
      Set.ext fun x ↦ by simp [TauCeti.mem_affineZeroLocus]]
    exact TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.isSemialgebraic_eval_eq_zero (f i)
  let S_ne := TauCeti.affineZeroLocus f ∩ {x : Fin d → ℝ | eval x R ≠ 0}
  have _ : Finite (ConnectedComponents ↥S_ne) :=
    (finite_range_iff (fun C D hCD ↦ (Quotient.out_eq' C).symm.trans
      (((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        (Quotient.out C).2 (Quotient.out D).2).mpr hCD).trans (Quotient.out_eq' D)))).mp <|
      (hsa.inter (TauCeti.isSemialgebraic_eval_ne_zero R)).finite_image_connectedComponentIn.subset
        (by rintro _ ⟨C, rfl⟩; exact ⟨(Quotient.out C).1, (Quotient.out C).2, rfl⟩)
  let φ := (ConnectedComponents.continuous_coe.comp
    (Continuous.subtype_mk continuous_subtype_val _ : Continuous fun x : ↥S_ne ↦
      (⟨x.1, x.2.2⟩ : {y : Fin d → ℝ | eval y R ≠ 0}))).connectedComponentsLift
  have hsub : {c | ∃ y ∈ TauCeti.affineZeroLocus f, ∃ hy : eval y R ≠ 0,
      ConnectedComponents.mk ⟨y, hy⟩ = c} ⊆ range φ := fun c ⟨y, hyV, hyR, hmk⟩ ↦
    ⟨ConnectedComponents.mk ⟨y, hyV, hyR⟩, by simpa [φ] using hmk⟩
  calc ({c | ∃ y ∈ TauCeti.affineZeroLocus f, ∃ hy : eval y R ≠ 0,
        ConnectedComponents.mk ⟨y, hy⟩ = c}).ncard
      ≤ (range φ).ncard := ncard_le_ncard hsub (finite_range φ)
    _ ≤ Nat.card (ConnectedComponents ↥S_ne) := by
        rw [← image_univ, ← ncard_univ (ConnectedComponents ↥S_ne)]
        exact ncard_image_le finite_univ
    _ ≤ 2 * PaperLib.MvPolynomial.varietyPosComponentConst d e * D₁ ^ k :=
        PaperLib.MvPolynomial.card_connectedComponents_affineZeroLocus_inter_ne_zero_le
          hk f hf hdim hD₁ R hR

/-- Connected-component cell-crossing bound for a complex plane curve embedded in `ℝ⁴`. -/
theorem ncard_connectedComponents_complexCurve_inter_ne_zero_le
    {d D : ℕ} (hD : 1 ≤ D) {γ : Set (Fin 2 → ℂ)} (hγ : IsIrredAlgebraicPlaneCurve ℂ d γ)
    (Q : MvPolynomial (Fin 4) ℝ) (hQ : Q.totalDegree ≤ D) :
    ({c : ConnectedComponents {y : Fin 4 → ℝ | eval y Q ≠ 0} |
      ∃ y ∈ c2ToR4 '' γ, ∃ hy : eval y Q ≠ 0, ConnectedComponents.mk ⟨y, hy⟩ = c}).ncard ≤
      2 * PaperLib.MvPolynomial.varietyPosComponentConst 4 d * D ^ 2 := by
  have hdim := semialgebraicDim_complexCurve_le_two hγ
  obtain ⟨g, _, hg_deg, rfl⟩ := hγ
  have hV_eq : c2ToR4 '' zeroLocus ℂ (Ideal.span {g}) =
      TauCeti.affineZeroLocus (complexCurveToR4Variety g) :=
    Set.ext fun x ↦ mem_zeroLocus_c2ToR4_iff g x
  simpa only [← hV_eq] using ncard_connectedComponents_inter_ne_zero_le (by omega)
    (complexCurveToR4Variety g) (fun i ↦ (totalDegree_complexCurveToR4Variety_le g i).trans hg_deg)
    (hV_eq ▸ hdim) hD Q hQ

/-- Anti-diagonal transport of semialgebraic dimension: if `r4PolyToC4Poly Q` vanishes at some
point of the anti-diagonal complex surface of `g` and is nonzero at another point of that surface,
then `(c2ToR4 '' zeroLocus ℂ {g}) ∩ Z_ℝ(Q)` has semialgebraic dimension at most `1`. -/
theorem antiDiag_transport_semialgebraicDim_le_one {g : MvPolynomial (Fin 2) ℂ}
    (hg : Irreducible g) {Q : MvPolynomial (Fin 4) ℝ}
    (hne : ({uv : Fin 4 → ℂ | eval ![uv 0, uv 1] g = 0 ∧ eval ![uv 2, uv 3] (conjPoly g) = 0} ∩
      {uv : Fin 4 → ℂ | eval uv (r4PolyToC4Poly Q) = 0}).Nonempty)
    (hproper : ∃ uv : Fin 4 → ℂ, eval ![uv 0, uv 1] g = 0 ∧
      eval ![uv 2, uv 3] (conjPoly g) = 0 ∧ eval uv (r4PolyToC4Poly Q) ≠ 0) :
    TauCeti.semialgebraicDim
      (c2ToR4 '' zeroLocus ℂ (Ideal.span {g}) ∩ {x : Fin 4 → ℝ | eval x Q = 0}) ≤ 1 := by
  classical
  obtain ⟨hZ'_aff, hZ'_irr, _, hZ'_sub⟩ := antiDiag_realTrace_sub_and_dim hg
  let Qc := Q.map (algebraMap ℝ ℂ)
  let Z' := c4Ψ ⁻¹'
    {uv : Fin 4 → ℂ | eval ![uv 0, uv 1] g = 0 ∧ eval ![uv 2, uv 3] (conjPoly g) = 0}
  let W' : Set (Fin 4 → ℂ) := {w : Fin 4 → ℂ | aeval w Qc = 0} ∩ Z'
  have hW'_ne : W'.Nonempty := by
    obtain ⟨uv, huvZ, huvQ⟩ := hne
    refine ⟨c4Φ uv, ?_, mem_preimage.mpr (by rw [c4Ψ_c4Φ]; exact huvZ)⟩
    change aeval (c4Φ uv) Qc = 0; rw [aeval_eq_eval, ← eval_c4ToR4, ← r4PolyToC4Poly_eq_algEquiv]
    exact huvQ
  have hW'_proper : W' ≠ Z' := fun heq ↦ by
    obtain ⟨uv, hu, hv, huvQ⟩ := hproper
    have hm : c4Φ uv ∈ Z' := mem_preimage.mpr (by rw [c4Ψ_c4Φ]; exact ⟨hu, hv⟩)
    rw [← heq] at hm; have h1 := hm.1; dsimp only [mem_ofPred_eq, Qc] at h1
    rw [aeval_eq_eval] at h1; exact huvQ (by rw [r4PolyToC4Poly_eq_algEquiv, eval_c4ToR4]; exact h1)
  have hW'_aff : IsAffineVariety ℂ W' := by
    let _ := affineZariskiTopology ℂ (Fin 4); rw [isAffineVariety_def] at hZ'_aff ⊢
    exact ((show {w : Fin 4 → ℂ | aeval w Qc = 0} = zeroLocus ℂ (Ideal.span {Qc}) from by
      ext w; simp [zeroLocus_span]) ▸ isClosed_affineZariski_zeroLocus _).inter hZ'_aff
  have hslice := variety_hypersurface_slice hZ'_aff hZ'_irr (by omega) (D := Qc.totalDegree)
    le_rfl hW'_ne hW'_proper
  have hreal_sub : c2ToR4 '' zeroLocus ℂ (Ideal.span {g}) ∩ {x : Fin 4 → ℝ | eval x Q = 0} ⊆
      {x : Fin 4 → ℝ | (fun i ↦ (x i : ℂ)) ∈ W'} := fun x ⟨hxZ, hxQ⟩ ↦ ⟨by
    change aeval (fun i ↦ (x i : ℂ)) (Q.map (algebraMap ℝ ℂ)) = 0; rw [aeval_eq_eval, eval_map]
    have hh := hom_eval₂ Q (RingHom.id ℝ) (algebraMap ℝ ℂ) x; rw [RingHom.comp_id] at hh
    change eval₂ (algebraMap ℝ ℂ) (fun i ↦ (algebraMap ℝ ℂ) (x i)) Q = 0
    rw [← hh, show eval₂ (RingHom.id ℝ) x Q = 0 from hxQ, map_zero], hZ'_sub hxZ⟩
  refine (TauCeti.semialgebraicDim_mono hreal_sub).trans
    (semialgebraicDim_realTrace_le_of_finset_cover hW'_aff fun C hC ↦ ?_)
  have h1 := (hslice.2.1 C hC).2.2; omega

/-- If an irreducible complex plane curve `zeroLocus ℂ {g}` is contained in the real zero locus
`{z | eval (c2ToR4 z) Q = 0}`, then `r4PolyToC4Poly Q` vanishes on the anti-diagonal surface
`{(u₀, u₁, v₀, v₁) : g(u₀, u₁) = 0 ∧ (conjPoly g)(v₀, v₁) = 0}`. -/
theorem complexCurve_subset_zeroLocus_implies_antiDiag {g : MvPolynomial (Fin 2) ℂ}
    (hg : Irreducible g) (Q : MvPolynomial (Fin 4) ℝ)
    (hsub : ∀ z ∈ zeroLocus ℂ (Ideal.span {g}), eval (c2ToR4 z) Q = 0) :
    ∀ u₀ u₁ v₀ v₁ : ℂ, eval ![u₀, u₁] g = 0 → eval ![v₀, v₁] (conjPoly g) = 0 →
      eval ![u₀, u₁, v₀, v₁] (r4PolyToC4Poly Q) = 0 := by
  by_contra hnot; push Not at hnot; obtain ⟨u₀, u₁, v₀, v₁, hu, hv, hQ_ne⟩ := hnot
  obtain ⟨z₀, hz₀⟩ := exists_root_of_irreducible hg
  have hQ0 : eval ![z₀ 0, z₀ 1, star (z₀ 0), star (z₀ 1)] (r4PolyToC4Poly Q) = 0 := by
    rw [eval_r4PolyToC4Poly, fin2_eta, hsub z₀ (mem_zl_of_eval hz₀), Complex.ofReal_zero]
  have hdim_le := antiDiag_transport_semialgebraicDim_le_one hg
    ⟨![z₀ 0, z₀ 1, star (z₀ 0), star (z₀ 1)],
      ⟨by change eval ![z₀ 0, z₀ 1] g = 0; rwa [fin2_eta], eval_conjPoly_star hz₀⟩, hQ0⟩
    ⟨![u₀, u₁, v₀, v₁], hu, hv, hQ_ne⟩
  rw [show c2ToR4 '' zeroLocus ℂ (Ideal.span {g}) ∩ {x : Fin 4 → ℝ | eval x Q = 0} =
      c2ToR4 '' zeroLocus ℂ (Ideal.span {g}) from
      inter_eq_left.mpr fun x ⟨z, hz, hzx⟩ ↦ hzx ▸ hsub z hz] at hdim_le
  have h21 := (two_le_semialgebraicDim_c2ToR4_zeroLocus hg).trans hdim_le; norm_num at h21

private lemma card_le_totalDegree_of_distinct_prime_dvd {σ R ι : Type*} [Field R]
    (s : Finset ι) (p : ι → MvPolynomial σ R) (z : MvPolynomial σ R) (hz : z ≠ 0)
    (hp : ∀ i ∈ s, Prime (p i)) (hdiff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Associated (p i) (p j))
    (hdvd : ∀ i ∈ s, p i ∣ z) : s.card ≤ z.totalDegree := by
  classical
  have hndvd : ∀ a ∈ s, ∀ u : Finset ι, u ⊆ s → a ∉ u → ¬ p a ∣ ∏ i ∈ u, p i := by
    intro a ha u hus hau hdiv; induction u using Finset.induction_on with
    | empty => exact (hp a ha).not_dvd_one (by simpa using hdiv)
    | @insert b t hb ih =>
      rw [prod_insert hb] at hdiv
      rcases (hp a ha).dvd_or_dvd hdiv with hd | hd
      · exact hdiff a ha b (hus (mem_insert_self _ _)) (fun e ↦ hau (e ▸ mem_insert_self _ _))
          ((hp a ha).associated_of_dvd (hp b (hus (mem_insert_self _ _))) hd)
      · exact ih (fun x hx ↦ hus (mem_insert_of_mem hx)) (fun h ↦ hau (mem_insert_of_mem h)) hd
  have hind : ∀ t : Finset ι, t ⊆ s → (∏ i ∈ t, p i) ∣ z ∧ t.card ≤ (∏ i ∈ t, p i).totalDegree :=
    fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        intro hts; have ha_s := hts (mem_insert_self a t)
        obtain ⟨⟨w, hw⟩, hcard_t⟩ := ih fun x hx ↦ hts (mem_insert_of_mem hx)
        obtain ⟨q, hq⟩ := ((hp a ha_s).dvd_or_dvd (hw ▸ hdvd a ha_s)).resolve_left
          (hndvd a ha_s t (fun x hx ↦ hts (mem_insert_of_mem hx)) ha)
        have hz' : z = (p a * ∏ i ∈ t, p i) * q := by rw [hw, hq]; ring
        have hprod_ne : p a * ∏ i ∈ t, p i ≠ 0 := fun h0 ↦ hz (by rw [hz', h0, zero_mul])
        refine ⟨⟨q, by rw [prod_insert ha]; exact hz'⟩, ?_⟩
        rw [prod_insert ha, card_insert_of_notMem ha,
          totalDegree_mul_of_isDomain (left_ne_zero_of_mul hprod_ne)
            (right_ne_zero_of_mul hprod_ne)]
        have h1 : 1 ≤ (p a).totalDegree := by
          by_contra h0; exact (hp a ha_s).not_isUnit
            ((isUnit_iff_totalDegree_eq_zero (hp a ha_s).ne_zero).mpr (by omega))
        omega
  obtain ⟨⟨w, hw⟩, hcard_s⟩ := hind s Finset.Subset.rfl
  have hp_ne : ∏ i ∈ s, p i ≠ 0 := fun h0 ↦ hz (by rw [hw, h0, zero_mul])
  have hw_ne : w ≠ 0 := fun h0 ↦ hz (by rw [hw, h0, mul_zero])
  exact hcard_s.trans
    (by rw [hw, totalDegree_mul_of_isDomain hp_ne hw_ne]; exact Nat.le_add_right _ _)

private lemma not_associated_of_zeroLocus_ne {σ K : Type*} [Field K]
    {g₁ g₂ : MvPolynomial σ K}
    (hne : zeroLocus K (Ideal.span {g₁}) ≠ zeroLocus K (Ideal.span {g₂})) :
    ¬ Associated g₁ g₂ := fun ⟨u, hu⟩ ↦ hne <| by
  rw [le_antisymm (Ideal.span_le.mpr (singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr
    ⟨u.inv, by rw [← hu, mul_assoc, u.val_inv, mul_one]⟩)))
    (Ideal.span_le.mpr (singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr ⟨u, hu.symm⟩)))]

private lemma conjPoly_r4PolyToC4Poly (Q : MvPolynomial (Fin 4) ℝ) :
    conjPoly (r4PolyToC4Poly Q) = rename ![2, 3, 0, 1] (r4PolyToC4Poly Q) := by
  change (r4PolyToC4Poly Q).map (starRingEnd ℂ) = rename ![2, 3, 0, 1] (r4PolyToC4Poly Q)
  rw [r4PolyToC4Poly]
  have hsub : ∀ i : Fin 4,
      (substR4ToC4 i).map (starRingEnd ℂ) = rename ![2, 3, 0, 1] (substR4ToC4 i) := fun i ↦ by
    fin_cases i <;> apply MvPolynomial.funext <;> intro x <;>
      apply Complex.ext <;> simp [substR4ToC4, map_inv₀, map_ofNat] <;> ring
  induction Q using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ha hb => simp [map_add, ha, hb]
  | mul_X _ i hp => simp [map_mul, hp, hsub i]

private lemma eval_star_eUV (Q_UV : MvPolynomial (Fin 4) ℂ) (p v : Fin 2 → ℂ) :
    eval ![star (v 0), star (v 1), star (p 0), star (p 1)] Q_UV =
      eval (star ∘ v) ((eUV Q_UV).map (eval (star ∘ p))) := by
  induction Q_UV using MvPolynomial.induction_on with
  | C _ => simp [eUV] | add _ _ ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
  | mul_X _ i hq =>
    simp only [map_mul] at hq ⊢; rw [hq]; congr 1
    fin_cases i <;> simp [eUV, eSum22, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

private lemma eUV_coeff_totalDegree_le {Q_UV : MvPolynomial (Fin 4) ℂ} {D : ℕ}
    (hQ : Q_UV.totalDegree ≤ D) (α : Fin 2 →₀ ℕ) : ((eUV Q_UV).coeff α).totalDegree ≤ D := by
  classical
  let s₁ : (Fin 4 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun s ↦ Finsupp.equivFunOnFinite.symm ![s 0, s 1]
  let s₂ : (Fin 4 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun s ↦ Finsupp.equivFunOnFinite.symm ![s 2, s 3]
  have heUV_mon (s : Fin 4 →₀ ℕ) (c : ℂ) :
      eUV (monomial s c) = monomial (s₁ s) (monomial (s₂ s) c) := by
    have hs : monomial s c =
        C c * ((X 0 : MvPolynomial (Fin 4) ℂ) ^ s 0 * X 1 ^ s 1 * (X 2 ^ s 2 * X 3 ^ s 3)) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_four]; ring
    have h01 : (X 0 : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℂ)) ^ s 0 * X 1 ^ s 1 =
        monomial (s₁ s) 1 := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]; simp [s₁]
    have h23 : (X 0 : MvPolynomial (Fin 2) ℂ) ^ s 2 * X 1 ^ s 3 = monomial (s₂ s) 1 := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]; simp [s₂]
    have he0 : eSum22.symm 0 = Sum.inl 0 := rfl; have he1 : eSum22.symm 1 = Sum.inl 1 := rfl
    have he2 : eSum22.symm 2 = Sum.inr 0 := rfl; have he3 : eSum22.symm 3 = Sum.inr 1 := rfl
    rw [hs, eUV, AlgEquiv.trans_apply]
    simp only [map_mul, map_pow, renameEquiv_apply, rename_C, rename_X, he0, he1, he2, he3,
      sumAlgEquiv_C_inl, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
    change C (C c) * _ = _; rw [← map_pow, ← map_pow, ← map_mul, h23, h01,
      mul_comm (monomial (s₁ s) (1 : MvPolynomial (Fin 2) ℂ)) _, ← mul_assoc, ← map_mul,
      mul_comm (C c) _, C_mul_monomial, mul_one, mul_comm, C_mul_monomial, mul_one]
  rw [show (eUV Q_UV).coeff α =
      ∑ s ∈ Q_UV.support, if s₁ s = α then monomial (s₂ s) (Q_UV.coeff s) else 0 from by
    conv_lhs => rw [as_sum Q_UV, map_sum, coeff_sum]
    exact sum_congr rfl fun s _ ↦ by rw [heUV_mon, coeff_monomial]]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_); split_ifs
  · refine (totalDegree_monomial_le _ _).trans ?_
    have h2 : (s₂ s).sum (fun _ k ↦ k) = s 2 + s 3 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp [s₂]
    have h4 : s.sum (fun _ k ↦ k) = s 0 + s 1 + s 2 + s 3 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_four]
    have hs_deg := (le_totalDegree hs).trans hQ
    change (s₂ s).sum (fun _ k ↦ k) ≤ D; change s.sum (fun _ k ↦ k) ≤ D at hs_deg; omega
  · simp

/-- Linear incidence bound for irreducible complex plane curves contained in a real algebraic
hypersurface `Z_ℝ(Q) ⊆ ℝ⁴`. -/
theorem card_incidences_complexCurves_subset_realHypersurface_le {d D : ℕ}
    {Q : MvPolynomial (Fin 4) ℝ} (hQ_ne : Q ≠ 0) (hQ_deg : Q.totalDegree ≤ D)
    (P₀ : Finset (Fin 2 → ℂ)) (𝒞₀ : Finset (Set (Fin 2 → ℂ)))
    (h𝒞₀ : ∀ γ ∈ 𝒞₀, IsIrredAlgebraicPlaneCurve ℂ d γ ∧
      γ ⊆ {z : Fin 2 → ℂ | eval (c2ToR4 z) Q = 0}) :
    (curvePointIncidences P₀ 𝒞₀ : ℝ) ≤
      (d * D : ℝ) * (P₀.card : ℝ) ^ (1 / 2 : ℝ) + (P₀.card : ℝ) +
        (d * D : ℝ) * (𝒞₀.card : ℝ) + (D : ℝ) * (P₀.card : ℝ) := by
  classical
  let Q_UV := r4PolyToC4Poly Q; have hQUV_ne := r4PolyToC4Poly_ne_zero hQ_ne
  have hQUV_deg : Q_UV.totalDegree ≤ D := (totalDegree_r4PolyToC4Poly_le Q).trans hQ_deg
  let g_of : Set (Fin 2 → ℂ) → MvPolynomial (Fin 2) ℂ := fun γ ↦
    if hγ : γ ∈ 𝒞₀ then Classical.choose (isIrredAlgebraicPlaneCurve_iff.mp (h𝒞₀ γ hγ).1) else X 0
  have hg_spec : ∀ γ ∈ 𝒞₀, Irreducible (g_of γ) ∧ (g_of γ).totalDegree ≤ d ∧
      γ = zeroLocus ℂ (Ideal.span {g_of γ}) := fun γ hγ ↦ by
    simp only [g_of, hγ, ↓reduceDIte]
    exact Classical.choose_spec (isIrredAlgebraicPlaneCurve_iff.mp (h𝒞₀ γ hγ).1)
  let gU (γ : Set (Fin 2 → ℂ)) : MvPolynomial (Fin 4) ℂ := rename ![0, 1] (g_of γ)
  let 𝒞_div := 𝒞₀.filter fun γ ↦ gU γ ∣ Q_UV; let 𝒞_good := 𝒞₀ \ 𝒞_div
  have h01_inj : Function.Injective (![0, 1] : Fin 2 → Fin 4) := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  have hdiv_card : 𝒞_div.card ≤ D := by
    refine (card_le_totalDegree_of_distinct_prime_dvd 𝒞_div gU Q_UV hQUV_ne
      (fun γ hγ ↦ by
        have hγ0 := (Finset.mem_filter.mp hγ).1
        have _ := isPrime_rename_fst_of_irreducible (hg_spec γ hγ0).1
        exact (Ideal.span_singleton_prime fun h0 ↦ (hg_spec γ hγ0).1.ne_zero
          (rename_injective _ h01_inj (by simpa [gU] using h0))).mp ‹_›)
      ?_ (fun γ hγ ↦ (Finset.mem_filter.mp hγ).2)).trans hQUV_deg
    intro γ₁ hγ₁ γ₂ hγ₂ hne ⟨u, hu⟩; apply hne
    rw [(hg_spec γ₁ (Finset.mem_filter.mp hγ₁).1).2.2,
      (hg_spec γ₂ (Finset.mem_filter.mp hγ₂).1).2.2]
    ext z; simp only [zeroLocus_span, mem_ofPred_eq, mem_singleton_iff, forall_eq, aeval_eq_eval]
    have hu_ne : eval ![z 0, z 1, 0, 0] (u : MvPolynomial (Fin 4) ℂ) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (eval ![z 0, z 1, 0, 0]) u.val_inv
      simp only [map_mul, h0, zero_mul, map_one, zero_ne_one] at h1
    have hu' := congrArg (eval ![z 0, z 1, 0, 0]) hu; dsimp only [gU] at hu'
    rw [map_mul, eval_rename, eval_rename,
      show ![z 0, z 1, 0, 0] ∘ (![0, 1] : Fin 2 → Fin 4) = z from
        _root_.funext fun i ↦ by fin_cases i <;> rfl] at hu'
    exact ⟨fun hz ↦ by rw [← hu', hz, zero_mul],
      fun hz ↦ (mul_eq_zero.mp (hu'.trans hz)).resolve_right hu_ne⟩
  have hdiv_bd : (curvePointIncidences P₀ 𝒞_div : ℝ) ≤
      (d * D : ℝ) * (P₀.card : ℝ) ^ (1 / 2 : ℝ) + (P₀.card : ℝ) := by
    have hkst := curvePointIncidences_dual_kovari_sos_turan d P₀ 𝒞_div
      fun γ hγ ↦ (h𝒞₀ γ (Finset.mem_filter.mp hγ).1).1
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hdiv_card : (𝒞_div.card : ℝ) ≤ D) (Nat.cast_nonneg d))
      (Real.rpow_nonneg (Nat.cast_nonneg P₀.card) (1 / 2 : ℝ))
    linarith
  let F_UV := eUV Q_UV
  let R_of : (Fin 2 → ℂ) → MvPolynomial (Fin 2) ℂ :=
    fun p ↦ bind₁ ![C (p 0), C (p 1), X 0, X 1] Q_UV
  have hR_eval (p v : Fin 2 → ℂ) : eval v (R_of p) = eval ![p 0, p 1, v 0, v 1] Q_UV := by
    dsimp only [R_of]; rw [← aeval_eq_eval, aeval_bind₁, aeval_eq_eval,
      show (fun i : Fin 4 ↦ aeval v (![C (p 0), C (p 1), X 0, X 1] i)) = ![p 0, p 1, v 0, v 1] from
        _root_.funext fun i ↦ by fin_cases i <;> simp]
  have hR_deg (p : Fin 2 → ℂ) : (R_of p).totalDegree ≤ D :=
    (totalDegree_bind₁_le (D := 1) (fun i ↦ by fin_cases i <;> simp) Q_UV).trans
      (by simpa only [mul_one] using hQUV_deg)
  have hR_star_map (p v : Fin 2 → ℂ) :
      star (eval v (R_of p)) = eval (star ∘ v) (F_UV.map (eval (star ∘ p))) := by
    rw [hR_eval, show star (eval ![p 0, p 1, v 0, v 1] Q_UV) =
        eval (star ∘ ![p 0, p 1, v 0, v 1]) (conjPoly Q_UV) from by
          rw [eval_conjPoly, star_comp_star],
      conjPoly_r4PolyToC4Poly, eval_rename, show (star ∘ ![p 0, p 1, v 0, v 1]) ∘ (![2, 3, 0, 1] :
        Fin 4 → Fin 4) = ![star (v 0), star (v 1), star (p 0), star (p 1)] from
        _root_.funext fun i ↦ by fin_cases i <;> rfl]
    exact eval_star_eUV Q_UV p v
  let P_zero := P₀.filter fun p ↦ R_of p = 0; let P_nz := P₀ \ P_zero
  have hzero_bd : (curvePointIncidences P_zero 𝒞_good : ℝ) ≤ (d * D : ℝ) * (𝒞₀.card : ℝ) := by
    rw [curvePointIncidences_eq_sum_curves]
    have hper : ∀ γ ∈ 𝒞_good, ((P_zero.filter fun p ↦ p ∈ γ).card : ℝ) ≤ (d * D : ℝ) := by
      intro γ hγ; obtain ⟨hγ0, hγ_ndiv⟩ := mem_sdiff.mp hγ
      have hndvd_V : ¬ rename (![2, 3] : Fin 2 → Fin 4) (conjPoly (g_of γ)) ∣ Q_UV := by
        rintro ⟨w, hw⟩; apply hγ_ndiv; refine Finset.mem_filter.mpr ⟨hγ0, ?_⟩
        have hc := congrArg (fun p ↦ rename (![2, 3, 0, 1] : Fin 4 → Fin 4) (conjPoly p)) hw
        rw [conjPoly_r4PolyToC4Poly, rename_rename, show (![2, 3, 0, 1] : Fin 4 → Fin 4) ∘
            ![2, 3, 0, 1] = id from _root_.funext fun i ↦ by fin_cases i <;> rfl, rename_id,
          conjPoly_mul, map_mul, conjPoly_def, map_rename, ← conjPoly_def, conjPoly_conjPoly,
          rename_rename, show (![2, 3, 0, 1] : Fin 4 → Fin 4) ∘ ![2, 3] = ![0, 1] from
            _root_.funext fun i ↦ by fin_cases i <;> rfl] at hc
        exact ⟨rename ![2, 3, 0, 1] (conjPoly w), hc⟩
      have hC_ndvd : ¬ C (conjPoly (g_of γ)) ∣ F_UV := fun ⟨w, hw⟩ ↦ hndvd_V
        ⟨eUV.symm w,
          eUV.injective (by rw [map_mul, eUV.apply_symm_apply, eUV_rename_snd]; exact hw)⟩
      obtain ⟨α, _, hα_ndvd⟩ : ∃ α ∈ F_UV.support, ¬ (conjPoly (g_of γ) ∣ F_UV.coeff α) := by
        by_contra hno; push Not at hno; apply hC_ndvd; choose q hq using hno
        refine ⟨∑ α ∈ F_UV.support, monomial α (if h : α ∈ F_UV.support then q α h else 0), ?_⟩
        ext α; rw [C_mul', coeff_smul, coeff_sum]; simp only [coeff_monomial, sum_ite_eq']
        split_ifs with hα <;> [rw [smul_eq_mul, hq α hα]; rw [notMem_support_iff.mp hα, smul_zero]]
      let A := F_UV.coeff α
      have hrel : IsRelPrime (conjPoly (g_of γ)) A := fun d ⟨r, hr⟩ ⟨q, hq⟩ ↦
        ((irreducible_conjPoly_iff.mpr (hg_spec γ hγ0).1).isUnit_or_isUnit hr).resolve_right
          fun ⟨u, hu⟩ ↦ absurd ⟨u.inv * q, by
            rw [show F_UV.coeff α = A from rfl, hq, hr, ← hu,
              mul_assoc d _ _, ← mul_assoc (u : MvPolynomial (Fin 2) ℂ), u.val_inv, one_mul]⟩
            hα_ndvd
      let S_img := (P_zero.filter fun p ↦ p ∈ γ).image (fun p : Fin 2 → ℂ ↦ star ∘ p)
      have hsub_zeros : (S_img : Set (Fin 2 → ℂ)) ⊆
          {q : Fin 2 → ℂ | eval q (conjPoly (g_of γ)) = 0 ∧ eval q A = 0} := by
        intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        refine ⟨by rw [eval_conjPoly, star_comp_star,
          eval_of_mem_zl ((hg_spec γ hγ0).2.2 ▸ hp.2), star_zero], ?_⟩
        have hmap0 : F_UV.map (eval (star ∘ p)) = 0 := MvPolynomial.funext fun v ↦ by
          have hv0 := hR_star_map p (star ∘ v)
          rw [hp.1.2, map_zero, star_zero, star_comp_star] at hv0; exact hv0.symm
        simpa [A, coeff_map] using congrArg (fun q : MvPolynomial (Fin 2) ℂ ↦ q.coeff α) hmap0
      have h1 : S_img.card ≤
          Nat.card {q : Fin 2 → ℂ // aeval q (conjPoly (g_of γ)) = 0 ∧ aeval q A = 0} := by
        rw [← ncard_coe_finset, ← Nat.card_coe_set_eq]
        exact ncard_le_ncard (by simpa [aeval_eq_eval] using hsub_zeros)
          (IsRelPrime.finite_commonAffineZeros (L := ℂ) hrel)
      have h2 := (h1.trans (IsRelPrime.natCard_commonAffineZeros_le (L := ℂ) hrel)).trans
        (Nat.mul_le_mul ((totalDegree_conjPoly _).le.trans (hg_spec γ hγ0).2.1)
          (eUV_coeff_totalDegree_le hQUV_deg α))
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ _root_.funext fun i ↦
        star_injective (congrFun h i)] at h2
      exact_mod_cast h2
    push_cast; exact (sum_le_sum hper).trans <| by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) (by positivity)
  have hnz_bd : (curvePointIncidences P_nz 𝒞_good : ℝ) ≤ (D : ℝ) * (P₀.card : ℝ) := by
    rw [curvePointIncidences_eq_sum_points]
    have hper : ∀ p ∈ P_nz, ((𝒞_good.filter fun γ ↦ p ∈ γ).card : ℝ) ≤ (D : ℝ) := fun p hp ↦ by
      obtain ⟨hp0, hp_nz⟩ := mem_sdiff.mp hp
      have hRp_ne : R_of p ≠ 0 := fun h0 ↦ hp_nz (Finset.mem_filter.mpr ⟨hp0, h0⟩)
      let 𝒞_p := 𝒞_good.filter fun γ ↦ p ∈ γ; let cg := fun γ ↦ conjPoly (g_of γ)
      have hcard_p : 𝒞_p.card ≤ D := by
        refine (card_le_totalDegree_of_distinct_prime_dvd 𝒞_p cg (R_of p) hRp_ne ?_ ?_ ?_).trans
          (hR_deg p)
        · intro γ hγ; exact irreducible_iff_prime.mp (irreducible_conjPoly_iff.mpr
            (hg_spec γ (mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1).1)
        · intro γ₁ hγ₁ γ₂ hγ₂ hne ⟨u, hu⟩
          have h1 := (hg_spec γ₁ (mem_sdiff.mp (Finset.mem_filter.mp hγ₁).1).1).2.2
          have h2 := (hg_spec γ₂ (mem_sdiff.mp (Finset.mem_filter.mp hγ₂).1).1).2.2
          exact not_associated_of_zeroLocus_ne (K := ℂ) (h1 ▸ h2 ▸ hne)
            ⟨Units.map conjPolyEquiv.toMonoidHom u,
              by simpa [cg, conjPolyEquiv] using congrArg conjPoly hu⟩
        · intro γ hγ; obtain ⟨hγ_good, hpγ⟩ := Finset.mem_filter.mp hγ
          have hγ0 := (mem_sdiff.mp hγ_good).1
          have hirr := (hg_spec γ hγ0).1; have hγ_eq := (hg_spec γ hγ0).2.2
          have hanti := complexCurve_subset_zeroLocus_implies_antiDiag hirr Q
            fun z hz ↦ (h𝒞₀ γ hγ0).2 (hγ_eq ▸ hz)
          have _ := isPrime_span_sing (irreducible_conjPoly_iff.mpr hirr)
          rw [← Ideal.mem_span_singleton,
            ← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (Ideal.span {cg γ})]
          intro v hv; rw [aeval_eq_eval, hR_eval]
          exact hanti (p 0) (p 1) (v 0) (v 1) (by rw [fin2_eta]; exact eval_of_mem_zl (hγ_eq ▸ hpγ))
            (by rw [fin2_eta]; exact eval_of_mem_zl hv)
      exact_mod_cast hcard_p
    push_cast; exact (sum_le_sum hper).trans <| by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) (by positivity)
  have hsplit : (curvePointIncidences P₀ 𝒞₀ : ℝ) ≤ (curvePointIncidences P₀ 𝒞_div : ℝ) +
      (curvePointIncidences P_zero 𝒞_good : ℝ) + (curvePointIncidences P_nz 𝒞_good : ℝ) := by
    have h1 := (show 𝒞₀ = 𝒞_div ∪ 𝒞_good from (union_sdiff_of_subset (filter_subset _ _)).symm) ▸
      curvePointIncidences_union_right_le P₀ 𝒞_div 𝒞_good
    have h2 := (show P₀ = P_zero ∪ P_nz from (union_sdiff_of_subset (filter_subset _ _)).symm) ▸
      curvePointIncidences_union_left_le P_zero P_nz 𝒞_good
    exact_mod_cast h1.trans ((Nat.add_le_add_left h2 _).trans_eq (Nat.add_assoc _ _ _).symm)
  linarith
end RealTraceAndCurvesInHypersurface

/-! ### 3. Concrete Non-Degenerate Witness -/
section Witnesses
example :
    ∃ (Q : MvPolynomial (Fin 4) ℝ) (P₀ : Finset (Fin 2 → ℂ)) (𝒞₀ : Finset (Set (Fin 2 → ℂ))),
      Q ≠ 0 ∧ Q.totalDegree ≤ 1 ∧ (∀ p ∈ P₀, eval (c2ToR4 p) Q = 0) ∧
      (∀ γ ∈ 𝒞₀, IsIrredAlgebraicPlaneCurve ℂ 1 γ ∧
        γ ⊆ {z : Fin 2 → ℂ | eval (c2ToR4 z) Q = 0}) ∧ curvePointIncidences P₀ 𝒞₀ = 2 := by
  classical
  let Q : MvPolynomial (Fin 4) ℝ := X 0; let g : MvPolynomial (Fin 2) ℂ := X 0
  let γ : Set (Fin 2 → ℂ) := zeroLocus ℂ (Ideal.span {g})
  have hg0 : g ≠ 0 := X_ne_zero 0; have hg_deg : g.totalDegree ≤ 1 := (totalDegree_X 0).le
  have hg_irr : Irreducible g := by
    have hdeg1 : g.totalDegree = 1 := totalDegree_X 0
    refine ⟨fun hu ↦ by have := (isUnit_iff_totalDegree_eq_zero hg0).mp hu; omega,
      fun a b hab ↦ ?_⟩
    have ha0 : a ≠ 0 := fun h ↦ hg0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h ↦ hg0 (by rw [hab, h, mul_zero])
    have hs : a.totalDegree + b.totalDegree = 1 := by
      rw [← totalDegree_mul_of_isDomain ha0 hb0, ← hab, hdeg1]
    rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with h | h <;>
      [exact Or.inl ((isUnit_iff_totalDegree_eq_zero ha0).mpr h);
       exact Or.inr ((isUnit_iff_totalDegree_eq_zero hb0).mpr h)]
  refine ⟨Q, {![0, 0], ![0, 1]}, {γ}, X_ne_zero 0, (totalDegree_X 0).le, fun p hp ↦ ?_,
    fun C hC ↦ ?_, ?_⟩
  · rcases Finset.mem_insert.mp hp with rfl | h1 <;> [skip; rw [Finset.mem_singleton.mp h1]] <;>
      simp [Q, c2ToR4_apply]
  · rw [Finset.mem_singleton.mp hC]; refine ⟨⟨g, hg_irr, hg_deg, rfl⟩, fun z hz ↦ ?_⟩
    have hz0 : z 0 = 0 := by
      simpa [g] using eval_of_mem_zl (show z ∈ zeroLocus ℂ (Ideal.span {g}) from hz)
    simp [Q, c2ToR4_apply, hz0]
  · rw [curvePointIncidences_singleton_right, filter_true_of_mem fun p hp ↦ ?_]
    · exact card_pair fun h ↦ by have h1 := congrFun h 1; simp at h1
    · rcases Finset.mem_insert.mp hp with rfl | h1 <;> [skip; rw [Finset.mem_singleton.mp h1]] <;>
        simp [γ, g, zeroLocus_span]
end Witnesses
end PaperLib.PlanarIncidence.PolynomialPartitionCore
