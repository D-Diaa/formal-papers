module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarFlatKahler
public import PaperLib.AlgebraicGeometry.Cohomology.KollarHodgeMetric
public import PaperLib.Geometry.Complex.KahlerPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar

import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Algebra.Lie.ExteriorPower
import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.Alternating.Derivation

/-!
# Complexified Hodge Star and Pointwise Hermitian Pairing on Kähler Manifolds

Complex conjugation (`conjForm`), vanishing of `(p, q)`-forms for `d < p ∨ d < q`, canonical
Kähler orientation and volume form (`kahlerOrientation`, `kahlerVolumeForm`), complex-linear Hodge
star (`complexHodgeStar`, `complexHodgeStarType`), and pointwise Hermitian pairing
(`kahlerPointwiseInner`) on complex manifolds modelled on `Fin d → ℂ`, including `⋆_ℂ² = (-1)^k`,
bidegree law `(p, q) ↦ (d - q, d - p)`, wedge identity `conj(φ) ∧ ⋆_ℂ ψ = ⟨φ, ψ⟩ vol_σ`,
bidegree orthogonality, agreement with `KollarFlatKahler.hermFormInner` at a flat point, and
restriction invariance on open subsets.
-/

@[expose] public section

noncomputable section

open Bundle TopologicalSpace Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate RealInnerProductSpace

namespace AlgebraicGeometry.Kollar

local instance instFiniteDimensionalRealFinComplex (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

/-! ### 1. Complex conjugation on forms and vanishing beyond complex dimension `d` -/

section ComplexConjAndVanishing

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Complex conjugation of coefficients on smooth `ℂ`-valued `k`-forms. -/
def conjForm {k : ℕ} :
    SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℂ k :=
  SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- Pointwise evaluation of `conjForm`. -/
@[simp] theorem conjForm_apply {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M)
    (v : Fin k → TangentSpace 𝓘(ℝ, E) x) :
    ((conjForm φ).1 x v : ℂ) = conj (φ.1 x v : ℂ) := by simp [conjForm]

/-- `conjForm` is an involution. -/
@[simp] theorem conjForm_conjForm {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    conjForm (conjForm φ) = φ := by
  ext x v
  exact (conjForm_apply (conjForm φ) x v).trans
    ((congrArg conj (conjForm_apply φ x v)).trans (Complex.conj_conj _))

/-- `conjForm` is conjugate-linear over `ℂ`. -/
theorem conjForm_smul {k : ℕ} (c : ℂ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    conjForm (c • φ) = conj c • conjForm φ := SmoothForm.mapCoeff_conj_smul c φ

/-- `conjForm` reverses bidegree `(p, q) ↦ (q, p)`. -/
theorem conjForm_isOfType {k p q : ℕ} {φ : SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hφ : φ.IsOfType (ofComplexManifold E M) p q) :
    (conjForm φ).IsOfType (ofComplexManifold E M) q p := by
  rw [SmoothForm.isOfType_iff_forall] at hφ ⊢
  refine ⟨by omega, fun x ↦ ContinuousAlternatingMap.isOfType_iff.mpr ⟨by omega, ?_⟩⟩
  have hx := (ContinuousAlternatingMap.isOfType_iff.mp (hφ.2 x)).2
  ext v; simp only [ContinuousLinearMap.alternatingDerivation_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  change ∑ i, ((conjForm φ).1 x (Function.update v i
      ((ofComplexManifold E M).toEndomorphism x (v i))) : ℂ) =
    (((q : ℂ) - p) * Complex.I) * ((conjForm φ).1 x v : ℂ)
  simp only [conjForm_apply, ← map_sum]
  have hval := congrArg (fun A : TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℂ ↦ (A v : ℂ)) hx
  simp only [ContinuousLinearMap.alternatingDerivation_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hval
  rw [hval, map_mul, map_mul, map_sub, Complex.conj_natCast, Complex.conj_natCast, Complex.conj_I]
  ring

/-- `conjForm` turns `∂` into `∂̄`. -/
theorem conjForm_del {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    conjForm ((ofComplexManifold E M).del φ) = (ofComplexManifold E M).delBar (conjForm φ) :=
  (ofComplexManifold E M).mapCoeff_del_of_map_smul_conj (fun c v ↦ by simp) φ

/-- `conjForm` turns `∂̄` into `∂`. -/
theorem conjForm_delBar {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    conjForm ((ofComplexManifold E M).delBar φ) = (ofComplexManifold E M).del (conjForm φ) :=
  (ofComplexManifold E M).mapCoeff_delBar_of_map_smul_conj (fun c v ↦ by simp) φ

/-- `conjForm` distributes over the complex-scalar wedge product `SmoothForm.wedgeWith mulℂ`. -/
theorem conjForm_wedgeC {k l : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℂ k)
    (ψ : SmoothForm 𝓘(ℝ, E) M ℂ l) :
    conjForm (SmoothForm.wedgeWith mulℂ φ ψ) =
      SmoothForm.wedgeWith mulℂ (conjForm φ) (conjForm ψ) :=
  SmoothForm.mapCoeff_conj_wedgeWith_mul φ ψ

/-- Multiply a smooth `ℂ`-valued `k`-form by a smooth function `g : M → ℂ`. -/
def smulSmoothForm {k : ℕ} (g : M → ℂ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) : SmoothForm 𝓘(ℝ, E) M ℂ k :=
  SmoothForm.wedgeWith mulℂ φ
    ⟨RoughForm.ofFunction 𝓘(ℝ, E) g, (isSmoothForm_ofFunction_iff.mpr hg).mem_smoothBundleForms⟩

/-- Pointwise evaluation of `smulSmoothForm`. -/
@[simp] theorem smulSmoothForm_apply {k : ℕ} (g : M → ℂ) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) (v : Fin k → TangentSpace 𝓘(ℝ, E) x) :
    ((smulSmoothForm g hg φ).1 x v : ℂ) = g x * (φ.1 x v : ℂ) := by
  let g0 : SmoothForm 𝓘(ℝ, E) M ℂ 0 :=
    ⟨RoughForm.ofFunction 𝓘(ℝ, E) g, (isSmoothForm_ofFunction_iff.mpr hg).mem_smoothBundleForms⟩
  rw [smulSmoothForm, SmoothForm.wedgeWith_apply_zero_right mulℂ φ g0 x v]
  simp [g0, mulℂ_apply, mul_comm]

private lemma stdRealVec_eval {d : ℕ} (a r : Fin d) :
    stdRealVec d a r = (Pi.single a (1 : ℂ) : Fin d → ℂ) r := rfl

private lemma stdImagVec_eval {d : ℕ} (a r : Fin d) :
    stdImagVec d a r = (Pi.single a Complex.I : Fin d → ℂ) r := rfl

private lemma stdRealBasisVec_even {d : ℕ} (r : Fin (2 * d)) (hr : r.1 % 2 = 0) :
    stdRealBasisVec d r = stdRealVec d ⟨r.1 / 2, by omega⟩ := by
  change (if r.1 % 2 = 0 then stdRealVec d ⟨r.1 / 2, by omega⟩ else _) = _; simp [hr]

private lemma stdRealBasisVec_odd {d : ℕ} (r : Fin (2 * d)) (hr : r.1 % 2 ≠ 0) :
    stdRealBasisVec d r = stdImagVec d ⟨r.1 / 2, by omega⟩ := by
  change (if r.1 % 2 = 0 then _ else stdImagVec d ⟨r.1 / 2, by omega⟩) = _; simp [hr]

private lemma intOp_alternatingDerivation {d k : ℕ} (a : Fin d) (b : Bool)
    (η : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    let J0 := Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)
    let op : ((Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
      if b then intDz a else intDzBar a
    J0.alternatingDerivation (op η) =
      op (J0.alternatingDerivation η) + (if b then -Complex.I else Complex.I) • op η := by
  intro J0 op
  have hsum (u : Fin d → ℂ) (v : Fin k → Fin d → ℂ) :
      ∑ i : Fin (k + 1), η (Function.update (Matrix.vecCons u v) i
          (Complex.I • Matrix.vecCons u v i)) =
        η (Matrix.vecCons (Complex.I • u) v) +
          ∑ i : Fin k, η (Matrix.vecCons u (Function.update v i (Complex.I • v i))) := by
    rw [Fin.sum_univ_succ]; congr 1
    · congr 1; ext j; cases j using Fin.cases <;> simp
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; ext j; cases j using Fin.cases with
      | zero => simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
      | succ r => by_cases h : r = i <;> simp [h]
  have h1 : Complex.I • stdRealVec d a = stdImagVec d a := by
    ext r; simp only [Pi.smul_apply, smul_eq_mul, stdRealVec_eval, stdImagVec_eval]
    by_cases h : r = a <;> simp [h]
  have h2 : Complex.I • stdImagVec d a = -stdRealVec d a := by
    ext r; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, stdRealVec_eval, stdImagVec_eval]
    by_cases h : r = a <;> simp [h]
  have hneg (v : Fin k → Fin d → ℂ) :
      η (Matrix.vecCons (-stdRealVec d a) v) = -η (Matrix.vecCons (stdRealVec d a) v) := by
    simpa [Matrix.vecCons] using η.toAlternatingMap.map_update_neg
      (Matrix.vecCons (stdRealVec d a) v) 0 (stdRealVec d a)
  ext v; cases b
  · simp only [op, J0, Bool.false_eq_true, ↓reduceIte,
      ContinuousLinearMap.alternatingDerivation_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, intDzBar_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, hsum, h1, h2, hneg, Finset.sum_add_distrib,
      ← Finset.mul_sum]; ring_nf; simp [Complex.I_sq]; ring
  · simp only [op, J0, ↓reduceIte, ContinuousLinearMap.alternatingDerivation_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, intDz_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hsum, h1, h2, hneg,
      Finset.sum_sub_distrib, ← Finset.mul_sum]; ring_nf; simp [Complex.I_sq]; ring

private lemma eq_zero_of_intDz_and_intDzBar {d k : ℕ}
    (η : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ)
    (h1 : ∀ a : Fin d, intDz a η = 0) (h2 : ∀ a : Fin d, intDzBar a η = 0) : η = 0 := by
  have hstd (a : Fin d) (w : Fin k → Fin d → ℂ) :
      η (Matrix.vecCons (stdRealVec d a) w) = 0 ∧ η (Matrix.vecCons (stdImagVec d a) w) = 0 := by
    have ha : (intDz a η) w = 0 := by rw [h1 a]; rfl
    have hb : (intDzBar a η) w = 0 := by rw [h2 a]; rfl
    simp only [intDz_apply, intDzBar_apply] at ha hb
    exact ⟨by linear_combination ha + hb, by
      linear_combination Complex.I * (ha - hb) +
        η (Matrix.vecCons (stdImagVec d a) w) * Complex.I_sq⟩
  ext v
  have hv0 : v 0 = ∑ a : Fin d, ((v 0 a).re • stdRealVec d a + (v 0 a).im • stdImagVec d a) := by
    ext r; simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, stdRealVec_eval,
      stdImagVec_eval, Complex.real_smul]
    rw [Finset.sum_eq_single r]
    · simp [Complex.re_add_im]
    · intro a _ har; simp [Pi.single_eq_of_ne (Ne.symm har)]
    · exact fun hr ↦ absurd (Finset.mem_univ r) hr
  have hu (u : Fin d → ℂ) :
      Function.update (Matrix.vecCons (0 : Fin d → ℂ) (Fin.tail v)) 0 u =
        Matrix.vecCons u (Fin.tail v) := by ext j; cases j using Fin.cases <;> simp
  rw [← Fin.cons_self_tail v]; change η (Matrix.vecCons (v 0) (Fin.tail v)) = 0; rw [hv0]
  classical
  suffices ∀ s : Finset (Fin d),
      η (Matrix.vecCons (∑ a ∈ s, ((v 0 a).re • stdRealVec d a + (v 0 a).im • stdImagVec d a))
        (Fin.tail v)) = 0 from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty =>
    simpa [Matrix.vecCons] using η.toAlternatingMap.map_update_zero
      (Matrix.vecCons 0 (Fin.tail v)) 0
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    have ha1 := η.toAlternatingMap.map_update_add (Matrix.vecCons 0 (Fin.tail v)) 0
      ((v 0 a).re • stdRealVec d a + (v 0 a).im • stdImagVec d a)
      (∑ b ∈ s, ((v 0 b).re • stdRealVec d b + (v 0 b).im • stdImagVec d b))
    have ha2 := η.toAlternatingMap.map_update_add (Matrix.vecCons 0 (Fin.tail v)) 0
      ((v 0 a).re • stdRealVec d a) ((v 0 a).im • stdImagVec d a)
    have hs1 := η.toAlternatingMap.map_update_smul (Matrix.vecCons 0 (Fin.tail v)) 0
      (v 0 a).re (stdRealVec d a)
    have hs2 := η.toAlternatingMap.map_update_smul (Matrix.vecCons 0 (Fin.tail v)) 0
      (v 0 a).im (stdImagVec d a)
    simp only [hu] at ha1 ha2 hs1 hs2; change η.toAlternatingMap _ = 0; rw [ha1, ha2, hs1, hs2]
    change ((v 0 a).re • η (Matrix.vecCons (stdRealVec d a) (Fin.tail v)) +
        (v 0 a).im • η (Matrix.vecCons (stdImagVec d a) (Fin.tail v))) +
      η (Matrix.vecCons (∑ b ∈ s, ((v 0 b).re • stdRealVec d b + (v 0 b).im • stdImagVec d b))
        (Fin.tail v)) = 0
    rw [ih, (hstd a _).1, (hstd a _).2, smul_zero, smul_zero, add_zero, add_zero]

private lemma eq_zero_of_alternatingDerivation_smul_out {d k : ℕ}
    {η : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ} {c : ℤ}
    (hc : ∀ p q : ℕ, p + q = k → (p : ℤ) - q ≠ c)
    (hη : (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)).alternatingDerivation η =
      ((c : ℂ) * Complex.I) • η) : η = 0 := by
  let J0 := Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)
  have hJ0 : ∀ v, J0 (J0 v) = -v := fun v ↦ by
    ext a; simp [J0, ← mul_assoc]
  rw [← J0.sum_typeProjection η]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have h1 := J0.typeProjection_alternatingDerivation (p := pq.1) (q := pq.2) hJ0 η
  rw [hη, map_smul] at h1
  have hne : (((pq.1 : ℂ) - pq.2) * Complex.I) - (c : ℂ) * Complex.I ≠ 0 := by
    refine sub_ne_zero.mpr fun heq ↦ ?_
    have h2 : (((pq.1 : ℤ) - pq.2 : ℤ) : ℂ) = (c : ℂ) := by
      push_cast; exact mul_right_cancel₀ Complex.I_ne_zero heq
    exact hc pq.1 pq.2 (Finset.mem_antidiagonal.mp hpq) (Int.cast_injective h2)
  ext v
  have hv := congrArg (fun A : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ ↦ A v) h1
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hv
  have hmul : ((((pq.1 : ℂ) - pq.2) * Complex.I) - (c : ℂ) * Complex.I) *
      (J0.typeProjection pq.1 pq.2 η) v = 0 := by linear_combination -hv
  exact (mul_eq_zero.mp hmul).resolve_left hne

private lemma eq_zero_of_isOfType_of_card_lt {d : ℕ} :
    ∀ {k p q : ℕ} (St Sf : Finset (Fin d)) (η : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ),
      η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) p q →
      (∀ a ∈ St, intDz a η = 0) → (∀ a ∈ Sf, intDzBar a η = 0) →
      (d < p + St.card ∨ d < q + Sf.card) → η = 0
  | 0, p, q, St, Sf, η, hη, hSt, hSf, hgt => by
    obtain ⟨hpq, hder0⟩ := ContinuousAlternatingMap.isOfType_iff.mp hη
    have hSt_le : St.card ≤ d := by simpa using Finset.card_le_univ St
    have hSf_le : Sf.card ≤ d := by simpa using Finset.card_le_univ Sf
    refine eq_zero_of_intDz_and_intDzBar η (fun a ↦ ?_) (fun a ↦ ?_)
    · by_cases hp0 : p = 0
      · have hder := intOp_alternatingDerivation a true η
        simp only [↓reduceIte, hder0, map_smul, hp0, Nat.cast_zero] at hder
        refine eq_zero_of_alternatingDerivation_smul_out (c := -((q : ℤ) + 1)) (fun _ _ _ ↦ by
          omega) (by rw [hder]; ext v; simp; ring)
      · exact hSt a (by rw [Finset.eq_univ_of_card St (by simp; omega)]; exact Finset.mem_univ a)
    · by_cases hq0 : q = 0
      · have hder := intOp_alternatingDerivation a false η
        simp only [Bool.false_eq_true, ↓reduceIte, hder0, map_smul, hq0, Nat.cast_zero] at hder
        refine eq_zero_of_alternatingDerivation_smul_out (c := (p : ℤ) + 1) (fun _ _ _ ↦ by
          omega) (by rw [hder]; ext v; simp; ring)
      · exact hSf a (by rw [Finset.eq_univ_of_card Sf (by simp; omega)]; exact Finset.mem_univ a)
  | k + 1, p, q, St, Sf, η, hη, hSt, hSf, hgt => by
    classical
    obtain ⟨hpq, hder0⟩ := ContinuousAlternatingMap.isOfType_iff.mp hη
    have hself {γ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ} (h : γ = -γ) : γ = 0 := by
      ext v; have hv := congrArg (fun A : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ ↦ A v) h
      simp only [ContinuousAlternatingMap.neg_apply] at hv
      change (γ v : ℂ) = 0; linear_combination (1 / 2 : ℂ) * hv
    refine eq_zero_of_intDz_and_intDzBar η (fun a ↦ ?_) (fun a ↦ ?_)
    · by_cases ha : a ∈ St
      · exact hSt a ha
      · have hder := intOp_alternatingDerivation a true η
        simp only [↓reduceIte, hder0, map_smul] at hder
        rcases p with _ | p
        · refine eq_zero_of_alternatingDerivation_smul_out (c := -((q : ℤ) + 1)) (fun _ _ _ ↦ by
            omega) (by rw [hder]; ext v; simp; ring)
        · refine eq_zero_of_isOfType_of_card_lt (p := p) (q := q) (insert a St) Sf (intDz a η)
            (ContinuousAlternatingMap.isOfType_iff.mpr
              ⟨by omega, by rw [hder]; ext v; simp; ring⟩)
            (fun b hb ↦ ?_) (fun b hb ↦ ?_) (by rw [Finset.card_insert_of_notMem ha]; omega)
          · rcases Finset.mem_insert.mp hb with rfl | hb
            · exact hself (intDz_intDz_anticomm b b η)
            · rw [intDz_intDz_anticomm, hSt b hb, map_zero, neg_zero]
          · have hc := intDz_intDzBar_anticomm a b η
            have hc' : intDzBar b (intDz a η) = -intDz a (intDzBar b η) := by
              rw [eq_neg_iff_add_eq_zero, add_comm]; exact eq_neg_iff_add_eq_zero.mp hc
            rw [hc', hSf b hb, map_zero, neg_zero]
    · by_cases ha : a ∈ Sf
      · exact hSf a ha
      · have hder := intOp_alternatingDerivation a false η
        simp only [Bool.false_eq_true, ↓reduceIte, hder0, map_smul] at hder
        rcases q with _ | q
        · refine eq_zero_of_alternatingDerivation_smul_out (c := (p : ℤ) + 1) (fun _ _ _ ↦ by
            omega) (by rw [hder]; ext v; simp; ring)
        · refine eq_zero_of_isOfType_of_card_lt (p := p) (q := q) St (insert a Sf) (intDzBar a η)
            (ContinuousAlternatingMap.isOfType_iff.mpr
              ⟨by omega, by rw [hder]; ext v; simp; ring⟩)
            (fun b hb ↦ by rw [intDz_intDzBar_anticomm, hSt b hb, map_zero, neg_zero])
            (fun b hb ↦ ?_) (by rw [Finset.card_insert_of_notMem ha]; omega)
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact hself (intDzBar_intDzBar_anticomm b b η)
          · rw [intDzBar_intDzBar_anticomm, hSf b hb, map_zero, neg_zero]

/-- Pointwise vanishing beyond complex dimension `d`: any alternating `(p, q)`-form on `Fin d → ℂ`
with `d < p` or `d < q` is zero. -/
theorem continuousAlternatingMap_isOfType_eq_zero_of_lt {d k p q : ℕ}
    {η : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (hη : η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) p q)
    (hgt : d < p ∨ d < q) : η = 0 := by
  rcases k with _ | k
  · have := (ContinuousAlternatingMap.isOfType_iff.mp hη).1; omega
  · exact eq_zero_of_isOfType_of_card_lt ∅ ∅ η hη (by simp) (by simp) (by simpa using hgt)

/-- Any smooth `(p, q)`-form on a `d`-dimensional complex manifold vanishes if `d < p` or
`d < q`. -/
theorem smoothForm_isOfType_eq_zero_of_lt {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] {k p q : ℕ}
    {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ k}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) N) p q) (hgt : d < p ∨ d < q) : φ = 0 := by
  apply Subtype.ext; funext x
  have hx := hφ.apply x
  rw [toEndomorphism_ofComplexManifold] at hx
  exact continuousAlternatingMap_isOfType_eq_zero_of_lt hx hgt

/-- Any smooth `L`-valued `(p, q)`-form on a `d`-dimensional complex manifold vanishes if `d < p`
or `d < q`. -/
theorem bundleDolbeaultForm_eq_zero_of_lt {d : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Fin d → ℂ) N] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N]
    {L : HolomorphicLineBundle (Fin d → ℂ) N} {W : Opens N} {p q : ℕ}
    (α : BundleDolbeaultForm L W p q) (hgt : d < p ∨ d < q) : α = 0 := by
  ext i x v
  have hzero : (α.localForm i).1 = 0 :=
    smoothForm_isOfType_eq_zero_of_lt (((ofComplexManifold _ _).mem_typeForms p q _).mp
      (α.localForm i).2) hgt
  rw [hzero]; rfl

end ComplexConjAndVanishing

/-! ### 2. Kähler orientation, `WithMetric` transport, and restriction to open subsets -/

section KahlerGeometrySetup

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]

private lemma finrank_real_fin_complex (d : ℕ) : Module.finrank ℝ (Fin d → ℂ) = 2 * d := by
  rw [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Canonical complex orientation on a complex manifold modelled on `Fin d → ℂ`, indexed by
`Fin (2 * d)`. -/
def kahlerOrientation : Manifold.Orientation 𝓘(ℝ, Fin d → ℂ) M (Fin (2 * d)) :=
  (complexManifoldOrientation (Fin d → ℂ) M).reindex
    (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ)))

/-- Pullback of `kahlerOrientation` to `WithMetric hσ.toContMDiffRiemannianMetric`. -/
def kahlerWithMetricOrientation {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) :
    Manifold.Orientation 𝓘(ℝ, Fin d → ℂ) (WithMetric hσ.toContMDiffRiemannianMetric)
      (Fin (2 * d)) :=
  (kahlerOrientation (d := d) (M := M)).pullback
    (WithMetric.contMDiff_ofWithMetric (g := hσ.toContMDiffRiemannianMetric))
    (fun x ↦ by
      rw [WithMetric.mfderiv_ofWithMetric]
      exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
    (by simp [finrank_real_fin_complex])

/-- At every point `x` of `WithMetric hσ.toContMDiffRiemannianMetric`, the tangent orientation of
`kahlerWithMetricOrientation` coincides with that of `kahlerOrientation` at `x.ofWithMetric`. -/
theorem orientationAt_kahlerWithMetricOrientation {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (x : WithMetric hσ.toContMDiffRiemannianMetric) :
    (kahlerWithMetricOrientation hσ).orientationAt x =
      (kahlerOrientation (d := d) (M := M)).orientationAt x.ofWithMetric := by
  have h := Manifold.Orientation.map_orientationAt_pullback (kahlerOrientation (d := d) (M := M))
    (WithMetric.contMDiff_ofWithMetric (g := hσ.toContMDiffRiemannianMetric))
    (fun y ↦ by rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
    (by simp [finrank_real_fin_complex]) x (ContinuousLinearEquiv.refl ℝ _)
    (WithMetric.mfderiv_ofWithMetric x).symm
  change _root_.Orientation.map (Fin (2 * d)) (LinearEquiv.refl ℝ _) _ = _ at h
  rw [_root_.Orientation.map_refl] at h
  exact h

private lemma orientationAt_kahlerOrientation (x : M) :
    (kahlerOrientation (d := d) (M := M)).orientationAt x =
      _root_.Orientation.reindex ℝ (Fin d → ℂ)
        (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ)))
        (complexOrientation (Fin d → ℂ)) := by
  simp only [kahlerOrientation, Manifold.Orientation.orientationAt_reindex,
    orientationAt_complexManifoldOrientation_eq_complexOrientation]; rfl

/-- Restrict a smooth `2`-form on `M` to an open subset `U : Opens M`. -/
def restrictKahlerForm (U : Opens M) (σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M) :
    SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) U :=
  SmoothForm.mpullback Subtype.val contMDiff_subtype_val σ

/-- Restricting a Kähler form to an open subset yields a Kähler form. -/
theorem isKahler_restrict (U : Opens M) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) : (restrictKahlerForm U σ).IsKahler (Fin d → ℂ) :=
  hσ.mpullback_of_isLocalDiffeomorph (isLocalDiffeomorph_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)))

/-- The Riemannian volume form of a Kähler metric `σ`, transported back to `M`. -/
def kahlerVolumeForm {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) :
    SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ (2 * d) :=
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) (∞ + 1) (WithMetric hσ.toContMDiffRiemannianMetric) := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ _)
  SmoothForm.mpullback (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric)
    (WithMetric.contMDiff_toWithMetric (g := hσ.toContMDiffRiemannianMetric))
    ⟨riemannianVolumeForm (kahlerWithMetricOrientation hσ),
      (isSmoothForm_riemannianVolumeForm (kahlerWithMetricOrientation hσ)).mem_smoothBundleForms⟩

/-- Pointwise evaluation of `kahlerVolumeForm`. -/
@[simp] theorem kahlerVolumeForm_apply {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (x : M) (v : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    (kahlerVolumeForm hσ).1 x v =
      riemannianVolumeForm (kahlerWithMetricOrientation hσ)
        (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) v := by
  simp only [kahlerVolumeForm, SmoothForm.coe_mpullback, mpullback_apply,
    WithMetric.mfderiv_toWithMetric_apply]

/-- Pull back a real smooth `k`-form on `M` to `WithMetric hσ.toContMDiffRiemannianMetric`. -/
def toWithMetricForm {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))
    {k : ℕ} (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ k) :
    SmoothForm 𝓘(ℝ, Fin d → ℂ) (WithMetric hσ.toContMDiffRiemannianMetric) ℝ k :=
  SmoothForm.mpullback (WithMetric.ofWithMetric (g := hσ.toContMDiffRiemannianMetric))
    WithMetric.contMDiff_ofWithMetric α

private lemma mpullback_ofWithMetric_apply {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M F k) (x : WithMetric hσ.toContMDiffRiemannianMetric)
    (v : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    (SmoothForm.mpullback (WithMetric.ofWithMetric (g := hσ.toContMDiffRiemannianMetric))
      WithMetric.contMDiff_ofWithMetric φ).1 x v = φ.1 x.ofWithMetric v := by
  simp only [SmoothForm.coe_mpullback, mpullback_apply, WithMetric.mfderiv_ofWithMetric_apply]

private lemma mpullback_toWithMetric_apply {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) (WithMetric hσ.toContMDiffRiemannianMetric) F k)
    (x : M) (v : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    (SmoothForm.mpullback (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric)
      WithMetric.contMDiff_toWithMetric φ).1 x v =
      φ.1 (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) v := by
  simp only [SmoothForm.coe_mpullback, mpullback_apply, WithMetric.mfderiv_toWithMetric_apply]

end KahlerGeometrySetup

/-! ### 3. Complexified Hodge star and pointwise Hermitian pairing -/

section ComplexHodgeStar

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]

/-- Derivation action of a real endomorphism on real-valued continuous alternating forms. -/
private def realDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} (A : V →L[ℝ] V) (α : V [⋀^Fin k]→L[ℝ] ℝ) : V [⋀^Fin k]→L[ℝ] ℝ :=
  (A.toLinearMap.alternatingDerivation α.toAlternatingMap).toContinuousAlternatingMap

private lemma realDeriv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (A : V →L[ℝ] V) (α : V [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → V) :
    realDeriv A α v = ∑ i : Fin k, α (Function.update v i (A (v i))) := by
  simp [realDeriv, LinearMap.alternatingDerivation_apply]

private lemma realDeriv_alternatingFormEquiv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {A : V →L[ℝ] V}
    (hA : ∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫) (a : ⋀[ℝ]^k V) :
    realDeriv A (alternatingFormEquiv V k a) =
      -alternatingFormEquiv V k (exteriorPower.lieMap k A.toLinearMap a) := by
  ext v
  rw [realDeriv_apply, ContinuousAlternatingMap.neg_apply, alternatingFormEquiv_apply]
  simp only [alternatingFormEquiv_apply, ← inner_sum]
  have hlie : ∑ i : Fin k, exteriorPower.ιMulti ℝ k (Function.update v i (A (v i))) =
      exteriorPower.lieMap k A.toLinearMap (exteriorPower.ιMulti ℝ k v) := by
    rw [exteriorPower.lieMap_apply_ιMulti]; rfl
  rw [hlie, real_inner_comm, exteriorPower.inner_lieMap_left hA, real_inner_comm]

private lemma realDeriv_formHodgeStar {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n k l : ℕ} [Fact (Module.finrank ℝ V = n)]
    (o : _root_.Orientation ℝ V (Fin n)) (hkl : k + l = Module.finrank ℝ V)
    {A : V →L[ℝ] V} (hA : ∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    realDeriv A (o.formHodgeStar hkl α) = o.formHodgeStar hkl (realDeriv A α) := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [Orientation.formHodgeStar_alternatingFormEquiv, realDeriv_alternatingFormEquiv hA,
    realDeriv_alternatingFormEquiv hA, map_neg, Orientation.formHodgeStar_alternatingFormEquiv,
    o.hodgeStar_lieMap hkl hA]

private lemma alternatingFormInner_realDeriv_left {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {A : V →L[ℝ] V}
    (hA : ∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫) (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner V k (realDeriv A α) β = -alternatingFormInner V k α (realDeriv A β) := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv V k).surjective α
  obtain ⟨b, rfl⟩ := (alternatingFormEquiv V k).surjective β
  rw [realDeriv_alternatingFormEquiv hA, realDeriv_alternatingFormEquiv hA, map_neg,
    LinearMap.neg_apply, map_neg, alternatingFormInner_alternatingFormEquiv,
    alternatingFormInner_alternatingFormEquiv, exteriorPower.inner_lieMap_left hA]

/-- The real Hodge star transported from `WithMetric hσ.toContMDiffRiemannianMetric` to `M`. -/
def kahlerRealHodgeStar {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))
    {k l : ℕ} (hkl : k + l = 2 * d) :
    SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ l :=
  (SmoothForm.mpullback (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric)
    WithMetric.contMDiff_toWithMetric).comp <|
    (SmoothForm.hodgeStar (kahlerWithMetricOrientation hσ) hkl).comp <|
      SmoothForm.mpullback (WithMetric.ofWithMetric (g := hσ.toContMDiffRiemannianMetric))
        WithMetric.contMDiff_ofWithMetric

private lemma kahlerRealHodgeStar_apply {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d)
    (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ k) (x : M) (v : Fin l → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    (kahlerRealHodgeStar hσ hkl α).1 x v =
      RoughForm.hodgeStar (kahlerWithMetricOrientation hσ) hkl (toWithMetricForm hσ α).1
        (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) v := by
  simp only [kahlerRealHodgeStar, toWithMetricForm, LinearMap.comp_apply,
    mpullback_toWithMetric_apply, SmoothForm.coe_hodgeStar]

private lemma kahlerRealHodgeStar_sq {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d) (hlk : l + k = 2 * d)
    (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ k) :
    kahlerRealHodgeStar hσ hlk (kahlerRealHodgeStar hσ hkl α) = (-1 : ℝ) ^ (k * l) • α := by
  ext x v
  have hcomp : toWithMetricForm hσ (kahlerRealHodgeStar hσ hkl α) =
      SmoothForm.hodgeStar (kahlerWithMetricOrientation hσ) hkl (toWithMetricForm hσ α) := by
    ext y w; rw [toWithMetricForm, mpullback_ofWithMetric_apply, SmoothForm.coe_hodgeStar]
    exact kahlerRealHodgeStar_apply hσ hkl α y.ofWithMetric w
  have h1 := congrArg (fun (η : SmoothForm 𝓘(ℝ, Fin d → ℂ)
      (WithMetric hσ.toContMDiffRiemannianMetric) ℝ k) ↦
      η.1 (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) v)
    (SmoothForm.hodgeStar_hodgeStar (kahlerWithMetricOrientation hσ) hkl hlk
      (toWithMetricForm hσ α))
  rw [kahlerRealHodgeStar_apply, hcomp, ← SmoothForm.coe_hodgeStar]
  refine h1.trans ?_
  change ((-1 : ℝ) ^ (k * l)) *
      ((toWithMetricForm hσ α).1 (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) v) =
    ((-1 : ℝ) ^ (k * l)) * (α.1 x v)
  congr 1; exact mpullback_ofWithMetric_apply hσ α _ v

/-- Complex-linear Hodge star `⋆_ℂ : Ω^k(M, ℂ) →ₗ[ℂ] Ω^l(M, ℂ)` (`k + l = 2 * d`) induced by a
Kähler form `σ` on a complex `d`-manifold `M`. -/
def complexHodgeStar {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))
    {k l : ℕ} (hkl : k + l = 2 * d) :
    SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k →ₗ[ℂ] SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ l where
  toFun φ :=
    SmoothForm.mapCoeff Complex.ofRealCLM
      (kahlerRealHodgeStar hσ hkl (SmoothForm.mapCoeff Complex.reCLM φ)) +
    Complex.I • SmoothForm.mapCoeff Complex.ofRealCLM
      (kahlerRealHodgeStar hσ hkl (SmoothForm.mapCoeff Complex.imCLM φ))
  map_add' _ _ := by simp only [map_add, smul_add]; abel
  map_smul' c φ := by
    have hre : SmoothForm.mapCoeff Complex.reCLM (c • φ) =
        c.re • SmoothForm.mapCoeff Complex.reCLM φ -
        c.im • SmoothForm.mapCoeff Complex.imCLM φ := by
      ext x v
      simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Submodule.coe_sub,
        SmoothForm.smul_toRoughForm, Pi.sub_apply, Pi.smul_apply,
        ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.mul_re]
    have him : SmoothForm.mapCoeff Complex.imCLM (c • φ) =
        c.re • SmoothForm.mapCoeff Complex.imCLM φ +
        c.im • SmoothForm.mapCoeff Complex.reCLM φ := by
      ext x v
      simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Submodule.coe_add,
        SmoothForm.smul_toRoughForm, Pi.add_apply, Pi.smul_apply,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.mul_im]
    rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
      map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    ext x v; apply Complex.ext <;> simp <;> ring

/-- Real part of `complexHodgeStar`. -/
theorem mapCoeff_re_complexHodgeStar {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) :
    SmoothForm.mapCoeff Complex.reCLM (complexHodgeStar hσ hkl φ) =
      kahlerRealHodgeStar hσ hkl (SmoothForm.mapCoeff Complex.reCLM φ) := by
  ext x v
  simp only [complexHodgeStar, LinearMap.coe_mk, AddHom.coe_mk, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, Submodule.coe_add, SmoothForm.smul_toRoughForm, Pi.add_apply,
    Pi.smul_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, smul_eq_mul]
  ring

/-- Imaginary part of `complexHodgeStar`. -/
theorem mapCoeff_im_complexHodgeStar {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) :
    SmoothForm.mapCoeff Complex.imCLM (complexHodgeStar hσ hkl φ) =
      kahlerRealHodgeStar hσ hkl (SmoothForm.mapCoeff Complex.imCLM φ) := by
  ext x v
  simp only [complexHodgeStar, LinearMap.coe_mk, AddHom.coe_mk, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, Submodule.coe_add, SmoothForm.smul_toRoughForm, Pi.add_apply,
    Pi.smul_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    Complex.imCLM_apply, Complex.ofRealCLM_apply, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, smul_eq_mul]
  ring

/-- Square of the complex-linear Hodge star: `⋆_ℂ (⋆_ℂ φ) = (-1)^k • φ` in dimension `2d`. -/
theorem complexHodgeStar_complexHodgeStar {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d) (hlk : l + k = 2 * d)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) :
    complexHodgeStar hσ hlk (complexHodgeStar hσ hkl φ) = (-1 : ℂ) ^ k • φ := by
  have hparity : (-1 : ℝ) ^ (k * l) = (-1 : ℝ) ^ k := by
    refine neg_one_pow_congr ?_
    have hev : Even (k + l) := ⟨d, by omega⟩
    rw [Nat.even_add] at hev; simp only [Nat.even_mul]; tauto
  have hre := kahlerRealHodgeStar_sq hσ hkl hlk (SmoothForm.mapCoeff Complex.reCLM φ)
  have him := kahlerRealHodgeStar_sq hσ hkl hlk (SmoothForm.mapCoeff Complex.imCLM φ)
  rw [hparity] at hre him
  ext x v
  have h1 : (((complexHodgeStar hσ hlk (complexHodgeStar hσ hkl φ)).1 x v : ℂ)).re =
      ((((-1 : ℂ) ^ k • φ).1 x v : ℂ)).re := by
    have hr := congrArg (fun (η : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ k) ↦ (η.1 x v : ℝ))
      ((mapCoeff_re_complexHodgeStar hσ hlk _).trans
        ((congrArg _ (mapCoeff_re_complexHodgeStar hσ hkl φ)).trans hre))
    simpa [Complex.mul_re, ← Complex.ofReal_neg, ← Complex.ofReal_one, ← Complex.ofReal_pow]
      using hr
  have h2 : (((complexHodgeStar hσ hlk (complexHodgeStar hσ hkl φ)).1 x v : ℂ)).im =
      ((((-1 : ℂ) ^ k • φ).1 x v : ℂ)).im := by
    have hi := congrArg (fun (η : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ k) ↦ (η.1 x v : ℝ))
      ((mapCoeff_im_complexHodgeStar hσ hlk _).trans
        ((congrArg _ (mapCoeff_im_complexHodgeStar hσ hkl φ)).trans him))
    simpa [Complex.mul_im, ← Complex.ofReal_neg, ← Complex.ofReal_one, ← Complex.ofReal_pow]
      using hi
  exact Complex.ext h1 h2

/-- The complex-linear Hodge star commutes with complex conjugation. -/
theorem complexHodgeStar_conj {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) :
    complexHodgeStar hσ hkl (conjForm φ) = conjForm (complexHodgeStar hσ hkl φ) := by
  have hre : SmoothForm.mapCoeff Complex.reCLM (conjForm φ) =
      SmoothForm.mapCoeff Complex.reCLM φ := by ext x v; simp [conjForm]
  have him : SmoothForm.mapCoeff Complex.imCLM (conjForm φ) =
      -SmoothForm.mapCoeff Complex.imCLM φ := by ext x v; simp [conjForm]
  ext x v
  apply Complex.ext
  · have hr := congrArg (fun (η : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ l) ↦ (η.1 x v : ℝ))
      ((mapCoeff_re_complexHodgeStar hσ hkl (conjForm φ)).trans
        ((congrArg _ hre).trans (mapCoeff_re_complexHodgeStar hσ hkl φ).symm))
    simpa [conjForm] using hr
  · have hi := congrArg (fun (η : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ l) ↦ (η.1 x v : ℝ))
      ((mapCoeff_im_complexHodgeStar hσ hkl (conjForm φ)).trans
        ((congrArg _ him).trans ((map_neg _ _).trans
          (congrArg Neg.neg (mapCoeff_im_complexHodgeStar hσ hkl φ).symm))))
    simpa [conjForm] using hi

private lemma toWithMetricForm_apply {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ k)
    (xg : WithMetric hσ.toContMDiffRiemannianMetric)
    (v : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) xg) :
    ((toWithMetricForm hσ α : RoughForm 𝓘(ℝ, Fin d → ℂ)
        (WithMetric hσ.toContMDiffRiemannianMetric) ℝ k) xg v) =
      (α : RoughForm 𝓘(ℝ, Fin d → ℂ) M ℝ k) xg.ofWithMetric v := by
  simp only [toWithMetricForm, SmoothForm.coe_mpullback, mpullback_apply,
    WithMetric.mfderiv_ofWithMetric_apply]

private lemma toWithMetricForm_mapCoeff_apply {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (L : ℂ →L[ℝ] ℝ)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (x : M)
    (v : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)) :
    ((toWithMetricForm hσ (SmoothForm.mapCoeff L φ) : RoughForm 𝓘(ℝ, Fin d → ℂ)
        (WithMetric hσ.toContMDiffRiemannianMetric) ℝ k)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) v) =
      L ((φ : RoughForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) x v) := by
  simp only [toWithMetricForm, SmoothForm.coe_mpullback, mpullback_apply, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply]
  rw [WithMetric.mfderiv_ofWithMetric]; rfl

private lemma toWithMetricForm_kahlerRealHodgeStar {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d)
    (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ k)
    (xg : WithMetric hσ.toContMDiffRiemannianMetric) :
    (toWithMetricForm hσ (kahlerRealHodgeStar hσ hkl α)).1 xg =
      RoughForm.hodgeStar (kahlerWithMetricOrientation hσ) hkl (toWithMetricForm hσ α).1 xg := by
  ext w; rw [toWithMetricForm_apply]; exact kahlerRealHodgeStar_apply hσ hkl α xg.ofWithMetric w

private lemma withMetricJ_eq_complex {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (x : M) (v : Fin d → ℂ) :
    (hσ.withMetricComplexStructure.toEndomorphism
        (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) v :
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x) =
      (ofComplexManifold (Fin d → ℂ) M).toEndomorphism x v := by
  have h := hσ.mfderiv_ofWithMetric_withMetricComplexStructure
    (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) v
  rw [WithMetric.mfderiv_ofWithMetric] at h; exact h

private lemma realDeriv_parts_of_isOfType {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k p q : ℕ} {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) M) p q) (x : M) :
    let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
    let Jg := hσ.withMetricComplexStructure.toEndomorphism xg
    realDeriv Jg ((toWithMetricForm hσ (SmoothForm.mapCoeff Complex.reCLM φ)).1 xg) =
      -((p : ℝ) - q) • (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.imCLM φ)).1 xg ∧
    realDeriv Jg ((toWithMetricForm hσ (SmoothForm.mapCoeff Complex.imCLM φ)).1 xg) =
      ((p : ℝ) - q) • (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.reCLM φ)).1 xg := by
  intro xg Jg
  have hx := (ContinuousAlternatingMap.isOfType_iff.mp (hφ.apply x)).2
  constructor
  · ext v; let vx : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := v
    have h1 := congrArg (fun A : TangentSpace 𝓘(ℝ, Fin d → ℂ) x [⋀^Fin k]→L[ℝ] ℂ ↦ (A vx).re) hx
    rw [realDeriv_apply]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, xg,
      toWithMetricForm_mapCoeff_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    have hsum : ∑ i : Fin k, (φ.1 x (Function.update vx i (Jg (v i))) : ℂ).re =
        ∑ i : Fin k, (φ.1 x (Function.update vx i
          ((ofComplexManifold (Fin d → ℂ) M).toEndomorphism x (vx i))) : ℂ).re :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hJ := withMetricJ_eq_complex hσ x (v i); dsimp only [Jg, xg]; rw [hJ]
    change ∑ i : Fin k, (φ.1 x (Function.update vx i (Jg (v i))) : ℂ).re =
      -((p : ℝ) - q) * (φ.1 x vx : ℂ).im
    rw [hsum]
    simp only [ContinuousLinearMap.alternatingDerivation_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
      Complex.I_re, Complex.I_im] at h1
    linarith
  · ext v; let vx : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := v
    have h1 := congrArg (fun A : TangentSpace 𝓘(ℝ, Fin d → ℂ) x [⋀^Fin k]→L[ℝ] ℂ ↦ (A vx).im) hx
    rw [realDeriv_apply]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, xg,
      toWithMetricForm_mapCoeff_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    have hsum : ∑ i : Fin k, (φ.1 x (Function.update vx i (Jg (v i))) : ℂ).im =
        ∑ i : Fin k, (φ.1 x (Function.update vx i
          ((ofComplexManifold (Fin d → ℂ) M).toEndomorphism x (vx i))) : ℂ).im :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hJ := withMetricJ_eq_complex hσ x (v i); dsimp only [Jg, xg]; rw [hJ]
    change ∑ i : Fin k, (φ.1 x (Function.update vx i (Jg (v i))) : ℂ).im =
      ((p : ℝ) - q) * (φ.1 x vx : ℂ).re
    rw [hsum]; simpa [ContinuousLinearMap.alternatingDerivation_apply] using h1

private lemma withMetricJ_skew {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))
    (x : M) (u w : TangentSpace 𝓘(ℝ, Fin d → ℂ)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)) :
    ⟪hσ.withMetricComplexStructure.toEndomorphism _ u, w⟫ =
      -⟪u, hσ.withMetricComplexStructure.toEndomorphism _ w⟫ := by
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let Jg := hσ.withMetricComplexStructure.toEndomorphism xg
  have h1 := hσ.isRiemannianHermitian_withMetricComplexStructure xg u (Jg w)
  change ⟪Jg u, hσ.withMetricComplexStructure xg (Jg w)⟫ = ⟪u, Jg w⟫ at h1
  rw [hσ.withMetricComplexStructure.apply_apply xg w, inner_neg_right] at h1; linarith

private lemma realDeriv_roughHodgeStar {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ E H} [IsManifold I 1 N]
    [RiemannianBundle fun x : N ↦ TangentSpace I x] {m k l : ℕ}
    (o : Manifold.Orientation I N (Fin m)) (hkl : k + l = m) (x : N)
    {A : TangentSpace I x →L[ℝ] TangentSpace I x} (hA : ∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫)
    (α β : RoughForm I N ℝ k) {c : ℝ} (h : realDeriv A (α x) = c • β x) :
    realDeriv A (RoughForm.hodgeStar o hkl α x) = c • RoughForm.hodgeStar o hkl β x := by
  let _ := o.fact_finrank_tangentSpace x
  rw [RoughForm.hodgeStar_apply, RoughForm.hodgeStar_apply, realDeriv_formHodgeStar _ _ hA, h,
    map_smul]

/-- `complexHodgeStar` preserves bidegrees, sending `(p, q)`-forms to `(d - q, d - p)`-forms. -/
theorem complexHodgeStar_isOfType {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l p q : ℕ} (hkl : k + l = 2 * d) (hp : p ≤ d) (hq : q ≤ d)
    {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) M) p q) :
    (complexHodgeStar hσ hkl φ).IsOfType (ofComplexManifold (Fin d → ℂ) M) (d - q) (d - p) := by
  have hpq : p + q = k := hφ.add_eq
  rw [SmoothForm.isOfType_iff_forall]
  refine ⟨by omega, fun x ↦ ContinuousAlternatingMap.isOfType_iff.mpr ⟨by omega, ?_⟩⟩
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let Jg := hσ.withMetricComplexStructure.toEndomorphism xg
  obtain ⟨hφr, hφi⟩ := realDeriv_parts_of_isOfType hσ hφ x
  have hstar_re := realDeriv_roughHodgeStar (kahlerWithMetricOrientation hσ) hkl xg
    (withMetricJ_skew hσ x) _ _ hφr
  have hstar_im := realDeriv_roughHodgeStar (kahlerWithMetricOrientation hσ) hkl xg
    (withMetricJ_skew hσ x) _ _ hφi
  rw [← toWithMetricForm_kahlerRealHodgeStar, ← toWithMetricForm_kahlerRealHodgeStar] at hstar_re
  rw [← toWithMetricForm_kahlerRealHodgeStar, ← toWithMetricForm_kahlerRealHodgeStar] at hstar_im
  have hdiff : ((d - q : ℕ) : ℂ) - ((d - p : ℕ) : ℂ) = (p : ℂ) - q := by
    rw [Nat.cast_sub hq, Nat.cast_sub hp]; ring
  rw [hdiff]; ext v; let vg : Fin l → TangentSpace 𝓘(ℝ, Fin d → ℂ) xg := v
  have hr1 := congrArg (fun A : TangentSpace 𝓘(ℝ, Fin d → ℂ) xg [⋀^Fin l]→L[ℝ] ℝ ↦ A vg) hstar_re
  have hi1 := congrArg (fun A : TangentSpace 𝓘(ℝ, Fin d → ℂ) xg [⋀^Fin l]→L[ℝ] ℝ ↦ A vg) hstar_im
  rw [realDeriv_apply] at hr1 hi1
  simp only [toWithMetricForm_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hr1 hi1
  have hre_eq (w : Fin l → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
      ((complexHodgeStar hσ hkl φ).1 x w : ℂ).re =
        (kahlerRealHodgeStar hσ hkl (SmoothForm.mapCoeff Complex.reCLM φ)).1 x w := by
    simpa only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply] using
      congrArg (fun (η : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ l) ↦ (η.1 x w : ℝ))
        (mapCoeff_re_complexHodgeStar hσ hkl φ)
  have him_eq (w : Fin l → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
      ((complexHodgeStar hσ hkl φ).1 x w : ℂ).im =
        (kahlerRealHodgeStar hσ hkl (SmoothForm.mapCoeff Complex.imCLM φ)).1 x w := by
    simpa only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.imCLM_apply] using
      congrArg (fun (η : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ l) ↦ (η.1 x w : ℝ))
        (mapCoeff_im_complexHodgeStar hσ hkl φ)
  apply Complex.ext
  · simp only [ContinuousLinearMap.alternatingDerivation_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.re_sum, hre_eq]
    have hsum : ∑ i : Fin l, ((kahlerRealHodgeStar hσ hkl (SmoothForm.mapCoeff Complex.reCLM φ)).1 x
          (Function.update v i ((ofComplexManifold (Fin d → ℂ) M).toEndomorphism x (v i))) : ℝ) =
        ∑ i : Fin l, ((kahlerRealHodgeStar hσ hkl (SmoothForm.mapCoeff Complex.reCLM φ)).1 x
          (Function.update v i (Jg (vg i))) : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hJ := withMetricJ_eq_complex hσ x (v i); dsimp only [Jg, xg, vg]; rw [hJ]
    rw [hsum, show ∑ i : Fin l, ((kahlerRealHodgeStar hσ hkl
          (SmoothForm.mapCoeff Complex.reCLM φ)).1 x (Function.update v i (Jg (vg i))) : ℝ) =
        -((p : ℝ) - q) * (kahlerRealHodgeStar hσ hkl (SmoothForm.mapCoeff Complex.imCLM φ)).1 x v
      from hr1, ← him_eq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.natCast_re,
      Complex.natCast_im, Complex.I_re, Complex.I_im]; ring
  · simp only [ContinuousLinearMap.alternatingDerivation_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.im_sum, him_eq]
    have hsum : ∑ i : Fin l, ((kahlerRealHodgeStar hσ hkl (SmoothForm.mapCoeff Complex.imCLM φ)).1 x
          (Function.update v i ((ofComplexManifold (Fin d → ℂ) M).toEndomorphism x (v i))) : ℝ) =
        ∑ i : Fin l, ((kahlerRealHodgeStar hσ hkl (SmoothForm.mapCoeff Complex.imCLM φ)).1 x
          (Function.update v i (Jg (vg i))) : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hJ := withMetricJ_eq_complex hσ x (v i); dsimp only [Jg, xg, vg]; rw [hJ]
    rw [hsum, show ∑ i : Fin l, ((kahlerRealHodgeStar hσ hkl
          (SmoothForm.mapCoeff Complex.imCLM φ)).1 x (Function.update v i (Jg (vg i))) : ℝ) =
        ((p : ℝ) - q) * (kahlerRealHodgeStar hσ hkl (SmoothForm.mapCoeff Complex.reCLM φ)).1 x v
      from hi1, ← hre_eq]
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.natCast_re,
      Complex.natCast_im, Complex.I_re, Complex.I_im]; ring

/-- Complex-linear Hodge star restricted to `(p, q)`-forms, landing in `(d - q, d - p)`-forms
when `p ≤ d` and `q ≤ d`. -/
def complexHodgeStarType {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))
    {p q : ℕ} (hp : p ≤ d) (hq : q ≤ d) :
    (ofComplexManifold (Fin d → ℂ) M).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold (Fin d → ℂ) M).typeForms (F := ℂ) (d - q) (d - p) where
  toFun φ :=
    ⟨complexHodgeStar hσ (show p + q + ((d - q) + (d - p)) = 2 * d by omega) φ.1,
      ((ofComplexManifold (Fin d → ℂ) M).mem_typeForms (d - q) (d - p) _).mpr <|
        complexHodgeStar_isOfType hσ (by omega) hp hq
          (((ofComplexManifold (Fin d → ℂ) M).mem_typeForms p q _).mp φ.2)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Underlying smooth form of `complexHodgeStarType`. -/
@[simp] theorem complexHodgeStarType_coe {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q : ℕ} (hp : p ≤ d) (hq : q ≤ d)
    (φ : (ofComplexManifold (Fin d → ℂ) M).typeForms (F := ℂ) p q) :
    (complexHodgeStarType hσ hp hq φ).1 =
      complexHodgeStar hσ (show p + q + ((d - q) + (d - p)) = 2 * d by omega) φ.1 := rfl

/-- `complexHodgeStar` is `C^∞(M, ℂ)`-linear at every point. -/
theorem complexHodgeStar_smulSmooth {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d)
    (g : M → ℂ) (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (x : M) :
    (complexHodgeStar hσ hkl (smulSmoothForm g hg φ)).1 x =
      g x • (complexHodgeStar hσ hkl φ).1 x := by
  have hstar0 (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ k) (hα : α.1 x = 0) :
      (kahlerRealHodgeStar hσ hkl α).1 x = 0 := by
    ext v; rw [kahlerRealHodgeStar_apply, RoughForm.hodgeStar_apply]
    have hpb : (toWithMetricForm hσ α).1
        (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) = 0 := by
      ext w; rw [toWithMetricForm_apply, hα]; rfl
    rw [hpb, map_zero]; rfl
  let ψ := smulSmoothForm g hg φ - g x • φ
  have h1 : (complexHodgeStar hσ hkl ψ).1 x = 0 := by
    have hψ0 (v : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : (ψ.1 x v : ℂ) = 0 := by
      simp only [ψ, Submodule.coe_sub, SmoothForm.smul_toRoughForm, Pi.sub_apply, Pi.smul_apply,
        ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
        smulSmoothForm_apply, smul_eq_mul, sub_self]
    have hre0 : (SmoothForm.mapCoeff Complex.reCLM ψ).1 x = 0 := by
      ext v; simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, hψ0, map_zero]; rfl
    have him0 : (SmoothForm.mapCoeff Complex.imCLM ψ).1 x = 0 := by
      ext v; simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, hψ0, map_zero]; rfl
    ext v; apply Complex.ext
    · have hr := congrArg (fun (η : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ l) ↦ (η.1 x v : ℝ))
        (mapCoeff_re_complexHodgeStar hσ hkl ψ)
      have h0 : (kahlerRealHodgeStar hσ hkl (SmoothForm.mapCoeff Complex.reCLM ψ)).1 x v = 0 := by
        rw [hstar0 _ hre0]; rfl
      simpa only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply, Complex.zero_re] using hr.trans h0
    · have hi := congrArg (fun (η : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ l) ↦ (η.1 x v : ℝ))
        (mapCoeff_im_complexHodgeStar hσ hkl ψ)
      have h0 : (kahlerRealHodgeStar hσ hkl (SmoothForm.mapCoeff Complex.imCLM ψ)).1 x v = 0 := by
        rw [hstar0 _ him0]; rfl
      simpa only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.imCLM_apply,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply, Complex.zero_im] using hi.trans h0
  exact sub_eq_zero.mp (by simpa only [ψ, map_sub, map_smul, Submodule.coe_sub,
    SmoothForm.smul_toRoughForm, Pi.sub_apply, Pi.smul_apply] using h1)

private def hermFormInnerAt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (u₁ v₁ u₂ v₂ : V [⋀^Fin k]→L[ℝ] ℝ) : ℂ :=
  ⟨alternatingFormInner V k u₁ u₂ + alternatingFormInner V k v₁ v₂,
   alternatingFormInner V k u₁ v₂ - alternatingFormInner V k v₁ u₂⟩

private lemma hermFormInnerAt_add_left {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (u₁ u₁' v₁ v₁' u₂ v₂ : V [⋀^Fin k]→L[ℝ] ℝ) :
    hermFormInnerAt (u₁ + u₁') (v₁ + v₁') u₂ v₂ =
      hermFormInnerAt u₁ v₁ u₂ v₂ + hermFormInnerAt u₁' v₁' u₂ v₂ := by
  apply Complex.ext <;> simp [hermFormInnerAt] <;> ring

private lemma hermFormInnerAt_smul_left {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (c : ℂ) (u₁ v₁ u₂ v₂ : V [⋀^Fin k]→L[ℝ] ℝ) :
    hermFormInnerAt (c.re • u₁ - c.im • v₁) (c.re • v₁ + c.im • u₁) u₂ v₂ =
      conj c * hermFormInnerAt u₁ v₁ u₂ v₂ := by
  apply Complex.ext <;>
    simp only [hermFormInnerAt, map_sub, map_add, map_smul, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im] <;> ring

/-- Pointwise Hermitian inner product `⟨φ, ψ⟩_x` of smooth `ℂ`-valued `k`-forms induced by a
Kähler form `σ` (conjugate-linear in `φ`, `ℂ`-linear in `ψ`). -/
def kahlerPointwiseInner {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))
    {k : ℕ} (φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (x : M) : ℂ :=
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let u₁ := (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.reCLM φ)).1 xg
  let v₁ := (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.imCLM φ)).1 xg
  let u₂ := (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.reCLM ψ)).1 xg
  let v₂ := (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.imCLM ψ)).1 xg
  ⟨alternatingFormInner (TangentSpace 𝓘(ℝ, Fin d → ℂ) xg) k u₁ u₂ +
      alternatingFormInner (TangentSpace 𝓘(ℝ, Fin d → ℂ) xg) k v₁ v₂,
    alternatingFormInner (TangentSpace 𝓘(ℝ, Fin d → ℂ) xg) k u₁ v₂ -
      alternatingFormInner (TangentSpace 𝓘(ℝ, Fin d → ℂ) xg) k v₁ u₂⟩

private lemma roughForm_wedge_eq_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [RiemannianBundle (fun x : N ↦ TangentSpace 𝓘(ℝ, E) x)] {k l : ℕ}
    (α : RoughForm 𝓘(ℝ, E) N ℝ k) (β : RoughForm 𝓘(ℝ, E) N ℝ l) (x : N)
    (v : Fin (k + l) → TangentSpace 𝓘(ℝ, E) x) :
    RoughForm.wedge α β x v = (α x).wedge (β x) v := by
  rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def]

private lemma wedge_real_kahlerRealHodgeStar {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d)
    (α β : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ k) (x : M)
    (v : Fin (k + l) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ((SmoothForm.wedge α (kahlerRealHodgeStar hσ hkl β)).1 x v : ℝ) =
      alternatingFormInner (TangentSpace 𝓘(ℝ, Fin d → ℂ)
            (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)) k
          ((toWithMetricForm hσ α).1 (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x))
          ((toWithMetricForm hσ β).1 (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)) *
        (kahlerVolumeForm hσ).1 x (v ∘ finCongr hkl.symm) := by
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let vg : Fin (k + l) → TangentSpace 𝓘(ℝ, Fin d → ℂ) xg := v
  let αg := toWithMetricForm hσ α
  let βg := toWithMetricForm hσ (kahlerRealHodgeStar hσ hkl β)
  have h1 : ((SmoothForm.wedge α (kahlerRealHodgeStar hσ hkl β)).1 x v : ℝ) =
      RoughForm.wedge αg.1 βg.1 xg vg := by
    rw [SmoothForm.coe_wedge, RoughForm.wedge_apply, RoughForm.wedge_apply]
    congr 1; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    congr 1; simp only [αg, βg, toWithMetricForm_apply]; rfl
  have hβ : βg.1 xg = RoughForm.hodgeStar (kahlerWithMetricOrientation hσ) hkl
      (toWithMetricForm hσ β).1 xg :=
    toWithMetricForm_kahlerRealHodgeStar hσ hkl β xg
  rw [h1, roughForm_wedge_eq_apply, hβ, kahlerVolumeForm_apply]
  exact RoughForm.wedge_hodgeStar_apply (kahlerWithMetricOrientation hσ) hkl
    (toWithMetricForm hσ α).1 (toWithMetricForm hσ β).1 xg vg

/-- **Wedge characterization of the complex Hodge star**:
`conj(φ) ∧ ⋆_ℂ ψ = ⟨φ, ψ⟩ · vol_σ`. -/
theorem wedgeC_conjForm_complexHodgeStar {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d)
    (φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (x : M)
    (v : Fin (k + l) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ((SmoothForm.wedgeWith mulℂ (conjForm φ) (complexHodgeStar hσ hkl ψ)).1 x v : ℂ) =
      kahlerPointwiseInner hσ φ ψ x * (kahlerVolumeForm hσ).1 x (v ∘ finCongr hkl.symm) := by
  let u₁ := SmoothForm.mapCoeff Complex.reCLM φ
  let v₁ := SmoothForm.mapCoeff Complex.imCLM φ
  let u₂ := SmoothForm.mapCoeff Complex.reCLM ψ
  let v₂ := SmoothForm.mapCoeff Complex.imCLM ψ
  have hdecomp : conjForm φ =
      SmoothForm.mapCoeff Complex.ofRealCLM u₁ +
        -(Complex.I • SmoothForm.mapCoeff Complex.ofRealCLM v₁) := by
    ext y w; apply Complex.ext <;> simp [u₁, v₁, conjForm]
  have hofReal_wedge (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ k)
      (β : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℝ l) :
      ((SmoothForm.wedgeWith mulℂ (SmoothForm.mapCoeff Complex.ofRealCLM α)
          (SmoothForm.mapCoeff Complex.ofRealCLM β)).1 x v : ℂ) =
        (((SmoothForm.wedge α β).1 x v : ℝ) : ℂ) := by
    have h1 : SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.wedge α β) =
        SmoothForm.wedgeWith mulℂ (SmoothForm.mapCoeff Complex.ofRealCLM α)
          (SmoothForm.mapCoeff Complex.ofRealCLM β) := by
      rw [SmoothForm.wedge_def]
      exact SmoothForm.mapCoeff_wedgeWith (ContinuousLinearMap.mul ℝ ℝ) mulℂ
        Complex.ofRealCLM Complex.ofRealCLM Complex.ofRealCLM
        (fun a b ↦ by simp [mulℂ_apply]) α β
    rw [← h1, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply]
  have hI_l (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (β : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ l) :
      SmoothForm.wedgeWith mulℂ (Complex.I • α) β = Complex.I • SmoothForm.wedgeWith mulℂ α β :=
    SmoothForm.wedgeWith_bilinearRestrictScalars_smul_left (μ := ContinuousLinearMap.mul ℂ ℂ) _ _ _
  have hI_r (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (β : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ l) :
      SmoothForm.wedgeWith mulℂ α (Complex.I • β) = Complex.I • SmoothForm.wedgeWith mulℂ α β :=
    SmoothForm.wedgeWith_bilinearRestrictScalars_smul_right (μ := ContinuousLinearMap.mul ℂ ℂ) _ _ _
  rw [hdecomp]
  change ((SmoothForm.wedgeWith mulℂ _
      (SmoothForm.mapCoeff Complex.ofRealCLM (kahlerRealHodgeStar hσ hkl u₂) +
        Complex.I • SmoothForm.mapCoeff Complex.ofRealCLM (kahlerRealHodgeStar hσ hkl v₂))).1 x v
      : ℂ) = _
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, hI_l, hI_r,
    Submodule.coe_add, Submodule.coe_neg, SmoothForm.smul_toRoughForm, Pi.add_apply,
    Pi.neg_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    hofReal_wedge, wedge_real_kahlerRealHodgeStar]
  apply Complex.ext <;> simp [kahlerPointwiseInner, u₁, v₁, u₂, v₂] <;> ring

/-- Hermitian symmetry of `kahlerPointwiseInner`. -/
theorem kahlerPointwiseInner_conj_symm {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (x : M) :
    conj (kahlerPointwiseInner hσ ψ φ x) = kahlerPointwiseInner hσ φ ψ x := by
  apply Complex.ext <;>
    simp only [kahlerPointwiseInner, Complex.conj_re, Complex.conj_im, alternatingFormInner_comm]
  ring

/-- Additivity of `kahlerPointwiseInner` in the first argument. -/
theorem kahlerPointwiseInner_add_left {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (φ₁ φ₂ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (x : M) :
    kahlerPointwiseInner hσ (φ₁ + φ₂) ψ x =
      kahlerPointwiseInner hσ φ₁ ψ x + kahlerPointwiseInner hσ φ₂ ψ x := by
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  have hadd (L : ℂ →L[ℝ] ℝ) :
      (toWithMetricForm hσ (SmoothForm.mapCoeff L (φ₁ + φ₂))).1 xg =
        (toWithMetricForm hσ (SmoothForm.mapCoeff L φ₁)).1 xg +
        (toWithMetricForm hσ (SmoothForm.mapCoeff L φ₂)).1 xg := by
    have h1 : toWithMetricForm hσ (SmoothForm.mapCoeff L (φ₁ + φ₂)) =
        toWithMetricForm hσ (SmoothForm.mapCoeff L φ₁) +
        toWithMetricForm hσ (SmoothForm.mapCoeff L φ₂) := by simp only [toWithMetricForm, map_add]
    rw [h1]; rfl
  change hermFormInnerAt _ _ _ _ = hermFormInnerAt _ _ _ _ + hermFormInnerAt _ _ _ _
  rw [hadd Complex.reCLM, hadd Complex.imCLM, hermFormInnerAt_add_left]

/-- Conjugate-linearity of `kahlerPointwiseInner` in the first argument. -/
theorem kahlerPointwiseInner_smul_left {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (c : ℂ) (φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k)
    (x : M) :
    kahlerPointwiseInner hσ (c • φ) ψ x = conj c * kahlerPointwiseInner hσ φ ψ x := by
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  have hre : (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.reCLM (c • φ))).1 xg =
      c.re • (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.reCLM φ)).1 xg -
        c.im • (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.imCLM φ)).1 xg := by
    ext v; let vx : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := v
    rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply]
    simp only [xg, toWithMetricForm_mapCoeff_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    change ((c • φ.1 x) vx : ℂ).re = c.re * (φ.1 x vx : ℂ).re - c.im * (φ.1 x vx : ℂ).im
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.mul_re]
  have him : (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.imCLM (c • φ))).1 xg =
      c.re • (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.imCLM φ)).1 xg +
        c.im • (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.reCLM φ)).1 xg := by
    ext v; let vx : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := v
    rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply]
    simp only [xg, toWithMetricForm_mapCoeff_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    change ((c • φ.1 x) vx : ℂ).im = c.re * (φ.1 x vx : ℂ).im + c.im * (φ.1 x vx : ℂ).re
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.mul_im]
  change hermFormInnerAt _ _ _ _ = conj c * hermFormInnerAt _ _ _ _
  rw [hre, him, hermFormInnerAt_smul_left]

/-- Additivity of `kahlerPointwiseInner` in the second argument. -/
theorem kahlerPointwiseInner_add_right {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (φ ψ₁ ψ₂ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (x : M) :
    kahlerPointwiseInner hσ φ (ψ₁ + ψ₂) x =
      kahlerPointwiseInner hσ φ ψ₁ x + kahlerPointwiseInner hσ φ ψ₂ x := by
  rw [← kahlerPointwiseInner_conj_symm hσ φ (ψ₁ + ψ₂), kahlerPointwiseInner_add_left, map_add,
    kahlerPointwiseInner_conj_symm, kahlerPointwiseInner_conj_symm]

/-- `ℂ`-linearity of `kahlerPointwiseInner` in the second argument. -/
theorem kahlerPointwiseInner_smul_right {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (c : ℂ) (φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k)
    (x : M) :
    kahlerPointwiseInner hσ φ (c • ψ) x = c * kahlerPointwiseInner hσ φ ψ x := by
  rw [← kahlerPointwiseInner_conj_symm hσ φ (c • ψ), kahlerPointwiseInner_smul_left, map_mul,
    Complex.conj_conj, kahlerPointwiseInner_conj_symm]

/-- Diagonal real part of `kahlerPointwiseInner` is nonnegative. -/
theorem kahlerPointwiseInner_self_re_nonneg {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (x : M) :
    0 ≤ (kahlerPointwiseInner hσ φ φ x).re :=
  add_nonneg (alternatingFormInner_self_nonneg _) (alternatingFormInner_self_nonneg _)

/-- Diagonal imaginary part of `kahlerPointwiseInner` vanishes. -/
theorem kahlerPointwiseInner_self_im {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (x : M) :
    (kahlerPointwiseInner hσ φ φ x).im = 0 := by
  simp [kahlerPointwiseInner, alternatingFormInner_comm]

/-- Positive definiteness of `kahlerPointwiseInner` at a point `x`. -/
theorem kahlerPointwiseInner_self_eq_zero_iff {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (x : M) :
    kahlerPointwiseInner hσ φ φ x = 0 ↔ φ.1 x = 0 := by
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hre : (kahlerPointwiseInner hσ φ φ x).re = 0 := congrArg Complex.re h
    have h0 := (add_eq_zero_iff_of_nonneg (alternatingFormInner_self_nonneg _)
      (alternatingFormInner_self_nonneg _)).mp hre
    have h1 := alternatingFormInner_self_eq_zero.mp h0.1
    have h2 := alternatingFormInner_self_eq_zero.mp h0.2
    ext v
    let vg : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) xg := v
    have hv1 := congrArg (fun A : TangentSpace 𝓘(ℝ, Fin d → ℂ) xg [⋀^Fin k]→L[ℝ] ℝ ↦ A vg) h1
    have hv2 := congrArg (fun A : TangentSpace 𝓘(ℝ, Fin d → ℂ) xg [⋀^Fin k]→L[ℝ] ℝ ↦ A vg) h2
    rw [toWithMetricForm_mapCoeff_apply] at hv1 hv2
    exact Complex.ext hv1 hv2
  · have h1 : (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.reCLM φ)).1 xg = 0 := by
      ext v; rw [toWithMetricForm_mapCoeff_apply, h]; rfl
    have h2 : (toWithMetricForm hσ (SmoothForm.mapCoeff Complex.imCLM φ)).1 xg = 0 := by
      ext v; rw [toWithMetricForm_mapCoeff_apply, h]; rfl
    apply Complex.ext <;> simp [kahlerPointwiseInner, xg, h1, h2, map_zero]

private lemma hermInner_eq_zero_of_realDeriv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {A : V →L[ℝ] V}
    (hA : ∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫) {c₁ c₂ : ℝ} (hne : c₁ ≠ c₂)
    {u₁ v₁ u₂ v₂ : V [⋀^Fin k]→L[ℝ] ℝ}
    (hu₁ : realDeriv A u₁ = -c₁ • v₁) (hv₁ : realDeriv A v₁ = c₁ • u₁)
    (hu₂ : realDeriv A u₂ = -c₂ • v₂) (hv₂ : realDeriv A v₂ = c₂ • u₂) :
    hermFormInnerAt u₁ v₁ u₂ v₂ = 0 := by
  have h1 := alternatingFormInner_realDeriv_left hA u₁ v₂
  have h2 := alternatingFormInner_realDeriv_left hA v₁ u₂
  have h3 := alternatingFormInner_realDeriv_left hA u₁ u₂
  have h4 := alternatingFormInner_realDeriv_left hA v₁ v₂
  rw [hu₁, hv₂] at h1; rw [hv₁, hu₂] at h2; rw [hu₁, hu₂] at h3; rw [hv₁, hv₂] at h4
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1 h2 h3 h4
  have hsub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  apply Complex.ext
  · unfold hermFormInnerAt; dsimp only
    exact (mul_eq_zero.mp (show (c₁ - c₂) * _ = 0 by linear_combination h2 - h1)).resolve_left hsub
  · unfold hermFormInnerAt; dsimp only
    exact (mul_eq_zero.mp (show (c₁ - c₂) * _ = 0 by linear_combination h3 + h4)).resolve_left hsub

/-- **Orthogonality of distinct bidegrees**: forms of distinct types `(p₁, q₁) ≠ (p₂, q₂)` of the
same total degree are pointwise orthogonal for `kahlerPointwiseInner`. -/
theorem kahlerPointwiseInner_eq_zero_of_isOfType_ne {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k p₁ q₁ p₂ q₂ : ℕ}
    {φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) M) p₁ q₁)
    (hψ : ψ.IsOfType (ofComplexManifold (Fin d → ℂ) M) p₂ q₂)
    (hne : (p₁, q₁) ≠ (p₂, q₂)) (x : M) :
    kahlerPointwiseInner hσ φ ψ x = 0 := by
  obtain ⟨hφr, hφi⟩ := realDeriv_parts_of_isOfType hσ hφ x
  obtain ⟨hψr, hψi⟩ := realDeriv_parts_of_isOfType hσ hψ x
  have hne' : ((p₁ : ℝ) - q₁) ≠ ((p₂ : ℝ) - q₂) := fun heq ↦ hne <| by
    have h1' := hφ.add_eq; have h2' := hψ.add_eq
    have hnat : p₁ + q₂ = p₂ + q₁ := Nat.cast_injective (R := ℝ) (by push_cast; linarith)
    exact Prod.ext (by omega) (by omega)
  change hermFormInnerAt _ _ _ _ = 0
  exact hermInner_eq_zero_of_realDeriv (withMetricJ_skew hσ x) hne' hφr hφi hψr hψi

private lemma mfderiv_ofWithMetric_val {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (xg : WithMetric hσ.toContMDiffRiemannianMetric)
    (u : TangentSpace 𝓘(ℝ, Fin d → ℂ) xg) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (WithMetric.ofWithMetric : WithMetric hσ.toContMDiffRiemannianMetric → M) xg u :
        TangentSpace 𝓘(ℝ, Fin d → ℂ) xg.ofWithMetric) = (u : Fin d → ℂ) :=
  congrArg (fun L : TangentSpace 𝓘(ℝ, Fin d → ℂ) xg →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) xg.ofWithMetric ↦ (L u : Fin d → ℂ))
    (WithMetric.mfderiv_ofWithMetric (g := hσ.toContMDiffRiemannianMetric) xg)

private lemma kahler_inner_eq {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (x : M)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)) :
    inner ℝ u v = (σ.1 x ![u, fun a ↦ Complex.I * v a] : ℝ) := by
  rw [WithMetric.inner_def, hσ.toContMDiffRiemannianMetric_inner, SmoothBundleForm.eval₂_apply,
    mfderiv_ofWithMetric_val, mfderiv_ofWithMetric_val]
  let u' : TangentSpace 𝓘(ℝ, Fin d → ℂ) x := (u : Fin d → ℂ)
  let v' : TangentSpace 𝓘(ℝ, Fin d → ℂ) x := (v : Fin d → ℂ)
  have hJv : (ofComplexManifold (Fin d → ℂ) M).toEndomorphism x v' =
      ((fun a ↦ Complex.I * v a : Fin d → ℂ) : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) := by
    rw [toEndomorphism_ofComplexManifold]; rfl
  change (σ.1 x ![u', (ofComplexManifold (Fin d → ℂ) M).toEndomorphism x v'] : ℝ) = _
  rw [hJv]

/-- **Agreement with `KollarFlatKahler.hermFormInner`** at a flat point where the Kähler form
equals `stdKahlerForm d` in the tangent model `Fin d → ℂ`. -/
theorem kahlerPointwiseInner_eq_hermFormInner {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) (x : M)
    (hflat : ∀ u v : Fin d → ℂ, (σ.1 x ![u, v] : ℂ) = stdKahlerForm d ![u, v]) :
    kahlerPointwiseInner hσ φ ψ x = hermFormInner (φ.1 x) (ψ.1 x) := by
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  have hinner (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) xg) :
      inner ℝ u v = ∑ a : Fin d, ((u a).re * (v a).re + (u a).im * (v a).im) := by
    let u0 : Fin d → ℂ := u; let v0 : Fin d → ℂ := v
    have hre := congrArg Complex.re (hflat u0 (fun a ↦ Complex.I * v0 a))
    rw [Complex.ofReal_re, stdKahlerForm_apply, Complex.re_sum] at hre
    rw [kahler_inner_eq hσ x u v]
    exact hre.trans (Finset.sum_congr rfl fun a _ ↦ by
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        u0, v0]; ring)
  let e : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) xg := fun r ↦ stdRealBasisVec d r
  have hon : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]; intro r s; rw [hinner]
    have hsum1 (a : Fin d) (f : Fin d → ℝ) (hf : ∀ b ≠ a, f b = 0) : ∑ b : Fin d, f b = f a :=
      Finset.sum_eq_single a (fun b _ hb ↦ hf b hb) (fun h ↦ absurd (Finset.mem_univ a) h)
    have hne_div (hr : r.1 % 2 = s.1 % 2) (hrs : r ≠ s) :
        (⟨r.1 / 2, by omega⟩ : Fin d) ≠ ⟨s.1 / 2, by omega⟩ := fun hc ↦
      hrs (Fin.ext (by have := congrArg Fin.val hc; dsimp at this; omega))
    by_cases hr : r.1 % 2 = 0 <;> by_cases hs : s.1 % 2 = 0
    · simp only [e, stdRealBasisVec_even r hr, stdRealBasisVec_even s hs, stdRealVec_eval]
      rw [hsum1 ⟨r.1 / 2, by omega⟩ _ (fun b hb ↦ by simp [Pi.single_eq_of_ne hb])]
      by_cases hrs : r = s
      · subst hrs; simp
      · simp [hrs, Pi.single_eq_of_ne (hne_div (by omega) hrs)]
    · simp only [show r ≠ s by rintro rfl; exact hs hr, ↓reduceIte, e,
        stdRealBasisVec_even r hr, stdRealBasisVec_odd s hs, stdRealVec_eval, stdImagVec_eval]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp only [Pi.single_apply]; split_ifs <;> simp
    · simp only [show r ≠ s by rintro rfl; exact hr hs, ↓reduceIte, e,
        stdRealBasisVec_odd r hr, stdRealBasisVec_even s hs, stdRealVec_eval, stdImagVec_eval]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp only [Pi.single_apply]; split_ifs <;> simp
    · simp only [e, stdRealBasisVec_odd r hr, stdRealBasisVec_odd s hs, stdImagVec_eval]
      rw [hsum1 ⟨r.1 / 2, by omega⟩ _ (fun b hb ↦ by simp [Pi.single_eq_of_ne hb])]
      by_cases hrs : r = s
      · subst hrs; simp
      · simp [hrs, Pi.single_eq_of_ne (hne_div (by omega) hrs)]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range e) := by
    intro u _; let u' : Fin d → ℂ := u
    have hu' : u' = ∑ a : Fin d, ((u' a).re • stdRealBasisVec d ⟨2 * a.1, by omega⟩ +
        (u' a).im • stdRealBasisVec d ⟨2 * a.1 + 1, by omega⟩) := by
      ext r; simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single r]
      · rw [stdRealBasisVec_even _ (by simp), stdRealBasisVec_odd _ (by dsimp; omega),
          stdRealVec_eval, stdImagVec_eval]
        simp [show (2 * r.1 + 1) / 2 = r.1 by omega, Complex.re_add_im]
      · intro a _ har
        rw [stdRealBasisVec_even _ (by simp), stdRealBasisVec_odd _ (by dsimp; omega),
          stdRealVec_eval, stdImagVec_eval]
        have hne' : (⟨(2 * a.1 + 1) / 2, by omega⟩ : Fin d) ≠ r := fun hc ↦
          har (Fin.ext (by have := congrArg Fin.val hc; dsimp at this; omega))
        simp [Pi.single_eq_of_ne har.symm, Pi.single_eq_of_ne hne'.symm]
      · exact fun hr ↦ absurd (Finset.mem_univ r) hr
    rw [show u = ∑ a : Fin d, ((u a).re • e ⟨2 * a.1, by omega⟩ +
        (u a).im • e ⟨2 * a.1 + 1, by omega⟩) from hu']
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨2 * a.1, by omega⟩, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨2 * a.1 + 1, by omega⟩, rfl⟩))
  let b := OrthonormalBasis.mk hon hsp
  let eIdx : Set.powersetCard (Fin (2 * d)) k ≃
      {S : Finset (Fin (2 * d)) // S ∈ Finset.powersetCard k Finset.univ} :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hsum_inner (L₁ L₂ : ℂ →L[ℝ] ℝ) :
      alternatingFormInner (TangentSpace 𝓘(ℝ, Fin d → ℂ) xg) k
          ((toWithMetricForm hσ (SmoothForm.mapCoeff L₁ φ)).1 xg)
          ((toWithMetricForm hσ (SmoothForm.mapCoeff L₂ ψ)).1 xg) =
        ∑ s : {S : Finset (Fin (2 * d)) // S ∈ Finset.powersetCard k Finset.univ},
          L₁ (φ.1 x (fun i ↦ stdRealBasisVec d
            (s.1.orderEmbOfFin (Finset.mem_powersetCard.1 s.2).2 i))) *
          L₂ (ψ.1 x (fun i ↦ stdRealBasisVec d
            (s.1.orderEmbOfFin (Finset.mem_powersetCard.1 s.2).2 i))) := by
    rw [alternatingFormInner_eq_sum b]; refine Fintype.sum_equiv eIdx _ _ fun s ↦ ?_
    let ws : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) xg :=
      fun i ↦ e ((eIdx s).1.orderEmbOfFin (Finset.mem_powersetCard.1 (eIdx s).2).2 i)
    have hcomp : b ∘ Set.powersetCard.ofFinEmbEquiv.symm s = ws := by
      funext i; simp only [Function.comp_apply, b, Set.powersetCard.ofFinEmbEquiv_symm_apply, ws]
      exact congrFun (OrthonormalBasis.coe_mk hon hsp) _
    rw [hcomp, toWithMetricForm_mapCoeff_apply, toWithMetricForm_mapCoeff_apply]
  have hherm : hermFormInner (φ.1 x) (ψ.1 x) =
      ∑ s : {S : Finset (Fin (2 * d)) // S ∈ Finset.powersetCard k Finset.univ},
        (ψ.1 x (fun i ↦ stdRealBasisVec d (s.1.orderEmbOfFin (Finset.mem_powersetCard.1 s.2).2 i))
          : ℂ) * conj (φ.1 x (fun i ↦ stdRealBasisVec d
            (s.1.orderEmbOfFin (Finset.mem_powersetCard.1 s.2).2 i)) : ℂ) := by
    change inner ℂ (formCoords d k (φ.1 x)) (formCoords d k (ψ.1 x)) = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hherm]; apply Complex.ext
  · unfold kahlerPointwiseInner; dsimp only
    rw [hsum_inner, hsum_inner, ← Finset.sum_add_distrib, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]; ring
  · unfold kahlerPointwiseInner; dsimp only
    rw [hsum_inner, hsum_inner, ← Finset.sum_sub_distrib, Complex.im_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_im, Complex.conj_re,
        Complex.conj_im]; ring

private lemma alternatingFormEquiv_map_eq {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {k : ℕ} (e : V ≃ₗᵢ[ℝ] W)
    {α : V [⋀^Fin k]→L[ℝ] ℝ} {α' : W [⋀^Fin k]→L[ℝ] ℝ} {a : ⋀[ℝ]^k V}
    (ha : alternatingFormEquiv V k a = α) (hα : ∀ w : Fin k → V, α w = α' (e ∘ w)) :
    alternatingFormEquiv W k (exteriorPower.map k e.toLinearMap a) = α' := by
  ext w
  have h1 := congrArg (fun A : V [⋀^Fin k]→L[ℝ] ℝ ↦ A (e.symm ∘ w))
    (LinearIsometry.alternatingFormEquiv_map e.toLinearIsometry a)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ha, hα (e.symm ∘ w)] at h1
  have hcomp : (fun i ↦ e.toLinearIsometry.toContinuousLinearMap (e.symm (w i))) = w :=
    funext fun i ↦ e.apply_symm_apply (w i)
  have hcomp' : (e : V → W) ∘ e.symm ∘ w = w := funext fun i ↦ e.apply_symm_apply (w i)
  change alternatingFormEquiv W k (exteriorPower.map k e.toLinearMap a)
    (fun i ↦ e.toLinearIsometry.toContinuousLinearMap (e.symm (w i))) = _ at h1
  rwa [hcomp, hcomp'] at h1

private lemma formHodgeStar_congr_isometry {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {m k l : ℕ}
    [Fact (Module.finrank ℝ V = m)] [Fact (Module.finrank ℝ W = m)]
    (hklV : k + l = Module.finrank ℝ V) (hklW : k + l = Module.finrank ℝ W)
    (e : V ≃ₗᵢ[ℝ] W) (oV : _root_.Orientation ℝ V (Fin m)) (oW : _root_.Orientation ℝ W (Fin m))
    (hor : _root_.Orientation.map (Fin m) e.toLinearEquiv oV = oW)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) (α' : W [⋀^Fin k]→L[ℝ] ℝ)
    (hα : ∀ w : Fin k → V, α w = α' (e ∘ w)) (v : Fin l → V) :
    oW.formHodgeStar hklW α' (e ∘ v) = oV.formHodgeStar hklV α v := by
  obtain ⟨a, ha⟩ := (alternatingFormEquiv V k).surjective α
  rw [← ha, ← alternatingFormEquiv_map_eq e ha hα, Orientation.formHodgeStar_alternatingFormEquiv,
    Orientation.formHodgeStar_alternatingFormEquiv, ← hor, oV.hodgeStar_map e hklV hklW a]
  have h2 := congrArg (fun A : V [⋀^Fin l]→L[ℝ] ℝ ↦ A v)
    (LinearIsometry.alternatingFormEquiv_map e.toLinearIsometry (oV.hodgeStar hklV a))
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h2; exact h2

private lemma alternatingFormInner_congr_isometry {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {k : ℕ}
    (e : V ≃ₗᵢ[ℝ] W) (α β : V [⋀^Fin k]→L[ℝ] ℝ) (α' β' : W [⋀^Fin k]→L[ℝ] ℝ)
    (hα : ∀ w : Fin k → V, α w = α' (e ∘ w)) (hβ : ∀ w : Fin k → V, β w = β' (e ∘ w)) :
    alternatingFormInner V k α β = alternatingFormInner W k α' β' := by
  obtain ⟨a, ha⟩ := (alternatingFormEquiv V k).surjective α
  obtain ⟨b, hb⟩ := (alternatingFormEquiv V k).surjective β
  rw [← ha, ← hb, ← alternatingFormEquiv_map_eq e ha hα, ← alternatingFormEquiv_map_eq e hb hβ,
    alternatingFormInner_alternatingFormEquiv, alternatingFormInner_alternatingFormEquiv]
  exact (exteriorPower.inner_map_map e.toLinearIsometry a b).symm

private lemma hermFormInnerAt_congr_isometry {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {k : ℕ}
    (e : V ≃ₗᵢ[ℝ] W) (u₁ v₁ u₂ v₂ : V [⋀^Fin k]→L[ℝ] ℝ) (u₁' v₁' u₂' v₂' : W [⋀^Fin k]→L[ℝ] ℝ)
    (hu₁ : ∀ w : Fin k → V, u₁ w = u₁' (e ∘ w)) (hv₁ : ∀ w : Fin k → V, v₁ w = v₁' (e ∘ w))
    (hu₂ : ∀ w : Fin k → V, u₂ w = u₂' (e ∘ w)) (hv₂ : ∀ w : Fin k → V, v₂ w = v₂' (e ∘ w)) :
    hermFormInnerAt u₁ v₁ u₂ v₂ = hermFormInnerAt u₁' v₁' u₂' v₂' := by
  unfold hermFormInnerAt
  rw [alternatingFormInner_congr_isometry e u₁ u₂ u₁' u₂' hu₁ hu₂,
    alternatingFormInner_congr_isometry e v₁ v₂ v₁' v₂' hv₁ hv₂,
    alternatingFormInner_congr_isometry e u₁ v₂ u₁' v₂' hu₁ hv₂,
    alternatingFormInner_congr_isometry e v₁ u₂ v₁' u₂' hv₁ hu₂]

private lemma restrictKahlerForm_apply (U : Opens M) (σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M)
    (x : U) (v : Fin 2 → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ((restrictKahlerForm U σ).1 x v : ℝ) = (σ.1 x.1 (fun i ↦ (v i : Fin d → ℂ)) : ℝ) := by
  simp only [restrictKahlerForm, SmoothForm.coe_mpullback, mpullback_apply,
    Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    Manifold.tangentSpaceOpenEquiv_apply]

private def tangentIsometryOfInner {U V : Opens M}
    (gU : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : U ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x))
    (gV : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : V ↦ TangentSpace 𝓘(ℝ, Fin d → ℂ) x)) (xU : U) (xV : V)
    (hinner : ∀ u : Fin d → ℂ,
      @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric gV xV)) _ u u =
      @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric gU xU)) _ u u) :
    TangentSpace 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric gU xU) ≃ₗᵢ[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) (WithMetric.toWithMetric gV xV) where
  toLinearEquiv :=
    { toFun := fun u ↦ (u : Fin d → ℂ), invFun := fun u ↦ (u : Fin d → ℂ),
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  norm_map' u := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; congr 1; exact hinner (u : Fin d → ℂ)

private def restrictTangentIsometry {U V : Opens M} (h : U ≤ V)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (x : U) :
    TangentSpace 𝓘(ℝ, Fin d → ℂ)
        (WithMetric.toWithMetric (isKahler_restrict U hσ).toContMDiffRiemannianMetric x) ≃ₗᵢ[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ)
        (WithMetric.toWithMetric (isKahler_restrict V hσ).toContMDiffRiemannianMetric
          (Opens.inclusion h x)) :=
  tangentIsometryOfInner _ _ x (Opens.inclusion h x) fun u ↦ by
    let xU := WithMetric.toWithMetric (isKahler_restrict U hσ).toContMDiffRiemannianMetric x
    let xV := WithMetric.toWithMetric (isKahler_restrict V hσ).toContMDiffRiemannianMetric
      (Opens.inclusion h x)
    let uU : TangentSpace 𝓘(ℝ, Fin d → ℂ) xU := u
    let uV : TangentSpace 𝓘(ℝ, Fin d → ℂ) xV := u
    change @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) xV) _ uV uV =
      @inner ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) xU) _ uU uU
    rw [kahler_inner_eq (isKahler_restrict V hσ), kahler_inner_eq (isKahler_restrict U hσ),
      restrictKahlerForm_apply, restrictKahlerForm_apply]; rfl

private lemma kahlerRealHodgeStar_restrict {U V : Opens M} (h : U ≤ V)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))
    {k l : ℕ} (hkl : k + l = 2 * d) (α : SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℝ k) :
    SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h)
        (kahlerRealHodgeStar (isKahler_restrict V hσ) hkl α) =
      kahlerRealHodgeStar (isKahler_restrict U hσ) hkl
        (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) α) := by
  ext x v
  let xU := WithMetric.toWithMetric (isKahler_restrict U hσ).toContMDiffRiemannianMetric x
  let xV := WithMetric.toWithMetric (isKahler_restrict V hσ).toContMDiffRiemannianMetric
    (Opens.inclusion h x)
  let e := restrictTangentIsometry h hσ x
  have hor : _root_.Orientation.map (Fin (2 * d)) e.toLinearEquiv
      ((kahlerWithMetricOrientation (isKahler_restrict U hσ)).orientationAt xU) =
      (kahlerWithMetricOrientation (isKahler_restrict V hσ)).orientationAt xV := by
    rw [orientationAt_kahlerWithMetricOrientation, orientationAt_kahlerWithMetricOrientation,
      orientationAt_kahlerOrientation, orientationAt_kahlerOrientation]
    change _root_.Orientation.map (Fin (2 * d)) (LinearEquiv.refl ℝ (Fin d → ℂ)) _ = _
    rw [_root_.Orientation.map_refl, Equiv.refl_apply]
  let _ := (kahlerWithMetricOrientation (isKahler_restrict U hσ)).fact_finrank_tangentSpace xU
  let _ := (kahlerWithMetricOrientation (isKahler_restrict V hσ)).fact_finrank_tangentSpace xV
  have hpb_lhs : ((SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h)
      (kahlerRealHodgeStar (isKahler_restrict V hσ) hkl α)).1 x v : ℝ) =
      (kahlerRealHodgeStar (isKahler_restrict V hσ) hkl α).1 (Opens.inclusion h x) v := by
    rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply]; rfl
  have hα (w : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) xU) :
      ((toWithMetricForm (isKahler_restrict U hσ)
        (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) α)).1 xU w : ℝ) =
      ((toWithMetricForm (isKahler_restrict V hσ) α).1 xV (e ∘ w) : ℝ) := by
    rw [toWithMetricForm_apply, toWithMetricForm_apply, SmoothForm.coe_mpullback,
      mpullback_inclusion_apply]; rfl
  have hmain := formHodgeStar_congr_isometry
    (hkl.trans ((kahlerWithMetricOrientation (isKahler_restrict U hσ)).fact_finrank_tangentSpace
      xU).out.symm)
    (hkl.trans ((kahlerWithMetricOrientation (isKahler_restrict V hσ)).fact_finrank_tangentSpace
      xV).out.symm) e _ _ hor _ _ hα v
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1
      (WithMetric (isKahler_restrict V hσ).toContMDiffRiemannianMetric) :=
    IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1
      (WithMetric (isKahler_restrict U hσ).toContMDiffRiemannianMetric) :=
    IsManifold.of_le (n := ∞) (by simp)
  have hV := kahlerRealHodgeStar_apply (isKahler_restrict V hσ) hkl α (Opens.inclusion h x) v
  have hU := kahlerRealHodgeStar_apply (isKahler_restrict U hσ) hkl
    (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) α) x v
  rw [RoughForm.hodgeStar_apply] at hV hU; exact hpb_lhs.trans (hV.trans (hmain.trans hU.symm))

/-- Restriction of `complexHodgeStar` along an inclusion of open subsets `U ≤ V`. -/
theorem complexHodgeStar_restrict {U V : Opens M} (h : U ≤ V)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))
    {k l : ℕ} (hkl : k + l = 2 * d) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ k) :
    SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h)
        (complexHodgeStar (isKahler_restrict V hσ) hkl φ) =
      complexHodgeStar (isKahler_restrict U hσ) hkl
        (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) φ) := by
  have hpart (L : ℂ →L[ℝ] ℝ) (hL : ∀ {W : Opens M} (hW : (restrictKahlerForm W σ).IsKahler _)
      (γ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ k),
      SmoothForm.mapCoeff L (complexHodgeStar hW hkl γ) =
        kahlerRealHodgeStar hW hkl (SmoothForm.mapCoeff L γ)) :
      SmoothForm.mapCoeff L (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h)
        (complexHodgeStar (isKahler_restrict V hσ) hkl φ)) =
      SmoothForm.mapCoeff L (complexHodgeStar (isKahler_restrict U hσ) hkl
        (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) φ)) :=
    (SmoothForm.mpullback_mapCoeff L _ _ _).symm.trans <|
      (congrArg _ (hL (isKahler_restrict V hσ) φ)).trans <|
      (kahlerRealHodgeStar_restrict h hσ hkl _).trans <|
      (congrArg _ (SmoothForm.mpullback_mapCoeff L _ _ _)).trans
        (hL (isKahler_restrict U hσ) _).symm
  ext x v; apply Complex.ext
  · simpa using congrArg (fun η : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℝ l ↦ (η.1 x v : ℝ))
      (hpart Complex.reCLM fun hW γ ↦ mapCoeff_re_complexHodgeStar hW hkl γ)
  · simpa using congrArg (fun η : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℝ l ↦ (η.1 x v : ℝ))
      (hpart Complex.imCLM fun hW γ ↦ mapCoeff_im_complexHodgeStar hW hkl γ)

/-- Restriction invariance of `kahlerPointwiseInner` along an inclusion `U ≤ V`. -/
theorem kahlerPointwiseInner_restrict {U V : Opens M} (h : U ≤ V)
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ}
    (φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ k) (x : U) :
    kahlerPointwiseInner (isKahler_restrict U hσ)
        (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) φ)
        (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) ψ) x =
      kahlerPointwiseInner (isKahler_restrict V hσ) φ ψ (Opens.inclusion h x) := by
  let e := restrictTangentIsometry h hσ x
  have hcomp (L : ℂ →L[ℝ] ℝ) (γ : SmoothForm 𝓘(ℝ, Fin d → ℂ) V ℂ k)
      (w : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ)
        (WithMetric.toWithMetric (isKahler_restrict U hσ).toContMDiffRiemannianMetric x)) :
      ((toWithMetricForm (isKahler_restrict U hσ) (SmoothForm.mapCoeff L
          (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) γ))).1 _ w : ℝ) =
      ((toWithMetricForm (isKahler_restrict V hσ) (SmoothForm.mapCoeff L γ)).1
        (WithMetric.toWithMetric (isKahler_restrict V hσ).toContMDiffRiemannianMetric
          (Opens.inclusion h x)) (e ∘ w) : ℝ) := by
    rw [toWithMetricForm_mapCoeff_apply, toWithMetricForm_mapCoeff_apply,
      SmoothForm.coe_mpullback, mpullback_inclusion_apply]; rfl
  exact hermFormInnerAt_congr_isometry e _ _ _ _ _ _ _ _
    (hcomp Complex.reCLM φ) (hcomp Complex.imCLM φ)
    (hcomp Complex.reCLM ψ) (hcomp Complex.imCLM ψ)

end ComplexHodgeStar

end AlgebraicGeometry.Kollar

end
