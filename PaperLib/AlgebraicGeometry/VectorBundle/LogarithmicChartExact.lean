module

public import PaperLib.AlgebraicGeometry.VectorBundle.LogarithmicTwist
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

import PaperLib.AlgebraicGeometry.Differential.BaseChange
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.RingTheory.Kaehler.FormallyEtale

/-!
# Short-Exactness of Twisted Logarithmic Cotangent Sequences on Étale Blowup Charts

Affine two-variable étale chart computations over a field `K` under standard Lean axioms:
non-zero-divisor images of polynomial coordinates under étale ring homomorphisms, explicit
two-variable matrix short-exact sequences, chart trivializations for `Ω¹_{X/K}` and
`ι_{E,*} Ω¹_{E/K}`, and short-exactness on sections of the twisted logarithmic cotangent sequence
`0 ⟶ Ω¹_X(log (D * E)) ⊗ 𝒪_X(-E) ⟶ Ω¹_X(log D) ⟶ ι_{E,*} Ω¹_{E/K} ⟶ 0` over an affine chart
disjoint from `D` where `E` is cut out by one coordinate.

## Main definitions

* `PaperLib.AlgebraicGeometry.subschemeDifferentialsRestriction`
* `PaperLib.AlgebraicGeometry.relativeDifferentialsChartEquiv`
* `PaperLib.AlgebraicGeometry.subschemeDifferentialsChartEquiv`

## Main results

* `PaperLib.AlgebraicGeometry.etale_mvPoly_X_mem_nonZeroDivisors`
* `PaperLib.AlgebraicGeometry.shortExact_logTwist_matrix`
* `PaperLib.AlgebraicGeometry.shortExact_blowupPullback_matrix`
* `PaperLib.AlgebraicGeometry.subschemeDifferentialsRestriction_app_d`
* `PaperLib.AlgebraicGeometry.relativeDifferentialsChartEquiv_d_coord`
* `PaperLib.AlgebraicGeometry.subschemeDifferentialsChartEquiv_restriction`
* `PaperLib.AlgebraicGeometry.shortExact_logCotangentTwist_sections_of_chart`

## References

* P. Deligne, *Équations différentielles à points singuliers réguliers*, LNM 163, Springer, 1970.
* H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Ch. II, §8.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Opposite TauCeti.AlgebraicGeometry TauCeti.SmoothPair

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Affine 2-Variable Étale Blowup Chart Short-Exactness -/

section EtaleBlowupChartMatrix

/-- Under an étale homomorphism `ψ : MvPolynomial (Fin 2) K →+* R`, the image of either
coordinate `X i` is a non-zero-divisor in `R`. -/
theorem etale_mvPoly_X_mem_nonZeroDivisors {K : Type u} [Field K] {R : Type u} [CommRing R]
    (ψ : MvPolynomial (Fin 2) K →+* R) (hψ : ψ.Etale) (i : Fin 2) :
    ψ (MvPolynomial.X i) ∈ nonZeroDivisors R := by
  let A := MvPolynomial (Fin 2) K
  let : Algebra A R := ψ.toAlgebra; have : Algebra.Etale A R := hψ
  let φ : A →ₗ[A] A := LinearMap.lsmul A A (MvPolynomial.X i)
  have hl_inj := Module.Flat.lTensor_preserves_injective_linearMap (M := R) φ fun a b hab ↦
    mul_left_cancel₀ (MvPolynomial.X_ne_zero i) hab
  have hmul : ∀ x : R, ψ (MvPolynomial.X i) * x = 0 → x = 0 := fun x hx ↦ by
    have hzero : φ.lTensor R (x ⊗ₜ[A] (1 : A)) = 0 := by
      change x ⊗ₜ[A] ((MvPolynomial.X i : A) • (1 : A)) = 0
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, ψ.algebraMap_toAlgebra, hx,
        TensorProduct.zero_tmul]
    simpa only [TensorProduct.rid_tmul, map_zero, one_smul] using
      congrArg (TensorProduct.rid A R) (hl_inj (hzero.trans (map_zero _).symm))
  exact mem_nonZeroDivisors_iff.mpr ⟨hmul, fun x hx ↦ hmul x (by rwa [mul_comm])⟩

private lemma fin2_eq_or_eq {i j : Fin 2} (hj : j ≠ i) (k : Fin 2) : k = i ∨ k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private def logTwistMatrixMap {R : Type u} [CommRing R] (i j : Fin 2) (u : R) :
    ModuleCat.of R (Fin 2 → R) ⟶ ModuleCat.of R (Fin 2 → R) :=
  ModuleCat.ofHom
    { toFun := fun a k ↦ if k = i then a i else u * a j
      map_add' := fun a b ↦ by ext k; by_cases hk : k = i <;> simp [hk, mul_add]
      map_smul' := fun r a ↦ by ext k; by_cases hk : k = i <;> simp [hk, mul_left_comm] }

private def logTwistMatrixQuot {R : Type u} [CommRing R] (j : Fin 2) (u : R) :
    ModuleCat.of R (Fin 2 → R) ⟶ ModuleCat.of R (R ⧸ Ideal.span {u}) :=
  ModuleCat.ofHom
    { toFun := fun c ↦ Ideal.Quotient.mk (Ideal.span {u}) (c j)
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp [Algebra.smul_def] }

private lemma logTwistMatrix_comp_zero {R : Type u} [CommRing R] {i j : Fin 2} (hj : j ≠ i)
    (u : R) : logTwistMatrixMap i j u ≫ logTwistMatrixQuot j u = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
  change Ideal.Quotient.mk (Ideal.span {u}) (if j = i then a i else u * a j) = 0
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]; exact dvd_mul_right u (a j)

/-- Short-exactness of the diagonal logarithmic-twist matrix sequence
`0 ⟶ R² --[a ↦ (a_i, u·a_j)]--> R² --[c ↦ c_j mod u]--> R/(u) ⟶ 0`
in `ModuleCat R` whenever `u ∈ nonZeroDivisors R`. -/
theorem shortExact_logTwist_matrix {R : Type u} [CommRing R] {i j : Fin 2} (hj : j ≠ i)
    {u : R} (hu : u ∈ nonZeroDivisors R) :
    let M := ModuleCat.of R (Fin 2 → R); let Q := ModuleCat.of R (R ⧸ Ideal.span {u})
    let f : M ⟶ M := ModuleCat.ofHom
      { toFun := fun a k ↦ if k = i then a i else u * a j
        map_add' := fun a b ↦ by ext k; by_cases hk : k = i <;> simp [hk, mul_add]
        map_smul' := fun r a ↦ by ext k; by_cases hk : k = i <;> simp [hk, mul_left_comm] }
    let q : M ⟶ Q := ModuleCat.ofHom
      { toFun := fun c ↦ Ideal.Quotient.mk (Ideal.span {u}) (c j)
        map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp [Algebra.smul_def] }
    have hfq : f ≫ q = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      change Ideal.Quotient.mk (Ideal.span {u}) (if j = i then a i else u * a j) = 0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton]; exact dvd_mul_right u (a j)
    (ShortComplex.mk f q hfq).ShortExact := by
  intro M Q f q hfq; refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]; intro c hc
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc)
    refine ⟨fun k ↦ if k = i then c i else b, ?_⟩; ext k
    change (if k = i then (if i = i then c i else b) else u * (if j = i then c i else b)) = c k
    rcases fin2_eq_or_eq hj k with hk | hk <;> subst hk <;> simp [hj, hb]
  · rw [ModuleCat.mono_iff_injective]; intro a₁ a₂ h; ext k
    rcases fin2_eq_or_eq hj k with hk | hk
    · rw [hk]; simpa [f] using congrFun h i
    · rw [hk]; have hj_eq := congrFun h j
      simp only [f, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' hj] at hj_eq
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hu).1 (a₁ j - a₂ j)
        (by linear_combination hj_eq))
  · rw [ModuleCat.epi_iff_surjective]; intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨fun k ↦ if k = j then r else 0, by simp [q]⟩

/-- Short-exactness of the blowup pullback matrix sequence
`0 ⟶ R² --[a ↦ (a_i + v·a_j, u·a_j)]--> R² --[c ↦ c_j mod u]--> R/(u) ⟶ 0`
in `ModuleCat R` whenever `u ∈ nonZeroDivisors R`. -/
theorem shortExact_blowupPullback_matrix {R : Type u} [CommRing R] {i j : Fin 2} (hj : j ≠ i)
    {u : R} (hu : u ∈ nonZeroDivisors R) (v : R) :
    let M := ModuleCat.of R (Fin 2 → R); let Q := ModuleCat.of R (R ⧸ Ideal.span {u})
    let f : M ⟶ M := ModuleCat.ofHom
      { toFun := fun a k ↦ if k = i then a i + v * a j else u * a j
        map_add' := fun a b ↦ by
          ext k; by_cases hk : k = i <;> simp only [hk, ↓reduceIte, Pi.add_apply] <;> ring
        map_smul' := fun r a ↦ by
          ext k; by_cases hk : k = i <;>
            simp only [hk, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }
    let q : M ⟶ Q := ModuleCat.ofHom
      { toFun := fun c ↦ Ideal.Quotient.mk (Ideal.span {u}) (c j)
        map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp [Algebra.smul_def] }
    have hfq : f ≫ q = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      change Ideal.Quotient.mk (Ideal.span {u}) (if j = i then a i + v * a j else u * a j) = 0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton]; exact dvd_mul_right u (a j)
    (ShortComplex.mk f q hfq).ShortExact := by
  intro M Q f q hfq
  let eShear : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) :=
    { toFun := fun a k ↦ if k = i then a i + v * a j else a j
      invFun := fun a k ↦ if k = i then a i - v * a j else a j
      left_inv := fun a ↦ by
        ext k; rcases fin2_eq_or_eq hj k with hk | hk <;> subst hk <;> simp [hj]
      right_inv := fun a ↦ by
        ext k; rcases fin2_eq_or_eq hj k with hk | hk <;> subst hk <;> simp [hj]
      map_add' := fun a b ↦ by
        ext k; by_cases hk : k = i <;> simp only [hk, ↓reduceIte, Pi.add_apply]; ring
      map_smul' := fun r a ↦ by
        ext k; by_cases hk : k = i <;>
          simp only [hk, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let eIso : ShortComplex.mk (logTwistMatrixMap i j u) (logTwistMatrixQuot j u)
      (logTwistMatrix_comp_zero hj u) ≅ ShortComplex.mk f q hfq :=
    ShortComplex.isoMk eShear.symm.toModuleIso (Iso.refl M) (Iso.refl Q)
      (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; ext k
        change (if k = i then (if i = i then a i - v * a j else a j) +
            v * (if j = i then a i - v * a j else a j)
          else u * (if j = i then a i - v * a j else a j)) = if k = i then a i else u * a j
        rcases fin2_eq_or_eq hj k with hk | hk <;> subst hk <;> simp [hj])
      (by simp; rfl)
  exact ShortComplex.shortExact_of_iso eIso (shortExact_logTwist_matrix hj hu)

end EtaleBlowupChartMatrix

/-! ### 2. Affine Scheme Chart Bridge for Twisted Logarithmic Cotangent Exactness -/

section EtaleBlowupChartScheme

private lemma subscheme_over_comp_id (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (E : X.IdealSheafData) :
    E.subschemeι ≫ (X ↘ Spec (.of K)) = (E.subscheme ↘ Spec (.of K)) ≫ 𝟙 (Spec (.of K)) := by
  rw [Category.comp_id, E.over_eq_subschemeι_comp]

/-- The canonical restriction morphism
`Ω¹_{X/K} ⟶ ι_{E,*} Ω¹_{E/K}` induced by the closed immersion `E.subschemeι : E.subscheme ⟶ X`.
-/
noncomputable def subschemeDifferentialsRestriction (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (E : X.IdealSheafData) :
    X.relativeDifferentials K ⟶
      (Scheme.Modules.pushforward E.subschemeι).obj (E.subscheme.relativeDifferentials K) :=
  (Scheme.Hom.differentialsIsoRelativeDifferentials K X).inv ≫
    Scheme.Hom.differentialsPushforwardHom (subscheme_over_comp_id K E) ≫
    (Scheme.Modules.pushforward E.subschemeι).map
      (Scheme.Hom.differentialsIsoRelativeDifferentials K E.subscheme).hom

/-- On universal differentials, `subschemeDifferentialsRestriction K E` sends `d a` to
`d (E.subschemeι.app U a)`. -/
theorem subschemeDifferentialsRestriction_app_d (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (E : X.IdealSheafData) (U : X.Opens) (a : Γ(X, U)) :
    Scheme.Modules.Hom.app (subschemeDifferentialsRestriction K E) U
        ((X.universalDerivation K).d a) =
      (E.subscheme.universalDerivation K).d (E.subschemeι.app U a) := by
  dsimp only [subschemeDifferentialsRestriction]
  change Scheme.Modules.Hom.app
      ((Scheme.Modules.pushforward E.subschemeι).map
        (Scheme.Hom.differentialsIsoRelativeDifferentials K E.subscheme).hom) U
      (Scheme.Modules.Hom.app (Scheme.Hom.differentialsPushforwardHom (subscheme_over_comp_id K E))
        U (Scheme.Modules.Hom.app (Scheme.Hom.differentialsIsoRelativeDifferentials K X).inv U
          ((X.universalDerivation K).d a))) = _
  rw [Scheme.Hom.differentialsIsoRelativeDifferentials_inv_app_d]
  exact (congrArg _ (Scheme.Hom.differentialsPushforwardHom_app_d
    (subscheme_over_comp_id K E) (U := U) a)).trans
    (Scheme.Hom.differentialsIsoRelativeDifferentials_hom_app_d K E.subscheme
      (E.subschemeι ⁻¹ᵁ U) (E.subschemeι.app U a))

/-- On an affine open `W` with a two-variable étale chart `ψ : K[X₀, X₁] →+* Γ(X, W)`,
sections of `X.relativeDifferentials K` identify `Γ(X, W)`-linearly with `Fin 2 → Γ(X, W)`. -/
noncomputable def relativeDifferentialsChartEquiv (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (W : X.affineOpens)
    (ψ : MvPolynomial (Fin 2) K →+* Γ(X, W.1))
    (hψC : ψ.comp MvPolynomial.C = ((X.baseRingToStructurePresheaf K).app (op W.1)).hom)
    (hψ : ψ.Etale) :
    Γ(X.relativeDifferentials K, W.1) ≃ₗ[Γ(X, W.1)] (Fin 2 → Γ(X, W.1)) :=
  let R := Γ(X, W.1)
  let : Algebra K R := ((X.baseRingToStructurePresheaf K).app (op W.1)).hom.toAlgebra
  let : Algebra (MvPolynomial (Fin 2) K) R := ψ.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin 2) K) R := IsScalarTower.of_algebraMap_eq' hψC.symm
  have : Algebra.Etale (MvPolynomial (Fin 2) K) R := hψ
  let bK := TauCeti.kaehlerBasisOfFormallyEtale K (MvPolynomial (Fin 2) K) R
    (KaehlerDifferential.mvPolynomialBasis K (Fin 2))
  ((TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv K X W).symm.trans bK.repr).trans
    (Finsupp.linearEquivFunOnFinite R R (Fin 2))

/-- On coordinate differentials `d (ψ (X k))`, `relativeDifferentialsChartEquiv` evaluates to the
`k`-th standard basis vector. -/
@[simp]
theorem relativeDifferentialsChartEquiv_d_coord (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (W : X.affineOpens)
    (ψ : MvPolynomial (Fin 2) K →+* Γ(X, W.1))
    (hψC : ψ.comp MvPolynomial.C = ((X.baseRingToStructurePresheaf K).app (op W.1)).hom)
    (hψ : ψ.Etale) (k m : Fin 2) :
    relativeDifferentialsChartEquiv K W ψ hψC hψ
        ((X.universalDerivation K).d (ψ (MvPolynomial.X k))) m =
      if m = k then 1 else 0 := by
  let R := Γ(X, W.1)
  let : Algebra K R := ((X.baseRingToStructurePresheaf K).app (op W.1)).hom.toAlgebra
  let : Algebra (MvPolynomial (Fin 2) K) R := ψ.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin 2) K) R := IsScalarTower.of_algebraMap_eq' hψC.symm
  have : Algebra.Etale (MvPolynomial (Fin 2) K) R := hψ
  let bK := TauCeti.kaehlerBasisOfFormallyEtale K (MvPolynomial (Fin 2) K) R
    (KaehlerDifferential.mvPolynomialBasis K (Fin 2))
  have hsymm : (TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv K X W).symm
      ((X.universalDerivation K).d (ψ (MvPolynomial.X k))) = bK k := by
    rw [show bK k = KaehlerDifferential.D K R (ψ (MvPolynomial.X k)) by
        rw [TauCeti.kaehlerBasisOfFormallyEtale_apply, KaehlerDifferential.mvPolynomialBasis_apply,
          KaehlerDifferential.map_D]; rfl,
      ← TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv_D,
      LinearEquiv.symm_apply_apply]
  change (Finsupp.linearEquivFunOnFinite R R (Fin 2) (bK.repr
    ((TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv K X W).symm
      ((X.universalDerivation K).d (ψ (MvPolynomial.X k)))))) m = _
  rw [hsymm, Module.Basis.repr_self, Finsupp.linearEquivFunOnFinite_apply, Finsupp.single_apply]
  by_cases hmk : m = k
  · subst hmk; simp
  · have hkm : k ≠ m := fun h ↦ hmk h.symm; simp [hmk, hkm]

private lemma eq_of_eq_on_d_coord (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {W : X.affineOpens} {ψ : MvPolynomial (Fin 2) K →+* Γ(X, W.1)}
    (hψC : ψ.comp MvPolynomial.C = ((X.baseRingToStructurePresheaf K).app (op W.1)).hom)
    (hψ : ψ.Etale) {N : Type u} [AddCommGroup N] [Module Γ(X, W.1) N]
    (f g : Γ(X.relativeDifferentials K, W.1) →ₗ[Γ(X, W.1)] N)
    (h : ∀ k : Fin 2, f ((X.universalDerivation K).d (ψ (MvPolynomial.X k))) =
      g ((X.universalDerivation K).d (ψ (MvPolynomial.X k))))
    (ω : Γ(X.relativeDifferentials K, W.1)) : f ω = g ω := by
  let eX := relativeDifferentialsChartEquiv K W ψ hψC hψ
  have hω : ω = eX ω 0 • (X.universalDerivation K).d (ψ (MvPolynomial.X 0)) +
      eX ω 1 • (X.universalDerivation K).d (ψ (MvPolynomial.X 1)) := by
    apply eX.injective
    have h1 : eX (eX ω 0 • (X.universalDerivation K).d (ψ (MvPolynomial.X 0)) +
        eX ω 1 • (X.universalDerivation K).d (ψ (MvPolynomial.X 1))) =
        eX ω 0 • eX ((X.universalDerivation K).d (ψ (MvPolynomial.X 0))) +
        eX ω 1 • eX ((X.universalDerivation K).d (ψ (MvPolynomial.X 1))) := by
      erw [eX.map_add, eX.map_smul, eX.map_smul]
    rw [h1]; ext m; fin_cases m <;> simp [eX, relativeDifferentialsChartEquiv_d_coord]
  have hlin : ∀ (l : Γ(X.relativeDifferentials K, W.1) →ₗ[Γ(X, W.1)] N) (a b : Γ(X, W.1))
      (x y : Γ(X.relativeDifferentials K, W.1)), l (a • x + b • y) = a • l x + b • l y :=
    fun l a b x y ↦ by rw [l.map_add, l.map_smul, l.map_smul]
  rw [hω]; erw [hlin f, hlin g]; rw [h 0, h 1]

private lemma mvPoly_etale_quotient {K : Type u} [Field K] {R : Type u} [CommRing R]
    [Algebra K R] (ψ : MvPolynomial (Fin 2) K →+* R)
    (hψC : ψ.comp MvPolynomial.C = algebraMap K R) (hψ : ψ.Etale)
    {i j : Fin 2} (hj : j ≠ i) :
    let u := ψ (MvPolynomial.X i); let v := ψ (MvPolynomial.X j); let S := R ⧸ Ideal.span {u}
    ((MvPolynomial.aeval (R := K) (S₁ := S)
      (fun _ : Unit ↦ Ideal.Quotient.mk (Ideal.span {u}) v)).toRingHom).Etale := by
  intro u v S
  let A := MvPolynomial (Fin 2) K; let B := MvPolynomial Unit K
  let I₀ : Ideal A := Ideal.span {(MvPolynomial.X i : A)}
  let π : A →ₐ[K] B := MvPolynomial.aeval fun k : Fin 2 ↦ if k = i then 0 else MvPolynomial.X ()
  let ι : B →ₐ[K] A := MvPolynomial.aeval fun _ : Unit ↦ MvPolynomial.X j
  have hπι : ∀ p : B, π (ι p) = p := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C a => dsimp only [ι, π]; rw [MvPolynomial.aeval_C, AlgHom.commutes]; rfl
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p _ hp =>
      rw [map_mul, map_mul, hp]; dsimp only [ι, π]
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
  have hker : RingHom.ker π.toRingHom = I₀ := by
    refine le_antisymm (fun p hp ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr (by
      change π (MvPolynomial.X i) = 0; dsimp only [π]; rw [MvPolynomial.aeval_X]; simp))
    have hdiff : ∀ q : A, q - ι (π q) ∈ I₀ := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C a =>
        dsimp only [ι, π]; rw [MvPolynomial.aeval_C, AlgHom.commutes]
        change MvPolynomial.C a - MvPolynomial.C a ∈ I₀; rw [sub_self]; exact Ideal.zero_mem _
      | add q₁ q₂ h₁ h₂ =>
        rw [show q₁ + q₂ - ι (π (q₁ + q₂)) = (q₁ - ι (π q₁)) + (q₂ - ι (π q₂)) by
          simp only [map_add]; ring]
        exact Ideal.add_mem _ h₁ h₂
      | mul_X q k hq =>
        rw [map_mul, map_mul]
        by_cases hki : k = i
        · subst hki
          have h0 : π (MvPolynomial.X k) = 0 := by dsimp only [π]; rw [MvPolynomial.aeval_X]; simp
          rw [h0, map_zero, mul_zero, sub_zero]
          exact Ideal.mul_mem_left _ q (Ideal.mem_span_singleton_self _)
        · have hX : ι (π (MvPolynomial.X k)) = MvPolynomial.X k := by
            dsimp only [π, ι]
            rw [MvPolynomial.aeval_X, ite_eq_right_iff.mpr fun h ↦ absurd h hki,
              MvPolynomial.aeval_X, (fin2_eq_or_eq hj k).resolve_left hki]
          rw [hX, ← sub_mul]; exact Ideal.mul_mem_right _ _ hq
    have hp0 : π p = 0 := hp; simpa only [hp0, map_zero, sub_zero] using hdiff p
  let eB : (A ⧸ I₀) ≃+* B :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (f := π.toRingHom) fun p ↦ ⟨ι p, hπι p⟩)
  let : Algebra A R := ψ.toAlgebra; have : Algebra.Etale A R := hψ
  have : Algebra.Etale (A ⧸ I₀) (TensorProduct A (A ⧸ I₀) R) :=
    Algebra.Etale.baseChange A R (A ⧸ I₀)
  have hmapI : Ideal.map (algebraMap A R) I₀ = Ideal.span {u} := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  let eTens : TensorProduct A (A ⧸ I₀) R ≃+* S :=
    ((Algebra.TensorProduct.comm A (A ⧸ I₀) R).toRingEquiv.trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I₀).symm.toRingEquiv).trans
      (Ideal.quotEquivOfEq hmapI)
  have heTens_mk : ∀ a : A, eTens (Ideal.Quotient.mk I₀ a ⊗ₜ[A] (1 : R)) =
      Ideal.Quotient.mk (Ideal.span {u}) (ψ a) := fun a ↦ by
    have hq := congrArg (Ideal.quotEquivOfEq hmapI)
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul R I₀ (1 : R) a)
    change Ideal.quotEquivOfEq hmapI ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I₀).symm
      ((1 : R) ⊗ₜ[A] Ideal.Quotient.mk I₀ a)) = _
    rw [hq]; change Ideal.Quotient.mk (Ideal.span {u}) (a • (1 : R)) = _
    rw [Algebra.smul_def, mul_one]; rfl
  have hEtale_of_equiv : ∀ {Q T : Type u} [CommRing Q] [CommRing T] [Algebra Q T]
      [Algebra.Etale Q T] (f : B →+* S) (e₁ : B ≃+* Q) (g : T → S)
      (_ : g 1 = 1) (_ : ∀ x y, g (x * y) = g x * g y)
      (_ : g 0 = 0) (_ : ∀ x y, g (x + y) = g x + g y)
      (_ : Function.Bijective g)
      (_ : ∀ a : K, f (MvPolynomial.C a) = g (algebraMap Q T (e₁ (MvPolynomial.C a))))
      (_ : f (MvPolynomial.X ()) = g (algebraMap Q T (e₁ (MvPolynomial.X ())))),
      f.Etale := by
    intro Q T _ _ _ _ f e₁ g hg1 hgmul hg0 hgadd hgbij hC hX
    let gHom : T →+* S :=
      { toFun := g, map_one' := hg1, map_mul' := hgmul, map_zero' := hg0, map_add' := hgadd }
    have hfeq : f = (gHom.comp (algebraMap Q T)).comp e₁.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a; exact hC a
      · intro x; cases x; exact hX
    rw [hfeq]
    exact ((RingHom.Etale.of_bijective (f := gHom) hgbij).comp
      (RingHom.etale_algebraMap.mpr inferInstance)).comp
      (RingHom.Etale.of_bijective e₁.bijective)
  refine hEtale_of_equiv (MvPolynomial.aeval (R := K) (S₁ := S)
      (fun _ : Unit ↦ Ideal.Quotient.mk (Ideal.span {u}) v)).toRingHom eB.symm
      (fun x ↦ eTens x)
      (by change Ideal.quotEquivOfEq hmapI
            ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I₀).symm
              (Algebra.TensorProduct.comm A (A ⧸ I₀) R 1)) = 1; simp)
      (fun x y ↦ by
        change Ideal.quotEquivOfEq hmapI
          ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I₀).symm
            (Algebra.TensorProduct.comm A (A ⧸ I₀) R (x * y))) = _
        simp; rfl)
      (by change Ideal.quotEquivOfEq hmapI
            ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I₀).symm
              (Algebra.TensorProduct.comm A (A ⧸ I₀) R 0)) = 0; simp)
      (fun x y ↦ by
        change Ideal.quotEquivOfEq hmapI
          ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I₀).symm
            (Algebra.TensorProduct.comm A (A ⧸ I₀) R (x + y))) = _
        simp; rfl)
      eTens.bijective ?_ ?_
  · intro a
    have hC : eB.symm (MvPolynomial.C a) = Ideal.Quotient.mk I₀ (MvPolynomial.C a) :=
      eB.injective (by
        rw [eB.apply_symm_apply]; change MvPolynomial.C a = π (MvPolynomial.C a)
        dsimp only [π]; rw [MvPolynomial.aeval_C]; rfl)
    change (MvPolynomial.aeval _ (MvPolynomial.C a) : S) =
      eTens (eB.symm (MvPolynomial.C a) ⊗ₜ[A] (1 : R))
    rw [MvPolynomial.aeval_C, hC, heTens_mk]
    change Ideal.Quotient.mk (Ideal.span {u}) (algebraMap K R a) = _; rw [← hψC]; rfl
  · have hX : eB.symm (MvPolynomial.X ()) = Ideal.Quotient.mk I₀ (MvPolynomial.X j) :=
      eB.injective (by
        rw [eB.apply_symm_apply]; change MvPolynomial.X () = π (MvPolynomial.X j)
        dsimp only [π]; rw [MvPolynomial.aeval_X, ite_eq_right_iff.mpr fun h ↦ absurd h hj])
    change (MvPolynomial.aeval _ (MvPolynomial.X ()) : S) =
      eTens (eB.symm (MvPolynomial.X ()) ⊗ₜ[A] (1 : R))
    rw [MvPolynomial.aeval_X, hX, heTens_mk]

private noncomputable def subschemeRingEquiv {X : Scheme.{u}} (E : X.IdealSheafData)
    (W : X.affineOpens) {u : Γ(X, W.1)} (hEW : E.ideal W = Ideal.span {u}) :
    (Γ(X, W.1) ⧸ Ideal.span {u}) ≃+* Γ(E.subscheme, E.subschemeι ⁻¹ᵁ W.1) :=
  have hfR_ker : RingHom.ker (E.subschemeι.app W.1).hom = Ideal.span {u} := by
    ext r; change (E.subschemeι.app W.1).hom r = 0 ↔ r ∈ Ideal.span {u}
    rw [← hEW, ← E.sections_eq_ideal W]; exact E.subschemeι_app_eq_zero_iff
  (Ideal.quotEquivOfEq hfR_ker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (E.subschemeι_app_surjective W))

private lemma subschemeι_app_baseRing (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (E : X.IdealSheafData) (W : X.Opens) (a : K) :
    (E.subschemeι.app W).hom (((X.baseRingToStructurePresheaf K).app (op W)).hom a) =
      ((E.subscheme.baseRingToStructurePresheaf K).app (op (E.subschemeι ⁻¹ᵁ W))).hom a := by
  have happLE : ∀ {f g : E.subscheme ⟶ Spec (.of K)} (_ : f = g) (U : (Spec (.of K)).Opens)
      (V : E.subscheme.Opens) (e₁ : V ≤ f ⁻¹ᵁ U) (e₂ : V ≤ g ⁻¹ᵁ U),
      f.appLE U V e₁ = g.appLE U V e₂ := by rintro f _ rfl U V _ _; rfl
  have h1 : (X.baseRingToStructurePresheaf K).app (op W) ≫ E.subschemeι.app W =
      (E.subscheme.baseRingToStructurePresheaf K).app (op (E.subschemeι ⁻¹ᵁ W)) := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
      Scheme.baseRingToStructurePresheaf_app_eq_appLE, Category.assoc]
    congr 1
    have hcomp := Scheme.Hom.appLE_comp_appLE E.subschemeι (X ↘ Spec (.of K)) ⊤ W
      (E.subschemeι ⁻¹ᵁ W) (by simp) le_rfl
    rw [Scheme.Hom.appLE_eq_app] at hcomp
    exact hcomp.trans (happLE (E.over_eq_subschemeι_comp (S := Spec (.of K))).symm _ _ _ _)
  exact congrArg (fun g : CommRingCat.of K ⟶ Γ(E.subscheme, E.subschemeι ⁻¹ᵁ W) ↦ g.hom a) h1

private noncomputable def subschemeDiffLinearEquiv (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (E : X.IdealSheafData) (W : X.affineOpens)
    (ψ : MvPolynomial (Fin 2) K →+* Γ(X, W.1))
    (hψC : ψ.comp MvPolynomial.C = ((X.baseRingToStructurePresheaf K).app (op W.1)).hom)
    (hψ : ψ.Etale) {i j : Fin 2} (hj : j ≠ i)
    (hEW : E.ideal W = Ideal.span {ψ (MvPolynomial.X i)}) :
    { e : Γ(E.subscheme.relativeDifferentials K, E.subschemeι ⁻¹ᵁ W.1) ≃ₗ[
        Γ(E.subscheme, E.subschemeι ⁻¹ᵁ W.1)] Γ(E.subscheme, E.subschemeι ⁻¹ᵁ W.1) //
      e ((E.subscheme.universalDerivation K).d (E.subschemeι.app W.1 (ψ (MvPolynomial.X j)))) =
        1 } := by
  let WE : E.subscheme.affineOpens := ⟨E.subschemeι ⁻¹ᵁ W.1, W.2.preimage E.subschemeι⟩
  let T := Γ(E.subscheme, WE.1)
  let : Algebra K Γ(X, W.1) := ((X.baseRingToStructurePresheaf K).app (op W.1)).hom.toAlgebra
  let : Algebra K T := ((E.subscheme.baseRingToStructurePresheaf K).app (op WE.1)).hom.toAlgebra
  let φT : MvPolynomial Unit K →+* T :=
    (subschemeRingEquiv E W hEW).toRingHom.comp
      (MvPolynomial.aeval (R := K) (S₁ := Γ(X, W.1) ⧸ Ideal.span {ψ (MvPolynomial.X i)})
        (fun _ : Unit ↦ Ideal.Quotient.mk _ (ψ (MvPolynomial.X j)))).toRingHom
  have hφT_etale : φT.Etale :=
    (RingHom.Etale.of_bijective (subschemeRingEquiv E W hEW).bijective).comp
      (mvPoly_etale_quotient ψ hψC hψ hj)
  have hφT_C : φT.comp MvPolynomial.C = algebraMap K T := by
    ext a; change (subschemeRingEquiv E W hEW) (MvPolynomial.aeval _ (MvPolynomial.C a)) = _
    rw [MvPolynomial.aeval_C]; exact subschemeι_app_baseRing K E W.1 a
  let : Algebra (MvPolynomial Unit K) T := φT.toAlgebra
  have : IsScalarTower K (MvPolynomial Unit K) T := IsScalarTower.of_algebraMap_eq' hφT_C.symm
  have : Algebra.Etale (MvPolynomial Unit K) T := hφT_etale
  let bT := TauCeti.kaehlerBasisOfFormallyEtale K (MvPolynomial Unit K) T
    (KaehlerDifferential.mvPolynomialBasis K Unit)
  refine ⟨((TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv K E.subscheme
    WE).symm.trans bT.repr).trans ((Finsupp.linearEquivFunOnFinite T T Unit).trans
    (LinearEquiv.funUnique Unit T T)), ?_⟩
  have hsymm : (TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv K E.subscheme WE).symm
      ((E.subscheme.universalDerivation K).d (E.subschemeι.app W.1 (ψ (MvPolynomial.X j)))) =
      bT () := by
    rw [show bT () = KaehlerDifferential.D K T (E.subschemeι.app W.1 (ψ (MvPolynomial.X j))) by
        rw [TauCeti.kaehlerBasisOfFormallyEtale_apply, KaehlerDifferential.mvPolynomialBasis_apply,
          KaehlerDifferential.map_D]
        exact congrArg (KaehlerDifferential.D K T) (by
          change (subschemeRingEquiv E W hEW) (MvPolynomial.aeval _ (MvPolynomial.X ())) = _
          rw [MvPolynomial.aeval_X]; rfl),
      ← TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv_D,
      LinearEquiv.symm_apply_apply]
  change ((Finsupp.linearEquivFunOnFinite T T Unit).trans (LinearEquiv.funUnique Unit T T))
    (bT.repr ((TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv K E.subscheme WE).symm
      ((E.subscheme.universalDerivation K).d (E.subschemeι.app W.1 (ψ (MvPolynomial.X j)))))) = 1
  rw [hsymm, Module.Basis.repr_self]; simp

/-- On an affine open `W` where `E.ideal W = Ideal.span {ψ (X i)}` for a two-variable étale chart
`ψ`, sections of `ι_{E,*} Ω¹_{E/K}` identify `Γ(X, W)`-linearly with `Γ(X, W) ⧸ Ideal.span {u}`. -/
noncomputable def subschemeDifferentialsChartEquiv (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (E : X.IdealSheafData) (W : X.affineOpens)
    (ψ : MvPolynomial (Fin 2) K →+* Γ(X, W.1))
    (hψC : ψ.comp MvPolynomial.C = ((X.baseRingToStructurePresheaf K).app (op W.1)).hom)
    (hψ : ψ.Etale) {i j : Fin 2} (hj : j ≠ i)
    (hEW : E.ideal W = Ideal.span {ψ (MvPolynomial.X i)}) :
    Γ((Scheme.Modules.pushforward E.subschemeι).obj (E.subscheme.relativeDifferentials K), W.1) ≃ₗ[
      Γ(X, W.1)] (Γ(X, W.1) ⧸ Ideal.span {ψ (MvPolynomial.X i)}) :=
  let eST := subschemeRingEquiv E W hEW
  let eT := (subschemeDiffLinearEquiv K E W ψ hψC hψ hj hEW).1
  { toFun := fun x ↦ eST.symm (eT x), invFun := fun y ↦ eT.symm (eST y)
    left_inv := fun x ↦ by
      let x' : Γ(E.subscheme.relativeDifferentials K, E.subschemeι ⁻¹ᵁ W.1) := x
      change eT.symm (eST (eST.symm (eT x'))) = x'; rw [eST.apply_symm_apply, eT.symm_apply_apply]
    right_inv := fun y ↦ by
      change eST.symm (eT (eT.symm (eST y))) = y; rw [eT.apply_symm_apply, eST.symm_apply_apply]
    map_add' := fun x₁ x₂ ↦ by
      let x₁' : Γ(E.subscheme.relativeDifferentials K, E.subschemeι ⁻¹ᵁ W.1) := x₁
      let x₂' : Γ(E.subscheme.relativeDifferentials K, E.subschemeι ⁻¹ᵁ W.1) := x₂
      change eST.symm (eT (x₁' + x₂')) = eST.symm (eT x₁') + eST.symm (eT x₂')
      rw [eT.map_add, map_add]
    map_smul' := fun r x ↦ by
      let x' : Γ(E.subscheme.relativeDifferentials K, E.subschemeι ⁻¹ᵁ W.1) := x
      change eST.symm (eT ((E.subschemeι.app W.1).hom r • x')) =
        Ideal.Quotient.mk (Ideal.span {ψ (MvPolynomial.X i)}) r * eST.symm (eT x')
      rw [eT.map_smul, smul_eq_mul, map_mul,
        show (E.subschemeι.app W.1).hom r = eST (Ideal.Quotient.mk _ r) from rfl,
        eST.symm_apply_apply] }

/-- Under `relativeDifferentialsChartEquiv` and `subschemeDifferentialsChartEquiv`, the canonical
restriction `subschemeDifferentialsRestriction K E` corresponds to `c ↦ mk (c j)`. -/
theorem subschemeDifferentialsChartEquiv_restriction (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (E : X.IdealSheafData) (W : X.affineOpens)
    (ψ : MvPolynomial (Fin 2) K →+* Γ(X, W.1))
    (hψC : ψ.comp MvPolynomial.C = ((X.baseRingToStructurePresheaf K).app (op W.1)).hom)
    (hψ : ψ.Etale) {i j : Fin 2} (hj : j ≠ i)
    (hEW : E.ideal W = Ideal.span {ψ (MvPolynomial.X i)})
    (ω : Γ(X.relativeDifferentials K, W.1)) :
    subschemeDifferentialsChartEquiv K E W ψ hψC hψ hj hEW
        (Scheme.Modules.Hom.app (subschemeDifferentialsRestriction K E) W.1 ω) =
      Ideal.Quotient.mk (Ideal.span {ψ (MvPolynomial.X i)})
        (relativeDifferentialsChartEquiv K W ψ hψC hψ ω j) := by
  let R := Γ(X, W.1); let u : R := ψ (MvPolynomial.X i)
  let eX := relativeDifferentialsChartEquiv K W ψ hψC hψ
  let eE := subschemeDifferentialsChartEquiv K E W ψ hψC hψ hj hEW
  let LHS : Γ(X.relativeDifferentials K, W.1) →ₗ[R] (R ⧸ Ideal.span {u}) :=
    eE.toLinearMap.comp
      ((Scheme.Modules.sectionsFunctor W.1).map (subschemeDifferentialsRestriction K E)).hom
  let RHS : Γ(X.relativeDifferentials K, W.1) →ₗ[R] (R ⧸ Ideal.span {u}) :=
    { toFun := fun α ↦ Ideal.Quotient.mk (Ideal.span {u}) (eX α j)
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp [Algebra.smul_def] }
  exact eq_of_eq_on_d_coord K hψC hψ LHS RHS (fun k ↦ by
    change eE (Scheme.Modules.Hom.app (subschemeDifferentialsRestriction K E) W.1
        ((X.universalDerivation K).d (ψ (MvPolynomial.X k)))) =
      Ideal.Quotient.mk (Ideal.span {u})
        (eX ((X.universalDerivation K).d (ψ (MvPolynomial.X k))) j)
    rw [subschemeDifferentialsRestriction_app_d, relativeDifferentialsChartEquiv_d_coord]
    rcases fin2_eq_or_eq hj k with hk | hk
    · subst hk
      have hu0 : E.subschemeι.app W.1 u = 0 := E.subschemeι_app_eq_zero_iff.mpr (by
        rw [E.sections_eq_ideal W, hEW]; exact Ideal.mem_span_singleton_self u)
      have hd0 : (E.subscheme.universalDerivation K).d (E.subschemeι.app W.1 u) = 0 := by
        rw [hu0]
        have h0 := (E.subscheme.universalDerivation K).d_mul
          (0 : Γ(E.subscheme, E.subschemeι ⁻¹ᵁ W.1)) 0
        rw [mul_zero, zero_smul, add_zero] at h0; exact h0
      rw [hd0, ite_eq_right_iff.mpr fun h ↦ absurd h hj, map_zero]; exact eE.map_zero
    · subst hk; simp only [↓reduceIte, map_one]
      change (subschemeRingEquiv E W hEW).symm ((subschemeDiffLinearEquiv K E W ψ hψC hψ hj hEW).1
        ((E.subscheme.universalDerivation K).d (E.subschemeι.app W.1 (ψ (MvPolynomial.X k))))) = 1
      rw [(subschemeDiffLinearEquiv K E W ψ hψC hψ hj hEW).2]; exact map_one _) ω

/-- On a two-variable étale blowup chart `W` where `D.ideal W = ⊤` and
`E.ideal W = Ideal.span {ψ (X i)}`, the twisted logarithmic cotangent sequence
`0 ⟶ Γ(Ω¹_X(log (D * E)) ⊗ 𝒪_X(-E), W) ⟶ Γ(Ω¹_X(log D), W) ⟶ Γ(ι_{E,*} Ω¹_{E/K}, W) ⟶ 0`
is short exact in `ModuleCat Γ(X, W)`. -/
theorem shortExact_logCotangentTwist_sections_of_chart (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    {D E : X.IdealSheafData} (hDE : (D * E).IsNormalCrossings K)
    (hE : E.IsEffectiveCartier) (W : X.affineOpens)
    (ψ : MvPolynomial (Fin 2) K →+* Γ(X, W.1))
    (hψC : ψ.comp MvPolynomial.C = ((X.baseRingToStructurePresheaf K).app (op W.1)).hom)
    (hψ : ψ.Etale) {i j : Fin 2} (hj : j ≠ i)
    (hDW : D.ideal W = ⊤) (hEW : E.ideal W = Ideal.span {ψ (MvPolynomial.X i)}) :
    have hWD : Disjoint (W.1 : Set X) (D.support : Set X) := disjoint_support_of_ideal_eq_top hDW
    have : IsIso ((Scheme.Modules.sectionsFunctor W.1).map (cotangentToLogCotangent K X D)) :=
      isIso_cotangentToLogCotangent_app_of_disjoint K hWD
    let fW := (Scheme.Modules.sectionsFunctor W.1).map
      (logCotangentTwistInclusion K (D := D) hE)
    let qW := inv ((Scheme.Modules.sectionsFunctor W.1).map (cotangentToLogCotangent K X D)) ≫
      (Scheme.Modules.sectionsFunctor W.1).map (subschemeDifferentialsRestriction K E)
    ∃ hfq : fW ≫ qW = 0, (ShortComplex.mk fW qW hfq).ShortExact := by
  intro hWD _ fW qW
  let R := Γ(X, W.1); let F := Scheme.Modules.sectionsFunctor W.1; let u : R := ψ (MvPolynomial.X i)
  have hu : u ∈ nonZeroDivisors R := etale_mvPoly_X_mem_nonZeroDivisors ψ hψ i
  let : Algebra K R := ((X.baseRingToStructurePresheaf K).app (op W.1)).hom.toAlgebra
  have hDEW : (D * E).ideal W = Ideal.span {u} := by
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hDW, hEW, Ideal.top_mul]
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 i
  have hσ0 : σ 0 = i := Equiv.swap_apply_left 0 i
  have hσ1 : σ 1 = j := (fin2_eq_or_eq hj (σ 1)).resolve_left fun h ↦
    absurd (σ.injective (h.trans hσ0.symm)) (by decide)
  let cTop : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op W.1)).hom) (D.ideal W) :=
    { n := 2, r := 0, le := Nat.zero_le 2, coord := ψ, coord_comp_C := hψC, etale := hψ,
      ideal_eq := by simp [hDW] }
  let cDE : AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (op W.1)).hom)
      ((D * E).ideal W) :=
    { n := 2, r := 1, le := by decide, coord := ψ.comp (MvPolynomial.rename σ).toRingHom,
      coord_comp_C := by
        ext a; change ψ ((MvPolynomial.rename σ) (MvPolynomial.C a)) = _
        rw [MvPolynomial.rename_C, ← RingHom.comp_apply, hψC]
      etale := hψ.comp (RingHom.Etale.of_bijective (MvPolynomial.renameEquiv K σ).bijective)
      ideal_eq := by
        rw [hDEW, Fin.prod_univ_one]
        change Ideal.span {u} = Ideal.span {ψ (MvPolynomial.rename σ (MvPolynomial.X 0))}
        rw [MvPolynomial.rename_X, hσ0] }
  have hcoord_eq : ∀ k : Fin 2, coordDeriv cDE rfl (σ.symm k) = coordDeriv cTop rfl k := fun k ↦ by
    let : Algebra (MvPolynomial (Fin 2) K) R := ψ.toAlgebra
    have : IsScalarTower K (MvPolynomial (Fin 2) K) R := IsScalarTower.of_algebraMap_eq' hψC.symm
    have : Algebra.Etale (MvPolynomial (Fin 2) K) R := hψ
    refine Derivation.eq_of_formallyUnramified (S := MvPolynomial (Fin 2) K) fun p ↦ ?_
    change coordDeriv cDE rfl (σ.symm k) (ψ p) = coordDeriv cTop rfl k (ψ p)
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← RingHom.comp_apply, hψC]; erw [Derivation.map_algebraMap, Derivation.map_algebraMap]
    | add p q hp hq => rw [map_add, Derivation.map_add, Derivation.map_add, hp, hq]
    | mul_X p m hp =>
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp]; congr 1
      have hm : ψ (MvPolynomial.X m) = cDE.coord (MvPolynomial.X (σ.symm m)) := by
        change ψ (MvPolynomial.X m) = ψ (MvPolynomial.rename σ (MvPolynomial.X (σ.symm m)))
        rw [MvPolynomial.rename_X, Equiv.apply_symm_apply]
      conv_lhs => rw [hm, coordDeriv_coord_X]
      conv_rhs => rw [show ψ (MvPolynomial.X m) = cTop.coord (MvPolynomial.X m) from rfl,
        coordDeriv_coord_X]
      simp [σ.symm.injective.eq_iff]
  have : (logCotangentSheaf K X (D * E)).IsQuasicoherent := isQuasicoherent_logCotangentSheaf K hDE
  let eTens := twistTensorEquivOfSpan (logCotangentSheaf K X (D * E)) hE W hEW hu
  let eΩDE_dual := logCotangentDualEquiv K hDE W
  let bTDE := ((logDerivationBasis cDE rfl).map (logTangentSectionsEquiv K W).symm).reindex σ
  let eΩDE_coord := eΩDE_dual.trans (bTDE.constr R).symm
  let e1 := eTens.symm.trans eΩDE_coord
  let e2 := (cotangentToLogCotangentSectionsEquivOfDisjoint K hWD).symm.trans
    (relativeDifferentialsChartEquiv K W ψ hψC hψ)
  let e3 := subschemeDifferentialsChartEquiv K E W ψ hψC hψ hj hEW
  have heΩDE_apply : ∀ (ω : Γ(logCotangentSheaf K X (D * E), W.1)) (k : Fin 2),
      eΩDE_coord ω k = logCotangentPairApp (D * E) W.1 ω (bTDE k) := fun ω k ↦ by
    have h1 := congrArg (fun g : Γ(logTangentSheaf K X (D * E), W.1) →ₗ[R] R ↦ g (bTDE k))
      ((bTDE.constr R).apply_symm_apply (eΩDE_dual ω))
    rw [Module.Basis.constr_basis] at h1
    exact h1.trans (logCotangentDualEquiv_apply K hDE W ω (bTDE k))
  let δTop : Fin 2 → Γ(logTangentSheaf K X D, W.1) := fun k ↦
    (logTangentSectionsEquiv K W).symm (logDerivElem cTop rfl k)
  have he2_apply : ∀ (β : Γ(logCotangentSheaf K X D, W.1)) (k : Fin 2),
      e2 β k = logCotangentPairApp D W.1 β (δTop k) := fun β k ↦ by
    let α := (cotangentToLogCotangentSectionsEquivOfDisjoint K hWD).symm β
    have hα : Scheme.Modules.Hom.app (cotangentToLogCotangent K X D) W.1 α = β := by
      rw [← cotangentToLogCotangentSectionsEquivOfDisjoint_apply K hWD]
      exact (cotangentToLogCotangentSectionsEquivOfDisjoint K hWD).apply_symm_apply β
    let lhsLin : Γ(X.relativeDifferentials K, W.1) →ₗ[R] R :=
      (LinearMap.proj k).comp (relativeDifferentialsChartEquiv K W ψ hψC hψ).toLinearMap
    let rhsLin : Γ(X.relativeDifferentials K, W.1) →ₗ[R] R :=
      (((Functor.ihomComparison F (X.relativeDifferentials K)).app (𝟙_ X.Modules)).hom
        (Scheme.Modules.Hom.app (logTangentι K X D) W.1 (δTop k))).hom
    rw [show logCotangentPairApp D W.1 β (δTop k) = rhsLin α by
      rw [← hα, logCotangentPairApp_cotangentToLogCotangent]; rfl]
    exact eq_of_eq_on_d_coord K hψC hψ lhsLin rhsLin (fun m ↦ by
      have happ : rhsLin ((X.universalDerivation K).d (ψ (MvPolynomial.X m))) =
          (tangentSectionsEquiv K W (Scheme.Modules.Hom.app (logTangentι K X D) W.1 (δTop k)))
            (ψ (MvPolynomial.X m)) := (tangentSectionsEquiv_apply K W _ _).symm
      change relativeDifferentialsChartEquiv K W ψ hψC hψ
        ((X.universalDerivation K).d (ψ (MvPolynomial.X m))) k = _
      rw [relativeDifferentialsChartEquiv_d_coord, happ, ← logTangentSectionsEquiv_apply]
      simp only [δTop, LinearEquiv.apply_symm_apply, coe_logDerivElem, cTop, Nat.not_lt_zero,
        ↓reduceIte, one_smul]
      rw [show (coordDeriv cTop rfl k) (ψ (MvPolynomial.X m)) = if m = k then 1 else 0 from
        coordDeriv_coord_X cTop rfl k m]
      by_cases hkm : k = m
      · subst hkm; simp
      · have hmk : m ≠ k := fun h ↦ hkm h.symm; simp [hkm, hmk]) α
  have huE : u ∈ E.sections W.1 := by
    rw [E.sections_eq_ideal W, hEW]; exact Ideal.mem_span_singleton_self (ψ (MvPolynomial.X i))
  have hfW_coord : ∀ (x : Γ(logCotangentSheaf K X (D * E) ⊗ hE.divisorLineBundle.dual.obj, W.1))
      (k : Fin 2), e2 (fW.hom x) k = if k = i then e1 x i else u * e1 x j := fun x k ↦ by
    let ω := eTens.symm x
    rw [show e2 (fW.hom x) k = logCotangentPairApp D W.1
        (Scheme.Modules.Hom.app (logCotangentTwistInclusion K (D := D) hE) W.1 (eTens ω))
        (δTop k) by rw [← eTens.apply_symm_apply x]; exact he2_apply (fW.hom (eTens ω)) k,
      logCotangentPairApp_twistInclusion_span K hDE hE W hEW hu huE]
    have hmul_eq : Scheme.Modules.Hom.app (idealSheafMulLogTangent K X D E) W.1
        ((Functor.LaxMonoidal.μ F E.sheaf (logTangentSheaf K X D)).hom
          (E.sectionMk u huE ⊗ₜ[R] δTop k)) = (if k = i then (1 : R) else u) • bTDE k := by
      apply (logTangentSectionsEquiv K W).injective; apply Subtype.ext
      rw [logTangentSectionsEquiv_apply, idealSheafMulLogTangent_app_tmul, map_smul, map_smul]
      change (show R from Scheme.Modules.Hom.app E.sheafι W.1 (E.sectionMk u huE)) •
          tangentSectionsEquiv K W (Scheme.Modules.Hom.app (logTangentι K X D) W.1 (δTop k)) =
        (if k = i then (1 : R) else u) • (logTangentSectionsEquiv K W (bTDE k) : Derivation K R R)
      rw [show (show R from Scheme.Modules.Hom.app E.sheafι W.1 (E.sectionMk u huE)) = u from
          E.sheafι_app_sectionMk u huE,
        ← logTangentSectionsEquiv_apply,
        show (logTangentSectionsEquiv K W (bTDE k) : Derivation K R R) =
          (logDerivElem cDE rfl (σ.symm k) : Derivation K R R) by
          dsimp only [bTDE]
          rw [Module.Basis.reindex_apply, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
            logDerivationBasis_apply]]
      simp only [δTop, LinearEquiv.apply_symm_apply, coe_logDerivElem, cTop]; rw [← hcoord_eq k]
      rcases fin2_eq_or_eq hj k with hk | hk
      · rw [hk, show σ.symm i = 0 by rw [← hσ0, Equiv.symm_apply_apply]]; simp [cDE, hσ0, u]
      · rw [hk, show σ.symm j = 1 by rw [← hσ1, Equiv.symm_apply_apply]]; simp [hj, cDE]
    rw [hmul_eq, ← logCotangentDualEquiv_apply K hDE W, map_smul, smul_eq_mul,
      logCotangentDualEquiv_apply, ← heΩDE_apply ω k]
    rcases fin2_eq_or_eq hj k with hk | hk <;> rw [hk] <;> simp [hj, e1, ω]
  have hqW_coord : ∀ (β : Γ(logCotangentSheaf K X D, W.1)),
      e3 (qW.hom β) = Ideal.Quotient.mk (Ideal.span {u}) (e2 β j) := fun β ↦ by
    have hqβ : qW.hom β = Scheme.Modules.Hom.app (subschemeDifferentialsRestriction K E) W.1
        ((cotangentToLogCotangentSectionsEquivOfDisjoint K hWD).symm β) := by
      rw [cotangentToLogCotangentSectionsEquivOfDisjoint_symm_apply]; rfl
    rw [hqβ]
    exact subschemeDifferentialsChartEquiv_restriction K E W ψ hψC hψ hj hEW _
  have hfq : fW ≫ qW = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    let x' : Γ(logCotangentSheaf K X (D * E) ⊗ hE.divisorLineBundle.dual.obj, W.1) := x
    apply e3.injective; change e3 (qW.hom (fW.hom x')) = e3 0
    rw [(hqW_coord (fW.hom x')).trans (congrArg (Ideal.Quotient.mk (Ideal.span {u}))
        (hfW_coord x' j)), ite_eq_right_iff.mpr fun h ↦ absurd h hj, map_zero,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_right u _
  refine ⟨hfq, ShortComplex.shortExact_of_iso (ShortComplex.isoMk
      e1.symm.toModuleIso e2.symm.toModuleIso e3.symm.toModuleIso
      (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; apply e2.injective; ext k
        change e2 (fW.hom (e1.symm a)) k = e2 (e2.symm ((logTwistMatrixMap i j u).hom a)) k
        rw [hfW_coord, e1.apply_symm_apply, e2.apply_symm_apply]; rfl)
      (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro c; apply e3.injective
        change e3 (qW.hom (e2.symm c)) = e3 (e3.symm ((logTwistMatrixQuot j u).hom c))
        rw [hqW_coord, e2.apply_symm_apply, e3.apply_symm_apply]; rfl))
    (shortExact_logTwist_matrix hj hu)⟩

end EtaleBlowupChartScheme

end PaperLib.AlgebraicGeometry
