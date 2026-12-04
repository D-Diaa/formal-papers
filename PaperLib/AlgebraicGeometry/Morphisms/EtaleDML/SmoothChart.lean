module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import PaperLib.AlgebraicGeometry.RationalPoint.Basic

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Standard Smooth Charts, Étale Transitions, and Finite Smooth Atlases

Over any commutative ring (and field `k : Type u` for scheme-level existence and point evaluation),
this module develops concrete `Fin`-indexed `SubmersivePresentation` charts on affine opens of
smooth `k`-schemes, principal-open polynomial transition formulas with explicit polynomial inverse
Jacobians derived from Kähler differentials for arbitrary étale `k`-morphisms `f : X ⟶ Y`,
rational-point coordinate evaluation, and finite smooth étale atlases for étale endomorphisms.

## Main definitions

* `PaperLib.AlgebraicGeometry.implDeriv`: formal implicit partial derivative along a submersive
  chart.
* `PaperLib.AlgebraicGeometry.jacNumPoly`: numerator of the implicit quotient Jacobian of
  `P / g ^ m`.
* `PaperLib.AlgebraicGeometry.homogEval`: denominator-cleared evaluation of `Q(P / g ^ m)`.
* `PaperLib.AlgebraicGeometry.chartAlgHom`, `PaperLib.AlgebraicGeometry.chartAlgebra`: canonical
  `k`-algebra structure on `Γ(X, U)` for an open `U` of a `k`-scheme `X`.
* `PaperLib.AlgebraicGeometry.StandardSmoothChart`: concrete `Fin`-indexed submersive presentation
  and polynomial inverse `z`-Jacobian on an affine open `U`.
* `PaperLib.AlgebraicGeometry.EtaleTransition`: principal-open polynomial transition data and
  polynomial inverse Jacobian between standard smooth charts along a `k`-morphism `f : X ⟶ Y`.
* `PaperLib.AlgebraicGeometry.ptEval`: `k`-algebra homomorphism evaluating sections on `U` at a
  `k`-rational point.
* `PaperLib.EtaleDML.EtaleSmoothAtlas`: complete finite polynomial atlas for a `k`-endomorphism
  `f : X ⟶ X`.

## Main results

* `PaperLib.AlgebraicGeometry.aeval_homogEval`, `implDeriv_map`, `jacNumPoly_map`, `homogEval_map`:
  evaluation and base-change compatibility for implicit derivatives and homogenized evaluation.
* `PaperLib.AlgebraicGeometry.exists_standardSmoothChart`: every point of a smooth `k`-scheme
  admits an affine open neighborhood carrying a `StandardSmoothChart`.
* `PaperLib.AlgebraicGeometry.exists_etaleTransition`: any nonempty basic open `D(g) ≤ f⁻¹(Uβ)`
  for an étale `k`-morphism `f : X ⟶ Y` carries complete `EtaleTransition` data.
* `PaperLib.AlgebraicGeometry.ptEval_ne_zero_iff_mem_basicOpen`, `ptEval_transition`,
  `exists_closed_defining_polys`: basic-open detection, transition compatibility, and finite
  defining polynomials for closed subsets on affine charts.
* `PaperLib.EtaleDML.exists_etaleSmoothAtlas`: constructs an `EtaleSmoothAtlas` for any smooth
  quasi-compact `k`-scheme `X` and étale `k`-endomorphism `f : X ⟶ X`.

## References

* J. P. Bell, D. Ghioca, and T. J. Tucker, *The dynamical Mordell-Lang problem for étale maps*,
  *Amer. J. Math.* **132** (2010), no. 6, 1655–1675, Section 4, `doi:10.1353/ajm.2010.a404144`.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
open scoped TensorProduct

universe u

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Polynomial helpers: implicit derivatives, homogenization, and derivations -/

/-- Formal implicit partial derivative of `Q(y, z)` with respect to `y_k` along the submersive
relations `h(y, z) = 0` with inverse `z`-Jacobian `Hinv`:
`∂Q/∂y_k - ∑ l, ∂Q/∂z_l * (∑ i, Hinv l i * ∂h_i/∂y_k)`. -/
noncomputable def implDeriv {R : Type*} [CommRing R] {d r : ℕ}
    (h : Fin r → MvPolynomial (Fin d ⊕ Fin r) R)
    (Hinv : Fin r → Fin r → MvPolynomial (Fin d ⊕ Fin r) R)
    (Q : MvPolynomial (Fin d ⊕ Fin r) R) (k : Fin d) :
    MvPolynomial (Fin d ⊕ Fin r) R :=
  MvPolynomial.pderiv (Sum.inl k) Q -
    ∑ l : Fin r, MvPolynomial.pderiv (Sum.inr l) Q *
      (∑ i : Fin r, Hinv l i * MvPolynomial.pderiv (Sum.inl k) (h i))

/-- Unfolding lemma for `implDeriv`. -/
theorem implDeriv_def {R : Type*} [CommRing R] {d r : ℕ}
    (h : Fin r → MvPolynomial (Fin d ⊕ Fin r) R)
    (Hinv : Fin r → Fin r → MvPolynomial (Fin d ⊕ Fin r) R)
    (Q : MvPolynomial (Fin d ⊕ Fin r) R) (k : Fin d) :
    implDeriv h Hinv Q k =
      MvPolynomial.pderiv (Sum.inl k) Q -
        ∑ l : Fin r, MvPolynomial.pderiv (Sum.inr l) Q *
          (∑ i : Fin r, Hinv l i * MvPolynomial.pderiv (Sum.inl k) (h i)) := by rfl

/-- The formal implicit partial derivative of `0` is `0`. -/
@[simp]
theorem implDeriv_zero {R : Type*} [CommRing R] {d r : ℕ}
    (h : Fin r → MvPolynomial (Fin d ⊕ Fin r) R)
    (Hinv : Fin r → Fin r → MvPolynomial (Fin d ⊕ Fin r) R) (k : Fin d) :
    implDeriv h Hinv 0 k = 0 := by
  simp [implDeriv]

/-- Explicit numerator of the implicit Jacobian of `P / g ^ m` with respect to `y_k`:
`g * implDeriv (P a) k - m • (P a * implDeriv g k)`. -/
noncomputable def jacNumPoly {R : Type*} [CommRing R] {d r d' : ℕ}
    (h : Fin r → MvPolynomial (Fin d ⊕ Fin r) R)
    (Hinv : Fin r → Fin r → MvPolynomial (Fin d ⊕ Fin r) R)
    (P : Fin d' → MvPolynomial (Fin d ⊕ Fin r) R)
    (g : MvPolynomial (Fin d ⊕ Fin r) R) (m : ℕ) (a : Fin d') (k : Fin d) :
    MvPolynomial (Fin d ⊕ Fin r) R :=
  g * implDeriv h Hinv (P a) k - m • (P a * implDeriv h Hinv g k)

/-- Unfolding lemma for `jacNumPoly`. -/
theorem jacNumPoly_def {R : Type*} [CommRing R] {d r d' : ℕ}
    (h : Fin r → MvPolynomial (Fin d ⊕ Fin r) R)
    (Hinv : Fin r → Fin r → MvPolynomial (Fin d ⊕ Fin r) R)
    (P : Fin d' → MvPolynomial (Fin d ⊕ Fin r) R)
    (g : MvPolynomial (Fin d ⊕ Fin r) R) (m : ℕ) (a : Fin d') (k : Fin d) :
    jacNumPoly h Hinv P g m a k =
      g * implDeriv h Hinv (P a) k - m • (P a * implDeriv h Hinv g k) := by rfl

/-- Homogenized evaluation of `Q` at `(P_x / g ^ m)`: multiplies `Q(P / g ^ m)` by
`g ^ (m * Q.totalDegree)` to obtain a genuine polynomial. -/
noncomputable def homogEval {R : Type*} [CommRing R] {σ τ : Type*}
    (Q : MvPolynomial τ R) (P : τ → MvPolynomial σ R)
    (g : MvPolynomial σ R) (m : ℕ) : MvPolynomial σ R :=
  ∑ μ ∈ Q.support, MvPolynomial.C (Q.coeff μ) *
    (μ.prod fun x e ↦ P x ^ e) *
    g ^ (m * (Q.totalDegree - μ.sum fun _ e ↦ e))

/-- Unfolding lemma for `homogEval`. -/
theorem homogEval_def {R : Type*} [CommRing R] {σ τ : Type*}
    (Q : MvPolynomial τ R) (P : τ → MvPolynomial σ R)
    (g : MvPolynomial σ R) (m : ℕ) :
    homogEval Q P g m =
      ∑ μ ∈ Q.support, MvPolynomial.C (Q.coeff μ) *
        (μ.prod fun x e ↦ P x ^ e) *
        g ^ (m * (Q.totalDegree - μ.sum fun _ e ↦ e)) := by rfl

theorem implDeriv_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {d r : ℕ}
    (h : Fin r → MvPolynomial (Fin d ⊕ Fin r) R)
    (Hinv : Fin r → Fin r → MvPolynomial (Fin d ⊕ Fin r) R)
    (Q : MvPolynomial (Fin d ⊕ Fin r) R) (k : Fin d) :
    MvPolynomial.map φ (implDeriv h Hinv Q k) =
      implDeriv (fun i ↦ MvPolynomial.map φ (h i))
        (fun l i ↦ MvPolynomial.map φ (Hinv l i)) (MvPolynomial.map φ Q) k := by
  simp only [implDeriv, map_sub, map_sum, map_mul, MvPolynomial.pderiv_map]

theorem jacNumPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {d r d' : ℕ}
    (h : Fin r → MvPolynomial (Fin d ⊕ Fin r) R)
    (Hinv : Fin r → Fin r → MvPolynomial (Fin d ⊕ Fin r) R)
    (P : Fin d' → MvPolynomial (Fin d ⊕ Fin r) R)
    (g : MvPolynomial (Fin d ⊕ Fin r) R) (m : ℕ) (a : Fin d') (k : Fin d) :
    MvPolynomial.map φ (jacNumPoly h Hinv P g m a k) =
      jacNumPoly (fun i ↦ MvPolynomial.map φ (h i))
        (fun l i ↦ MvPolynomial.map φ (Hinv l i))
        (fun j ↦ MvPolynomial.map φ (P j)) (MvPolynomial.map φ g) m a k := by
  simp only [jacNumPoly, map_sub, map_mul, implDeriv_map, map_nsmul]

theorem homogEval_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {σ τ : Type*}
    (Q : MvPolynomial τ R) (P : τ → MvPolynomial σ R)
    (g : MvPolynomial σ R) (m : ℕ)
    (hdeg : (MvPolynomial.map φ Q).totalDegree = Q.totalDegree) :
    MvPolynomial.map φ (homogEval Q P g m) =
      homogEval (MvPolynomial.map φ Q) (fun x ↦ MvPolynomial.map φ (P x))
        (MvPolynomial.map φ g) m := by
  classical
  simp only [homogEval, map_sum, map_mul, map_pow, MvPolynomial.map_C, hdeg]
  have hsub : (MvPolynomial.map φ Q).support ⊆ Q.support := by
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hμ
    rw [MvPolynomial.mem_support_iff]
    exact fun h0 ↦ hμ (by rw [h0, map_zero])
  have hterm : ∀ μ : τ →₀ ℕ,
      MvPolynomial.C (φ (Q.coeff μ)) *
          MvPolynomial.map φ (μ.prod fun x e ↦ P x ^ e) *
          MvPolynomial.map φ g ^ (m * (Q.totalDegree - μ.sum fun _ e ↦ e)) =
        MvPolynomial.C ((MvPolynomial.map φ Q).coeff μ) *
          (μ.prod fun x e ↦ MvPolynomial.map φ (P x) ^ e) *
          MvPolynomial.map φ g ^ (m * (Q.totalDegree - μ.sum fun _ e ↦ e)) := by
    intro μ
    rw [MvPolynomial.coeff_map]
    congr 2
    unfold Finsupp.prod
    rw [map_prod]
    exact Finset.prod_congr rfl fun x _ ↦ map_pow _ _ _
  simp_rw [hterm]
  symm
  refine Finset.sum_subset hsub fun μ _ hnot ↦ ?_
  rw [MvPolynomial.notMem_support_iff] at hnot
  simp [hnot]

/-- Evaluation of `homogEval Q P g m` in any `R`-algebra `A` where `g` evaluates to a unit `u`. -/
theorem aeval_homogEval {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {σ τ : Type*} (Q : MvPolynomial τ R) (P : τ → MvPolynomial σ R)
    (g : MvPolynomial σ R) (m : ℕ) (w : σ → A) (u : Aˣ)
    (hu : MvPolynomial.aeval w g = (u : A)) :
    MvPolynomial.aeval w (homogEval Q P g m) =
      (u : A) ^ (m * Q.totalDegree) *
        MvPolynomial.aeval (fun x ↦ MvPolynomial.aeval w (P x) * ((u⁻¹ : Aˣ) : A) ^ m) Q := by
  classical
  simp only [homogEval, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, hu]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hle : (μ.sum fun _ e ↦ e) ≤ Q.totalDegree :=
    Finset.le_sup (f := fun s : τ →₀ ℕ ↦ s.sum fun _ e ↦ e) hμ
  have hprod : MvPolynomial.aeval w (μ.prod fun x e ↦ P x ^ e) =
      μ.prod fun x e ↦ MvPolynomial.aeval w (P x) ^ e := by
    unfold Finsupp.prod
    rw [map_prod]
    exact Finset.prod_congr rfl fun x _ ↦ map_pow _ _ _
  rw [hprod]
  have hmul_prod :
      (μ.prod fun x e ↦ (MvPolynomial.aeval w (P x) * ((u⁻¹ : Aˣ) : A) ^ m) ^ e) =
        (μ.prod fun x e ↦ MvPolynomial.aeval w (P x) ^ e) *
          ((u⁻¹ : Aˣ) : A) ^ (m * (μ.sum fun _ e ↦ e)) := by
    unfold Finsupp.prod Finsupp.sum
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
      ← Finset.mul_sum]
  rw [show (∏ i ∈ μ.support, (MvPolynomial.aeval w (P i) * ((u⁻¹ : Aˣ) : A) ^ m) ^ μ i) =
      (μ.prod fun x e ↦ (MvPolynomial.aeval w (P x) * ((u⁻¹ : Aˣ) : A) ^ m) ^ e) from rfl,
    hmul_prod]
  have hpow : (u : A) ^ (m * Q.totalDegree) * ((u⁻¹ : Aˣ) : A) ^ (m * (μ.sum fun _ e ↦ e)) =
      (u : A) ^ (m * (Q.totalDegree - μ.sum fun _ e ↦ e)) := by
    have hsplit : m * Q.totalDegree =
        m * (Q.totalDegree - μ.sum fun _ e ↦ e) + m * (μ.sum fun _ e ↦ e) := by
      rw [← mul_add, Nat.sub_add_cancel hle]
    rw [hsplit, pow_add, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  calc algebraMap R A (Q.coeff μ) * (μ.prod fun x e ↦ MvPolynomial.aeval w (P x) ^ e) *
        (u : A) ^ (m * (Q.totalDegree - μ.sum fun _ e ↦ e))
      = algebraMap R A (Q.coeff μ) * (μ.prod fun x e ↦ MvPolynomial.aeval w (P x) ^ e) *
          ((u : A) ^ (m * Q.totalDegree) *
            ((u⁻¹ : Aˣ) : A) ^ (m * (μ.sum fun _ e ↦ e))) := by
        rw [hpow]
    _ = (u : A) ^ (m * Q.totalDegree) * (algebraMap R A (Q.coeff μ) *
          ((μ.prod fun x e ↦ MvPolynomial.aeval w (P x) ^ e) *
            ((u⁻¹ : Aˣ) : A) ^ (m * (μ.sum fun _ e ↦ e)))) := by ring

/-- Chain rule for an `R`-derivation `D : A →ₗ[R] M` applied to `MvPolynomial.aeval w Q`. -/
private theorem derivation_aeval {R A M σ : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [Fintype σ]
    (D : Derivation R A M) (w : σ → A) (Q : MvPolynomial σ R) :
    D (MvPolynomial.aeval w Q) =
      ∑ x : σ, MvPolynomial.aeval w (MvPolynomial.pderiv x Q) • D (w x) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ, add_smul, Finset.sum_add_distrib]
  | mul_X P y hP =>
    have hrhs : ∀ x : σ, MvPolynomial.aeval w (MvPolynomial.pderiv x (P * MvPolynomial.X y)) •
          D (w x) =
        (MvPolynomial.aeval w P * (if x = y then (1 : A) else 0)) • D (w x) +
          (w y * MvPolynomial.aeval w (MvPolynomial.pderiv x P)) • D (w x) := by
      intro x
      simp only [map_mul, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply,
        smul_eq_mul, map_add, MvPolynomial.aeval_X, add_smul]
      congr 1
      · by_cases hxy : x = y
        · subst hxy; simp
        · have hyx : y ≠ x := Ne.symm hxy
          simp [hxy, hyx]
    simp_rw [hrhs, Finset.sum_add_distrib]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hP, Finset.smul_sum]
    simp_rw [smul_smul]
    congr 1
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [hxy]
    · intro h; exact absurd (Finset.mem_univ y) h

/-! ### 2. Standard smooth charts with concrete `Fin` presentations -/

/-- The canonical `k`-algebra homomorphism `k →+* Γ(X, U)` for an open `U` of a `k`-scheme
`X`. -/
@[expose]
noncomputable def chartAlgHom (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (U : X.Opens) : k →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ U le_top).hom

/-- Unfolding lemma for `chartAlgHom`. -/
theorem chartAlgHom_def (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (U : X.Opens) :
    chartAlgHom k U =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ U le_top).hom := by rfl

/-- Canonical `k`-algebra structure on `Γ(X, U)` induced by `chartAlgHom k U`. -/
@[expose, instance_reducible]
noncomputable def chartAlgebra (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (U : X.Opens) : Algebra k Γ(X, U) :=
  (chartAlgHom k U).toAlgebra

section
attribute [local instance] chartAlgebra

/-- Standard smooth chart data on an affine open `U` of a `k`-scheme `X`: a concrete
`Fin d ⊕ Fin r` submersive presentation of `Γ(X, U)` over `k` with `pres.map = Sum.inr` and
explicit inverse `z`-Jacobian polynomials `Hinv`. -/
structure StandardSmoothChart (k : Type u) [CommRing k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (U : X.affineOpens) where
  /-- Relative dimension (number of free coordinates `y`). -/
  d : ℕ
  /-- Codimension (number of dependent coordinates `z` and defining relations `h`). -/
  r : ℕ
  /-- Underlying `SubmersivePresentation` realizing the coordinates and relations on `Γ(X, U)`. -/
  pres : Algebra.SubmersivePresentation k Γ(X, U.1) (Fin d ⊕ Fin r) (Fin r)
  pres_map : ∀ i, pres.map i = Sum.inr i
  /-- Polynomial matrix inverse to the `z`-Jacobian `(∂h_k / ∂z_j)` modulo `(h)`. -/
  Hinv : Fin r → Fin r → MvPolynomial (Fin d ⊕ Fin r) k
  Hinv_mul : ∀ i j : Fin r,
    ∑ l : Fin r, MvPolynomial.aeval pres.val (Hinv i l) *
      MvPolynomial.aeval pres.val (MvPolynomial.pderiv (Sum.inr j) (pres.relation l)) =
    if i = j then 1 else 0

namespace StandardSmoothChart

variable {k : Type u} [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {U : X.affineOpens} (C : StandardSmoothChart k U)

/-- Coordinate generators of `Γ(X, U)` indexed by `Fin C.d ⊕ Fin C.r`. -/
@[expose]
noncomputable def val : Fin C.d ⊕ Fin C.r → Γ(X, U.1) := C.pres.val

/-- Unfolding lemma for `StandardSmoothChart.val`. -/
theorem val_def : C.val = C.pres.val := by rfl

/-- Defining polynomial relations for `Γ(X, U)` in the `C.d + C.r` variables. -/
@[expose]
noncomputable def h : Fin C.r → MvPolynomial (Fin C.d ⊕ Fin C.r) k := C.pres.relation

/-- Unfolding lemma for `StandardSmoothChart.h`. -/
theorem h_def : C.h = C.pres.relation := by rfl

/-- Surjectivity of the chart coordinate evaluation map `k[Y, Z] →ₐ[k] Γ(X, U)`. -/
theorem ev_surj :
    Function.Surjective
      (MvPolynomial.aeval C.val : MvPolynomial (Fin C.d ⊕ Fin C.r) k →ₐ[k] Γ(X, U.1)) :=
  C.pres.aeval_val_surjective

/-- The kernel of the chart coordinate evaluation map equals `(C.h)`. -/
theorem ker_eq_span :
    RingHom.ker
        (MvPolynomial.aeval C.val :
          MvPolynomial (Fin C.d ⊕ Fin C.r) k →ₐ[k] Γ(X, U.1)).toRingHom =
      Ideal.span (Set.range C.h) := by
  ext p
  change MvPolynomial.aeval C.pres.val p = 0 ↔ p ∈ Ideal.span (Set.range C.pres.relation)
  rw [C.pres.span_range_relation_eq_ker, C.pres.ker_eq_ker_aeval_val, RingHom.mem_ker]

end StandardSmoothChart

/-- Every point of a smooth `k`-scheme `X` has an affine open neighborhood carrying a concrete
`StandardSmoothChart`. -/
theorem exists_standardSmoothChart (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] (x : X) :
    ∃ (U : X.affineOpens), x ∈ U.1 ∧ Nonempty (StandardSmoothChart k U) := by
  classical
  let π : X ⟶ Spec (.of k) := X ↘ Spec (.of k)
  obtain ⟨W, hW, V, hV, hxV, hVW, hsm⟩ := Smooth.exists_isStandardSmooth π x
  have hW_top : W = ⊤ := by
    ext t
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rw [Subsingleton.elim t (π x)]
    exact hVW hxV
  subst hW_top
  have hstd_ring : (chartAlgHom k V).IsStandardSmooth := by
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appLE ⊤ V le_top).hom.IsStandardSmooth
    rw [CommRingCat.hom_comp]
    exact RingHom.isStandardSmooth_respectsIso.right _
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv hsm
  have hstd_alg : Algebra.IsStandardSmooth k Γ(X, V) := hstd_ring.toAlgebra
  obtain ⟨ι, σ, hιfin, hσfin, ⟨P0⟩⟩ := hstd_alg.out
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  let r : ℕ := Fintype.card σ
  let eσ : Fin r ≃ σ := (Fintype.equivFin σ).symm
  let S : Set ι := Set.range P0.map
  let d : ℕ := Fintype.card (Sᶜ : Set ι)
  let ed : Fin d ≃ (Sᶜ : Set ι) := (Fintype.equivFin (Sᶜ : Set ι)).symm
  let eι : Fin d ⊕ Fin r ≃ ι :=
    Equiv.ofBijective
      (Sum.elim (fun j ↦ (ed j).1) (fun j ↦ P0.map (eσ j)))
      ⟨by
        intro a b hab
        cases a with
        | inl j₁ =>
          cases b with
          | inl j₂ =>
            exact congrArg Sum.inl (ed.injective (Subtype.ext hab))
          | inr j₂ =>
            exact absurd ⟨eσ j₂, hab.symm⟩ (ed j₁).2
        | inr j₁ =>
          cases b with
          | inl j₂ =>
            exact absurd ⟨eσ j₁, hab⟩ (ed j₂).2
          | inr j₂ =>
            exact congrArg Sum.inr (eσ.injective (P0.map_inj hab)),
       by
        intro y
        by_cases hy : y ∈ S
        · obtain ⟨s, rfl⟩ := hy
          exact ⟨Sum.inr (eσ.symm s), by simp⟩
        · exact ⟨Sum.inl (ed.symm ⟨y, hy⟩), by simp⟩⟩
  let P : Algebra.SubmersivePresentation k Γ(X, V) (Fin d ⊕ Fin r) (Fin r) :=
    P0.reindex eι eσ
  have hPmap : ∀ i : Fin r, P.map i = Sum.inr i := fun i ↦ by
    apply eι.injective
    change eι (eι.symm (P0.map (eσ i))) = eι (Sum.inr i)
    rw [Equiv.apply_symm_apply]
    rfl
  let ev : MvPolynomial (Fin d ⊕ Fin r) k →ₐ[k] Γ(X, V) := MvPolynomial.aeval P.val
  have hev_surj : Function.Surjective ev := P.algebraMap_surjective
  -- Build `Hinv` using the adjugate of `Jz = P.jacobiMatrixᵀ`.
  let Jz : Matrix (Fin r) (Fin r) (MvPolynomial (Fin d ⊕ Fin r) k) :=
    Matrix.of fun i j ↦ MvPolynomial.pderiv (Sum.inr j) (P.relation i)
  have hJz_eq : Jz = P.jacobiMatrix.transpose := by
    ext i j
    simp only [Jz, Matrix.of_apply, Matrix.transpose_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply, hPmap]
  have hdet_unit : IsUnit (ev Jz.det) := by
    rw [hJz_eq, Matrix.det_transpose]
    have hjac := P.jacobian_isUnit
    rwa [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det] at hjac
  obtain ⟨u, hu⟩ := hdet_unit
  obtain ⟨uInvPoly, huInv⟩ := hev_surj ((u⁻¹ : (Γ(X, V))ˣ) : Γ(X, V))
  let Hinv : Fin r → Fin r → MvPolynomial (Fin d ⊕ Fin r) k :=
    fun i j ↦ uInvPoly * Jz.adjugate i j
  have hHinv_mul : ∀ i j : Fin r,
      ∑ l : Fin r, ev (Hinv i l) * ev (MvPolynomial.pderiv (Sum.inr j) (P.relation l)) =
        if i = j then 1 else 0 := by
    intro i j
    have hadj := Matrix.adjugate_mul Jz
    have hEntry := congrArg (fun M ↦ ev (M i j)) hadj
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hEntry
    have hJz_entry : ∀ l : Fin r, Jz l j = MvPolynomial.pderiv (Sum.inr j) (P.relation l) :=
      fun _ ↦ rfl
    simp_rw [hJz_entry] at hEntry
    calc ∑ l : Fin r, ev (Hinv i l) * ev (MvPolynomial.pderiv (Sum.inr j) (P.relation l))
        = ev uInvPoly * ∑ l : Fin r,
            ev (Jz.adjugate i l) * ev (MvPolynomial.pderiv (Sum.inr j) (P.relation l)) := by
          simp only [Hinv, map_mul, Finset.mul_sum, mul_assoc]
      _ = ((u⁻¹ : (Γ(X, V))ˣ) : Γ(X, V)) * (ev Jz.det * if i = j then 1 else 0) := by
          rw [huInv, hEntry]
          split_ifs <;> simp
      _ = if i = j then 1 else 0 := by
          rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
  exact ⟨⟨V, hV⟩, hxV, ⟨{
    d := d
    r := r
    pres := P
    pres_map := hPmap
    Hinv := Hinv
    Hinv_mul := hHinv_mul
  }⟩⟩

/-! ### 3. Étale transition data and Jacobian invertibility via Kähler differentials -/

/-- Complete polynomial transition data between two standard smooth charts `Cα` on `Uα ⊆ X` and
`Cβ` on `Uβ ⊆ Y` for a `k`-morphism `f : X ⟶ Y` along a basic open
`D(g) ⊆ Uα ∩ f⁻¹(Uβ)`. -/
structure EtaleTransition {k : Type u} [CommRing k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    (f : X ⟶ Y) {Uα : X.affineOpens} {Uβ : Y.affineOpens}
    (Cα : StandardSmoothChart k Uα) (Cβ : StandardSmoothChart k Uβ) where
  /-- Polynomial defining the basic open `D(g) ⊆ Uα ∩ f⁻¹(Uβ)`. -/
  gPoly : MvPolynomial (Fin Cα.d ⊕ Fin Cα.r) k
  g_le : X.basicOpen (MvPolynomial.aeval Cα.val gPoly) ≤ f ⁻¹ᵁ Uβ.1
  dEq : Cβ.d = Cα.d
  /-- Common denominator exponent for expressing pulled-back coordinates as `P / g ^ m`. -/
  m : ℕ
  /-- Numerator polynomials for the pulled-back coordinates of `Cβ` on `D(g)`. -/
  P : Fin Cβ.d ⊕ Fin Cβ.r → MvPolynomial (Fin Cα.d ⊕ Fin Cα.r) k
  pullback_eq :
    let g := MvPolynomial.aeval Cα.val gPoly
    let res := X.presheaf.map (homOfLE (X.basicOpen_le g)).op
    ∀ j : Fin Cβ.d ⊕ Fin Cβ.r,
      f.appLE Uβ.1 (X.basicOpen g) g_le (Cβ.val j) * (res g) ^ m =
        res (MvPolynomial.aeval Cα.val (P j))
  /-- Annihilating power of `g` clearing the homogenized pullback relations in `Γ(X, Uα)`. -/
  relN : ℕ
  rel_eq : ∀ i : Fin Cβ.r,
    MvPolynomial.aeval Cα.val gPoly ^ relN *
      MvPolynomial.aeval Cα.val (homogEval (Cβ.h i) P gPoly m) = 0
  /-- Denominator power of `g` in the cleared Jacobian-inverse identity. -/
  jacQ : ℕ
  /-- Annihilating power of `g` clearing the Jacobian-inverse identity in `Γ(X, Uα)`. -/
  jacN : ℕ
  /-- Polynomial numerator matrix inverse to the implicit Jacobian `jacNumPoly` on `D(g)`. -/
  Mpoly : Fin Cα.d → Fin Cα.d → MvPolynomial (Fin Cα.d ⊕ Fin Cα.r) k
  jac_inv_eq :
    let P_y : Fin Cα.d → MvPolynomial (Fin Cα.d ⊕ Fin Cα.r) k :=
      fun a ↦ P (Sum.inl (dEq.symm ▸ a))
    ∀ a j : Fin Cα.d,
      MvPolynomial.aeval Cα.val gPoly ^ jacN *
        (∑ b : Fin Cα.d, MvPolynomial.aeval Cα.val (Mpoly a b) *
          MvPolynomial.aeval Cα.val (jacNumPoly Cα.h Cα.Hinv P_y gPoly m b j) -
          if a = j then MvPolynomial.aeval Cα.val gPoly ^ jacQ else 0) = 0

/-- Given two standard smooth charts `Cα` on `Uα ⊆ X` and `Cβ` on `Uβ ⊆ Y`, an étale
`k`-morphism `f : X ⟶ Y`, and a polynomial `gPoly` cutting out a nonempty basic open
`D(g) ≤ f⁻¹(Uβ)`, construct complete `EtaleTransition` data (including dimension equality
`Cβ.d = Cα.d` and the polynomial inverse Jacobian `Mpoly`). -/
theorem exists_etaleTransition {k : Type u} [CommRing k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Etale f]
    {Uα : X.affineOpens} {Uβ : Y.affineOpens}
    (Cα : StandardSmoothChart k Uα) (Cβ : StandardSmoothChart k Uβ)
    (gPoly : MvPolynomial (Fin Cα.d ⊕ Fin Cα.r) k)
    (hg_le : X.basicOpen (MvPolynomial.aeval Cα.val gPoly) ≤ f ⁻¹ᵁ Uβ.1)
    (hg_ne : (X.basicOpen (MvPolynomial.aeval Cα.val gPoly) : Set X).Nonempty) :
    ∃ tr : EtaleTransition f Cα Cβ, tr.gPoly = gPoly := by
  classical
  let g : Γ(X, Uα.1) := MvPolynomial.aeval Cα.val gPoly
  let Dg : X.Opens := X.basicOpen g
  have hDg_aff : IsAffineOpen Dg := Uα.2.basicOpen g
  let res : Γ(X, Uα.1) ⟶ Γ(X, Dg) := X.presheaf.map (homOfLE (X.basicOpen_le g)).op
  let fp : Γ(Y, Uβ.1) ⟶ Γ(X, Dg) := f.appLE Uβ.1 Dg hg_le
  -- `Γ(X, Dg)` is `IsLocalization.Away g` as a `Γ(X, Uα.1)`-algebra via `res`.
  let _ : Algebra Γ(X, Uα.1) Γ(X, Dg) := res.hom.toAlgebra
  have hloc : IsLocalization.Away g Γ(X, Dg) := Uα.2.isLocalization_basicOpen g
  have htower_α : IsScalarTower k Γ(X, Uα.1) Γ(X, Dg) := by
    refine IsScalarTower.of_algebraMap_eq fun z ↦ ?_
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ Dg le_top) z =
      res (((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ Uα.1 le_top) z)
    have hcomm : (X ↘ Spec (.of k)).appLE ⊤ Uα.1 le_top ≫ res =
        (X ↘ Spec (.of k)).appLE ⊤ Dg le_top :=
      Scheme.Hom.appLE_map _ _ _
    rw [← hcomm]
    rfl
  -- Also view `Γ(X, Dg)` as a `Γ(Y, Uβ.1)`-algebra via `fp` (for Kähler differentials).
  have hfp_et : fp.hom.Etale :=
    HasRingHomProperty.appLE @Etale f inferInstance Uβ ⟨Dg, hDg_aff⟩ hg_le
  have hfp_comm : fp.hom.comp (chartAlgHom k Uβ.1) = chartAlgHom k Dg := by
    ext z
    change fp (((Scheme.ΓSpecIso (.of k)).inv ≫
        (Y ↘ Spec (.of k)).appLE ⊤ Uβ.1 le_top) z) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ Dg le_top) z
    have h1 : (Y ↘ Spec (.of k)).appLE ⊤ Uβ.1 le_top ≫ fp =
        (f ≫ (Y ↘ Spec (.of k))).appLE ⊤ Dg le_top :=
      Scheme.Hom.appLE_comp_appLE f (Y ↘ Spec (.of k)) ⊤ Uβ.1 Dg le_top hg_le
    have h2 : f ≫ (Y ↘ Spec (.of k)) = X ↘ Spec (.of k) := comp_over f (Spec (.of k))
    rw [h2] at h1
    change (((Scheme.ΓSpecIso (.of k)).inv ≫
      (Y ↘ Spec (.of k)).appLE ⊤ Uβ.1 le_top ≫ fp) z) = _
    rw [h1]
  -- Nonempty `Dg` implies `Nontrivial Γ(X, Dg)`.
  have hNontriv : Nontrivial Γ(X, Dg) := by
    obtain ⟨x₀, hx₀⟩ := hg_ne
    have hne : (hDg_aff.primeIdealOf ⟨x₀, hx₀⟩).asIdeal ≠ ⊤ := Ideal.IsPrime.ne_top'
    refine ⟨⟨0, 1, fun h01 ↦ hne (Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one)⟩⟩
    rw [← h01]; exact Submodule.zero_mem _
  -- Step 1: Clear denominators for `fp (Cβ.val j)` in `Γ(X, Dg) = Localization.Away g`.
  have hex_j : ∀ j : Fin Cβ.d ⊕ Fin Cβ.r,
      ∃ (m : ℕ) (p : MvPolynomial (Fin Cα.d ⊕ Fin Cα.r) k),
        fp (Cβ.val j) * (res g) ^ m = res (MvPolynomial.aeval Cα.val p) := by
    intro j
    obtain ⟨⟨a, s⟩, hsec⟩ := IsLocalization.surj (Submonoid.powers g) (fp (Cβ.val j))
    obtain ⟨m, hm⟩ := s.2
    obtain ⟨p, hp⟩ := Cα.ev_surj a
    refine ⟨m, p, ?_⟩
    have h1 : fp (Cβ.val j) * algebraMap Γ(X, Uα.1) Γ(X, Dg) s.1 =
        algebraMap Γ(X, Uα.1) Γ(X, Dg) a := hsec
    rw [← hm, map_pow, ← hp] at h1
    exact h1
  choose mj pj hpj using hex_j
  let m : ℕ := Finset.univ.sup mj
  let P : Fin Cβ.d ⊕ Fin Cβ.r → MvPolynomial (Fin Cα.d ⊕ Fin Cα.r) k :=
    fun j ↦ pj j * gPoly ^ (m - mj j)
  have hP_eq : ∀ j : Fin Cβ.d ⊕ Fin Cβ.r,
      fp (Cβ.val j) * (res g) ^ m = res (MvPolynomial.aeval Cα.val (P j)) := by
    intro j
    have hle : mj j ≤ m := Finset.le_sup (f := mj) (Finset.mem_univ j)
    have h1 : (res g) ^ m = (res g) ^ mj j * (res g) ^ (m - mj j) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [h1, ← mul_assoc, hpj j]
    simp only [P, map_mul, map_pow, g]
  -- Step 2: Pullback relations `homogEval (Cβ.h i) P gPoly m` vanish in `Γ(X, Dg)`,
  -- hence killed by some `g ^ rel_N` in `Γ(X, Uα.1)`.
  have hu_g : IsUnit (res g) := IsLocalization.Away.algebraMap_isUnit g
  let ug : (Γ(X, Dg))ˣ := hu_g.unit
  have hug_val : (ug : Γ(X, Dg)) = res g := hu_g.unit_spec
  let resAlg : Γ(X, Uα.1) →ₐ[k] Γ(X, Dg) :=
    IsScalarTower.toAlgHom k Γ(X, Uα.1) Γ(X, Dg)
  have hres_aeval : ∀ Q : MvPolynomial (Fin Cα.d ⊕ Fin Cα.r) k,
      MvPolynomial.aeval (fun x ↦ res (Cα.val x)) Q =
        res (MvPolynomial.aeval Cα.val Q) := fun Q ↦
    (MvPolynomial.comp_aeval_apply Cα.val resAlg Q).symm
  have hrel_Dg : ∀ i : Fin Cβ.r,
      res (MvPolynomial.aeval Cα.val (homogEval (Cβ.h i) P gPoly m)) = 0 := by
    intro i
    rw [← hres_aeval]
    have hgu : MvPolynomial.aeval (fun x ↦ res (Cα.val x)) gPoly = (ug : Γ(X, Dg)) := by
      rw [hres_aeval, hug_val]
    rw [aeval_homogEval (Cβ.h i) P gPoly m _ ug hgu]
    have hval_j : ∀ j : Fin Cβ.d ⊕ Fin Cβ.r,
        MvPolynomial.aeval (fun x ↦ res (Cα.val x)) (P j) *
            ((ug⁻¹ : (Γ(X, Dg))ˣ) : Γ(X, Dg)) ^ m =
          fp (Cβ.val j) := by
      intro j
      rw [hres_aeval, ← hP_eq j, mul_assoc, ← hug_val, ← mul_pow, Units.mul_inv,
        one_pow, mul_one]
    simp_rw [hval_j]
    have hzero_β : MvPolynomial.aeval Cβ.val (Cβ.h i) = 0 := by
      rw [← RingHom.mem_ker]
      change Cβ.h i ∈ RingHom.ker (MvPolynomial.aeval Cβ.val :
        MvPolynomial (Fin Cβ.d ⊕ Fin Cβ.r) k →ₐ[k] Γ(Y, Uβ.1)).toRingHom
      rw [Cβ.ker_eq_span]
      exact Ideal.subset_span ⟨i, rfl⟩
    have hfp_aeval : MvPolynomial.aeval (fun j ↦ fp (Cβ.val j)) (Cβ.h i) =
        fp (MvPolynomial.aeval Cβ.val (Cβ.h i)) := by
      let fpAlg : Γ(Y, Uβ.1) →ₐ[k] Γ(X, Dg) :=
        { toRingHom := fp.hom
          commutes' := fun z ↦ RingHom.congr_fun hfp_comm z }
      exact (MvPolynomial.comp_aeval_apply Cβ.val fpAlg (Cβ.h i)).symm
    rw [hfp_aeval, hzero_β, map_zero, mul_zero]
  have hrel_ex : ∀ i : Fin Cβ.r, ∃ n : ℕ,
      g ^ n * MvPolynomial.aeval Cα.val (homogEval (Cβ.h i) P gPoly m) = 0 := by
    intro i
    have h0 : algebraMap Γ(X, Uα.1) Γ(X, Dg)
        (MvPolynomial.aeval Cα.val (homogEval (Cβ.h i) P gPoly m)) =
        algebraMap Γ(X, Uα.1) Γ(X, Dg) 0 := by
      rw [map_zero]; exact hrel_Dg i
    obtain ⟨n, hn⟩ := (Uα.2.isLocalization_basicOpen g).exists_of_eq g h0
    exact ⟨n, by simpa using hn⟩
  choose relN_i hrelN_i using hrel_ex
  let rel_N : ℕ := Finset.univ.sup relN_i
  have hrel_eq : ∀ i : Fin Cβ.r,
      g ^ rel_N * MvPolynomial.aeval Cα.val (homogEval (Cβ.h i) P gPoly m) = 0 := by
    intro i
    have hle : relN_i i ≤ rel_N := Finset.le_sup (f := relN_i) (Finset.mem_univ i)
    rw [show g ^ rel_N = g ^ (rel_N - relN_i i) * g ^ relN_i i by
      rw [← pow_add, Nat.sub_add_cancel hle], mul_assoc, hrelN_i i, mul_zero]
  -- Step 3: Build `Γ(X, Dg)`-bases `Bα` and `Bβ` of `Ω[Γ(X, Dg) / k]`.
  have hcompl_α : IsCompl (Set.range (Sum.inl : Fin Cα.d → Fin Cα.d ⊕ Fin Cα.r))
      (Set.range Cα.pres.map) := by
    have hr : Set.range Cα.pres.map = Set.range Sum.inr := by
      ext x; simp [Cα.pres_map]
    rw [hr]
    exact Set.isCompl_range_inl_range_inr
  have hcompl_β : IsCompl (Set.range (Sum.inl : Fin Cβ.d → Fin Cβ.d ⊕ Fin Cβ.r))
      (Set.range Cβ.pres.map) := by
    have hr : Set.range Cβ.pres.map = Set.range Sum.inr := by
      ext x; simp [Cβ.pres_map]
    rw [hr]
    exact Set.isCompl_range_inl_range_inr
  let bα : Module.Basis (Fin Cα.d) Γ(X, Uα.1) (KaehlerDifferential k Γ(X, Uα.1)) :=
    Cα.pres.basisKaehlerOfIsCompl Sum.inl_injective hcompl_α
  let bβ : Module.Basis (Fin Cβ.d) Γ(Y, Uβ.1) (KaehlerDifferential k Γ(Y, Uβ.1)) :=
    Cβ.pres.basisKaehlerOfIsCompl Sum.inl_injective hcompl_β
  have hα_et : Algebra.FormallyEtale Γ(X, Uα.1) Γ(X, Dg) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := Γ(X, Dg)) (Submonoid.powers g)
  let eα : Γ(X, Dg) ⊗[Γ(X, Uα.1)] KaehlerDifferential k Γ(X, Uα.1) ≃ₗ[Γ(X, Dg)]
      KaehlerDifferential k Γ(X, Dg) :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k Γ(X, Uα.1) Γ(X, Dg)
  let Bα : Module.Basis (Fin Cα.d) Γ(X, Dg) (KaehlerDifferential k Γ(X, Dg)) :=
    (bα.baseChange Γ(X, Dg)).map eα
  have hBα_apply : ∀ j : Fin Cα.d,
      Bα j = KaehlerDifferential.D k Γ(X, Dg) (res (Cα.val (Sum.inl j))) := fun j ↦ by
    simp only [Bα, Module.Basis.map_apply, Module.Basis.baseChange_apply, eα,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, bα,
      Algebra.SubmersivePresentation.basisKaehlerOfIsCompl_apply,
      KaehlerDifferential.map_D]
    rfl
  -- Construct `Bβ` using a local `Algebra Γ(Y, Uβ.1) Γ(X, Dg)` instance via `fp`.
  have hBβ_ex : ∃ Bβ : Module.Basis (Fin Cβ.d) Γ(X, Dg) (KaehlerDifferential k Γ(X, Dg)),
      ∀ a : Fin Cβ.d,
        Bβ a = KaehlerDifferential.D k Γ(X, Dg) (fp (Cβ.val (Sum.inl a))) := by
    let _ : Algebra Γ(Y, Uβ.1) Γ(X, Dg) := fp.hom.toAlgebra
    have _ : IsScalarTower k Γ(Y, Uβ.1) Γ(X, Dg) :=
      IsScalarTower.of_algebraMap_eq fun z ↦ (RingHom.congr_fun hfp_comm z).symm
    have _ : Algebra.Etale Γ(Y, Uβ.1) Γ(X, Dg) := hfp_et.toAlgebra
    let eβ : Γ(X, Dg) ⊗[Γ(Y, Uβ.1)] KaehlerDifferential k Γ(Y, Uβ.1) ≃ₗ[Γ(X, Dg)]
        KaehlerDifferential k Γ(X, Dg) :=
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k Γ(Y, Uβ.1) Γ(X, Dg)
    refine ⟨(bβ.baseChange Γ(X, Dg)).map eβ, fun a ↦ ?_⟩
    simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply, eβ,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, bβ,
      Algebra.SubmersivePresentation.basisKaehlerOfIsCompl_apply,
      KaehlerDifferential.map_D]
    rfl
  obtain ⟨Bβ, hBβ_apply⟩ := hBβ_ex
  -- Step 4: Deduce `dEq : Cβ.d = Cα.d` from `Nontrivial Γ(X, Dg)`.
  have hdEq : Cβ.d = Cα.d := by
    have h1 := Module.finrank_eq_card_basis Bβ
    have h2 := Module.finrank_eq_card_basis Bα
    rw [Fintype.card_fin] at h1 h2
    exact h1.symm.trans h2
  -- Step 5: Compute `D (res (aeval Cα.val Q))` in basis `Bα` via `implDeriv`.
  let Dg_D : Derivation k Γ(X, Dg) (KaehlerDifferential k Γ(X, Dg)) :=
    KaehlerDifferential.D k Γ(X, Dg)
  let ev_g : MvPolynomial (Fin Cα.d ⊕ Fin Cα.r) k →ₐ[k] Γ(X, Dg) :=
    MvPolynomial.aeval (fun x ↦ res (Cα.val x))
  have hev_g_eq : ∀ Q : MvPolynomial (Fin Cα.d ⊕ Fin Cα.r) k,
      ev_g Q = res (MvPolynomial.aeval Cα.val Q) := hres_aeval
  have hDz : ∀ l : Fin Cα.r,
      Dg_D (res (Cα.val (Sum.inr l))) =
        ∑ j : Fin Cα.d,
          (-(∑ i : Fin Cα.r, ev_g (Cα.Hinv l i) *
              ev_g (MvPolynomial.pderiv (Sum.inl j) (Cα.h i)))) • Bα j := by
    intro l
    have hrel_D : ∀ i : Fin Cα.r,
        (∑ j : Fin Cα.d, ev_g (MvPolynomial.pderiv (Sum.inl j) (Cα.h i)) • Bα j) +
          (∑ q : Fin Cα.r, ev_g (MvPolynomial.pderiv (Sum.inr q) (Cα.h i)) •
            Dg_D (res (Cα.val (Sum.inr q)))) = 0 := by
      intro i
      have hh0 : ev_g (Cα.h i) = 0 := by
        rw [hev_g_eq]
        have hmem : Cα.h i ∈ RingHom.ker (MvPolynomial.aeval Cα.val :
            MvPolynomial (Fin Cα.d ⊕ Fin Cα.r) k →ₐ[k] Γ(X, Uα.1)).toRingHom := by
          rw [Cα.ker_eq_span]; exact Ideal.subset_span ⟨i, rfl⟩
        have h0 : MvPolynomial.aeval Cα.val (Cα.h i) = 0 := RingHom.mem_ker.mp hmem
        rw [h0, map_zero]
      have hd := derivation_aeval Dg_D (fun x ↦ res (Cα.val x)) (Cα.h i)
      rw [show MvPolynomial.aeval (fun x ↦ res (Cα.val x)) (Cα.h i) = ev_g (Cα.h i) from rfl,
        hh0, map_zero, Fintype.sum_sum_type] at hd
      have hBα' : ∀ j : Fin Cα.d, Dg_D (res (Cα.val (Sum.inl j))) = Bα j :=
        fun j ↦ (hBα_apply j).symm
      simpa only [hBα'] using hd.symm
    have hsum : ∑ i : Fin Cα.r, ev_g (Cα.Hinv l i) •
        ((∑ j : Fin Cα.d, ev_g (MvPolynomial.pderiv (Sum.inl j) (Cα.h i)) • Bα j) +
          (∑ q : Fin Cα.r, ev_g (MvPolynomial.pderiv (Sum.inr q) (Cα.h i)) •
            Dg_D (res (Cα.val (Sum.inr q))))) = 0 := by
      simp only [hrel_D, smul_zero, Finset.sum_const_zero]
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul] at hsum
    have hswap1 : ∑ i : Fin Cα.r, ∑ j : Fin Cα.d,
          (ev_g (Cα.Hinv l i) * ev_g (MvPolynomial.pderiv (Sum.inl j) (Cα.h i))) • Bα j =
        ∑ j : Fin Cα.d,
          (∑ i : Fin Cα.r, ev_g (Cα.Hinv l i) *
            ev_g (MvPolynomial.pderiv (Sum.inl j) (Cα.h i))) • Bα j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul.symm
    have hswap2 : ∑ i : Fin Cα.r, ∑ q : Fin Cα.r,
          (ev_g (Cα.Hinv l i) * ev_g (MvPolynomial.pderiv (Sum.inr q) (Cα.h i))) •
            Dg_D (res (Cα.val (Sum.inr q))) =
        Dg_D (res (Cα.val (Sum.inr l))) := by
      rw [Finset.sum_comm]
      have hterm : ∀ q : Fin Cα.r,
          (∑ i : Fin Cα.r, (ev_g (Cα.Hinv l i) *
            ev_g (MvPolynomial.pderiv (Sum.inr q) (Cα.h i))) •
              Dg_D (res (Cα.val (Sum.inr q)))) =
          (if l = q then (1 : Γ(X, Dg)) else 0) • Dg_D (res (Cα.val (Sum.inr q))) := by
        intro q
        rw [← Finset.sum_smul]
        congr 1
        simp_rw [hev_g_eq, ← map_mul res.hom, ← map_sum res.hom, Cα.val_def, Cα.h_def]
        rw [Cα.Hinv_mul l q]
        split_ifs <;> simp
      simp_rw [hterm]
      rw [Finset.sum_eq_single l]
      · simp
      · intro q _ hql; simp [Ne.symm hql]
      · intro h; exact absurd (Finset.mem_univ l) h
    rw [hswap1, hswap2] at hsum
    have := eq_neg_of_add_eq_zero_right hsum
    rw [this, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (neg_smul _ _).symm
  have hDQ : ∀ Q : MvPolynomial (Fin Cα.d ⊕ Fin Cα.r) k,
      Dg_D (ev_g Q) = ∑ j : Fin Cα.d, ev_g (implDeriv Cα.h Cα.Hinv Q j) • Bα j := by
    intro Q
    rw [derivation_aeval Dg_D (fun x ↦ res (Cα.val x)) Q, Fintype.sum_sum_type]
    have hBα' : ∀ j : Fin Cα.d, Dg_D (res (Cα.val (Sum.inl j))) = Bα j :=
      fun j ↦ (hBα_apply j).symm
    simp_rw [hBα', hDz, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [implDeriv, map_sub, map_sum, map_mul, sub_smul]
    rw [← Finset.sum_smul]
    simp only [mul_neg, Finset.sum_neg_distrib, neg_smul, ← sub_eq_add_neg]
    rfl
  -- Step 6: Express `(res g) ^ (m + 1) • Bβ (dEq.symm ▸ a)` in basis `Bα` via `jacNumPoly`.
  let P_y : Fin Cα.d → MvPolynomial (Fin Cα.d ⊕ Fin Cα.r) k :=
    fun a ↦ P (Sum.inl (hdEq.symm ▸ a))
  have hBβ_expand : ∀ a : Fin Cα.d,
      (res g) ^ (m + 1) • Bβ (hdEq.symm ▸ a) =
        ∑ j : Fin Cα.d, ev_g (jacNumPoly Cα.h Cα.Hinv P_y gPoly m a j) • Bα j := by
    intro a
    let w' : Γ(X, Dg) := fp (Cβ.val (Sum.inl (hdEq.symm ▸ a)))
    have hrel : w' * (res g) ^ m = ev_g (P_y a) := by
      rw [hev_g_eq]
      exact hP_eq (Sum.inl (hdEq.symm ▸ a))
    have hDrel := congrArg Dg_D hrel
    rw [Derivation.leibniz, Derivation.leibniz_pow] at hDrel
    have hmul := congrArg (fun v ↦ (res g) • v) hDrel
    simp only [smul_add, ← smul_assoc] at hmul
    have hterm1 : res g • (res g) ^ m = (res g) ^ (m + 1) := by
      rw [smul_eq_mul, pow_succ']
    have hterm2 : (res g • w') • m • (res g) ^ (m - 1) = m • ev_g (P_y a) := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · simp [hm]
      · simp only [smul_eq_mul, nsmul_eq_mul]
        rw [← hrel]
        have hpow : res g * (res g) ^ (m - 1) = (res g) ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel hm]
        calc res g * w' * ((m : Γ(X, Dg)) * (res g) ^ (m - 1))
            = (m : Γ(X, Dg)) * (w' * (res g * (res g) ^ (m - 1))) := by ring
          _ = (m : Γ(X, Dg)) * (w' * (res g) ^ m) := by rw [hpow]
    rw [hterm1, hterm2] at hmul
    have hsol : (res g) ^ (m + 1) • Dg_D w' =
        res g • Dg_D (ev_g (P_y a)) - (m • ev_g (P_y a)) • Dg_D (res g) :=
      eq_sub_of_add_eq' hmul
    rw [show Bβ (hdEq.symm ▸ a) = Dg_D w' from hBβ_apply _, hsol,
      show res g = ev_g gPoly from (hev_g_eq gPoly).symm, hDQ (P_y a), hDQ gPoly,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_smul, jacNumPoly, map_sub, map_mul, map_nsmul, smul_mul_assoc, sub_smul]
  -- Step 7: Reindex `Bβ` via `finCongr hdEq` to get invertibility of `Jmat` in `Γ(X, Dg)`.
  let Bβ' : Module.Basis (Fin Cα.d) Γ(X, Dg) (KaehlerDifferential k Γ(X, Dg)) :=
    Bβ.reindex (finCongr hdEq)
  have hcast_eq : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : Fin n₂),
      (finCongr h).symm x = h.symm ▸ x := fun h x ↦ by
    cases h; rfl
  have hBβ'_apply : ∀ a : Fin Cα.d, Bβ' a = Bβ (hdEq.symm ▸ a) := fun a ↦ by
    simp only [Bβ', Module.Basis.reindex_apply, hcast_eq]
  let Jmat : Matrix (Fin Cα.d) (Fin Cα.d) Γ(X, Dg) :=
    Matrix.of fun a j ↦ ev_g (jacNumPoly Cα.h Cα.Hinv P_y gPoly m a j)
  let Tmat : Matrix (Fin Cα.d) (Fin Cα.d) Γ(X, Dg) := (Bα.toMatrix Bβ').transpose
  have hJ_eq_T : Jmat = (res g) ^ (m + 1) • Tmat := by
    ext a j
    simp only [Jmat, Tmat, Matrix.of_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Module.Basis.toMatrix_apply, smul_eq_mul]
    have h1 := congrArg (fun v ↦ Bα.repr v j) (hBβ_expand a)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_sum] at h1
    change _ = (Finsupp.applyAddHom j)
      (∑ x : Fin Cα.d, Bα.repr (ev_g (jacNumPoly Cα.h Cα.Hinv P_y gPoly m a x) • Bα x)) at h1
    rw [map_sum] at h1
    simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    rw [← hBβ'_apply a] at h1
    exact h1.symm
  let Tinv : Matrix (Fin Cα.d) (Fin Cα.d) Γ(X, Dg) := (Bβ'.toMatrix Bα).transpose
  have hTinv_mul : Tinv * Tmat = 1 := by
    rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  let Jinv : Matrix (Fin Cα.d) (Fin Cα.d) Γ(X, Dg) :=
    (((ug⁻¹ : (Γ(X, Dg))ˣ) : Γ(X, Dg)) ^ (m + 1)) • Tinv
  have hJinv_mul : Jinv * Jmat = 1 := by
    dsimp only [Jinv]
    rw [hJ_eq_T, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hug_val, ← mul_pow,
      Units.inv_mul, one_pow, one_smul, hTinv_mul]
  -- Step 8: Clear denominators of `Jinv` to obtain `Mpoly`, `jac_q`, `jac_N`.
  have hex_M : ∀ a b : Fin Cα.d,
      ∃ (q : ℕ) (mp : MvPolynomial (Fin Cα.d ⊕ Fin Cα.r) k),
        Jinv a b * (res g) ^ q = res (MvPolynomial.aeval Cα.val mp) := by
    intro a b
    obtain ⟨⟨r0, s⟩, hsec⟩ := IsLocalization.surj (Submonoid.powers g) (Jinv a b)
    obtain ⟨q, hq⟩ := s.2
    obtain ⟨mp, hmp⟩ := Cα.ev_surj r0
    refine ⟨q, mp, ?_⟩
    have h1 : Jinv a b * algebraMap Γ(X, Uα.1) Γ(X, Dg) s.1 =
        algebraMap Γ(X, Uα.1) Γ(X, Dg) r0 := hsec
    rw [← hq, map_pow, ← hmp] at h1
    exact h1
  choose q_ab mp_ab hmp_ab using hex_M
  let jac_q : ℕ := Finset.univ.sup fun ab : Fin Cα.d × Fin Cα.d ↦ q_ab ab.1 ab.2
  let Mpoly : Fin Cα.d → Fin Cα.d → MvPolynomial (Fin Cα.d ⊕ Fin Cα.r) k :=
    fun a b ↦ mp_ab a b * gPoly ^ (jac_q - q_ab a b)
  have hM_Dg : ∀ a b : Fin Cα.d,
      Jinv a b * (res g) ^ jac_q = res (MvPolynomial.aeval Cα.val (Mpoly a b)) := by
    intro a b
    have hle : q_ab a b ≤ jac_q :=
      Finset.le_sup (f := fun ab : Fin Cα.d × Fin Cα.d ↦ q_ab ab.1 ab.2)
        (Finset.mem_univ (a, b))
    have h1 : (res g) ^ jac_q = (res g) ^ q_ab a b * (res g) ^ (jac_q - q_ab a b) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [h1, ← mul_assoc, hmp_ab a b]
    simp only [Mpoly, map_mul, map_pow, g]
  have hjac_Dg : ∀ a j : Fin Cα.d,
      res (∑ b : Fin Cα.d, MvPolynomial.aeval Cα.val (Mpoly a b) *
          MvPolynomial.aeval Cα.val (jacNumPoly Cα.h Cα.Hinv P_y gPoly m b j) -
          if a = j then g ^ jac_q else 0) = 0 := by
    intro a j
    simp only [map_sub, map_sum, map_mul, ← hM_Dg, ← hev_g_eq]
    have hsum_eq : ∑ b : Fin Cα.d, Jinv a b * (res g) ^ jac_q * Jmat b j =
        (res g) ^ jac_q * (Jinv * Jmat) a j := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    change (∑ b : Fin Cα.d, Jinv a b * (res g) ^ jac_q * Jmat b j) - _ = 0
    rw [hsum_eq, hJinv_mul, Matrix.one_apply]
    split_ifs <;> simp
  have hjac_ex : ∀ a j : Fin Cα.d, ∃ n : ℕ,
      g ^ n * (∑ b : Fin Cα.d, MvPolynomial.aeval Cα.val (Mpoly a b) *
        MvPolynomial.aeval Cα.val (jacNumPoly Cα.h Cα.Hinv P_y gPoly m b j) -
        if a = j then g ^ jac_q else 0) = 0 := by
    intro a j
    have h0 : algebraMap Γ(X, Uα.1) Γ(X, Dg)
        (∑ b : Fin Cα.d, MvPolynomial.aeval Cα.val (Mpoly a b) *
          MvPolynomial.aeval Cα.val (jacNumPoly Cα.h Cα.Hinv P_y gPoly m b j) -
          if a = j then g ^ jac_q else 0) =
        algebraMap Γ(X, Uα.1) Γ(X, Dg) 0 := by
      rw [map_zero]; exact hjac_Dg a j
    obtain ⟨n, hn⟩ := (Uα.2.isLocalization_basicOpen g).exists_of_eq g h0
    exact ⟨n, by simpa using hn⟩
  choose jacN_aj hjacN_aj using hjac_ex
  let jac_N : ℕ := Finset.univ.sup fun aj : Fin Cα.d × Fin Cα.d ↦ jacN_aj aj.1 aj.2
  have hjac_inv_eq : ∀ a j : Fin Cα.d,
      g ^ jac_N * (∑ b : Fin Cα.d, MvPolynomial.aeval Cα.val (Mpoly a b) *
        MvPolynomial.aeval Cα.val (jacNumPoly Cα.h Cα.Hinv P_y gPoly m b j) -
        if a = j then g ^ jac_q else 0) = 0 := by
    intro a j
    have hle : jacN_aj a j ≤ jac_N :=
      Finset.le_sup (f := fun aj : Fin Cα.d × Fin Cα.d ↦ jacN_aj aj.1 aj.2)
        (Finset.mem_univ (a, j))
    rw [show g ^ jac_N = g ^ (jac_N - jacN_aj a j) * g ^ jacN_aj a j by
      rw [← pow_add, Nat.sub_add_cancel hle], mul_assoc, hjacN_aj a j, mul_zero]
  exact ⟨{
    gPoly := gPoly
    g_le := hg_le
    dEq := hdEq
    m := m
    P := P
    pullback_eq := hP_eq
    relN := rel_N
    rel_eq := hrel_eq
    jacQ := jac_q
    jacN := jac_N
    Mpoly := Mpoly
    jac_inv_eq := hjac_inv_eq
  }, rfl⟩

/-! ### 4. Rational-point coordinate evaluation and closed-subset equations -/

/-- The `k`-algebra homomorphism `Γ(X, U) →ₐ[k] k` evaluating sections at a `k`-rational
point `x : (X ↘ Spec (.of k)).RationalPoint k` lying in `U`. -/
noncomputable def ptEval {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (U : X.Opens) (x : (X ↘ Spec (.of k)).RationalPoint k)
    (hx : x.hom (IsLocalRing.closedPoint k) ∈ U) :
    Γ(X, U) →ₐ[k] k := by
  have hle : (⊤ : (Spec (.of k)).Opens) ≤ x.hom ⁻¹ᵁ U := by
    intro t _
    have ht : t = IsLocalRing.closedPoint k := Subsingleton.elim t _
    rwa [Scheme.Hom.mem_preimage, ht]
  refine
    { toRingHom := (x.hom.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
      commutes' := fun z ↦ ?_ }
  change (((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ U le_top) ≫
    (x.hom.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso (.of k)).hom)) z = z
  have h1 : (X ↘ Spec (.of k)).appLE ⊤ U le_top ≫ x.hom.appLE U ⊤ hle =
      (x.hom ≫ (X ↘ Spec (.of k))).appLE ⊤ ⊤ le_top :=
    Scheme.Hom.appLE_comp_appLE x.hom (X ↘ Spec (.of k)) ⊤ U ⊤ le_top hle
  have h2 : x.hom ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
    simp [Spec.map_id]
  rw [Category.assoc, ← Category.assoc ((X ↘ Spec (.of k)).appLE ⊤ U le_top), h1, h2]
  simp [Scheme.Hom.appLE]

/-- Application formula for `ptEval`. -/
theorem ptEval_apply {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (U : X.Opens) (x : (X ↘ Spec (.of k)).RationalPoint k)
    (hx : x.hom (IsLocalRing.closedPoint k) ∈ U) (s : Γ(X, U)) :
    ptEval U x hx s =
      (Scheme.ΓSpecIso (.of k)).hom
        (x.hom.appLE U ⊤ (fun t _ ↦ by
          have ht : t = IsLocalRing.closedPoint k := Subsingleton.elim t _
          rwa [Scheme.Hom.mem_preimage, ht]) s) := by rfl

/-- A section `r ∈ Γ(X, U)` is nonzero at `x` iff `x ∈ X.basicOpen r`. -/
theorem ptEval_ne_zero_iff_mem_basicOpen {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (U : X.Opens) (x : (X ↘ Spec (.of k)).RationalPoint k)
    (hx : x.hom (IsLocalRing.closedPoint k) ∈ U) (r : Γ(X, U)) :
    ptEval U x hx r ≠ 0 ↔ x.hom (IsLocalRing.closedPoint k) ∈ X.basicOpen r := by
  let c : Spec (.of k) := IsLocalRing.closedPoint k
  have hle : (⊤ : (Spec (.of k)).Opens) ≤ x.hom ⁻¹ᵁ U := by
    intro t _
    have ht : t = c := Subsingleton.elim t c
    rwa [Scheme.Hom.mem_preimage, ht]
  have hpre : x.hom ⁻¹ᵁ X.basicOpen r =
      (Spec (.of k)).basicOpen (x.hom.appLE U ⊤ hle r) := by
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res, top_inf_eq,
      Scheme.preimage_basicOpen]
  have hmem : x.hom c ∈ X.basicOpen r ↔
      c ∈ (Spec (.of k)).basicOpen (x.hom.appLE U ⊤ hle r) := by
    rw [← Scheme.Hom.mem_preimage, hpre]
  rw [hmem]
  have hiso := (isAffineOpen_top (Spec (.of k))).mem_basicOpen_iff_notMem_primeIdealOf
    ⟨c, TopologicalSpace.Opens.mem_top c⟩ (x.hom.appLE U ⊤ hle r)
  rw [hiso]
  -- In the field `k`, the unique prime ideal of `Γ(Spec k, ⊤) ≅ k` is `⊥`.
  let e : Γ(Spec (.of k), ⊤) ≃+* k :=
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  have hval : ptEval U x hx r = e (x.hom.appLE U ⊤ hle r) := rfl
  rw [hval]
  let P := (isAffineOpen_top (Spec (.of k))).primeIdealOf ⟨c, TopologicalSpace.Opens.mem_top c⟩
  have hbot : P.asIdeal = ⊥ :=
    eq_bot_iff.mpr fun a ha ↦ by_contra fun ha0 ↦ by
      have hea : e a ≠ 0 := fun h0 ↦ ha0 (e.injective (by rwa [map_zero]))
      have h1 : a * e.symm (e a)⁻¹ = 1 := e.injective (by simp [mul_inv_cancel₀ hea])
      exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (h1 ▸ P.asIdeal.mul_mem_right _ ha))
  rw [show ((isAffineOpen_top (Spec (.of k))).primeIdealOf
      ⟨c, TopologicalSpace.Opens.mem_top c⟩).asIdeal = ⊥ from hbot, Ideal.mem_bot]
  exact ⟨fun h h0 ↦ h (by rw [h0, map_zero]),
    fun h h0 ↦ h (e.injective (by rwa [map_zero]))⟩

/-- Compatibility of `ptEval` with `f.appLE` on a basic open `D(g) ≤ f⁻¹(Uβ)` for an arbitrary
`k`-morphism `f : X ⟶ Y`. -/
theorem ptEval_transition {k : Type u} [Field k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    {Uα : X.affineOpens} {Uβ : Y.affineOpens}
    (Cα : StandardSmoothChart k Uα) (Cβ : StandardSmoothChart k Uβ)
    (tr : EtaleTransition f Cα Cβ)
    (x : (X ↘ Spec (.of k)).RationalPoint k)
    (hxα : x.hom (IsLocalRing.closedPoint k) ∈ Uα.1)
    (hxg : x.hom (IsLocalRing.closedPoint k) ∈
      X.basicOpen (MvPolynomial.aeval Cα.val tr.gPoly)) :
    let fx : (Y ↘ Spec (.of k)).RationalPoint k :=
      Scheme.Hom.RationalPoint.map (comp_over f (Spec (.of k))) x
    let hfxβ : fx.hom (IsLocalRing.closedPoint k) ∈ Uβ.1 := by
      have h : x.hom (IsLocalRing.closedPoint k) ∈ f ⁻¹ᵁ Uβ.1 := tr.g_le hxg
      rw [Scheme.Hom.mem_preimage] at h
      rw [Scheme.Hom.RationalPoint.map_hom]
      exact h
    let wα : Fin Cα.d ⊕ Fin Cα.r → k := fun j ↦ ptEval Uα.1 x hxα (Cα.val j)
    let wβ : Fin Cβ.d ⊕ Fin Cβ.r → k := fun j ↦ ptEval Uβ.1 fx hfxβ (Cβ.val j)
    ∀ j : Fin Cβ.d ⊕ Fin Cβ.r,
      wβ j * (MvPolynomial.eval wα tr.gPoly) ^ tr.m = MvPolynomial.eval wα (tr.P j) := by
  intro fx hfxβ wα wβ j
  let g := MvPolynomial.aeval Cα.val tr.gPoly
  let Dg := X.basicOpen g
  let res := X.presheaf.map (homOfLE (X.basicOpen_le g)).op
  have h1 := congrArg (ptEval Dg x hxg) (tr.pullback_eq j)
  simp only [map_mul, map_pow] at h1
  have hres_pt : ∀ s : Γ(X, Uα.1),
      ptEval Dg x hxg (res s) = ptEval Uα.1 x hxα s := fun s ↦ by
    change (Scheme.ΓSpecIso (.of k)).hom ((res ≫ x.hom.appLE Dg ⊤ _) s) =
      (Scheme.ΓSpecIso (.of k)).hom (x.hom.appLE Uα.1 ⊤ _ s)
    congr 1
    exact congrArg (fun φ : Γ(X, Uα.1) ⟶ Γ(Spec (.of k), ⊤) ↦ φ s)
      (Scheme.Hom.map_appLE _ _ _)
  have hfp_pt : ∀ s : Γ(Y, Uβ.1),
      ptEval Dg x hxg (f.appLE Uβ.1 Dg tr.g_le s) = ptEval Uβ.1 fx hfxβ s := fun s ↦ by
    let fx' : (Y ↘ Spec (.of k)).RationalPoint k :=
      ⟨x.hom ≫ f, by rw [Category.assoc, comp_over, x.comp_eq]⟩
    have hfx_eq : fx = fx' :=
      Scheme.Hom.RationalPoint.ext
        (Scheme.Hom.RationalPoint.map_hom (comp_over f (Spec (.of k))) x)
    have hfxβ' : fx'.hom (IsLocalRing.closedPoint k) ∈ Uβ.1 := by
      have h : x.hom (IsLocalRing.closedPoint k) ∈ f ⁻¹ᵁ Uβ.1 := tr.g_le hxg
      rw [Scheme.Hom.mem_preimage] at h
      exact h
    have hpt_eq : ptEval Uβ.1 fx hfxβ s = ptEval Uβ.1 fx' hfxβ' s := by
      have hfn : ∀ (y₁ y₂ : (Y ↘ Spec (.of k)).RationalPoint k)
          (hy₁ : y₁.hom (IsLocalRing.closedPoint k) ∈ Uβ.1)
          (hy₂ : y₂.hom (IsLocalRing.closedPoint k) ∈ Uβ.1),
          y₁ = y₂ → ptEval Uβ.1 y₁ hy₁ s = ptEval Uβ.1 y₂ hy₂ s := by
        rintro y _ hy₁ hy₂ rfl; rfl
      exact hfn fx fx' hfxβ hfxβ' hfx_eq
    rw [hpt_eq]
    have hcomp : f.appLE Uβ.1 Dg tr.g_le ≫ x.hom.appLE Dg ⊤ (by
        intro t _
        rw [Subsingleton.elim t (IsLocalRing.closedPoint k)]
        exact hxg) =
      (x.hom ≫ f).appLE Uβ.1 ⊤ (by
        intro t _
        rw [Subsingleton.elim t (IsLocalRing.closedPoint k)]
        exact hfxβ') :=
      Scheme.Hom.appLE_comp_appLE x.hom f Uβ.1 Dg ⊤ tr.g_le _
    change (Scheme.ΓSpecIso (.of k)).hom ((f.appLE Uβ.1 Dg tr.g_le ≫ x.hom.appLE Dg ⊤ _) s) =
      (Scheme.ΓSpecIso (.of k)).hom ((x.hom ≫ f).appLE Uβ.1 ⊤ _ s)
    congr 1
    exact congrArg (fun φ : Γ(Y, Uβ.1) ⟶ Γ(Spec (.of k), ⊤) ↦ φ s) hcomp
  rw [hfp_pt, hres_pt, hres_pt] at h1
  have hev_pt : ∀ Q : MvPolynomial (Fin Cα.d ⊕ Fin Cα.r) k,
      ptEval Uα.1 x hxα (MvPolynomial.aeval Cα.val Q) = MvPolynomial.eval wα Q := fun Q ↦ by
    rw [MvPolynomial.comp_aeval_apply]
    exact congrFun (MvPolynomial.aeval_eq_eval wα) Q
  simpa only [hev_pt, wβ, g] using h1

/-- For any closed subset `W ⊆ X` and standard smooth chart `C` on `U`, there exist finitely many
polynomials `Zpoly : Fin s → MvPolynomial (Fin C.d ⊕ Fin C.r) k` cutting out `W ∩ U` on
`k`-points. -/
theorem exists_closed_defining_polys {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (U : X.affineOpens) (C : StandardSmoothChart k U)
    (W : Set X) (hW : IsClosed W) :
    ∃ (s : ℕ) (Zpoly : Fin s → MvPolynomial (Fin C.d ⊕ Fin C.r) k),
      ∀ (x : (X ↘ Spec (.of k)).RationalPoint k)
        (hx : x.hom (IsLocalRing.closedPoint k) ∈ U.1),
        x.hom (IsLocalRing.closedPoint k) ∈ W ↔
          ∀ a : Fin s, MvPolynomial.eval (fun j ↦ ptEval U.1 x hx (C.val j)) (Zpoly a) = 0 := by
  classical
  have hft : Algebra.FiniteType k Γ(X, U.1) :=
    (X ↘ Spec (.of k)).finiteType_ΓSpecIso_inv_comp_appLE U.2
  have hnoeth : IsNoetherianRing Γ(X, U.1) := Algebra.FiniteType.isNoetherianRing k Γ(X, U.1)
  let Zc : Closeds X := ⟨W, hW⟩
  let I : Ideal Γ(X, U.1) := (Scheme.IdealSheafData.vanishingIdeal Zc).ideal U
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
  let s : ℕ := S.card
  let eS : Fin s ≃ S := S.equivFin.symm
  have hlift : ∀ a : Fin s, ∃ Q : MvPolynomial (Fin C.d ⊕ Fin C.r) k,
      MvPolynomial.aeval C.val Q = (eS a).1 := fun a ↦ C.ev_surj (eS a).1
  choose Zpoly hZpoly using hlift
  refine ⟨s, Zpoly, fun x hx ↦ ?_⟩
  let c : Spec (.of k) := IsLocalRing.closedPoint k
  have hmem_zeroLocus : x.hom c ∈ W ↔
      x.hom c ∈ X.zeroLocus (U := U.1) (I : Set Γ(X, U.1)) := by
    have hsup := Scheme.IdealSheafData.coe_support_vanishingIdeal (X := X) Zc
    rw [show W = (Zc : Set X) from rfl, ← hsup, SetLike.mem_coe,
      Scheme.IdealSheafData.mem_support_iff_of_mem hx]
  rw [hmem_zeroLocus, X.mem_zeroLocus_iff]
  have hzero : (∀ r ∈ (I : Set Γ(X, U.1)), x.hom c ∉ X.basicOpen r) ↔
      (∀ r ∈ I, ptEval U.1 x hx r = 0) := by
    refine ⟨fun h r hr ↦ not_ne_iff.mp ((ptEval_ne_zero_iff_mem_basicOpen U.1 x hx r).not.mpr
        (h r hr)),
      fun h r hr hbo ↦ (ptEval_ne_zero_iff_mem_basicOpen U.1 x hx r).mpr hbo (h r hr)⟩
  rw [hzero]
  have hspan : (∀ r ∈ I, ptEval U.1 x hx r = 0) ↔
      (∀ a : Fin s, ptEval U.1 x hx (eS a).1 = 0) := by
    constructor
    · intro h a
      refine h (eS a).1 ?_
      rw [← hS]
      exact Ideal.subset_span (eS a).2
    · intro h r hr
      have hker : I ≤ RingHom.ker (ptEval U.1 x hx).toRingHom := by
        rw [← hS, Ideal.span_le]
        intro t ht
        exact RingHom.mem_ker.mpr (by simpa using h (eS.symm ⟨t, ht⟩))
      exact RingHom.mem_ker.mp (hker hr)
  rw [hspan]
  refine forall_congr' fun a ↦ ?_
  rw [← hZpoly a, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]

end

end PaperLib.AlgebraicGeometry

namespace PaperLib.EtaleDML

open PaperLib.AlgebraicGeometry

section
attribute [local instance] PaperLib.AlgebraicGeometry.chartAlgebra

/-! ### 5. Complete finite smooth étale atlas -/

/-- A complete finite standard-smooth affine atlas with principal-open étale transitions for an
étale `k`-endomorphism `f : X ⟶ X` of a smooth quasi-compact `k`-scheme `X`. -/
structure EtaleSmoothAtlas (k : Type u) [CommRing k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] (f : X ⟶ X) where
  /-- Number of affine charts in the finite cover. -/
  M : ℕ
  /-- Affine open subsets forming the finite cover of `X`. -/
  U : Fin M → X.affineOpens
  cover : ∀ x : X, ∃ α : Fin M, x ∈ (U α).1
  /-- Concrete `StandardSmoothChart` presentation on each affine open `U α`. -/
  chart : ∀ α : Fin M, StandardSmoothChart k (U α)
  /-- Number of principal-open transition edges outgoing from each chart `α`. -/
  E : Fin M → ℕ
  /-- Target chart index for each transition edge `(α, e)`. -/
  β : ∀ α : Fin M, Fin (E α) → Fin M
  /-- Polynomial étale transition data for each edge `(α, e)`. -/
  trans : ∀ (α : Fin M) (e : Fin (E α)), EtaleTransition f (chart α) (chart (β α e))
  /-- Partition-of-unity coefficient polynomials witnessing `∑ c_e g_e = 1` on `U α`. -/
  cPoly : ∀ (α : Fin M), Fin (E α) → MvPolynomial (Fin (chart α).d ⊕ Fin (chart α).r) k
  part_unity : ∀ α : Fin M,
    ∑ e : Fin (E α),
      MvPolynomial.aeval (chart α).val (cPoly α e) *
        MvPolynomial.aeval (chart α).val (trans α e).gPoly = 1

/-- Every smooth quasi-compact `k`-scheme `X` with an étale `k`-endomorphism `f : X ⟶ X` admits
a finite `EtaleSmoothAtlas`. -/
theorem exists_etaleSmoothAtlas (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] (f : X ⟶ X) [f.IsOver (Spec (.of k))] [Etale f] :
    Nonempty (EtaleSmoothAtlas k X f) := by
  classical
  have hX_compact : CompactSpace X := by
    rw [← isCompact_univ_iff]
    simpa using QuasiCompact.isCompact_preimage (f := X ↘ Spec (.of k)) Set.univ
      isOpen_univ isCompact_univ
  -- Step 1: Finite standard smooth affine cover of `X`.
  have hpt : ∀ x : X, ∃ (U : X.affineOpens), x ∈ U.1 ∧ Nonempty (StandardSmoothChart k U) :=
    exists_standardSmoothChart k
  choose Ux hxUx hCx using hpt
  obtain ⟨sX, hsX⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ ((Ux x).1 : Set X))
    (fun x ↦ (Ux x).1.isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxUx x⟩)
  let M : ℕ := sX.card
  let eM : Fin M ≃ sX := sX.equivFin.symm
  let U : Fin M → X.affineOpens := fun α ↦ Ux (eM α).1
  have hcover : ∀ x : X, ∃ α : Fin M, x ∈ (U α).1 := by
    intro x
    have hx := hsX (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact ⟨eM.symm ⟨y, hy⟩, by simpa [U] using hxy⟩
  let chart : ∀ α : Fin M, StandardSmoothChart k (U α) :=
    fun α ↦ Classical.choice (hCx (eM α).1)
  -- Step 2: Cover each `U α` by finitely many nonempty basic opens `D(g) ≤ f⁻¹(U β)`.
  have htrans_α : ∀ α : Fin M,
      ∃ (Eα : ℕ) (βα : Fin Eα → Fin M)
        (trα : ∀ e : Fin Eα, EtaleTransition f (chart α) (chart (βα e)))
        (cα : Fin Eα → MvPolynomial (Fin (chart α).d ⊕ Fin (chart α).r) k),
        ∑ e : Fin Eα,
          MvPolynomial.aeval (chart α).val (cα e) *
            MvPolynomial.aeval (chart α).val (trα e).gPoly = 1 := by
    intro α
    have hpt_α : ∀ x : (U α).1, ∃ (β : Fin M) (g : Γ(X, (U α).1)),
        X.basicOpen g ≤ f ⁻¹ᵁ (U β).1 ∧ x.1 ∈ X.basicOpen g := by
      intro x
      obtain ⟨β, hfxβ⟩ := hcover (f x.1)
      obtain ⟨g, hgle, hxg⟩ :=
        (U α).2.exists_basicOpen_le (V := f ⁻¹ᵁ (U β).1) ⟨x.1, hfxβ⟩ x.2
      exact ⟨β, g, hgle, hxg⟩
    choose βx gx hgx_le hxgx using hpt_α
    have hcomp_α : IsCompact ((U α).1 : Set X) := (U α).2.isCompact
    obtain ⟨sα, hsα⟩ := hcomp_α.elim_finite_subcover
      (fun x : (U α).1 ↦ (X.basicOpen (gx x) : Set X))
      (fun x ↦ (X.basicOpen (gx x)).isOpen)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxgx ⟨x, hx⟩⟩)
    let Eα : ℕ := sα.card
    let eE : Fin Eα ≃ sα := sα.equivFin.symm
    let βα : Fin Eα → Fin M := fun e ↦ βx (eE e).1
    let g_e : Fin Eα → Γ(X, (U α).1) := fun e ↦ gx (eE e).1
    have hge_ne : ∀ e : Fin Eα, (X.basicOpen (g_e e) : Set X).Nonempty :=
      fun e ↦ ⟨(eE e).1.1, hxgx (eE e).1⟩
    have hge_le : ∀ e : Fin Eα, X.basicOpen (g_e e) ≤ f ⁻¹ᵁ (U (βα e)).1 :=
      fun e ↦ hgx_le (eE e).1
    have hge_cover : ∀ x : (U α).1, ∃ e : Fin Eα, x.1 ∈ X.basicOpen (g_e e) := by
      intro x
      have hx := hsα x.2
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      exact ⟨eE.symm ⟨y, hy⟩, by simpa [g_e] using hxy⟩
    have hgPoly_ex : ∀ e : Fin Eα,
        ∃ gp : MvPolynomial (Fin (chart α).d ⊕ Fin (chart α).r) k,
          MvPolynomial.aeval (chart α).val gp = g_e e := fun e ↦ (chart α).ev_surj (g_e e)
    choose gPoly hgPoly using hgPoly_ex
    have htr_ex : ∀ e : Fin Eα,
        ∃ tr : EtaleTransition f (chart α) (chart (βα e)), tr.gPoly = gPoly e := fun e ↦ by
      refine exists_etaleTransition f (chart α) (chart (βα e)) (gPoly e) ?_ ?_
      · rw [hgPoly e]; exact hge_le e
      · rw [hgPoly e]; exact hge_ne e
    choose trα htrα_g using htr_ex
    -- The sections `g_e` generate the unit ideal in `Γ(X, (U α).1)` since `⋃ D(g_e) = U α`.
    have hspan_top : Ideal.span (Set.range g_e) = ⊤ := by
      by_contra hne
      obtain ⟨p, hmax, hle⟩ := Ideal.exists_le_maximal _ hne
      have hp_prime : p.IsPrime := hmax.isPrime
      let pt : Spec Γ(X, (U α).1) := ⟨p, hp_prime⟩
      have hUα : IsAffineOpen (U α).1 := (U α).2
      let u : (U α).1 := hUα.isoSpec.inv pt
      obtain ⟨e, hue⟩ := hge_cover u
      have hnotmem := (hUα.mem_basicOpen_iff_notMem_primeIdealOf u (g_e e)).mp hue
      have hpid : hUα.primeIdealOf u = pt := by
        change hUα.isoSpec.hom (hUα.isoSpec.inv pt) = pt
        rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
        rfl
      rw [hpid] at hnotmem
      exact hnotmem (hle (Ideal.subset_span ⟨e, rfl⟩))
    have h1_mem : (1 : Γ(X, (U α).1)) ∈ Ideal.span (Set.range g_e) := by
      rw [hspan_top]; exact Submodule.mem_top
    rw [Ideal.mem_span_range_iff_exists_fun] at h1_mem
    obtain ⟨c_e, hc_e⟩ := h1_mem
    have hcPoly_ex : ∀ e : Fin Eα,
        ∃ cp : MvPolynomial (Fin (chart α).d ⊕ Fin (chart α).r) k,
          MvPolynomial.aeval (chart α).val cp = c_e e := fun e ↦ (chart α).ev_surj (c_e e)
    choose cPoly hcPoly using hcPoly_ex
    refine ⟨Eα, βα, trα, cPoly, ?_⟩
    simpa only [hcPoly, htrα_g, hgPoly, smul_eq_mul] using hc_e
  choose E β trans cPoly hpu using htrans_α
  exact ⟨{
    M := M
    U := U
    cover := hcover
    chart := chart
    E := E
    β := β
    trans := trans
    cPoly := cPoly
    part_unity := hpu
  }⟩

end

end PaperLib.EtaleDML
