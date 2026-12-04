/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Basic
public import PaperLib.RepresentationTheory.AuslanderReiten.GorensteinProjective.Defs
public import PaperLib.RepresentationTheory.Quiver.AuxiliaryQuiver
public import PaperLib.RepresentationTheory.Quiver.MonomialIdeal
public import PaperLib.RingTheory.SimpleModule.ExactAlgebra
public import TauCeti.Combinatorics.Quiver.Line
public import TauCeti.Combinatorics.Quiver.UnderlyingGraph
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
public import TauCeti.RingTheory.Semisimple.BasicAlgebra

import PaperLib.CategoryTheory.Abelian.ObjectLength.Socle
import PaperLib.RepresentationTheory.BrauerConfiguration.SpecialMultiserial
import PaperLib.RepresentationTheory.Quiver.ComponentDecomposition
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Presentation
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Basic
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
import TauCeti.RingTheory.Idempotents.Projective

/-!
# Nakayama Algebras and the Assem–Simson–Skowroński Classification

Formalization of the degree characterization of bound quiver Nakayama algebras, the classification
of finite connected Nakayama quivers into `TauCeti.LineQuiver` and directed cycles, and the
Assem–Simson–Skowroński classification of finite-dimensional basic Nakayama algebras over
algebraically closed fields (Theorem V.3.2), built on `PaperLib.Ring.IsNakayama` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Ring.isNakayama_iff_of_ringEquiv_of_complete_primitive`: universe-polymorphic invariance of
  `PaperLib.Ring.IsNakayama` under ring isomorphism for two-sided Artinian rings with a complete
  family of primitive orthogonal idempotents.
* `Quiver.isPrimitiveIdempotent_mk_vertexIdempotent`: primitivity of vertex idempotents in
  admissible quotients `kQ ⧸ I`.
* `Quiver.isNakayama_quotient_iff_subsingleton_star_costar`,
  `Quiver.isNakayama_quotient_iff_inDegree_outDegree_le_one`,
  `Quiver.subsingleton_star_and_costar_of_isNakayama_quotient`,
  `Quiver.inDegree_outDegree_le_one_of_isNakayama_quotient`: Nakayama degree criterion for bound
  quiver algebras (`inDegree ≤ 1` and `outDegree ≤ 1`).
* `Quiver.exists_equiv_lineQuiver_of_source`,
  `Quiver.exists_equiv_cyclicMcKayQuiver_of_inDegree_pos`,
  `Quiver.exists_equiv_lineQuiver_or_cyclicMcKayQuiver`: classification of nonempty finite
  connected Nakayama quivers into `TauCeti.LineQuiver n` or the directed cycle
  `TauCeti.CyclicMcKayQuiver n (fun _ : Unit ↦ 1)`.
* `Ring.IsNakayama.exists_algEquiv_boundQuiver`,
  `Ring.IsNakayama.exists_algEquiv_line_or_cyclic`,
  `Ring.IsNakayama.exists_algEquiv_pi_line_or_cyclic`: Assem–Simson–Skowroński Theorem V.3.2 in
  the general bound-quiver, connected, and finite-product cases.
* `Ring.IsNakayama.polynomial_quotient_X_sq`, `Ring.IsNakayama.lineQuiver_pathAlgebra`,
  `Ring.IsNakayama.lineQuiver_two_pathAlgebra`, `Ring.IsNakayama.nontrivial_witnesses`:
  non-vacuity and separating witnesses (`k`, `k[X] ⧸ (X ^ 2)`, `k(LineQuiver n)`, `k × k`, and
  two-loop `kQ ⧸ R_Q ^ 2`).

## References

* I. Assem, D. Simson, and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1: Techniques of Representation Theory* (2006), London Mathematical Society
  Student Texts 65, Cambridge University Press, Chapter V, §3 (Theorem V.3.2),
  doi:10.1017/cbo9780511614309, ISBN 978-0-521-58423-4.
* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras* (1995),
  Cambridge Studies in Advanced Mathematics 36, Cambridge University Press, Chapter IV,
  doi:10.1017/cbo9780511623608, ISBN 978-0-521-41134-9.
* Companion LaTeX outline:.

## Tags

nakayama algebra, uniserial module, bound quiver algebra, admissible ideal, quiver classification
-/

public section

universe u v w u' v'

/-! ### 1. Universe-Polymorphic Transport for Artinian Nakayama Rings -/

namespace Ring

private def spanSingletonSemilinear {A : Type u} {B : Type v} [Ring A] [Ring B] (σ : A ≃+* B)
    (e : A) : (Ideal.span {e} : Ideal A) →ₛₗ[σ.toRingHom] (Ideal.span {σ e} : Ideal B) where
  toFun x := ⟨σ x.1, let ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2
    Ideal.mem_span_singleton'.mpr ⟨σ r, by rw [← map_mul, hr]⟩⟩
  map_add' x y := Subtype.ext (map_add σ x.1 y.1)
  map_smul' r x := Subtype.ext (map_mul σ r x.1)

private lemma bijective_spanSingletonSemilinear {A : Type u} {B : Type v} [Ring A] [Ring B]
    (σ : A ≃+* B) (e : A) : Function.Bijective (spanSingletonSemilinear σ e) :=
  ⟨fun _ _ h ↦ Subtype.ext (σ.injective (congrArg Subtype.val h)), fun y ↦
    let ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp y.2
    ⟨⟨σ.symm y.1, Ideal.mem_span_singleton'.mpr
      ⟨σ.symm r, by simpa only [map_mul, RingEquiv.symm_apply_apply] using congrArg σ.symm hr⟩⟩,
      Subtype.ext (σ.apply_symm_apply y.1)⟩⟩

private lemma isArtinianRing_op_of_finiteDimensional (k R : Type*) [Field k] [Ring R]
    [Algebra k R] [FiniteDimensional k R] : IsArtinianRing Rᵐᵒᵖ :=
  have : FiniteDimensional k Rᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k)
  IsArtinianRing.of_finite k _

private lemma isUniserial_op_span_of_commRing {R : Type u} [CommRing R] (e : R)
    (hu : Module.IsUniserial R (Ideal.span {e} : Ideal R)) :
    Module.IsUniserial Rᵐᵒᵖ (Ideal.span {MulOpposite.op e} : Ideal Rᵐᵒᵖ) :=
  have : RingHomSurjective (RingEquiv.toOpposite R).toRingHom :=
    ⟨(RingEquiv.toOpposite R).surjective⟩
  (LinearMap.isUniserial_iff_of_bijective (spanSingletonSemilinear (RingEquiv.toOpposite R) e)
    (bijective_spanSingletonSemilinear (RingEquiv.toOpposite R) e)).mp hu

/-- Universe-polymorphic invariance of `PaperLib.Ring.IsNakayama` under ring isomorphism between
two-sided Artinian rings equipped with a complete family of primitive orthogonal idempotents. -/
theorem isNakayama_iff_of_ringEquiv_of_complete_primitive {A : Type u} {B : Type v} {ι : Type w}
    [Ring A] [Ring B] [IsArtinianRing A] [IsArtinianRing Aᵐᵒᵖ]
    [IsArtinianRing B] [IsArtinianRing Bᵐᵒᵖ] [Fintype ι]
    (σ : A ≃+* B) {e : ι → A} (he : CompleteOrthogonalIdempotents e)
    (hpe : ∀ i, TauCeti.IsPrimitiveIdempotent (e i)) :
    PaperLib.Ring.IsNakayama A ↔ PaperLib.Ring.IsNakayama B := by
  have heB : CompleteOrthogonalIdempotents (fun i ↦ σ (e i)) :=
    { idem := fun i ↦ by rw [IsIdempotentElem, ← map_mul, (he.idem i).eq]
      ortho := fun {i j} hij ↦ by dsimp only; rw [← map_mul, he.ortho hij, map_zero]
      complete := by rw [← map_sum, he.complete, map_one] }
  have hpeB : ∀ i, TauCeti.IsPrimitiveIdempotent (σ (e i)) := fun i ↦ (hpe i).map σ
  rw [PaperLib.Ring.isNakayama_iff_of_complete_primitive he hpe,
    PaperLib.Ring.isNakayama_iff_of_complete_primitive heB hpeB]
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  have : RingHomSurjective σ.op.toRingHom := ⟨σ.op.surjective⟩
  exact and_congr
    (forall_congr' fun i ↦ LinearMap.isUniserial_iff_of_bijective
      (spanSingletonSemilinear σ (e i)) (bijective_spanSingletonSemilinear σ (e i)))
    (forall_congr' fun i ↦ LinearMap.isUniserial_iff_of_bijective
      (spanSingletonSemilinear σ.op (.op (e i)))
      (bijective_spanSingletonSemilinear σ.op (.op (e i))))

end Ring

/-! ### 2. Bound Quiver Nakayama Degree Criterion -/

namespace Quiver

open TauCeti.PathAlgebra

private lemma completeOrthogonalIdempotents_vertexIdempotent {k : Type w} {Q : Type u}
    [CommRing k] [Quiver.{v} Q] [Fintype Q] (I : Ideal (TauCeti.pathAlgebra k Q)) [I.IsTwoSided] :
    CompleteOrthogonalIdempotents
      (fun v : Q ↦ Ideal.Quotient.mk I (vertexIdempotent k v)) where
  idem v := by rw [IsIdempotentElem, ← map_mul, vertexIdempotent_mul_self]
  ortho {u v} huv := by
    dsimp only
    rw [← map_mul, vertexIdempotent_mul_vertexIdempotent_of_ne huv, map_zero]
  complete := by rw [← map_sum, ← TauCeti.PathAlgebra.one_def, map_one]

section BoundQuiver

variable {k : Type w} {Q : Type u} [Field k] [Quiver.{v} Q] [Finite Q]

omit [Finite Q] in
private lemma repr_ofPath' (x : TauCeti.Quiver.TotalPath Q) :
    (TauCeti.pathAlgebraBasis k Q).repr (ofPath x) = Finsupp.single x 1 := by
  rw [← congrFun (TauCeti.coe_pathAlgebraBasis k Q) x, Module.Basis.repr_self]

omit [Finite Q] in
private lemma supp_mul_vertexIdempotent_src' (g : TauCeti.pathAlgebra k Q) (v : Q)
    {x : TauCeti.Quiver.TotalPath Q}
    (hx : x ∈ ((TauCeti.pathAlgebraBasis k Q).repr (g * vertexIdempotent k v)).support) :
    x.1 = v := by
  classical
  rw [Finsupp.mem_support_iff, TauCeti.pathAlgebraBasis_repr_mul_vertexIdempotent] at hx
  by_contra hne
  simp [hne] at hx

/-- In a bound quiver algebra `kQ ⧸ I` over a field `k`, every vertex idempotent `e_v` projects to
a primitive idempotent. -/
theorem isPrimitiveIdempotent_mk_vertexIdempotent {I : Ideal (TauCeti.pathAlgebra k Q)}
    [I.IsTwoSided] (hI : TauCeti.IsAdmissibleIdeal I) (v : Q) :
    TauCeti.IsPrimitiveIdempotent (Ideal.Quotient.mk I (vertexIdempotent k v)) := by
  classical
  refine ⟨by rw [IsIdempotentElem, ← map_mul, vertexIdempotent_mul_self],
    fun h ↦ hI.vertexIdempotent_notMem v (Ideal.Quotient.eq_zero_iff_mem.mp h),
    fun {e₁ e₂} h₁ h₂ h₁₂ _ hsum ↦ ?_⟩
  -- Step 1: Project `e_v = e₁ + e₂` into the semisimple quotient `B / rad(B) ≃ k^Q`.
  let B := TauCeti.pathAlgebra k Q ⧸ I
  let φ := hI.quotientJacobsonAlgEquiv.toAlgHom.comp (Ideal.Quotient.mkₐ k (Ring.jacobson B))
  have hOrtho : ∀ u, φ e₁ u * φ e₂ u = 0 := fun u ↦
    congrFun (by rw [← map_mul, h₁₂, map_zero] : φ e₁ * φ e₂ = 0) u
  have hSum : ∀ u, φ e₁ u + φ e₂ u = if u = v then 1 else 0 := fun u ↦ by
    rw [← Pi.add_apply, ← map_add, hsum]
    change hI.quotientJacobsonAlgEquiv (Ideal.Quotient.mk _ (Ideal.Quotient.mk I _)) u = _
    rw [hI.quotientJacobsonAlgEquiv_mk, quotientTrivialCoeff_mk, trivialCoeff_vertexIdempotent,
      Pi.single_apply]
  have hIdem : ∀ (e : B), IsIdempotentElem e → ∀ u, φ e u = 0 ∨ φ e u = 1 := fun e he u ↦ by
    have hsq : φ e u * φ e u = φ e u := congrFun (by rw [← map_mul, he.eq] : φ e * φ e = φ e) u
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hsq, sub_self] : (φ e u - 1) * φ e u = 0)).elim
      (fun h ↦ Or.inr (sub_eq_zero.mp h)) Or.inl
  -- Step 2: Idempotents with vanishing `φ`-image lie in the nilpotent radical, hence vanish.
  have hKill : ∀ (e : B), IsIdempotentElem e → (∀ u, φ e u = 0) → e = 0 := fun e he h0 ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective e
    have hmk0 : Ideal.Quotient.mk (Ring.jacobson B) (Ideal.Quotient.mk I a) = 0 := by
      apply hI.quotientJacobsonAlgEquiv.injective
      ext u
      rw [map_zero, Pi.zero_apply]
      exact h0 u
    exact he.eq_zero_of_isNilpotent (hI.isNilpotent_mk_of_mem_arrowIdeal
      ((hI.mk_mem_jacobson_iff a).mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)))
  -- Step 3: Off-vertex coordinates vanish; the `v`-coordinate selects which summand is zero.
  have hOff : ∀ u ≠ v, φ e₁ u = 0 ∧ φ e₂ u = 0 := fun u huv ↦ by
    have hs := hSum u
    simp only [huv, ↓reduceIte] at hs
    rcases hIdem e₁ h₁ u with h10 | h11
    · exact ⟨h10, by simpa [h10] using hs⟩
    · rw [h11, show φ e₂ u = 0 by simpa [h11] using hOrtho u, add_zero] at hs
      exact absurd hs one_ne_zero
  rcases hIdem e₁ h₁ v with h10 | h11
  · exact Or.inl (hKill e₁ h₁ fun u ↦ if h : u = v then h ▸ h10 else (hOff u h).1)
  · exact Or.inr (hKill e₂ h₂ fun u ↦ if h : u = v then h ▸ (by simpa [h11] using hOrtho v) else
      (hOff u h).2)

private lemma isUniserial_span_vertexIdempotent_of_subsingleton_star
    {I : Ideal (TauCeti.pathAlgebra k Q)} [I.IsTwoSided] (hI : TauCeti.IsAdmissibleIdeal I)
    (hS : ∀ u : Q, Subsingleton (Quiver.Star u)) (v : Q) :
    Module.IsUniserial (TauCeti.pathAlgebra k Q ⧸ I)
      (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k v)} :
        Ideal (TauCeti.pathAlgebra k Q ⧸ I)) := by
  classical
  let B := TauCeti.pathAlgebra k Q ⧸ I
  have hidem : IsIdempotentElem (Ideal.Quotient.mk I (vertexIdempotent k v)) := by
    rw [IsIdempotentElem, ← map_mul, vertexIdempotent_mul_self]
  let E : Ideal B := Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k v)}
  -- Step 1: Write every nonzero element of `B e_v` as `u * bar(p)` for a unit `u` and path `p`.
  have hrep : ∀ y : E, y ≠ 0 → ∃ (p : TauCeti.Quiver.TotalPath Q) (u : Bˣ), p.1 = v ∧
      y.1 = (u : B) * Ideal.Quotient.mk I (ofPath p) := fun y hy ↦ by
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective y.1
    have hmk : Ideal.Quotient.mk I (g * vertexIdempotent k v) = y.1 := by
      rw [map_mul, hg]
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self hidem).mp y.2
    obtain ⟨p, u, hp, hfeq⟩ := exists_unit_mul_ofPath_of_subsingleton_star hI hS
      (fun h0 ↦ hy (Subtype.ext (by rw [← hmk, h0, map_zero]; rfl)))
      (fun _ ↦ supp_mul_vertexIdempotent_src' g v)
    exact ⟨p, u, supp_mul_vertexIdempotent_src' g v hp, hmk.symm.trans hfeq⟩
  -- Step 2: Thin out-degree factors shorter paths into longer ones, linearly ordering submodules.
  have hstep : ∀ {M : Submodule B E} {y₁ y₂ : E} {b₁ b₂ : Q} {q₁ : Path v b₁} {q₂ : Path v b₂}
      {u₁ u₂ : Bˣ}, y₁ ∈ M → y₁.1 = (u₁ : B) * Ideal.Quotient.mk I (ofPath ⟨v, b₁, q₁⟩) →
      y₂.1 = (u₂ : B) * Ideal.Quotient.mk I (ofPath ⟨v, b₂, q₂⟩) →
      q₁.length ≤ q₂.length → y₂ ∈ M :=
    fun {M y₁ y₂ b₁ b₂ q₁ q₂ u₁ u₂} hy₁ h1 h2 hle ↦ by
      obtain ⟨r, hr⟩ := exists_comp_of_subsingleton_star hS q₁ q₂ hle
      have heq : ((u₂ : B) * Ideal.Quotient.mk I (ofPath ⟨b₁, b₂, r⟩) * (↑u₁⁻¹ : B)) • y₁ = y₂ :=
        Subtype.ext (by
          change (u₂ : B) * Ideal.Quotient.mk I (ofPath ⟨b₁, b₂, r⟩) * (↑u₁⁻¹ : B) * y₁.1 = y₂.1
          rw [h1, mul_assoc ((u₂ : B) * _) (↑u₁⁻¹ : B), ← mul_assoc (↑u₁⁻¹ : B) (u₁ : B),
            u₁.inv_mul, one_mul, mul_assoc, ← map_mul, ofPath_mul_ofPath_of_comp, hr, h2])
      exact heq ▸ M.smul_mem _ hy₁
  refine ⟨fun U V ↦ if hUV : U ≤ V then Or.inl hUV else Or.inr fun y₂ hy₂ ↦ ?_⟩
  by_cases hy₂0 : y₂ = 0
  · exact hy₂0 ▸ U.zero_mem
  obtain ⟨y₁, hy₁U, hy₁V⟩ := IsConcreteLE.not_le_iff_exists.mp hUV
  obtain ⟨⟨_, b₁, q₁⟩, u₁, hp₁, hy₁eq⟩ := hrep y₁ fun h0 ↦ hy₁V (h0 ▸ V.zero_mem)
  obtain ⟨⟨_, b₂, q₂⟩, u₂, hp₂, hy₂eq⟩ := hrep y₂ hy₂0
  dsimp only at hp₁ hp₂
  subst hp₁
  subst hp₂
  exact (le_or_gt q₂.length q₁.length).elim
    (fun hle ↦ absurd (hstep hy₂ hy₂eq hy₁eq hle) hy₁V) (fun hlt ↦ hstep hy₁U hy₁eq hy₂eq hlt.le)

private lemma subsingleton_star_of_isNakayama_quotient {I : Ideal (TauCeti.pathAlgebra k Q)}
    [I.IsTwoSided] (hI : TauCeti.IsAdmissibleIdeal I)
    (hN : PaperLib.Ring.IsNakayama (TauCeti.pathAlgebra k Q ⧸ I)) (v : Q) :
    Subsingleton (Quiver.Star v) := by
  classical
  let B := TauCeti.pathAlgebra k Q ⧸ I
  let ev : B := Ideal.Quotient.mk I (vertexIdempotent k v)
  have hev := isPrimitiveIdempotent_mk_vertexIdempotent hI v
  let E : Ideal B := Ideal.span {ev}
  have hmem : ∀ {w : Q} (a : v ⟶ w), Ideal.Quotient.mk I (ofArrow a) ∈ E := fun a ↦
    (TauCeti.mem_span_singleton_iff_mul_eq_self hev.isIdempotentElem).mpr
      (by rw [← map_mul, ofArrow_mul_vertexIdempotent_self])
  -- Step 1: Comparing cyclic submodules `B bar(b₁)` and `B bar(b₂)` forces `b₁ = b₂` mod `R_Q^2`.
  have hcmp : ∀ {u₁ u₂ : Q} (b₁ : v ⟶ u₁) (b₂ : v ⟶ u₂),
      Submodule.span B ({(⟨Ideal.Quotient.mk I (ofArrow b₁), hmem b₁⟩ : E)} : Set E) ≤
        Submodule.span B ({(⟨Ideal.Quotient.mk I (ofArrow b₂), hmem b₂⟩ : E)} : Set E) →
      (⟨u₁, b₁⟩ : Quiver.Star v) = ⟨u₂, b₂⟩ := fun {u₁ u₂} b₁ b₂ hle ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle (Submodule.subset_span rfl))
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hdiff : ofArrow b₁ - g * ofArrow b₂ ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
      (by rw [map_sub, map_mul, show Ideal.Quotient.mk I g * Ideal.Quotient.mk I (ofArrow b₂) =
        Ideal.Quotient.mk I (ofArrow b₁) from congrArg Subtype.val hc, sub_self])
    let c₀ := (TauCeti.pathAlgebraBasis k Q).repr g ⟨u₂, u₂, Path.nil⟩
    have hg_rest : (g - c₀ • vertexIdempotent k u₂) * vertexIdempotent k u₂ ∈
        TauCeti.arrowIdeal k Q := TauCeti.mem_arrowIdeal_iff_repr_nil.mpr fun a ↦ by
      rw [TauCeti.pathAlgebraBasis_repr_mul_vertexIdempotent]
      by_cases ha : a = u₂
      · subst ha; simp [c₀, vertexIdempotent_eq_ofPath, repr_ofPath']
      · simp [ha]
    have hlin : ofArrow b₁ - c₀ • ofArrow b₂ ∈ TauCeti.arrowIdeal k Q ^ 2 := by
      have heq : ofArrow b₁ - c₀ • ofArrow b₂ = (ofArrow b₁ - g * ofArrow b₂) +
          ((g - c₀ • vertexIdempotent k u₂) * vertexIdempotent k u₂) * ofArrow b₂ := by
        rw [mul_assoc, vertexIdempotent_mul_ofArrow_self, sub_mul, smul_mul_assoc,
          vertexIdempotent_mul_ofArrow_self]
        abel
      rw [heq]
      refine Submodule.add_mem _ (hI.le_arrowIdeal_sq hdiff) ?_
      rw [Ideal.IsTwoSided.pow_succ, Submodule.pow_one]
      exact Ideal.mul_mem_mul hg_rest (TauCeti.ofArrow_mem_arrowIdeal b₂)
    by_contra hne
    have hne_tp : (⟨v, u₂, b₂.toPath⟩ : TauCeti.Quiver.TotalPath Q) ≠ ⟨v, u₁, b₁.toPath⟩ := fun h ↦
      hne (by
        rcases Sigma.mk.inj_iff.mp h with ⟨_, h2⟩
        rcases Sigma.mk.inj_iff.mp (eq_of_heq h2) with ⟨rfl, hp⟩
        cases eq_of_heq hp
        rfl)
    have hlen := TauCeti.mem_pathSpan_iff.mp (TauCeti.mem_arrowIdeal_pow.mp hlin)
      ⟨v, u₁, b₁.toPath⟩ (by
        rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, ofArrow_eq_ofPath,
          ofArrow_eq_ofPath, repr_ofPath', repr_ofPath', Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hne_tp.symm, smul_zero, sub_zero]
        exact one_ne_zero)
    simp [Path.length_toPath] at hlen
  -- Step 2: Uniseriality of the indecomposable projective ideal `E = B e_v` orders any two arrows.
  have : Module.Projective B E := hev.isIdempotentElem.projective_span_singleton
  have huni : Module.IsUniserial B E :=
    hN.isUniserial_left (ModuleCat.of B E) inferInstance
      (ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of B E))
      ((TauCeti.indecomposable_iff_isIndecomposableModule (ModuleCat.of B E)).mpr
        hev.isIndecomposableModule)
  exact ⟨fun ⟨_, a₁⟩ ⟨_, a₂⟩ ↦ (huni.le_total
    (Submodule.span B ({(⟨Ideal.Quotient.mk I (ofArrow a₁), hmem a₁⟩ : E)} : Set E))
    (Submodule.span B ({(⟨Ideal.Quotient.mk I (ofArrow a₂), hmem a₂⟩ : E)} : Set E))).elim
      (hcmp a₁ a₂) fun h ↦ (hcmp a₂ a₁ h).symm⟩

/-- **Nakayama degree criterion for bound quiver algebras**: over a field `k`, `kQ ⧸ I` (with `I`
admissible) is Nakayama if and only if every vertex of `Q` has at most one outgoing arrow and at
most one incoming arrow. -/
theorem isNakayama_quotient_iff_subsingleton_star_costar {I : Ideal (TauCeti.pathAlgebra k Q)}
    [I.IsTwoSided] (hI : TauCeti.IsAdmissibleIdeal I) :
    PaperLib.Ring.IsNakayama (TauCeti.pathAlgebra k Q ⧸ I) ↔
      (∀ v : Q, Subsingleton (Quiver.Star v)) ∧ (∀ v : Q, Subsingleton (Quiver.Costar v)) := by
  let _ := isTwoSided_opComapIdeal (k := k) (Q := Q) I
  have hIop := isAdmissibleIdeal_opComapIdeal hI
  let eop := opQuotientAlgEquiv I
  refine ⟨fun hN ↦ ⟨subsingleton_star_of_isNakayama_quotient hI hN, fun v ↦
      have _hStarOp := subsingleton_star_of_isNakayama_quotient hIop
        ((PaperLib.RingEquiv.isNakayama_iff eop.toRingEquiv).mpr
          ((PaperLib.Ring.isNakayama_mulOpposite_iff _).mpr hN)) (.op v)
      (starOpEquivCostar Q v).symm.subsingleton⟩, fun ⟨hS, _hC⟩ ↦ ?_⟩
  have : ∀ u v : Q, Finite (u ⟶ v) := fun u v ↦
    Finite.of_injective (fun a : u ⟶ v ↦ (⟨v, a⟩ : Quiver.Star u)) fun _ _ h ↦ by
      cases (Sigma.mk.inj_iff.mp h).2
      rfl
  let B := TauCeti.pathAlgebra k Q ⧸ I
  have : FiniteDimensional k B := hI.finiteDimensional_quotient
  have : IsArtinianRing B := IsArtinianRing.of_finite k _
  have : IsArtinianRing Bᵐᵒᵖ := Ring.isArtinianRing_op_of_finiteDimensional k B
  let _ := Fintype.ofFinite Q
  let ev : Q → B := fun v ↦ Ideal.Quotient.mk I (vertexIdempotent k v)
  have hev : CompleteOrthogonalIdempotents ev := completeOrthogonalIdempotents_vertexIdempotent I
  refine (PaperLib.Ring.isNakayama_iff_of_complete_primitive hev
    (isPrimitiveIdempotent_mk_vertexIdempotent hI)).mpr
    ⟨isUniserial_span_vertexIdempotent_of_subsingleton_star hI hS, fun v ↦ ?_⟩
  have hu := isUniserial_span_vertexIdempotent_of_subsingleton_star hIop
    (fun u : Qᵒᵖ ↦ (starOpEquivCostar Q u.unop).subsingleton) (.op v)
  have heqv : eop (Ideal.Quotient.mk _ (vertexIdempotent k (.op v))) = .op (ev v) := by
    rw [opQuotientAlgEquiv_mk, opAlgEquiv_vertexIdempotent]
    rfl
  have : RingHomSurjective eop.toRingEquiv.toRingHom := ⟨eop.surjective⟩
  exact heqv ▸ (LinearMap.isUniserial_iff_of_bijective
    (Ring.spanSingletonSemilinear eop.toRingEquiv _)
    (Ring.bijective_spanSingletonSemilinear eop.toRingEquiv _)).mp hu

/-- Degree formulation of `Quiver.isNakayama_quotient_iff_subsingleton_star_costar` for quivers
with finite arrow types. -/
theorem isNakayama_quotient_iff_inDegree_outDegree_le_one [∀ u v : Q, Finite (u ⟶ v)]
    {I : Ideal (TauCeti.pathAlgebra k Q)} [I.IsTwoSided] (hI : TauCeti.IsAdmissibleIdeal I) :
    PaperLib.Ring.IsNakayama (TauCeti.pathAlgebra k Q ⧸ I) ↔
      ∀ v : Q, inDegree Q v ≤ 1 ∧ outDegree Q v ≤ 1 := by
  rw [isNakayama_quotient_iff_subsingleton_star_costar hI]
  exact ⟨fun ⟨_, _⟩ v ↦ ⟨inDegree_def Q v ▸ Finite.card_le_one_iff_subsingleton.mpr inferInstance,
      outDegree_def Q v ▸ Finite.card_le_one_iff_subsingleton.mpr inferInstance⟩,
    fun h ↦ ⟨fun v ↦ Finite.card_le_one_iff_subsingleton.mp (outDegree_def Q v ▸ (h v).2),
      fun v ↦ Finite.card_le_one_iff_subsingleton.mp (inDegree_def Q v ▸ (h v).1)⟩⟩

/-- Every vertex of a Nakayama bound quiver algebra has at most one outgoing and at most one
incoming arrow. -/
theorem subsingleton_star_and_costar_of_isNakayama_quotient {I : Ideal (TauCeti.pathAlgebra k Q)}
    [I.IsTwoSided] (hI : TauCeti.IsAdmissibleIdeal I)
    (hN : PaperLib.Ring.IsNakayama (TauCeti.pathAlgebra k Q ⧸ I)) :
    (∀ v : Q, Subsingleton (Quiver.Star v)) ∧ (∀ v : Q, Subsingleton (Quiver.Costar v)) :=
  (isNakayama_quotient_iff_subsingleton_star_costar hI).mp hN

/-- Every vertex of a finite-arrow Nakayama bound quiver algebra satisfies `inDegree ≤ 1` and
`outDegree ≤ 1`. -/
theorem inDegree_outDegree_le_one_of_isNakayama_quotient [∀ u v : Q, Finite (u ⟶ v)]
    {I : Ideal (TauCeti.pathAlgebra k Q)} [I.IsTwoSided] (hI : TauCeti.IsAdmissibleIdeal I)
    (hN : PaperLib.Ring.IsNakayama (TauCeti.pathAlgebra k Q ⧸ I)) (v : Q) :
    inDegree Q v ≤ 1 ∧ outDegree Q v ≤ 1 :=
  (isNakayama_quotient_iff_inDegree_outDegree_le_one hI).mp hN v

end BoundQuiver

/-! ### 3. Connected Nakayama Quiver Classification -/

section QuiverClassification

variable {Q : Type u} [Quiver.{v} Q] [Finite Q] [∀ u v : Q, Finite (u ⟶ v)]

private noncomputable def quiverEquivOfSubsingleton {Q₁ : Type u'} {Q₂ : Type u}
    [Quiver.{v'} Q₁] [Quiver.{v} Q₂] (ev : Q₁ ≃ Q₂)
    (h1 : ∀ a b : Q₁, Subsingleton (a ⟶ b)) (h2 : ∀ v : Q₂, Subsingleton (Quiver.Star v))
    (hiff : ∀ a b : Q₁, Nonempty (a ⟶ b) ↔ Nonempty (ev a ⟶ ev b)) : Quiver.Equiv Q₁ Q₂ :=
  ⟨ev, fun {a b} ↦ by
    classical
    have := h1 a b
    have : Subsingleton (ev a ⟶ ev b) := ⟨fun x y ↦ by
      cases (Sigma.mk.inj_iff.mp (Subsingleton.elim (⟨ev b, x⟩ : Quiver.Star _) ⟨ev b, y⟩)).2
      rfl⟩
    by_cases ha : Nonempty (a ⟶ b)
    · exact ⟨fun _ ↦ ((hiff a b).mp ha).some, fun _ ↦ ha.some,
        fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
    · have : IsEmpty (a ⟶ b) := not_nonempty_iff.mp ha
      have : IsEmpty (ev a ⟶ ev b) := not_nonempty_iff.mp fun hb ↦ ha ((hiff a b).mpr hb)
      exact _root_.Equiv.equivOfIsEmpty _ _⟩

omit [Finite Q] [∀ u v : Q, Finite (u ⟶ v)] in
private lemma surjective_of_connected {ι : Type*} {f : ι → Q} {v₀ : Q}
    (hconn : (TauCeti.Quiver.underlyingGraph Q).Connected) (hv₀ : v₀ ∈ Set.range f)
    (hclosed : ∀ {x y : Q}, x ∈ Set.range f →
      (TauCeti.Quiver.underlyingGraph Q).Adj x y → y ∈ Set.range f) :
    Function.Surjective f := fun w ↦ by
  obtain ⟨p⟩ := hconn v₀ w
  have hwm : ∀ {x y : Q}, (TauCeti.Quiver.underlyingGraph Q).Walk x y →
      x ∈ Set.range f → y ∈ Set.range f := fun p hx ↦ by
    induction p with | nil => exact hx | cons hab _ ih => exact ih (hclosed hx hab)
  exact hwm p hv₀

/-- A finite connected quiver with `inDegree ≤ 1`, `outDegree ≤ 1`, and a source vertex is
quiver-isomorphic to `TauCeti.LineQuiver (Nat.card Q)`. -/
theorem exists_equiv_lineQuiver_of_source
    (hconn : (TauCeti.Quiver.underlyingGraph Q).Connected)
    (hin : ∀ v : Q, inDegree Q v ≤ 1) (hout : ∀ v : Q, outDegree Q v ≤ 1)
    {v₀ : Q} (hsrc : inDegree Q v₀ = 0) :
    Nonempty (Quiver.Equiv (TauCeti.LineQuiver (Nat.card Q)) Q) := by
  classical
  -- Step 1: Build the partial successor map `next` from unique outgoing arrows.
  have hS : ∀ v : Q, Subsingleton (Quiver.Star v) := fun v ↦
    Finite.card_le_one_iff_subsingleton.mp (outDegree_def Q v ▸ hout v)
  have hC : ∀ v : Q, Subsingleton (Quiver.Costar v) := fun v ↦
    Finite.card_le_one_iff_subsingleton.mp (inDegree_def Q v ▸ hin v)
  have hsrc_empty : IsEmpty (Quiver.Costar v₀) :=
    let _ := Fintype.ofFinite (Quiver.Costar v₀)
    Fintype.card_eq_zero_iff.mp (by rw [← Nat.card_eq_fintype_card, ← inDegree_def]; exact hsrc)
  let next (v : Q) : Option Q := if h : Nonempty (Quiver.Star v) then some h.some.1 else none
  have hnext_iff : ∀ u v : Q, Nonempty (u ⟶ v) ↔ next u = some v := fun u v ↦
    ⟨fun ⟨a⟩ ↦ by
      have hne : Nonempty (Quiver.Star u) := ⟨⟨v, a⟩⟩
      simp only [next, hne, ↓reduceDIte, Option.some.injEq]
      exact congrArg Sigma.fst (Subsingleton.elim hne.some ⟨v, a⟩),
     fun h ↦ by
      by_cases hne : Nonempty (Quiver.Star u) <;> simp only [next, hne, ↓reduceDIte] at h
      · cases h; exact ⟨hne.some.2⟩
      · cases h⟩
  have hnext_inj : ∀ {u₁ u₂ v : Q}, next u₁ = some v → next u₂ = some v → u₁ = u₂ := fun h1 h2 ↦
    let ⟨a₁⟩ := (hnext_iff _ _).mpr h1
    let ⟨a₂⟩ := (hnext_iff _ _).mpr h2
    congrArg Sigma.fst (Subsingleton.elim (⟨_, a₁⟩ : Quiver.Costar _) ⟨_, a₂⟩)
  have hnext_ne_v₀ : ∀ u : Q, next u ≠ some v₀ := fun u h ↦
    let ⟨a⟩ := (hnext_iff u v₀).mpr h
    hsrc_empty.false ⟨u, a⟩
  -- Step 2: Walk forward from `v₀` until termination at step `L`, giving an injection `Fin L → Q`.
  let walk : ℕ → Option Q := Nat.rec (some v₀) fun _ o ↦ o.bind next
  have hwalk_succ : ∀ {k : ℕ} {w : Q}, walk (k + 1) = some w →
      ∃ u : Q, walk k = some u ∧ next u = some w := fun {k _} h ↦ by
    change (walk k).bind next = some _ at h
    cases hk : walk k <;> rw [hk] at h
    · cases h
    · exact ⟨_, rfl, h⟩
  have hwalk_inj : ∀ {i j : ℕ} {w : Q}, walk i = some w → walk j = some w → i = j := fun {i} ↦ by
    induction i with
    | zero =>
      intro j _ hi hj
      cases hi
      cases j with
      | zero => rfl
      | succ _ => obtain ⟨u, _, hu⟩ := hwalk_succ hj; exact absurd hu (hnext_ne_v₀ u)
    | succ _ ih =>
      intro j _ hi hj
      obtain ⟨u₁, hi', hn₁⟩ := hwalk_succ hi
      cases j with
      | zero => cases hj; exact absurd hn₁ (hnext_ne_v₀ u₁)
      | succ _ =>
        obtain ⟨u₂, hj', hn₂⟩ := hwalk_succ hj
        obtain rfl := hnext_inj hn₁ hn₂
        exact congrArg Nat.succ (ih hi' hj')
  have hex_none : ∃ m : ℕ, walk m = none := by
    by_contra hall
    push Not at hall
    let g : ℕ → Q := fun k ↦ (walk k).get (Option.isSome_iff_ne_none.mpr (hall k))
    have : Finite ℕ := Finite.of_injective g fun i j h ↦
      hwalk_inj (show walk i = some (g i) from (Option.some_get _).symm)
        (h ▸ (show walk j = some (g j) from (Option.some_get _).symm))
    exact not_finite ℕ
  let L := @Nat.find (fun n ↦ walk n = none) (Classical.decPred _) hex_none
  have hL_none : walk L = none := @Nat.find_spec _ (Classical.decPred _) hex_none
  let f : Fin L → Q := fun k ↦ (walk k.val).get
    (Option.isSome_iff_ne_none.mpr (@Nat.find_min _ (Classical.decPred _) hex_none k.val k.isLt))
  have hf_eq : ∀ k : Fin L, walk k.val = some (f k) := fun k ↦ (Option.some_get _).symm
  have hfinj : Function.Injective f := fun _ _ h ↦ Fin.ext (hwalk_inj (hf_eq _) (h ▸ hf_eq _))
  have hstep : ∀ (i : Fin L) (w : Q), Nonempty (f i ⟶ w) →
      ∃ hlt : i.val + 1 < L, f ⟨i.val + 1, hlt⟩ = w := fun i w hw ↦ by
    have hnw : walk (i.val + 1) = some w := by
      change (walk i.val).bind next = _
      rw [hf_eq i]
      exact (hnext_iff _ _).mp hw
    have hlt : i.val + 1 < L := by
      by_contra hge
      have hnone : ∀ d, walk (L + d) = none := fun d ↦ by
        induction d with
        | zero => simpa using hL_none
        | succ d ih => change (walk (L + d)).bind next = none; rw [ih]; rfl
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hge)
      rw [hd, hnone d] at hnw
      cases hnw
    exact ⟨hlt, Option.some.inj ((hf_eq ⟨i.val + 1, hlt⟩).symm.trans hnw)⟩
  -- Step 3: Connectedness forces `f` to be surjective, so `L = Nat.card Q`.
  have hLpos : 0 < L := Nat.pos_of_ne_zero fun h0 ↦ by
    have : walk 0 = none := h0 ▸ hL_none
    cases this
  have hsurj : Function.Surjective f := surjective_of_connected hconn
    ⟨⟨0, hLpos⟩, Option.some.inj (hf_eq ⟨0, hLpos⟩).symm⟩ (by
      rintro _ y ⟨i, rfl⟩ hadj
      rcases (TauCeti.Quiver.underlyingGraph_adj.mp hadj).2 with hfwd | hbwd
      · obtain ⟨hlt, hfy⟩ := hstep i y hfwd; exact ⟨⟨i.val + 1, hlt⟩, hfy⟩
      · cases hi : i.val with
        | zero =>
          rw [show f i = v₀ from Option.some.inj (hi ▸ hf_eq i).symm] at hbwd
          exact absurd ((hnext_iff y v₀).mp hbwd) (hnext_ne_v₀ y)
        | succ j =>
          have hjlt : j < L := by omega
          have hnj : next (f ⟨j, hjlt⟩) = some (f i) := by
            have hfi := hf_eq i
            rw [hi] at hfi
            change (walk j).bind next = _ at hfi
            rw [hf_eq ⟨j, hjlt⟩] at hfi
            exact hfi
          exact ⟨⟨j, hjlt⟩, hnext_inj hnj ((hnext_iff y (f i)).mp hbwd)⟩)
  -- Step 4: Assemble the quiver equivalence `LineQuiver (Nat.card Q) ≃q Q`.
  let ef : Fin L ≃ Q := _root_.Equiv.ofBijective f ⟨hfinj, hsurj⟩
  have hcard : L = Nat.card Q := by rw [← Nat.card_congr ef]; simp
  let veq := (TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv
    (SimpleGraph.pathGraph (Nat.card Q)) (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)).symm
  refine ⟨quiverEquivOfSubsingleton ((veq.trans (finCongr hcard.symm)).trans ef)
    (fun _ _ ↦ ⟨fun x y ↦ by cases Subsingleton.elim x.toPath y.toPath; rfl⟩) hS fun a b ↦ ?_⟩
  rw [TauCeti.LineQuiver.nonempty_hom_iff]
  let i := finCongr hcard.symm (veq a)
  let j := finCongr hcard.symm (veq b)
  exact ⟨fun hij ↦ (hnext_iff _ _).mpr (by
      have hij' : i.val + 1 = j.val := by simpa [i, j] using hij
      have hfj := hf_eq j
      rw [← hij'] at hfj
      change (walk i.val).bind next = _ at hfj
      rw [hf_eq i] at hfj
      exact hfj),
    fun h ↦ let ⟨hlt, hfj⟩ := hstep i (f j) h
      congrArg Fin.val (hfinj hfj : (⟨i.val + 1, hlt⟩ : Fin L) = j)⟩

/-- A nonempty finite connected quiver with `inDegree = 1` and `outDegree ≤ 1` at every vertex is
quiver-isomorphic to the directed cycle `CyclicMcKayQuiver (Nat.card Q) (fun _ : Unit ↦ 1)`. -/
theorem exists_equiv_cyclicMcKayQuiver_of_inDegree_pos [Nonempty Q] [NeZero (Nat.card Q)]
    (hconn : (TauCeti.Quiver.underlyingGraph Q).Connected)
    (hin : ∀ v : Q, inDegree Q v = 1) (hout : ∀ v : Q, outDegree Q v ≤ 1) :
    Nonempty (Quiver.Equiv
      (TauCeti.CyclicMcKayQuiver (Nat.card Q) (fun _ : Unit ↦ (1 : ZMod (Nat.card Q)))) Q) := by
  classical
  -- Step 1: Unique incoming arrows give an injective (hence bijective) predecessor/successor pair.
  have hS : ∀ v : Q, Subsingleton (Quiver.Star v) := fun v ↦
    Finite.card_le_one_iff_subsingleton.mp (outDegree_def Q v ▸ hout v)
  have hC : ∀ v : Q, Subsingleton (Quiver.Costar v) := fun v ↦
    Finite.card_le_one_iff_subsingleton.mp (inDegree_def Q v ▸ le_of_eq (hin v))
  have hCne : ∀ v : Q, Nonempty (Quiver.Costar v) := fun v ↦
    let _ := Fintype.ofFinite (Quiver.Costar v)
    Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card, ← inDegree_def, hin v]; decide)
  let pred (v : Q) : Q := (hCne v).some.1
  have hpred_inj : Function.Injective pred := fun v₁ v₂ h ↦ by
    have hsub : ∀ {u₁ u₂ : Q}, u₁ = u₂ → (u₁ ⟶ v₁) → (u₂ ⟶ v₂) → v₁ = v₂ := by
      rintro u _ rfl a₁ a₂
      exact congrArg Sigma.fst (Subsingleton.elim (⟨v₁, a₁⟩ : Quiver.Star u) ⟨v₂, a₂⟩)
    exact hsub h (hCne v₁).some.2 (hCne v₂).some.2
  let ePred : Q ≃ Q := _root_.Equiv.ofBijective pred (Finite.injective_iff_bijective.mp hpred_inj)
  let succ : Q ≃ Q := ePred.symm
  have hpred_succ : ∀ u, pred (succ u) = u := ePred.apply_symm_apply
  have hsucc_iff : ∀ u v : Q, Nonempty (u ⟶ v) ↔ succ u = v := fun u v ↦
    ⟨fun ⟨a⟩ ↦ ePred.injective (by
        change pred (succ u) = pred v
        rw [hpred_succ]
        exact congrArg Sigma.fst (Subsingleton.elim ⟨u, a⟩ (hCne v).some)),
     fun h ↦ by
        subst h
        have ha : pred (succ u) ⟶ succ u := (hCne (succ u)).some.2
        rw [hpred_succ] at ha
        exact ⟨ha⟩⟩
  -- Step 2: Find the minimal positive period `d` of `succ` at `v₀` and inject `Fin d → Q`.
  obtain ⟨v₀⟩ := ‹Nonempty Q›
  have hper : ∃ k : ℕ, 0 < k ∧ succ^[k] v₀ = v₀ := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ succ^[k] v₀)
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm heq.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hab.symm)
    refine ⟨b - a, Nat.sub_pos_of_lt hlt, (succ.bijective.iterate a).1 ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
    exact heq.symm
  let d := Nat.find hper
  have hd_pos : 0 < d := (Nat.find_spec hper).1
  have hd_eq : succ^[d] v₀ = v₀ := (Nat.find_spec hper).2
  let f : Fin d → Q := fun k ↦ succ^[k.val] v₀
  have hfinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm (Ne.symm hne)
        (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
    exact Nat.find_min hper (by omega : j.val - i.val < d) ⟨Nat.sub_pos_of_lt hlt,
      (succ.bijective.iterate i.val).1 (by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]; exact hij.symm)⟩
  -- Step 3: Connectedness forces the `d`-orbit to cover `Q`, giving `d = Nat.card Q`.
  have hsurj : Function.Surjective f := surjective_of_connected hconn ⟨⟨0, hd_pos⟩, rfl⟩ (by
    rintro _ y ⟨i, rfl⟩ hadj
    rcases (TauCeti.Quiver.underlyingGraph_adj.mp hadj).2 with hfwd | hbwd
    · rw [← (hsucc_iff _ y).mp hfwd]
      by_cases h : i.val + 1 < d
      · exact ⟨⟨i.val + 1, h⟩, Function.iterate_succ_apply' succ i.val v₀⟩
      · exact ⟨⟨0, hd_pos⟩, hd_eq.symm.trans (by
          rw [show d = i.val + 1 by omega, Function.iterate_succ_apply'])⟩
    · rw [← (by rw [← (hsucc_iff y _).mp hbwd, hpred_succ] : pred (f i) = y)]
      cases hi : i.val with
      | zero =>
        refine ⟨⟨d - 1, by omega⟩, ePred.symm.injective ?_⟩
        change succ (succ^[d - 1] v₀) = succ (pred (f i))
        rw [← Function.iterate_succ_apply' succ (d - 1) v₀, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hd_pos, hd_eq, show f i = v₀ by simp [f, hi]]
        exact (ePred.symm_apply_apply v₀).symm
      | succ j =>
        exact ⟨⟨j, by omega⟩, by simp [f, hi, Function.iterate_succ_apply', hpred_succ]⟩)
  -- Step 4: Match `succ` with `(· + 1)` on `ZMod (Nat.card Q)` to build the cycle equivalence.
  let ef : Fin d ≃ Q := _root_.Equiv.ofBijective f ⟨hfinj, hsurj⟩
  have hcard : d = Nat.card Q := by rw [← Nat.card_congr ef]; simp
  let ez : ZMod (Nat.card Q) ≃ Fin (Nat.card Q) :=
    ⟨fun z ↦ ⟨z.val, z.val_lt⟩, fun k ↦ (k.val : ZMod (Nat.card Q)),
      ZMod.natCast_zmod_val, fun k ↦ Fin.ext (ZMod.val_natCast_of_lt k.isLt)⟩
  let ev : TauCeti.CyclicMcKayQuiver (Nat.card Q) (fun _ : Unit ↦ (1 : ZMod (Nat.card Q))) ≃ Q :=
    ((TauCeti.CyclicMcKayQuiver.equivZMod _ _).trans ez).trans ((finCongr hcard.symm).trans ef)
  have hsucc_ev : ∀ a : TauCeti.CyclicMcKayQuiver (Nat.card Q) (fun _ : Unit ↦ 1),
      succ (ev a) = ev ⟨a.val + 1⟩ := fun a ↦ by
    have hmul : ∀ q : ℕ, succ^[d * q] v₀ = v₀ := fun q ↦ by
      induction q with
      | zero => rfl
      | succ _ ih => rw [Nat.mul_succ, Function.iterate_add_apply, hd_eq, ih]
    have hval : (a.val + 1).val = (a.val.val + 1) % d := by
      have h1' : (a.val + 1).val = (a.val.val + 1) % Nat.card Q := by
        rcases eq_or_ne (Nat.card Q) 1 with h1 | hne1
        · exact (show (a.val + 1).val = 0 by have hlt := (a.val + 1).val_lt; omega).trans
            ((Nat.mod_one _).symm.trans (congrArg ((a.val.val + 1) % ·) h1.symm))
        · have : Fact (1 < Nat.card Q) := ⟨by have _hpos := NeZero.pos (Nat.card Q); omega⟩
          simpa [ZMod.val_one] using ZMod.val_add a.val 1
      exact h1'.trans (congrArg ((a.val.val + 1) % ·) hcard.symm)
    change succ (succ^[a.val.val] v₀) = succ^[(a.val + 1).val] v₀
    rw [← Function.iterate_succ_apply' succ a.val.val v₀, Nat.succ_eq_add_one, hval]
    conv_lhs => rw [← Nat.div_add_mod (a.val.val + 1) d, add_comm, Function.iterate_add_apply, hmul]
  refine ⟨quiverEquivOfSubsingleton ev (fun _ _ ↦ ⟨fun ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ ↦ rfl⟩) hS fun a b ↦ ?_⟩
  rw [hsucc_iff, hsucc_ev]
  exact ⟨fun ⟨⟨(), h⟩⟩ ↦ congrArg ev (TauCeti.CyclicMcKayQuiver.ext h),
    fun h ↦ ⟨⟨(), congrArg TauCeti.CyclicMcKayQuiver.val (ev.injective h)⟩⟩⟩

/-- **Classification of connected Nakayama quivers**: every nonempty finite connected quiver with
`inDegree ≤ 1` and `outDegree ≤ 1` at every vertex is quiver-isomorphic either to `LineQuiver n`
or to the directed cycle `CyclicMcKayQuiver n (fun _ : Unit ↦ 1)`, where `n = Nat.card Q`. -/
theorem exists_equiv_lineQuiver_or_cyclicMcKayQuiver [Nonempty Q] [NeZero (Nat.card Q)]
    (hconn : (TauCeti.Quiver.underlyingGraph Q).Connected)
    (hin : ∀ v : Q, inDegree Q v ≤ 1) (hout : ∀ v : Q, outDegree Q v ≤ 1) :
    Nonempty (Quiver.Equiv (TauCeti.LineQuiver (Nat.card Q)) Q) ∨
      Nonempty (Quiver.Equiv
        (TauCeti.CyclicMcKayQuiver (Nat.card Q) (fun _ : Unit ↦ (1 : ZMod (Nat.card Q)))) Q) := by
  by_cases hsrc : ∃ v : Q, inDegree Q v = 0
  · obtain ⟨v₀, hv₀⟩ := hsrc; exact Or.inl (exists_equiv_lineQuiver_of_source hconn hin hout hv₀)
  · push Not at hsrc
    exact Or.inr (exists_equiv_cyclicMcKayQuiver_of_inDegree_pos hconn
      (fun v ↦ Nat.le_antisymm (hin v) (Nat.pos_of_ne_zero (hsrc v))) hout)

end QuiverClassification

end Quiver

/-! ### 4. Assem–Simson–Skowroński Classification (Theorem V.3.2) -/

namespace Ring

namespace IsNakayama

variable {k : Type w} {A : Type u} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
  [FiniteDimensional k A]

/-- Every finite-dimensional basic Nakayama algebra over an algebraically closed field is
isomorphic to a bound quiver algebra `kQ ⧸ I` where `Q` is finite with `inDegree ≤ 1`,
`outDegree ≤ 1` at every vertex, and `I` is an admissible monomial ideal. -/
theorem exists_algEquiv_boundQuiver (hbasic : TauCeti.IsBasic A)
    (hN : PaperLib.Ring.IsNakayama A) :
    ∃ (Q : Type) (_ : Quiver.{0} Q) (_ : Finite Q) (_ : ∀ u v : Q, Finite (u ⟶ v))
      (I : Ideal (TauCeti.pathAlgebra k Q)) (_ : I.IsTwoSided),
      (∀ v : Q, Quiver.inDegree Q v ≤ 1 ∧ Quiver.outDegree Q v ≤ 1) ∧
      TauCeti.IsAdmissibleIdeal I ∧ Quiver.IsMonomialIdeal I ∧
      Nonempty (A ≃ₐ[k] TauCeti.pathAlgebra k Q ⧸ I) := by
  obtain ⟨Q, hQ, hfin, harr, F, hsurj, hadm⟩ :=
    hbasic.exists_surjective_pathAlgebra_isAdmissibleIdeal_ker (k := k)
  let B := TauCeti.pathAlgebra k Q ⧸ RingHom.ker F.toRingHom
  let e : A ≃ₐ[k] B := (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm
  have : IsArtinianRing A := IsArtinianRing.of_finite k _
  have : IsArtinianRing Aᵐᵒᵖ := isArtinianRing_op_of_finiteDimensional k A
  have : FiniteDimensional k B := hadm.finiteDimensional_quotient
  have : IsArtinianRing B := IsArtinianRing.of_finite k _
  have : IsArtinianRing Bᵐᵒᵖ := isArtinianRing_op_of_finiteDimensional k B
  let _ := Fintype.ofFinite Q
  let ev : Q → B := fun v ↦ Ideal.Quotient.mk _ (TauCeti.PathAlgebra.vertexIdempotent k v)
  have hev : CompleteOrthogonalIdempotents ev :=
    Quiver.completeOrthogonalIdempotents_vertexIdempotent (RingHom.ker F.toRingHom)
  have hNB : PaperLib.Ring.IsNakayama B :=
    (Ring.isNakayama_iff_of_ringEquiv_of_complete_primitive e.symm.toRingEquiv hev
      (Quiver.isPrimitiveIdempotent_mk_vertexIdempotent hadm)).mpr hN
  have hdeg := Quiver.inDegree_outDegree_le_one_of_isNakayama_quotient hadm hNB
  exact ⟨Q, hQ, hfin, harr, RingHom.ker F.toRingHom, inferInstance, hdeg, hadm,
    Quiver.isMonomialIdeal_of_inDegree_le_one hadm (fun v ↦ (hdeg v).1), ⟨e⟩⟩

/-- **Assem–Simson–Skowroński Theorem V.3.2 (connected case)**: every finite-dimensional basic
connected (ring-indecomposable) Nakayama algebra over an algebraically closed field `k` is
`k`-algebra isomorphic to `kQ ⧸ I` where `Q` is either `LineQuiver n` or the directed cycle
`CyclicMcKayQuiver n (fun _ : Unit ↦ 1)` (`n ≥ 1`) and `I` is an admissible monomial ideal. -/
theorem exists_algEquiv_line_or_cyclic (hbasic : TauCeti.IsBasic A)
    (hN : PaperLib.Ring.IsNakayama A) (hind : IsIndecomposableRing A) :
    ∃ (n : ℕ) (_ : NeZero n),
      (∃ (I : Ideal (TauCeti.pathAlgebra k (TauCeti.LineQuiver n))) (_ : I.IsTwoSided),
        TauCeti.IsAdmissibleIdeal I ∧ Quiver.IsMonomialIdeal I ∧
        Nonempty (A ≃ₐ[k] TauCeti.pathAlgebra k (TauCeti.LineQuiver n) ⧸ I)) ∨
      (∃ (I : Ideal (TauCeti.pathAlgebra k
          (TauCeti.CyclicMcKayQuiver n (fun _ : Unit ↦ (1 : ZMod n))))) (_ : I.IsTwoSided),
        TauCeti.IsAdmissibleIdeal I ∧ Quiver.IsMonomialIdeal I ∧
        Nonempty (A ≃ₐ[k] TauCeti.pathAlgebra k
          (TauCeti.CyclicMcKayQuiver n (fun _ : Unit ↦ (1 : ZMod n))) ⧸ I)) := by
  obtain ⟨Q, _, _, _, I, _, hdeg, hadm, hmon, ⟨e⟩⟩ := exists_algEquiv_boundQuiver (k := k) hbasic hN
  have hconn := Quiver.connected_underlyingGraph_of_isIndecomposableRing hadm
    (e.toRingEquiv.isIndecomposableRing_iff.mp hind)
  have : Nonempty Q := hconn.nonempty
  have : NeZero (Nat.card Q) := ⟨Nat.ne_of_gt Nat.card_pos⟩
  have htr : ∀ {R : Type} [Quiver.{0} R] [Finite R], Nonempty (Quiver.Equiv R Q) →
      ∃ (J : Ideal (TauCeti.pathAlgebra k R)) (_ : J.IsTwoSided), TauCeti.IsAdmissibleIdeal J ∧
        Quiver.IsMonomialIdeal J ∧ Nonempty (A ≃ₐ[k] TauCeti.pathAlgebra k R ⧸ J) := fun ⟨q⟩ ↦
    let _ := q.symm.isTwoSided_map I
    let J := I.map (q.symm.pathAlgebraAlgEquiv k).toRingHom
    ⟨J, q.symm.isTwoSided_map I, (q.symm.isAdmissibleIdeal_map_iff I).mpr hadm,
      (q.symm.isMonomialIdeal_map_iff I).mpr hmon,
      ⟨e.trans (Ideal.quotientEquivAlg I J (q.symm.pathAlgebraAlgEquiv k) rfl)⟩⟩
  exact ⟨Nat.card Q, inferInstance, (Quiver.exists_equiv_lineQuiver_or_cyclicMcKayQuiver hconn
    (fun v ↦ (hdeg v).1) (fun v ↦ (hdeg v).2)).imp htr htr⟩

/-- **General (possibly disconnected) ASS Theorem V.3.2**: every finite-dimensional basic
Nakayama algebra over an algebraically closed field `k` is isomorphic to a finite product of
bound quiver algebras `kQᵢ ⧸ Iᵢ` where each `Qᵢ` is quiver-isomorphic to `LineQuiver nᵢ` or the
directed cycle `CyclicMcKayQuiver nᵢ (fun _ : Unit ↦ 1)` (`nᵢ ≥ 1`) and each `Iᵢ` is an
admissible monomial ideal. -/
theorem exists_algEquiv_pi_line_or_cyclic (hbasic : TauCeti.IsBasic A)
    (hN : PaperLib.Ring.IsNakayama A) :
    ∃ (m : ℕ) (Qi : Fin m → Type) (_ : ∀ i, Quiver.{0} (Qi i))
      (_ : ∀ i, Finite (Qi i)) (_ : ∀ i (u v : Qi i), Finite (u ⟶ v))
      (Ii : ∀ i, Ideal (TauCeti.pathAlgebra k (Qi i))) (_ : ∀ i, (Ii i).IsTwoSided),
      (∀ i, TauCeti.IsAdmissibleIdeal (Ii i) ∧ Quiver.IsMonomialIdeal (Ii i)) ∧
      (∀ i, ∃ (n : ℕ) (_ : NeZero n),
        Nonempty (Quiver.Equiv (TauCeti.LineQuiver n) (Qi i)) ∨
        Nonempty (Quiver.Equiv (TauCeti.CyclicMcKayQuiver n (fun _ : Unit ↦ (1 : ZMod n)))
          (Qi i))) ∧
      Nonempty (A ≃ₐ[k] ∀ i, TauCeti.pathAlgebra k (Qi i) ⧸ Ii i) := by
  classical
  obtain ⟨Q, _, _, _, I, _, hdeg, hadm, hmon, ⟨e⟩⟩ := exists_algEquiv_boundQuiver (k := k) hbasic hN
  obtain ⟨Ic, h2s, hadmc, hmonc, ⟨edec⟩⟩ := Quiver.boundQuiverComponentDecomposition I hadm
  have : Finite (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent :=
    Finite.of_surjective _ (fun c ↦ let ⟨v, hv⟩ := c.nonempty_supp; ⟨v, hv⟩)
  let _ := Fintype.ofFinite (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent
  let σ := Fintype.equivFin (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent
  let Qi : Fin (Fintype.card _) → Type := fun i ↦ Quiver.ComponentSubquiver Q (σ.symm i)
  refine ⟨Fintype.card _, Qi, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ _ _ ↦ inferInstance, fun i ↦ Ic (σ.symm i), fun i ↦ h2s (σ.symm i),
    fun i ↦ ⟨hadmc (σ.symm i), hmonc hmon (σ.symm i)⟩, fun i ↦ ?_,
    ⟨(e.trans edec).trans (AlgEquiv.piCongrLeft' k
      (fun c ↦ TauCeti.pathAlgebra k (Quiver.ComponentSubquiver Q c) ⧸ Ic c) σ)⟩⟩
  have : NeZero (Nat.card (Qi i)) := ⟨Nat.ne_of_gt Nat.card_pos⟩
  exact ⟨Nat.card (Qi i), inferInstance, Quiver.exists_equiv_lineQuiver_or_cyclicMcKayQuiver
    Quiver.ComponentSubquiver.connected_underlyingGraph
    (fun u ↦ by rw [Quiver.ComponentSubquiver.inDegree_eq]; exact (hdeg u.1).1)
    (fun u ↦ by rw [Quiver.ComponentSubquiver.outDegree_eq]; exact (hdeg u.1).2)⟩

end IsNakayama

/-! ### 5. Separating Examples and Non-Vacuity Witnesses -/

section Witnesses

open Polynomial

/-- Over any field `k`, the truncated polynomial algebra `k[X] ⧸ (X ^ 2)` is nontrivial and
Nakayama. -/
theorem IsNakayama.polynomial_quotient_X_sq (k : Type u) [Field k] :
    Nontrivial (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2}) ∧
      PaperLib.Ring.IsNakayama (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2}) := by
  let I : Ideal k[X] := Ideal.span {(X : k[X]) ^ 2}
  let R := k[X] ⧸ I
  -- Step 1: Verify nontriviality and linear normal form `a + b X` with explicit unit inverses.
  have hnt : Nontrivial R := ⟨Ideal.Quotient.mk I 1, 0, fun h ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have h0 := congrArg (eval 0) hq
    simp at h0⟩
  have hlin : ∀ r : R, ∃ a b : k, r = Ideal.Quotient.mk I (C a + C b * X) := fun r ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨p.coeff 0, p.coeff 1, Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      ⟨p.divX.divX, by ext n; rcases n with _ | _ | n <;> simp [pow_two, mul_assoc]⟩)⟩
  have hunit : ∀ (a b : k), a ≠ 0 → IsUnit (Ideal.Quotient.mk I (C a + C b * X)) := fun a b ha ↦ by
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk I (C a⁻¹ - C (a⁻¹ ^ 2 * b) * X), ?_⟩
    rw [← map_mul]
    refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨-C (a⁻¹ ^ 2 * b * b), ?_⟩)
    have h1 : C a * C a⁻¹ = (1 : k[X]) := by rw [← C_mul, mul_inv_cancel₀ ha, map_one]
    have h2 : C a * C (a⁻¹ ^ 2 * b) = C b * C a⁻¹ := by rw [← C_mul, ← C_mul]; congr 1; field_simp
    have h3 : C b * C (a⁻¹ ^ 2 * b) = C (a⁻¹ ^ 2 * b * b) := by rw [← C_mul]; congr 1; ring
    linear_combination h1 - X * h2 - X ^ 2 * h3
  -- Step 2: Classify all ideals of `R` as `{⊥, (X), ⊤}`, proving `R` is uniserial.
  have hclass : ∀ J : Ideal R, J = ⊥ ∨ J = Ideal.span {Ideal.Quotient.mk I X} ∨ J = ⊤ := fun J ↦ by
    by_cases hJ : J = ⊥; · exact Or.inl hJ
    by_cases htop : J = ⊤; · exact Or.inr (Or.inr htop)
    have h0 : ∀ s ∈ J, ∃ b : k, s = Ideal.Quotient.mk I (C b * X) := fun s hs ↦ by
      obtain ⟨a, b, rfl⟩ := hlin s
      have ha : a = 0 := by_contra fun ha ↦ htop (Ideal.eq_top_of_isUnit_mem J hs (hunit a b ha))
      exact ⟨b, by simp [ha]⟩
    refine Or.inr (Or.inl (le_antisymm (fun s hs ↦ by
        obtain ⟨b, rfl⟩ := h0 s hs
        simpa [map_mul] using Ideal.mul_mem_left _ (Ideal.Quotient.mk I (C b))
          (Ideal.mem_span_singleton_self _))
      ((Ideal.span_singleton_le_iff_mem J).mpr (by
        obtain ⟨r, hrJ, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
        obtain ⟨b, rfl⟩ := h0 r hrJ
        have hb : b ≠ 0 := fun hb ↦ hr0 (by simp [hb])
        simpa [← map_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hb] using
          J.mul_mem_left (Ideal.Quotient.mk I (C b⁻¹)) hrJ))))
  have hu : Module.IsUniserial R R := ⟨fun U V ↦ by
    rcases hclass U with rfl | rfl | rfl <;> rcases hclass V with rfl | rfl | rfl <;> simp⟩
  -- Step 3: Establish two-dimensionality (hence Artinianness) and primitivity of `1`.
  have hfd : FiniteDimensional k R := by
    let φ : (Fin 2 → k) →ₗ[k] R :=
      { toFun := fun v ↦ Ideal.Quotient.mk I (C (v 0) + C (v 1) * X)
        map_add' := fun v w ↦ by simp [map_add, add_mul]; ring
        map_smul' := fun c v ↦ by
          dsimp only [RingHom.id_apply]
          rw [← Ideal.Quotient.mkₐ_eq_mk k I, ← map_smul, Ideal.Quotient.mkₐ_eq_mk]
          congr 1
          simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, Polynomial.algebraMap_eq,
            C_mul, mul_assoc, mul_add] }
    exact Module.Finite.of_surjective φ fun r ↦ let ⟨a, b, hr⟩ := hlin r; ⟨![a, b], hr.symm⟩
  have : IsArtinianRing R := IsArtinianRing.of_finite k _
  have : IsArtinianRing Rᵐᵒᵖ := isArtinianRing_op_of_finiteDimensional k R
  have h1prim : TauCeti.IsPrimitiveIdempotent (1 : R) := by
    refine ⟨by simp [IsIdempotentElem], one_ne_zero, fun {e₁ _} h₁ _ h₁₂ _ _ ↦ ?_⟩
    obtain ⟨a, b, rfl⟩ := hlin e₁
    by_cases ha : a = 0
    · refine Or.inl ?_
      have hsq : Ideal.Quotient.mk I (C a + C b * X) * Ideal.Quotient.mk I (C a + C b * X) = 0 := by
        rw [ha, map_zero, zero_add, ← map_mul]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨C (b * b), by
          rw [C_mul]; ring⟩)
      exact h₁.eq.symm.trans hsq
    · refine Or.inr ?_
      have hmul := congrArg ((hunit a b ha).unit⁻¹.val * ·) h₁₂
      simpa [← mul_assoc] using hmul
  -- Step 4: Conclude Nakayama from the complete primitive singleton idempotent `{1}`.
  have hcompl : CompleteOrthogonalIdempotents (fun _ : Fin 1 ↦ (1 : R)) :=
    { idem := fun _ ↦ by simp [IsIdempotentElem]
      ortho := fun {i j} h ↦ absurd (Subsingleton.elim i j) h
      complete := by simp }
  exact ⟨hnt, (PaperLib.Ring.isNakayama_iff_of_complete_primitive hcompl (fun _ ↦ h1prim)).mpr
    ⟨fun _ ↦ Module.IsUniserial.submodule _, fun _ ↦
      isUniserial_op_span_of_commRing 1 (Module.IsUniserial.submodule _)⟩⟩

private lemma lineQuiver_eq_of_eq_index {n : ℕ} {w₁ w₂ : TauCeti.LineQuiver n}
    (h : (TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph n)
      (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)).symm w₁ =
      (TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph n)
        (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)).symm w₂) : w₁ = w₂ :=
  (TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph n)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)).symm.injective h

/-- Over any field `k`, the path algebra `k(LineQuiver n)` of every linearly oriented type-`A`
quiver is Nakayama. -/
theorem IsNakayama.lineQuiver_pathAlgebra (k : Type u) [Field k] (n : ℕ) :
    PaperLib.Ring.IsNakayama (TauCeti.pathAlgebra k (TauCeti.LineQuiver n)) := by
  have hadm := TauCeti.isAdmissibleIdeal_bot_of_isAcyclic k (TauCeti.LineQuiver n)
    (TauCeti.Quiver.isAcyclic_def.mpr fun _ p ↦ Subsingleton.elim p .nil)
  have hS : ∀ v : TauCeti.LineQuiver n, Subsingleton (Quiver.Star v) := fun _ ↦
    ⟨fun ⟨w₁, a₁⟩ ⟨w₂, a₂⟩ ↦ by
      have hw : w₁ = w₂ := lineQuiver_eq_of_eq_index (Fin.ext (by
        have h1 := TauCeti.LineQuiver.index_add_one_eq a₁
        have h2 := TauCeti.LineQuiver.index_add_one_eq a₂
        omega))
      subst hw; congr 1; cases Subsingleton.elim a₁.toPath a₂.toPath; rfl⟩
  have hC : ∀ v : TauCeti.LineQuiver n, Subsingleton (Quiver.Costar v) := fun _ ↦
    ⟨fun ⟨w₁, a₁⟩ ⟨w₂, a₂⟩ ↦ by
      have hw : w₁ = w₂ := lineQuiver_eq_of_eq_index (Fin.ext (by
        have h1 := TauCeti.LineQuiver.index_add_one_eq a₁
        have h2 := TauCeti.LineQuiver.index_add_one_eq a₂
        omega))
      subst hw; congr 1; cases Subsingleton.elim a₁.toPath a₂.toPath; rfl⟩
  exact (PaperLib.RingEquiv.isNakayama_iff (RingEquiv.quotientBot _)).mp
    ((Quiver.isNakayama_quotient_iff_subsingleton_star_costar hadm).mpr ⟨hS, hC⟩)

/-- Over any field `k`, the path algebra `k(LineQuiver 2)` (2×2 lower triangular matrices) is
nontrivial and Nakayama. -/
theorem IsNakayama.lineQuiver_two_pathAlgebra (k : Type u) [Field k] :
    Nontrivial (TauCeti.pathAlgebra k (TauCeti.LineQuiver 2)) ∧
      PaperLib.Ring.IsNakayama (TauCeti.pathAlgebra k (TauCeti.LineQuiver 2)) := by
  have hadm := TauCeti.isAdmissibleIdeal_bot_of_isAcyclic k (TauCeti.LineQuiver 2)
    (TauCeti.Quiver.isAcyclic_def.mpr fun _ p ↦ Subsingleton.elim p .nil)
  have : Nonempty (TauCeti.LineQuiver 2) :=
    ⟨TauCeti.DoubledQuiver.OrientedQuiver.vertex _ _ ⟨0, by decide⟩⟩
  have : Nontrivial (TauCeti.pathAlgebra k (TauCeti.LineQuiver 2) ⧸ (⊥ : Ideal _)) :=
    hadm.nontrivial_quotient
  exact ⟨(RingEquiv.quotientBot _).symm.surjective.nontrivial, lineQuiver_pathAlgebra k 2⟩

private lemma isPrimitiveIdempotent_prod_fst (k : Type u) [Field k] :
    TauCeti.IsPrimitiveIdempotent ((1 : k), (0 : k)) := by
  refine ⟨by simp [IsIdempotentElem], by simp, fun {x y} hx hy hxy hyx hs ↦ ?_⟩
  have hx2 : x.2 = 0 := by
    have hmul := congrArg Prod.snd (show x * (x + y) = x by rw [mul_add, hx.eq, hxy, add_zero])
    simpa [hs] using hmul.symm
  have hy2 : y.2 = 0 := by
    have hmul := congrArg Prod.snd (show y * (x + y) = y by rw [mul_add, hyx, hy.eq, zero_add])
    simpa [hs] using hmul.symm
  have hxs : x.1 * x.1 = x.1 := congrArg Prod.fst hx.eq
  rcases mul_eq_zero.mp (show x.1 * (x.1 - 1) = 0 by linear_combination hxs) with h0 | h1
  · exact Or.inl (Prod.ext h0 hx2)
  · exact Or.inr (Prod.ext (show y.1 = 0 by
      have hsum : x.1 + y.1 = 1 := congrArg Prod.fst hs
      linear_combination hsum - h1) hy2)

private lemma isUniserial_span_prod_fst (k : Type u) [Field k] :
    Module.IsUniserial (k × k) (Ideal.span {((1 : k), (0 : k))} : Ideal (k × k)) :=
  ⟨fun U V ↦ by
    by_cases hU : U = ⊥; · exact Or.inl (hU ▸ bot_le)
    refine Or.inr fun v _ ↦ ?_
    obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp u.2
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp v.2
    have hr1 : r.1 ≠ 0 := fun h ↦ hu0 (Subtype.ext (by rw [← hr]; apply Prod.ext <;> simp [h]))
    have hmul : (s.1 * r.1⁻¹, (0 : k)) • u = v := Subtype.ext (by
      change (s.1 * r.1⁻¹, (0 : k)) * u.1 = v.1
      rw [← hr, ← hs]
      apply Prod.ext <;> simp [mul_assoc, inv_mul_cancel₀ hr1])
    exact hmul ▸ U.smul_mem (s.1 * r.1⁻¹, (0 : k)) huU⟩

private lemma isNakayama_prod_self_field (k : Type u) [Field k] :
    PaperLib.Ring.IsNakayama (k × k) := by
  have : IsArtinianRing (k × k) := IsArtinianRing.of_finite k _
  have : IsArtinianRing (k × k)ᵐᵒᵖ := isArtinianRing_op_of_finiteDimensional k (k × k)
  let e : Bool → k × k := fun b ↦ if b then (1, 0) else (0, 1)
  have he : CompleteOrthogonalIdempotents e :=
    { idem := fun b ↦ by cases b <;> simp [e, IsIdempotentElem]
      ortho := fun {a b} h ↦ by cases a <;> cases b <;> simp_all [e]
      complete := by simp [e] }
  let sw : k × k ≃+* k × k := RingEquiv.prodComm
  have hsw : sw ((1 : k), (0 : k)) = e false := rfl
  have hpe : ∀ b, TauCeti.IsPrimitiveIdempotent (e b) := fun b ↦ by
    cases b
    · exact hsw ▸ (isPrimitiveIdempotent_prod_fst k).map sw
    · exact isPrimitiveIdempotent_prod_fst k
  have huni_left : ∀ b, Module.IsUniserial (k × k) (Ideal.span {e b} : Ideal (k × k)) := fun b ↦ by
    cases b
    · have : RingHomSurjective sw.toRingHom := ⟨sw.surjective⟩
      exact hsw ▸ (LinearMap.isUniserial_iff_of_bijective
        (spanSingletonSemilinear sw ((1 : k), (0 : k)))
        (bijective_spanSingletonSemilinear sw ((1 : k), (0 : k)))).mp
        (isUniserial_span_prod_fst k)
    · exact isUniserial_span_prod_fst k
  exact (PaperLib.Ring.isNakayama_iff_of_complete_primitive he hpe).mpr
    ⟨huni_left, fun b ↦ isUniserial_op_span_of_commRing (e b) (huni_left b)⟩

/-- Separating non-vacuity witnesses over any field `k`: `k`, `k[X] ⧸ (X ^ 2)`, and
`pathAlgebra k (LineQuiver 2)` are nontrivial Nakayama algebras; `k × k` is nontrivial Nakayama
but not ring-indecomposable; and the two-loop quiver modulo `arrowIdeal ^ 2` is nontrivial and
basic yet not Nakayama. -/
theorem IsNakayama.nontrivial_witnesses (k : Type u) [Field k] :
    (Nontrivial k ∧ PaperLib.Ring.IsNakayama k ∧ IsIndecomposableRing k) ∧
    (Nontrivial (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2}) ∧
      PaperLib.Ring.IsNakayama (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2})) ∧
    (Nontrivial (TauCeti.pathAlgebra k (TauCeti.LineQuiver 2)) ∧
      PaperLib.Ring.IsNakayama (TauCeti.pathAlgebra k (TauCeti.LineQuiver 2))) ∧
    (Nontrivial (k × k) ∧ PaperLib.Ring.IsNakayama (k × k) ∧ ¬ IsIndecomposableRing (k × k)) ∧
    (∃ (Q : Type) (_ : Quiver.{0} Q) (_ : Finite Q) (_ : ∀ u v : Q, Finite (u ⟶ v))
      (I : Ideal (TauCeti.pathAlgebra k Q)) (_ : I.IsTwoSided),
      Nontrivial (TauCeti.pathAlgebra k Q ⧸ I) ∧
      TauCeti.IsBasic (TauCeti.pathAlgebra k Q ⧸ I) ∧
      ¬ PaperLib.Ring.IsNakayama (TauCeti.pathAlgebra k Q ⧸ I)) := by
  refine ⟨⟨inferInstance, inferInstance, Field.isIndecomposableRing k⟩,
    IsNakayama.polynomial_quotient_X_sq k, IsNakayama.lineQuiver_two_pathAlgebra k,
    ⟨inferInstance, isNakayama_prod_self_field k, not_isIndecomposableRing_prod k k⟩, ?_⟩
  let _ : Quiver.{0} Unit := ⟨fun _ _ ↦ Bool⟩
  have hadm := TauCeti.isAdmissibleIdeal_arrowIdeal_pow k Unit (n := 2) le_rfl
  refine ⟨Unit, inferInstance, inferInstance, fun _ _ ↦ inferInstanceAs (Finite Bool),
    TauCeti.arrowIdeal k Unit ^ 2, inferInstance, hadm.nontrivial_quotient, hadm.isBasic,
    fun hN ↦ ?_⟩
  have hStar := (Quiver.subsingleton_star_and_costar_of_isNakayama_quotient hadm hN).1 ()
  have htf : (⟨(), true⟩ : Quiver.Star (U := Unit) ()) = ⟨(), false⟩ := Subsingleton.elim _ _
  exact Bool.noConfusion (eq_of_heq (Sigma.mk.inj_iff.mp htf).2)

end Witnesses

end Ring
