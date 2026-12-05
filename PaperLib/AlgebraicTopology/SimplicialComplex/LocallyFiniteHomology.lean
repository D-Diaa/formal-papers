module

public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedHomology.Boundary
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Locally Finite Oriented Simplicial Homology

This module develops locally finite oriented simplicial chains and homology
$H_p^{\mathrm{LF}}(K; R)$ on locally finite abstract simplicial complexes over arbitrary rings under
standard Lean axioms:

1. **Locally finite complexes and chains** (`AbstractSimplicialComplex.IsLocallyFinite`,
   `AbstractSimplicialComplex.LocallyFiniteChain`,
   `AbstractSimplicialComplex.FiniteOrientedChain`): unrestricted alternating coefficient chains
   `K.OrientedSimplex p → R` alongside finitely supported chains over `R`.
2. **Alternating boundary and covariant functoriality**
   (`AbstractSimplicialComplex.locallyFiniteBoundary`,
   `AbstractSimplicialComplex.LocallyFiniteHomology`,
   `AbstractSimplicialComplex.LocallyFiniteChain.pushforward`): well-defined coboundary-finite
   boundary operator extending `finiteOrientedBoundary` and satisfying $\partial_p \circ
   \partial_{p+1} = 0$, chain pushforward along injective simplicial maps commuting with $\partial$,
   and equivariant `MonoidAlgebra R G`-module structure under simplicial group actions.

## Main definitions

- `AbstractSimplicialComplex.IsLocallyFinite`,
  `AbstractSimplicialComplex.LocallyFiniteChain`,
  `AbstractSimplicialComplex.FiniteOrientedChain`
- `AbstractSimplicialComplex.finiteOrientedBoundary`,
  `AbstractSimplicialComplex.locallyFiniteBoundary`,
  `AbstractSimplicialComplex.locallyFiniteCycles`,
  `AbstractSimplicialComplex.locallyFiniteBoundaries`,
  `AbstractSimplicialComplex.LocallyFiniteHomology`,
  `AbstractSimplicialComplex.finiteOrientedCycles`,
  `AbstractSimplicialComplex.finiteOrientedBoundaries`,
  `AbstractSimplicialComplex.FiniteOrientedHomology`
- `AbstractSimplicialComplex.OrientedSimplex.mapInjective`,
  `AbstractSimplicialComplex.LocallyFiniteChain.pushforward`,
  `AbstractSimplicialComplex.LocallyFiniteHomology.mapInjective`,
  `AbstractSimplicialComplex.locallyFiniteHomologyModuleMonoidAlgebra`

## Main results

- `AbstractSimplicialComplex.isLocallyFinite_of_finite`,
  `AbstractSimplicialComplex.finiteOrientedBoundary_apply`,
  `AbstractSimplicialComplex.finiteOrientedBoundary_comp_finiteOrientedBoundary`,
  `AbstractSimplicialComplex.locallyFiniteBoundary_apply`,
  `AbstractSimplicialComplex.toLocallyFinite_finiteOrientedBoundary`,
  `AbstractSimplicialComplex.locallyFiniteBoundary_comp_locallyFiniteBoundary`
- `AbstractSimplicialComplex.locallyFiniteBoundary_pushforward`,
  `AbstractSimplicialComplex.LocallyFiniteHomology.mapInjective_mk`,
  `AbstractSimplicialComplex.locallyFiniteHomologyModuleMonoidAlgebra_single_smul`

## References

* E. H. Spanier, *Algebraic Topology* (1966), McGraw-Hill, Chapter 4, Section 4.1,
  ISBN 978-0-387-94426-5.
* W. S. Massey, *Homology and Cohomology Theory: An Approach Based on Alexander--Spanier Cochains*
  (1978), Marcel Dekker, Chapter 1 (Locally finite chains), ISBN 0-8247-6662-8.
* A. Hatcher, *Algebraic Topology* (2002), Cambridge University Press, Chapter 2, Section 2.1,
  ISBN 0-521-79540-0.
-/

public section

namespace AbstractSimplicialComplex

universe u v

/-- An abstract simplicial complex `K` on `ι` is **locally finite** if every vertex belongs to
only finitely many simplices of `K`. -/
@[expose]
def IsLocallyFinite {ι : Type u} (K : AbstractSimplicialComplex ι) : Prop :=
  ∀ v : ι, {s ∈ K.faces | v ∈ s}.Finite

/-- Definitional unfolding of `IsLocallyFinite`. -/
theorem isLocallyFinite_def {ι : Type u} (K : AbstractSimplicialComplex ι) :
    K.IsLocallyFinite = ∀ v : ι, {s ∈ K.faces | v ∈ s}.Finite := rfl

@[simp, grind =]
theorem isLocallyFinite_iff {ι : Type u} {K : AbstractSimplicialComplex ι} :
    K.IsLocallyFinite ↔ ∀ v : ι, {s ∈ K.faces | v ∈ s}.Finite := Iff.rfl

/-- Every abstract simplicial complex on a finite vertex set is locally finite. -/
theorem isLocallyFinite_of_finite {ι : Type u} [Finite ι] (K : AbstractSimplicialComplex ι) :
    K.IsLocallyFinite := fun _ ↦ by
  classical
  have := Fintype.ofFinite ι
  exact Set.toFinite _

/-- On a locally finite complex, only finitely many `(p + 1)`-cells contain a given `p`-simplex. -/
theorem IsLocallyFinite.finite_coboundaryCells {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hK : K.IsLocallyFinite) {p : ℕ} (τ : K.OrientedSimplex p) :
    {s : K.RealizationCell (p + 1) | τ.face.1.1 ⊆ s.1.1}.Finite := by
  obtain ⟨o, -⟩ := τ.exists_ofOrdering
  let v : ι := (o 0).1
  have hv : v ∈ τ.face.1.1 := (o 0).2
  have hinj : Function.Injective (fun s : K.RealizationCell (p + 1) ↦ s.1.1) :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  exact ((hK v).preimage hinj.injOn).subset fun s hs ↦ ⟨s.1.2, hs hv⟩

/-- An unrestricted **locally finite oriented `p`-chain** on `K` over a ring `R`: an alternating
function `K.OrientedSimplex p → R`. -/
structure LocallyFiniteChain {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (p : ℕ) : Type (max u v) where
  /-- Coefficient of each oriented `p`-simplex. -/
  toFun : K.OrientedSimplex p → R
  /-- Oppositely oriented simplices receive negated coefficients. -/
  map_opposite' : ∀ {σ σ' : K.OrientedSimplex p}, σ.IsOpposite σ' → toFun σ' = -toFun σ

/-- A **finitely supported oriented `p`-chain** on `K` over a ring `R`. -/
structure FiniteOrientedChain {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (p : ℕ) : Type (max u v) where
  /-- Coefficient of each oriented `p`-simplex. -/
  toFun : K.OrientedSimplex p → R
  /-- Oppositely oriented simplices receive negated coefficients. -/
  map_opposite' : ∀ {σ σ' : K.OrientedSimplex p}, σ.IsOpposite σ' → toFun σ' = -toFun σ
  /-- Only finitely many oriented simplices have nonzero coefficient. -/
  finite_support' : (Function.support toFun).Finite

namespace LocallyFiniteChain

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {R : Type v} [Ring R] {p : ℕ}

/-- Coercion from a locally finite oriented chain to its coefficient function. -/
instance instFunLike : FunLike (K.LocallyFiniteChain R p) (K.OrientedSimplex p) R where
  coe c := c.toFun
  coe_injective c₁ c₂ h := by cases c₁; cases c₂; congr

/-- Two locally finite oriented chains are equal if and only if they agree on all oriented
simplices. -/
@[ext]
theorem ext {c₁ c₂ : K.LocallyFiniteChain R p} (h : ∀ σ, c₁ σ = c₂ σ) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ h

@[simp, grind =]
theorem coe_mk (f : K.OrientedSimplex p → R)
    (hf : ∀ {σ σ' : K.OrientedSimplex p}, σ.IsOpposite σ' → f σ' = -f σ)
    (σ : K.OrientedSimplex p) :
    (⟨f, hf⟩ : K.LocallyFiniteChain R p) σ = f σ := rfl

/-- Oppositely oriented simplices have negated coefficients under `c`. -/
theorem map_opposite (c : K.LocallyFiniteChain R p) {σ σ' : K.OrientedSimplex p}
    (h : σ.IsOpposite σ') : c σ' = -c σ := c.map_opposite' h

@[simp, grind =]
theorem map_opposite_eq_neg (c : K.LocallyFiniteChain R p) (hp : 1 ≤ p)
    (σ : K.OrientedSimplex p) : c (σ.opposite hp) = -c σ :=
  c.map_opposite (OrientedSimplex.isOpposite_opposite hp σ)

/-- The zero locally finite chain. -/
instance instZero : Zero (K.LocallyFiniteChain R p) where
  zero := ⟨0, fun _ ↦ by simp⟩

/-- Pointwise addition of locally finite chains. -/
instance instAdd : Add (K.LocallyFiniteChain R p) where
  add c₁ c₂ := ⟨fun σ ↦ c₁ σ + c₂ σ, fun h ↦ by
    rw [c₁.map_opposite h, c₂.map_opposite h]; abel⟩

/-- Pointwise negation of locally finite chains. -/
instance instNeg : Neg (K.LocallyFiniteChain R p) where
  neg c := ⟨fun σ ↦ -c σ, fun h ↦ by rw [c.map_opposite h]⟩

/-- Pointwise subtraction of locally finite chains. -/
instance instSub : Sub (K.LocallyFiniteChain R p) where
  sub c₁ c₂ := ⟨fun σ ↦ c₁ σ - c₂ σ, fun h ↦ by
    rw [c₁.map_opposite h, c₂.map_opposite h]; abel⟩

/-- Natural-number scalar multiplication on locally finite chains. -/
instance instSMulNat : SMul ℕ (K.LocallyFiniteChain R p) where
  smul m c := ⟨fun σ ↦ m • c σ, fun h ↦ by rw [c.map_opposite h, smul_neg]⟩

/-- Integer scalar multiplication on locally finite chains. -/
instance instSMulInt : SMul ℤ (K.LocallyFiniteChain R p) where
  smul z c := ⟨fun σ ↦ z • c σ, fun h ↦ by rw [c.map_opposite h, smul_neg]⟩

/-- Left `R`-scalar multiplication on locally finite chains. -/
instance instSMul : SMul R (K.LocallyFiniteChain R p) where
  smul r c := ⟨fun σ ↦ r * c σ, fun h ↦ by rw [c.map_opposite h, mul_neg]⟩

/-- Additive commutative group structure on locally finite chains. -/
instance instAddCommGroup : AddCommGroup (K.LocallyFiniteChain R p) :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Left `R`-module structure on locally finite chains. -/
instance instModule : Module R (K.LocallyFiniteChain R p) :=
  Function.Injective.module R
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    DFunLike.coe_injective fun _ _ ↦ rfl

@[simp, grind =] theorem zero_apply (σ : K.OrientedSimplex p) :
    (0 : K.LocallyFiniteChain R p) σ = 0 := rfl

@[simp, grind =] theorem add_apply (c₁ c₂ : K.LocallyFiniteChain R p) (σ : K.OrientedSimplex p) :
    (c₁ + c₂) σ = c₁ σ + c₂ σ := rfl

@[simp, grind =] theorem neg_apply (c : K.LocallyFiniteChain R p) (σ : K.OrientedSimplex p) :
    (-c) σ = -c σ := rfl

@[simp, grind =] theorem sub_apply (c₁ c₂ : K.LocallyFiniteChain R p) (σ : K.OrientedSimplex p) :
    (c₁ - c₂) σ = c₁ σ - c₂ σ := rfl

@[simp, grind =] theorem smul_apply (r : R) (c : K.LocallyFiniteChain R p)
    (σ : K.OrientedSimplex p) : (r • c) σ = r * c σ := rfl

end LocallyFiniteChain

namespace FiniteOrientedChain

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {R : Type v} [Ring R] {p : ℕ}

/-- Coercion from a finitely supported oriented chain to its coefficient function. -/
instance instFunLike : FunLike (K.FiniteOrientedChain R p) (K.OrientedSimplex p) R where
  coe c := c.toFun
  coe_injective c₁ c₂ h := by cases c₁; cases c₂; congr

/-- Two finitely supported oriented chains are equal if and only if they agree on all oriented
simplices. -/
@[ext]
theorem ext {c₁ c₂ : K.FiniteOrientedChain R p} (h : ∀ σ, c₁ σ = c₂ σ) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ h

@[simp, grind =]
theorem coe_mk (f : K.OrientedSimplex p → R)
    (hf : ∀ {σ σ' : K.OrientedSimplex p}, σ.IsOpposite σ' → f σ' = -f σ)
    (hfin : (Function.support f).Finite) (σ : K.OrientedSimplex p) :
    (⟨f, hf, hfin⟩ : K.FiniteOrientedChain R p) σ = f σ := rfl

/-- Oppositely oriented simplices have negated coefficients under `c`. -/
theorem map_opposite (c : K.FiniteOrientedChain R p) {σ σ' : K.OrientedSimplex p}
    (h : σ.IsOpposite σ') : c σ' = -c σ := c.map_opposite' h

/-- Only finitely many oriented simplices lie in the support of `c`. -/
theorem finite_support (c : K.FiniteOrientedChain R p) : (Function.support c).Finite :=
  c.finite_support'

/-- The zero finitely supported oriented chain. -/
instance instZero : Zero (K.FiniteOrientedChain R p) where
  zero := ⟨0, fun _ ↦ by simp, by simp⟩

/-- Pointwise addition of finitely supported oriented chains. -/
instance instAdd : Add (K.FiniteOrientedChain R p) where
  add c₁ c₂ := ⟨fun σ ↦ c₁ σ + c₂ σ,
    fun h ↦ by rw [c₁.map_opposite h, c₂.map_opposite h]; abel,
    (c₁.finite_support.union c₂.finite_support).subset fun σ hσ ↦ by
      by_contra hnot
      simp only [Function.mem_support, Set.mem_union, not_or, not_not] at hσ hnot
      exact hσ (by rw [hnot.1, hnot.2, add_zero])⟩

/-- Pointwise negation of finitely supported oriented chains. -/
instance instNeg : Neg (K.FiniteOrientedChain R p) where
  neg c := ⟨fun σ ↦ -c σ, fun h ↦ by rw [c.map_opposite h],
    c.finite_support.subset fun _ h ↦ neg_ne_zero.mp h⟩

/-- Pointwise subtraction of finitely supported oriented chains. -/
instance instSub : Sub (K.FiniteOrientedChain R p) where
  sub c₁ c₂ := ⟨fun σ ↦ c₁ σ - c₂ σ,
    fun h ↦ by rw [c₁.map_opposite h, c₂.map_opposite h]; abel,
    (c₁.finite_support.union c₂.finite_support).subset fun σ hσ ↦ by
      by_contra hnot
      simp only [Function.mem_support, Set.mem_union, not_or, not_not] at hσ hnot
      exact hσ (by rw [hnot.1, hnot.2, sub_zero])⟩

/-- Natural-number scalar multiplication on finitely supported oriented chains. -/
instance instSMulNat : SMul ℕ (K.FiniteOrientedChain R p) where
  smul m c := ⟨fun σ ↦ m • c σ, fun h ↦ by rw [c.map_opposite h, smul_neg],
    c.finite_support.subset fun σ hσ ↦ by
      simp only [Function.mem_support] at hσ ⊢
      intro hc; apply hσ; rw [hc, smul_zero]⟩

/-- Integer scalar multiplication on finitely supported oriented chains. -/
instance instSMulInt : SMul ℤ (K.FiniteOrientedChain R p) where
  smul z c := ⟨fun σ ↦ z • c σ, fun h ↦ by rw [c.map_opposite h, smul_neg],
    c.finite_support.subset fun σ hσ ↦ by
      simp only [Function.mem_support] at hσ ⊢
      intro hc; apply hσ; rw [hc, smul_zero]⟩

/-- Left `R`-scalar multiplication on finitely supported oriented chains. -/
instance instSMul : SMul R (K.FiniteOrientedChain R p) where
  smul r c := ⟨fun σ ↦ r * c σ, fun h ↦ by rw [c.map_opposite h, mul_neg],
    c.finite_support.subset fun σ hσ ↦ by
      simp only [Function.mem_support] at hσ ⊢
      intro hc; apply hσ; rw [hc, mul_zero]⟩

/-- Additive commutative group structure on finitely supported oriented chains. -/
instance instAddCommGroup : AddCommGroup (K.FiniteOrientedChain R p) :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Left `R`-module structure on finitely supported oriented chains. -/
instance instModule : Module R (K.FiniteOrientedChain R p) :=
  Function.Injective.module R
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    DFunLike.coe_injective fun _ _ ↦ rfl

@[simp, grind =] theorem zero_apply (σ : K.OrientedSimplex p) :
    (0 : K.FiniteOrientedChain R p) σ = 0 := rfl

@[simp, grind =] theorem add_apply (c₁ c₂ : K.FiniteOrientedChain R p) (σ : K.OrientedSimplex p) :
    (c₁ + c₂) σ = c₁ σ + c₂ σ := rfl

@[simp, grind =] theorem neg_apply (c : K.FiniteOrientedChain R p) (σ : K.OrientedSimplex p) :
    (-c) σ = -c σ := rfl

@[simp, grind =] theorem sub_apply (c₁ c₂ : K.FiniteOrientedChain R p) (σ : K.OrientedSimplex p) :
    (c₁ - c₂) σ = c₁ σ - c₂ σ := rfl

@[simp, grind =] theorem smul_apply (r : R) (c : K.FiniteOrientedChain R p)
    (σ : K.OrientedSimplex p) : (r • c) σ = r * c σ := rfl

variable (K R p) in
/-- Canonical linear embedding of finitely supported chains into locally finite chains. -/
@[expose]
def toLocallyFinite :
    K.FiniteOrientedChain R p →ₗ[R] K.LocallyFiniteChain R p where
  toFun c := ⟨c.toFun, c.map_opposite'⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toLocallyFinite_apply (c : K.FiniteOrientedChain R p) (σ : K.OrientedSimplex p) :
    toLocallyFinite K R p c σ = c σ := rfl

end FiniteOrientedChain

section SimplicialBoundary

private noncomputable def cellTerm {ι : Type u} {K : AbstractSimplicialComplex ι} {R : Type v}
    [Ring R] {p : ℕ} (c : K.LocallyFiniteChain R (p + 1))
    (s : K.RealizationCell (p + 1)) (τ : K.OrientedSimplex p) : R :=
  let ω := Classical.choice (K.nonempty_orientationChoice (p + 1))
  let σ : K.OrientedSimplex (p + 1) := ⟨s, ω s⟩
  ((orientedBoundarySimplex σ) τ) • c σ

private theorem cellTerm_eq_of_orient {ι : Type u} {K : AbstractSimplicialComplex ι} {R : Type v}
    [Ring R] {p : ℕ} (c : K.LocallyFiniteChain R (p + 1))
    (s : K.RealizationCell (p + 1)) (ω' : SimplexOrientation s.1.1 (p + 1))
    (τ : K.OrientedSimplex p) :
    cellTerm c s τ = ((orientedBoundarySimplex ⟨s, ω'⟩) τ) • c ⟨s, ω'⟩ := by
  dsimp only [cellTerm]
  set ω₀ := (Classical.choice (K.nonempty_orientationChoice (p + 1))) s
  have hp : 1 ≤ p + 1 := by omega
  rcases SimplexOrientation.eq_or_eq_opposite hp ω₀ ω' with h | h
  · rw [h]
  · have hopp : (⟨s, ω₀⟩ : K.OrientedSimplex (p + 1)) =
        (⟨s, ω'⟩ : K.OrientedSimplex (p + 1)).opposite hp := by
      ext1
      · rfl
      · exact heq_of_eq h
    rw [hopp, orientedBoundarySimplex_opposite (hp := hp), OrientedChain.neg_apply,
      c.map_opposite_eq_neg hp, neg_smul, smul_neg, neg_neg]

/-- If the face of `τ` is not contained in the face of `σ`, then `(orientedBoundarySimplex σ) τ`
vanishes. -/
theorem orientedBoundarySimplex_eq_zero_of_not_subset {ι : Type u}
    {K : AbstractSimplicialComplex ι} {p : ℕ}
    (σ : K.OrientedSimplex (p + 1)) (τ : K.OrientedSimplex p)
    (hnot : ¬ τ.face.1.1 ⊆ σ.face.1.1) : (orientedBoundarySimplex σ) τ = 0 := by
  obtain ⟨o, ho⟩ := σ.exists_ofOrdering
  rw [← ho, orientedBoundarySimplex_ofOrdering, orientedBoundaryOrdering_def]
  have hall : ∀ i : Fin (p + 2),
      (elementaryChain (OrientedSimplex.faceDelete K σ.face o i)) τ = 0 := by
    intro i
    by_contra hne
    have hface : (OrientedSimplex.faceDelete K σ.face o i).face = τ.face := by
      by_contra hdiff
      exact hne (elementaryChain_apply_of_ne_face (Ne.symm hdiff))
    apply hnot
    have hval : (OrientedSimplex.faceDelete K σ.face o i).face.1.1 = τ.face.1.1 :=
      congrArg (fun z : K.RealizationCell p ↦ z.1.1) hface
    rw [← hval]
    exact fun x hx ↦ ((OrientedSimplex.mem_faceDelete_face_iff K σ.face o i x).mp hx).1
  have hsum : ∀ (l : Finset (Fin (p + 2))),
      (∑ i ∈ l, (-1 : ℤ) ^ (i : ℕ) •
        elementaryChain (OrientedSimplex.faceDelete K σ.face o i)) τ = 0 := by
    intro l
    induction l using Finset.induction_on with
    | empty => rfl
    | insert a l ha ih =>
      rw [Finset.sum_insert ha, OrientedChain.add_apply, ih, add_zero]
      change ((-1 : ℤ) ^ (a : ℕ) * (elementaryChain _) τ) = 0
      rw [hall a, mul_zero]
  exact hsum Finset.univ

private theorem cellTerm_eq_zero_of_not_subset {ι : Type u} {K : AbstractSimplicialComplex ι}
    {R : Type v} [Ring R] {p : ℕ} (c : K.LocallyFiniteChain R (p + 1))
    (s : K.RealizationCell (p + 1)) (τ : K.OrientedSimplex p)
    (hnot : ¬ τ.face.1.1 ⊆ s.1.1) : cellTerm c s τ = 0 := by
  dsimp only [cellTerm]
  rw [orientedBoundarySimplex_eq_zero_of_not_subset _ _ hnot, zero_smul]

/-- Oriented simplicial boundary map `∂_p : C_{p+1}(K; R) →ₗ[R] C_p(K; R)` on finitely supported
chains. -/
noncomputable def finiteOrientedBoundary {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (p : ℕ) :
    K.FiniteOrientedChain R (p + 1) →ₗ[R] K.FiniteOrientedChain R p where
  toFun c :=
    let hfin : (OrientedSimplex.face '' Function.support c).Finite := c.finite_support.image _
    { toFun := fun τ ↦
        ∑ s ∈ hfin.toFinset, cellTerm (FiniteOrientedChain.toLocallyFinite K R (p + 1) c) s τ
      map_opposite' := fun {τ τ'} h ↦ by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [cellTerm]
        rw [(orientedBoundarySimplex _).map_opposite h, neg_smul]
      finite_support' := by
        classical
        let facesSet : Set (K.OrientedSimplex p) :=
          ⋃ s ∈ hfin.toFinset, Function.support
            (orientedBoundarySimplex
              ⟨s, (Classical.choice (K.nonempty_orientationChoice (p + 1))) s⟩)
        have hfSet : facesSet.Finite := hfin.toFinset.finite_toSet.biUnion fun s _ ↦
          (orientedBoundarySimplex _).finite_support
        refine hfSet.subset fun τ hτ ↦ ?_
        rw [Function.mem_support] at hτ
        obtain ⟨s, hs, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
        refine Set.mem_biUnion hs ?_
        rw [Function.mem_support]
        intro h0
        dsimp only [cellTerm] at hnz
        rw [h0, zero_smul] at hnz
        exact hnz rfl }
  map_add' c₁ c₂ := by
    classical
    ext τ
    let S₁ := (c₁.finite_support.image OrientedSimplex.face).toFinset
    let S₂ := (c₂.finite_support.image OrientedSimplex.face).toFinset
    let S₁₂ := (((c₁ + c₂).finite_support).image OrientedSimplex.face).toFinset
    let U := S₁₂ ∪ (S₁ ∪ S₂)
    have hexp : ∀ (d : K.FiniteOrientedChain R (p + 1))
        (hd : (d.finite_support.image OrientedSimplex.face).toFinset ⊆ U),
        (∑ s ∈ (d.finite_support.image OrientedSimplex.face).toFinset,
          cellTerm (FiniteOrientedChain.toLocallyFinite K R (p + 1) d) s τ) =
          ∑ s ∈ U, cellTerm (FiniteOrientedChain.toLocallyFinite K R (p + 1) d) s τ := by
      intro d hd
      refine Finset.sum_subset hd fun s _ hnot ↦ ?_
      dsimp only [cellTerm]
      set ωs := (Classical.choice (K.nonempty_orientationChoice (p + 1))) s
      have h0 : d ⟨s, ωs⟩ = 0 := by
        by_contra hnz
        exact hnot ((d.finite_support.image OrientedSimplex.face).mem_toFinset.mpr
          ⟨⟨s, ωs⟩, hnz, rfl⟩)
      change _ • d ⟨s, ωs⟩ = 0
      rw [h0, smul_zero]
    simp only [FiniteOrientedChain.coe_mk, FiniteOrientedChain.add_apply]
    rw [hexp (c₁ + c₂) Finset.subset_union_left,
      hexp c₁ (Finset.subset_union_left.trans Finset.subset_union_right),
      hexp c₂ (Finset.subset_union_right.trans Finset.subset_union_right),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [cellTerm]
    simp [smul_add]
  map_smul' r c := by
    classical
    ext τ
    let S := (c.finite_support.image OrientedSimplex.face).toFinset
    let Sr := ((r • c).finite_support.image OrientedSimplex.face).toFinset
    have hsub : Sr ⊆ S := fun s hs ↦ by
      obtain ⟨σ, hσ, rfl⟩ := ((r • c).finite_support.image OrientedSimplex.face).mem_toFinset.mp hs
      refine (c.finite_support.image OrientedSimplex.face).mem_toFinset.mpr ⟨σ, ?_, rfl⟩
      intro h0; apply hσ; change r * c σ = 0; rw [h0, mul_zero]
    simp only [FiniteOrientedChain.coe_mk, RingHom.id_apply, FiniteOrientedChain.smul_apply]
    change ∑ s ∈ Sr, _ = r * ∑ s ∈ S, _
    rw [Finset.sum_subset hsub]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [cellTerm]
      set ωs := (Classical.choice (K.nonempty_orientationChoice (p + 1))) s
      change ((orientedBoundarySimplex ⟨s, ωs⟩) τ) • (r • c ⟨s, ωs⟩) =
        r • (((orientedBoundarySimplex ⟨s, ωs⟩) τ) • c ⟨s, ωs⟩)
      exact smul_comm _ r _
    · intro s _ hnot
      dsimp only [cellTerm]
      set ωs := (Classical.choice (K.nonempty_orientationChoice (p + 1))) s
      have h0 : (r • c) ⟨s, ωs⟩ = 0 := by
        by_contra hnz
        exact hnot (((r • c).finite_support.image OrientedSimplex.face).mem_toFinset.mpr
          ⟨⟨s, ωs⟩, hnz, rfl⟩)
      change _ • (r • c) ⟨s, ωs⟩ = 0
      rw [h0, smul_zero]

/-- Explicit evaluation of `finiteOrientedBoundary` with respect to any orientation choice `ω`. -/
theorem finiteOrientedBoundary_apply {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] {p : ℕ} (ω : K.OrientationChoice (p + 1))
    (c : K.FiniteOrientedChain R (p + 1)) (τ : K.OrientedSimplex p) :
    finiteOrientedBoundary K R p c τ =
      ∑ s ∈ (c.finite_support.image OrientedSimplex.face).toFinset,
        ((orientedBoundarySimplex ⟨s, ω s⟩) τ) • c ⟨s, ω s⟩ := by
  change ∑ s ∈ (c.finite_support.image OrientedSimplex.face).toFinset,
      cellTerm (FiniteOrientedChain.toLocallyFinite K R (p + 1) c) s τ = _
  exact Finset.sum_congr rfl fun s _ ↦ cellTerm_eq_of_orient _ s (ω s) τ

/-- Locally finite simplicial boundary operator `∂_p : C_{p+1}^{LF}(K; R) →ₗ[R] C_p^{LF}(K; R)`
on a locally finite abstract simplicial complex `K`. -/
noncomputable def locallyFiniteBoundary {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hK : K.IsLocallyFinite) (R : Type v) [Ring R] (p : ℕ) :
    K.LocallyFiniteChain R (p + 1) →ₗ[R] K.LocallyFiniteChain R p where
  toFun c :=
    { toFun := fun τ ↦ ∑ s ∈ (hK.finite_coboundaryCells τ).toFinset, cellTerm c s τ
      map_opposite' := fun {τ τ'} h ↦ by
        have hface : τ'.face = τ.face := h.1.symm
        have hset : (hK.finite_coboundaryCells τ').toFinset =
            (hK.finite_coboundaryCells τ).toFinset := by
          ext s; simp [hface]
        rw [hset, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [cellTerm]
        rw [(orientedBoundarySimplex _).map_opposite h, neg_smul] }
  map_add' c₁ c₂ := by
    ext τ
    change ∑ s ∈ (hK.finite_coboundaryCells τ).toFinset, cellTerm (c₁ + c₂) s τ =
      (∑ s ∈ (hK.finite_coboundaryCells τ).toFinset, cellTerm c₁ s τ) +
        ∑ s ∈ (hK.finite_coboundaryCells τ).toFinset, cellTerm c₂ s τ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [cellTerm]; simp [smul_add]
  map_smul' r c := by
    ext τ
    change ∑ s ∈ (hK.finite_coboundaryCells τ).toFinset, cellTerm (r • c) s τ =
      r * ∑ s ∈ (hK.finite_coboundaryCells τ).toFinset, cellTerm c s τ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [cellTerm]
    set ωs := (Classical.choice (K.nonempty_orientationChoice (p + 1))) s
    change ((orientedBoundarySimplex ⟨s, ωs⟩) τ) • (r • c ⟨s, ωs⟩) =
      r • (((orientedBoundarySimplex ⟨s, ωs⟩) τ) • c ⟨s, ωs⟩)
    exact smul_comm _ r _

/-- Explicit evaluation of `locallyFiniteBoundary` with respect to any orientation choice `ω`. -/
theorem locallyFiniteBoundary_apply {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hK : K.IsLocallyFinite) (R : Type v) [Ring R] {p : ℕ} (ω : K.OrientationChoice (p + 1))
    (c : K.LocallyFiniteChain R (p + 1)) (τ : K.OrientedSimplex p) :
    locallyFiniteBoundary hK R p c τ =
      ∑ s ∈ (hK.finite_coboundaryCells τ).toFinset,
        ((orientedBoundarySimplex ⟨s, ω s⟩) τ) • c ⟨s, ω s⟩ := by
  change ∑ s ∈ (hK.finite_coboundaryCells τ).toFinset, cellTerm c s τ = _
  exact Finset.sum_congr rfl fun s _ ↦ cellTerm_eq_of_orient c s (ω s) τ

/-- On a locally finite complex, `locallyFiniteBoundary` extends `finiteOrientedBoundary`. -/
theorem toLocallyFinite_finiteOrientedBoundary {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hK : K.IsLocallyFinite) (R : Type v) [Ring R] (p : ℕ)
    (c : K.FiniteOrientedChain R (p + 1)) :
    FiniteOrientedChain.toLocallyFinite K R p (finiteOrientedBoundary K R p c) =
      locallyFiniteBoundary hK R p (FiniteOrientedChain.toLocallyFinite K R (p + 1) c) := by
  classical
  ext τ
  let A := (c.finite_support.image OrientedSimplex.face).toFinset
  let B := (hK.finite_coboundaryCells τ).toFinset
  let U := A ∪ B
  change ∑ s ∈ A, cellTerm (FiniteOrientedChain.toLocallyFinite K R (p + 1) c) s τ =
    ∑ s ∈ B, cellTerm (FiniteOrientedChain.toLocallyFinite K R (p + 1) c) s τ
  have hA : ∑ s ∈ A, cellTerm (FiniteOrientedChain.toLocallyFinite K R (p + 1) c) s τ =
      ∑ s ∈ U, cellTerm (FiniteOrientedChain.toLocallyFinite K R (p + 1) c) s τ := by
    refine Finset.sum_subset Finset.subset_union_left fun s _ hnot ↦ ?_
    dsimp only [cellTerm]
    set ωs := (Classical.choice (K.nonempty_orientationChoice (p + 1))) s
    have h0 : c ⟨s, ωs⟩ = 0 := by
      by_contra hnz
      exact hnot ((c.finite_support.image OrientedSimplex.face).mem_toFinset.mpr
        ⟨⟨s, ωs⟩, hnz, rfl⟩)
    change _ • c ⟨s, ωs⟩ = 0; rw [h0, smul_zero]
  have hB : ∑ s ∈ B, cellTerm (FiniteOrientedChain.toLocallyFinite K R (p + 1) c) s τ =
      ∑ s ∈ U, cellTerm (FiniteOrientedChain.toLocallyFinite K R (p + 1) c) s τ := by
    refine Finset.sum_subset Finset.subset_union_right fun s _ hnot ↦ ?_
    refine cellTerm_eq_zero_of_not_subset _ s τ fun hsub ↦ ?_
    exact hnot ((hK.finite_coboundaryCells τ).mem_toFinset.mpr hsub)
  rw [hA, hB]

private theorem zsmul_orientedBoundary_eval {ι : Type u} {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω : K.OrientationChoice (p + 1)) (d : K.OrientedChain (p + 1)) (ρ : K.OrientedSimplex p) :
    (orientedBoundary K p d) ρ =
      ∑ s ∈ (d.finite_support.image OrientedSimplex.face).toFinset,
        ((orientedBoundarySimplex ⟨s, ω s⟩) ρ) * d ⟨s, ω s⟩ := by
  classical
  have hd : (orientedChainEquivFinsupp ω d).sum
      (fun s a ↦ a • elementaryChain (ω.simplex s)) = d :=
    (orientedChainEquivFinsupp ω).left_inv d
  let S := (d.finite_support.image OrientedSimplex.face).toFinset
  have hsupp : (orientedChainEquivFinsupp ω d).support ⊆ S := fun s hs ↦ by
    rw [Finsupp.mem_support_iff] at hs
    refine (d.finite_support.image OrientedSimplex.face).mem_toFinset.mpr ⟨⟨s, ω s⟩, ?_, rfl⟩
    simpa [orientedChainEquivFinsupp_apply, OrientationChoice.simplex_def] using hs
  conv_lhs => rw [← hd]
  rw [Finsupp.sum]
  have heval : ∀ (l : Finset (K.RealizationCell (p + 1))),
      (orientedBoundary K p
        (∑ s ∈ l, (orientedChainEquivFinsupp ω d s) • elementaryChain (ω.simplex s))) ρ =
        ∑ s ∈ l, ((orientedBoundarySimplex ⟨s, ω s⟩) ρ) * d ⟨s, ω s⟩ := by
    intro l
    induction l using Finset.induction_on with
    | empty => simp
    | insert a l ha ih =>
      rw [Finset.sum_insert ha, map_add, OrientedChain.add_apply, ih, Finset.sum_insert ha,
        map_zsmul, orientedBoundary_elementaryChain]
      change (orientedChainEquivFinsupp ω d a) * (orientedBoundarySimplex (ω.simplex a)) ρ + _ = _
      rw [orientedChainEquivFinsupp_apply, OrientationChoice.simplex_def, mul_comm]
  rw [heval, Finset.sum_subset hsupp]
  intro s _ hnot
  rw [Finsupp.notMem_support_iff, orientedChainEquivFinsupp_apply,
    OrientationChoice.simplex_def] at hnot
  rw [hnot, mul_zero]

/-- The locally finite simplicial boundary operator satisfies `∂_p ∘ ∂_{p+1} = 0`. -/
theorem locallyFiniteBoundary_comp_locallyFiniteBoundary {ι : Type u}
    {K : AbstractSimplicialComplex ι}
    (hK : K.IsLocallyFinite) (R : Type v) [Ring R] (p : ℕ) :
    (locallyFiniteBoundary hK R p).comp (locallyFiniteBoundary hK R (p + 1)) = 0 := by
  classical
  ext c ρ
  let ω₁ := Classical.choice (K.nonempty_orientationChoice (p + 1))
  let ω₂ := Classical.choice (K.nonempty_orientationChoice (p + 2))
  let S₁ := (hK.finite_coboundaryCells ρ).toFinset
  change ∑ s ∈ S₁, cellTerm (locallyFiniteBoundary hK R (p + 1) c) s ρ = 0
  obtain ⟨oρ, -⟩ := ρ.exists_ofOrdering
  let v₀ : ι := (oρ 0).1
  have hv₀ : v₀ ∈ ρ.face.1.1 := (oρ 0).2
  have hS₂fin : {t : K.RealizationCell (p + 2) | ρ.face.1.1 ⊆ t.1.1}.Finite := by
    have hinj : Function.Injective (fun t : K.RealizationCell (p + 2) ↦ t.1.1) :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    exact ((hK v₀).preimage hinj.injOn).subset fun t ht ↦ ⟨t.1.2, ht hv₀⟩
  let S₂ := hS₂fin.toFinset
  have hinner : ∀ s ∈ S₁,
      cellTerm (locallyFiniteBoundary hK R (p + 1) c) s ρ =
        ∑ t ∈ S₂, (((orientedBoundarySimplex ⟨s, ω₁ s⟩) ρ) *
          ((orientedBoundarySimplex ⟨t, ω₂ t⟩) ⟨s, ω₁ s⟩)) • c ⟨t, ω₂ t⟩ := by
    intro s hs
    have hρs : ρ.face.1.1 ⊆ s.1.1 := (hK.finite_coboundaryCells ρ).mem_toFinset.mp hs
    rw [cellTerm_eq_of_orient _ s (ω₁ s) ρ]
    change ((orientedBoundarySimplex ⟨s, ω₁ s⟩) ρ) •
      (∑ t ∈ (hK.finite_coboundaryCells ⟨s, ω₁ s⟩).toFinset,
        cellTerm c t ⟨s, ω₁ s⟩) = _
    have hsub : (hK.finite_coboundaryCells ⟨s, ω₁ s⟩).toFinset ⊆ S₂ := fun t ht ↦ by
      have hst := (hK.finite_coboundaryCells ⟨s, ω₁ s⟩).mem_toFinset.mp ht
      exact hS₂fin.mem_toFinset.mpr (hρs.trans hst)
    rw [Finset.sum_subset hsub]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [cellTerm_eq_of_orient c t (ω₂ t), mul_smul]
    · intro t _ hnot
      exact cellTerm_eq_zero_of_not_subset c t ⟨s, ω₁ s⟩ fun hst ↦
        hnot ((hK.finite_coboundaryCells ⟨s, ω₁ s⟩).mem_toFinset.mpr hst)
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [← Finset.sum_smul]
  suffices hzero : (∑ s ∈ S₁,
      ((orientedBoundarySimplex ⟨s, ω₁ s⟩) ρ) *
        ((orientedBoundarySimplex ⟨t, ω₂ t⟩) ⟨s, ω₁ s⟩)) = 0 by
    rw [hzero, zero_smul]
  let d := orientedBoundarySimplex ⟨t, ω₂ t⟩
  have hzero0 : (orientedBoundary K p d) ρ = 0 := by
    rw [orientedBoundary_orientedBoundarySimplex]; rfl
  rw [zsmul_orientedBoundary_eval ω₁ d ρ] at hzero0
  let Sd := (d.finite_support.image OrientedSimplex.face).toFinset
  let U := S₁ ∪ Sd
  have hU1 : ∑ s ∈ S₁, ((orientedBoundarySimplex ⟨s, ω₁ s⟩) ρ) * (d ⟨s, ω₁ s⟩) =
      ∑ s ∈ U, ((orientedBoundarySimplex ⟨s, ω₁ s⟩) ρ) * (d ⟨s, ω₁ s⟩) := by
    refine Finset.sum_subset Finset.subset_union_left fun s _ hnot ↦ ?_
    have hnotρ : ¬ ρ.face.1.1 ⊆ s.1.1 := fun hsub ↦
      hnot ((hK.finite_coboundaryCells ρ).mem_toFinset.mpr hsub)
    rw [orientedBoundarySimplex_eq_zero_of_not_subset _ _ hnotρ, zero_mul]
  have hU2 : ∑ s ∈ Sd, ((orientedBoundarySimplex ⟨s, ω₁ s⟩) ρ) * (d ⟨s, ω₁ s⟩) =
      ∑ s ∈ U, ((orientedBoundarySimplex ⟨s, ω₁ s⟩) ρ) * (d ⟨s, ω₁ s⟩) := by
    refine Finset.sum_subset Finset.subset_union_right fun s _ hnot ↦ ?_
    have h0 : d ⟨s, ω₁ s⟩ = 0 := by
      by_contra hnz
      exact hnot ((d.finite_support.image OrientedSimplex.face).mem_toFinset.mpr
        ⟨⟨s, ω₁ s⟩, hnz, rfl⟩)
    rw [h0, mul_zero]
  rw [hU1, ← hU2]
  exact hzero0

/-- The finitely supported boundary operator satisfies `∂_p ∘ ∂_{p+1} = 0` on any complex `K`. -/
theorem finiteOrientedBoundary_comp_finiteOrientedBoundary {ι : Type u}
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (p : ℕ) :
    (finiteOrientedBoundary K R p).comp (finiteOrientedBoundary K R (p + 1)) = 0 := by
  classical
  ext c ρ
  let ω₁ := Classical.choice (K.nonempty_orientationChoice (p + 1))
  let ω₂ := Classical.choice (K.nonempty_orientationChoice (p + 2))
  let S₂ := (c.finite_support.image OrientedSimplex.face).toFinset
  let d₁ := finiteOrientedBoundary K R (p + 1) c
  let S₁ := (d₁.finite_support.image OrientedSimplex.face).toFinset
  let U₁ := S₁ ∪ Finset.biUnion S₂ fun t ↦
    ((orientedBoundarySimplex ⟨t, ω₂ t⟩).finite_support.image OrientedSimplex.face).toFinset
  change (∑ s ∈ S₁, cellTerm (FiniteOrientedChain.toLocallyFinite K R (p + 1) d₁) s ρ) = 0
  have hU1 : (∑ s ∈ S₁, cellTerm (FiniteOrientedChain.toLocallyFinite K R (p + 1) d₁) s ρ) =
      ∑ s ∈ U₁, ((orientedBoundarySimplex ⟨s, ω₁ s⟩) ρ) •
        (∑ t ∈ S₂, ((orientedBoundarySimplex ⟨t, ω₂ t⟩) ⟨s, ω₁ s⟩) • c ⟨t, ω₂ t⟩) := by
    rw [Finset.sum_subset Finset.subset_union_left]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [cellTerm_eq_of_orient _ s (ω₁ s) ρ]
      rfl
    · intro s _ hnot
      rw [cellTerm_eq_of_orient _ s (ω₁ s) ρ]
      have h0 : d₁ ⟨s, ω₁ s⟩ = 0 := by
        by_contra hnz
        exact hnot ((d₁.finite_support.image OrientedSimplex.face).mem_toFinset.mpr
          ⟨⟨s, ω₁ s⟩, hnz, rfl⟩)
      change _ • d₁ ⟨s, ω₁ s⟩ = 0
      rw [h0, smul_zero]
  rw [hU1]
  trans ∑ s ∈ U₁, ∑ t ∈ S₂, (((orientedBoundarySimplex ⟨s, ω₁ s⟩) ρ) *
    ((orientedBoundarySimplex ⟨t, ω₂ t⟩) ⟨s, ω₁ s⟩)) • c ⟨t, ω₂ t⟩
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ (mul_smul _ _ _).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t htS₂ ↦ ?_
    rw [← Finset.sum_smul]
    suffices hz : (∑ s ∈ U₁, ((orientedBoundarySimplex ⟨s, ω₁ s⟩) ρ) *
        ((orientedBoundarySimplex ⟨t, ω₂ t⟩) ⟨s, ω₁ s⟩)) = 0 by
      rw [hz, zero_smul]
    let d := orientedBoundarySimplex ⟨t, ω₂ t⟩
    have hz0 : (orientedBoundary K p d) ρ = 0 := by
      rw [orientedBoundary_orientedBoundarySimplex]; rfl
    rw [zsmul_orientedBoundary_eval ω₁ d ρ] at hz0
    have hsub : (d.finite_support.image OrientedSimplex.face).toFinset ⊆ U₁ := fun s hs ↦
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, htS₂, hs⟩)
    rw [← Finset.sum_subset hsub]
    · exact hz0
    · intro s _ hnot
      have h0 : d ⟨s, ω₁ s⟩ = 0 := by
        by_contra hnz
        exact hnot ((d.finite_support.image OrientedSimplex.face).mem_toFinset.mpr
          ⟨⟨s, ω₁ s⟩, hnz, rfl⟩)
      rw [h0, mul_zero]

/-- Locally finite simplicial `p`-cycles on a locally finite complex `K`. -/
@[expose]
noncomputable def locallyFiniteCycles {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hK : K.IsLocallyFinite) (R : Type v) [Ring R] :
    (p : ℕ) → Submodule R (K.LocallyFiniteChain R p)
  | 0 => ⊤
  | m + 1 => LinearMap.ker (locallyFiniteBoundary hK R m)

/-- Locally finite simplicial `p`-boundaries on `K`. -/
@[expose]
noncomputable def locallyFiniteBoundaries {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hK : K.IsLocallyFinite) (R : Type v) [Ring R] (p : ℕ) :
    Submodule R (locallyFiniteCycles hK R p) :=
  (LinearMap.range (locallyFiniteBoundary hK R p)).comap (locallyFiniteCycles hK R p).subtype

/-- The `p`-th **locally finite oriented simplicial homology** module `H_p^{LF}(K; R)`. -/
@[expose]
def LocallyFiniteHomology {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hK : K.IsLocallyFinite) (R : Type v) [Ring R] (p : ℕ) : Type (max u v) :=
  (locallyFiniteCycles hK R p) ⧸ (locallyFiniteBoundaries hK R p)

/-- Additive commutative group structure on `LocallyFiniteHomology hK R p`. -/
noncomputable instance instAddCommGroupLocallyFiniteHomology {ι : Type u}
    {K : AbstractSimplicialComplex ι} (hK : K.IsLocallyFinite) (R : Type v) [Ring R] (p : ℕ) :
    AddCommGroup (LocallyFiniteHomology hK R p) :=
  Submodule.Quotient.addCommGroup _

/-- Left `R`-module structure on `LocallyFiniteHomology hK R p`. -/
noncomputable instance instModuleLocallyFiniteHomology {ι : Type u}
    {K : AbstractSimplicialComplex ι} (hK : K.IsLocallyFinite) (R : Type v) [Ring R] (p : ℕ) :
    Module R (LocallyFiniteHomology hK R p) :=
  Submodule.Quotient.module _

/-- Finitely supported simplicial `p`-cycles on `K`. -/
@[expose]
noncomputable def finiteOrientedCycles {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] : (p : ℕ) → Submodule R (K.FiniteOrientedChain R p)
  | 0 => ⊤
  | m + 1 => LinearMap.ker (finiteOrientedBoundary K R m)

/-- Finitely supported simplicial `p`-boundaries on `K`. -/
@[expose]
noncomputable def finiteOrientedBoundaries {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (p : ℕ) : Submodule R (finiteOrientedCycles K R p) :=
  (LinearMap.range (finiteOrientedBoundary K R p)).comap (finiteOrientedCycles K R p).subtype

/-- Finitely supported oriented simplicial homology `H_p(K; R)`. -/
@[expose]
def FiniteOrientedHomology {ι : Type u} (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (p : ℕ) : Type (max u v) :=
  (finiteOrientedCycles K R p) ⧸ (finiteOrientedBoundaries K R p)

/-- Additive commutative group structure on `FiniteOrientedHomology K R p`. -/
noncomputable instance instAddCommGroupFiniteOrientedHomology {ι : Type u}
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (p : ℕ) :
    AddCommGroup (FiniteOrientedHomology K R p) :=
  Submodule.Quotient.addCommGroup _

/-- Left `R`-module structure on `FiniteOrientedHomology K R p`. -/
noncomputable instance instModuleFiniteOrientedHomology {ι : Type u}
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (p : ℕ) :
    Module R (FiniteOrientedHomology K R p) :=
  Submodule.Quotient.module _

end SimplicialBoundary

section SimplicialPushforward

/-- Embedding into `ι` induced by a `SimplexOrdering` of a finite vertex set `s`. -/
@[expose]
noncomputable def embOfOrdering {ι : Type u} {s : Finset ι} {p : ℕ}
    (o : SimplexOrdering s p) : Fin (p + 1) ↪ ι :=
  ⟨fun i ↦ (o i).1, fun _ _ h ↦ o.injective (Subtype.ext h)⟩

/-- Mapping `Finset.univ` along `embOfOrdering o` recovers the underlying vertex finset `s`. -/
theorem univ_map_embOfOrdering {ι : Type u} {s : Finset ι} {p : ℕ}
    (o : SimplexOrdering s p) : Finset.univ.map (embOfOrdering o) = s := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, embOfOrdering]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (o i).2, fun hx ↦
    let ⟨i, hi⟩ := o.surjective ⟨x, hx⟩; ⟨i, congrArg Subtype.val hi⟩⟩

private theorem ofOrdering_eq_ofOrdering_of_val_eq {ι : Type u} (K : AbstractSimplicialComplex ι)
    {p : ℕ} {c₁ c₂ : K.RealizationCell p} {o₁ : SimplexOrdering c₁.1.1 p}
    {o₂ : SimplexOrdering c₂.1.1 p} (hc : c₁ = c₂) (hval : ∀ i, (o₁ i : ι) = (o₂ i : ι)) :
    OrientedSimplex.ofOrdering K c₁ o₁ = OrientedSimplex.ofOrdering K c₂ o₂ := by
  subst hc
  rw [OrientedSimplex.ofOrdering_eq_ofOrdering_iff]
  have ho : o₂ = o₁ := Equiv.ext fun i ↦ Subtype.ext (hval i).symm
  rw [ho]

/-- Expressing `OrientedSimplex.ofOrdering` as `OrientedSimplex.ofMap` along `embOfOrdering`. -/
theorem ofOrdering_eq_ofMap {ι : Type u} (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.1.1 p) :
    OrientedSimplex.ofOrdering K c o =
      OrientedSimplex.ofMap K (embOfOrdering o) (by rw [univ_map_embOfOrdering]; exact c.1.2) :=
  ofOrdering_eq_ofOrdering_of_val_eq K
    (Subtype.ext (Subtype.ext (univ_map_embOfOrdering o).symm)) fun _ ↦ rfl

/-- Push an oriented `p`-simplex forward along an injective map `f : ι₁ → ι₂` preserving faces. -/
noncomputable def OrientedSimplex.mapInjective {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces) {p : ℕ}
    (σ : K₁.OrientedSimplex p) : K₂.OrientedSimplex p :=
  SimplexOrientation.lift
    (fun o ↦ OrientedSimplex.ofMap K₂ ((embOfOrdering o).trans ⟨f, hf⟩) (by
      have hmap : Finset.univ.map ((embOfOrdering o).trans ⟨f, hf⟩) =
          Finset.map ⟨f, hf⟩ σ.face.1.1 := by
        rw [← Finset.map_map, univ_map_embOfOrdering]
      rw [hmap]; exact hMap σ.face.1.1 σ.face.1.2))
    (fun o₁ o₂ heq ↦ by
      have h1 : OrientedSimplex.ofOrdering K₁ σ.face o₁ =
          OrientedSimplex.ofOrdering K₁ σ.face o₂ :=
        (OrientedSimplex.ofOrdering_eq_ofOrdering_iff K₁ σ.face o₁ o₂).mpr heq
      rw [ofOrdering_eq_ofMap, ofOrdering_eq_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff] at h1
      obtain ⟨π, hπ, hcomp⟩ := h1
      rw [OrientedSimplex.ofMap_eq_ofMap_iff]
      exact ⟨π, hπ, funext fun i ↦ congrArg f (congrFun hcomp i)⟩)
    σ.orient

/-- Pushing `OrientedSimplex.ofMap` forward along an injective simplicial map composes the
underlying vertex embedding. -/
theorem mapInjective_ofMap {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces) {p : ℕ}
    (g : Fin (p + 1) ↪ ι₁) (hg : Finset.univ.map g ∈ K₁) :
    OrientedSimplex.mapInjective (K₁ := K₁) (K₂ := K₂) hf hMap (OrientedSimplex.ofMap K₁ g hg) =
      OrientedSimplex.ofMap K₂ (g.trans ⟨f, hf⟩) (by
        rw [← Finset.map_map]; exact hMap _ hg) :=
  (OrientedSimplex.ofMap_eq_ofMap_iff K₂ _ _).mpr ⟨1, Subgroup.one_mem _, rfl⟩

/-- Pushing an oriented simplex forward maps its underlying vertex finset via `Finset.map`. -/
theorem mapInjective_face_val {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces) {p : ℕ}
    (σ : K₁.OrientedSimplex p) :
    (OrientedSimplex.mapInjective (K₁ := K₁) (K₂ := K₂) hf hMap σ).face.1.1 =
      Finset.map ⟨f, hf⟩ σ.face.1.1 := by
  obtain ⟨o, ho⟩ := σ.exists_ofOrdering
  rw [← ho, ofOrdering_eq_ofMap, mapInjective_ofMap, OrientedSimplex.ofMap_face_val,
    OrientedSimplex.ofMap_face_val, Finset.map_map]

private theorem mapInjective_injective {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces) {p : ℕ} :
    Function.Injective (OrientedSimplex.mapInjective (K₁ := K₁) (K₂ := K₂) hf hMap (p := p)) := by
  intro σ₁ σ₂ h
  obtain ⟨o₁, ho₁⟩ := σ₁.exists_ofOrdering
  obtain ⟨o₂, ho₂⟩ := σ₂.exists_ofOrdering
  rw [← ho₁, ← ho₂, ofOrdering_eq_ofMap, ofOrdering_eq_ofMap] at h ⊢
  rw [mapInjective_ofMap, mapInjective_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff] at h
  obtain ⟨π, hπ, hcomp⟩ := h
  rw [OrientedSimplex.ofMap_eq_ofMap_iff]
  exact ⟨π, hπ, funext fun i ↦ hf (congrFun hcomp i)⟩

private theorem mapInjective_opposite {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces) {p : ℕ} (hp : 1 ≤ p)
    (σ : K₁.OrientedSimplex p) :
    OrientedSimplex.mapInjective (K₁ := K₁) (K₂ := K₂) hf hMap (σ.opposite hp) =
      (OrientedSimplex.mapInjective (K₁ := K₁) (K₂ := K₂) hf hMap σ).opposite hp := by
  obtain ⟨o, ho⟩ := σ.exists_ofOrdering
  rw [← ho, ofOrdering_eq_ofMap, OrientedSimplex.opposite_ofMap, mapInjective_ofMap,
    mapInjective_ofMap, OrientedSimplex.opposite_ofMap]
  rfl

/-- Covariant pushforward of locally finite chains along an injective simplicial map, extending by
zero outside the image subcomplex. -/
noncomputable def LocallyFiniteChain.pushforward {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces)
    (R : Type v) [Ring R] (p : ℕ) :
    K₁.LocallyFiniteChain R p →ₗ[R] K₂.LocallyFiniteChain R p where
  toFun c :=
    { toFun := fun τ ↦ by
        classical
        exact if h : ∃ σ : K₁.OrientedSimplex p,
          OrientedSimplex.mapInjective hf hMap σ = τ then c h.choose else 0
      map_opposite' := fun {τ τ'} hopp ↦ by
        classical
        have hp : 1 ≤ p := by
          cases p with
          | zero => exact False.elim (OrientedSimplex.not_isOpposite_zero τ τ' hopp)
          | succ m => omega
        have hτ' : τ' = τ.opposite hp :=
          (OrientedSimplex.isOpposite_iff_eq_opposite hp τ τ').mp hopp
        subst hτ'
        by_cases hex : ∃ σ : K₁.OrientedSimplex p, OrientedSimplex.mapInjective hf hMap σ = τ
        · obtain ⟨σ, rfl⟩ := hex
          have hex1 : ∃ σ' : K₁.OrientedSimplex p,
              OrientedSimplex.mapInjective hf hMap σ' =
                (OrientedSimplex.mapInjective hf hMap σ).opposite hp :=
            ⟨σ.opposite hp, mapInjective_opposite hf hMap hp σ⟩
          have hex0 : ∃ σ' : K₁.OrientedSimplex p,
              OrientedSimplex.mapInjective hf hMap σ' =
                OrientedSimplex.mapInjective hf hMap σ := ⟨σ, rfl⟩
          rw [dite_eq_left_of_eq_true (eq_true hex1), dite_eq_left_of_eq_true (eq_true hex0)]
          have hch1 : hex1.choose = σ.opposite hp :=
            mapInjective_injective hf hMap
              (hex1.choose_spec.trans (mapInjective_opposite hf hMap hp σ).symm)
          have hch0 : hex0.choose = σ := mapInjective_injective hf hMap hex0.choose_spec
          rw [hch1, hch0, c.map_opposite_eq_neg hp]
        · have hex1 : ¬ ∃ σ' : K₁.OrientedSimplex p,
              OrientedSimplex.mapInjective hf hMap σ' = τ.opposite hp := by
            rintro ⟨σ', hσ'⟩
            refine hex ⟨σ'.opposite hp, ?_⟩
            rw [mapInjective_opposite hf hMap hp, hσ', OrientedSimplex.opposite_opposite]
          rw [dite_eq_right_of_eq_false (eq_false hex1),
            dite_eq_right_of_eq_false (eq_false hex), neg_zero] }
  map_add' c₁ c₂ := by
    classical
    ext τ
    change (if h : ∃ σ : K₁.OrientedSimplex p,
        OrientedSimplex.mapInjective hf hMap σ = τ then (c₁ + c₂) h.choose else 0) =
      (if h : ∃ σ : K₁.OrientedSimplex p,
        OrientedSimplex.mapInjective hf hMap σ = τ then c₁ h.choose else 0) +
      (if h : ∃ σ : K₁.OrientedSimplex p,
        OrientedSimplex.mapInjective hf hMap σ = τ then c₂ h.choose else 0)
    split_ifs <;> simp
  map_smul' r c := by
    classical
    ext τ
    change (if h : ∃ σ : K₁.OrientedSimplex p,
        OrientedSimplex.mapInjective hf hMap σ = τ then (r • c) h.choose else 0) =
      r * (if h : ∃ σ : K₁.OrientedSimplex p,
        OrientedSimplex.mapInjective hf hMap σ = τ then c h.choose else 0)
    split_ifs <;> simp

@[simp]
theorem LocallyFiniteChain.pushforward_apply_mapInjective {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces)
    {R : Type v} [Ring R] {p : ℕ}
    (c : K₁.LocallyFiniteChain R p) (σ : K₁.OrientedSimplex p) :
    LocallyFiniteChain.pushforward hf hMap R p c (OrientedSimplex.mapInjective hf hMap σ) =
      c σ := by
  classical
  change (if h : ∃ σ' : K₁.OrientedSimplex p,
      OrientedSimplex.mapInjective hf hMap σ' = OrientedSimplex.mapInjective hf hMap σ
    then c h.choose else 0) = c σ
  have hex : ∃ σ' : K₁.OrientedSimplex p,
      OrientedSimplex.mapInjective hf hMap σ' = OrientedSimplex.mapInjective hf hMap σ :=
    ⟨σ, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex), mapInjective_injective hf hMap hex.choose_spec]

/-- Evaluating `LocallyFiniteChain.pushforward` outside the image of `mapInjective` returns `0`. -/
theorem LocallyFiniteChain.pushforward_apply_of_not_exists {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces)
    {R : Type v} [Ring R] {p : ℕ}
    (c : K₁.LocallyFiniteChain R p) (τ : K₂.OrientedSimplex p)
    (hnot : ¬ ∃ σ : K₁.OrientedSimplex p, OrientedSimplex.mapInjective hf hMap σ = τ) :
    LocallyFiniteChain.pushforward hf hMap R p c τ = 0 := by
  classical
  change (if h : ∃ σ : K₁.OrientedSimplex p,
      OrientedSimplex.mapInjective hf hMap σ = τ then c h.choose else 0) = 0
  exact dite_eq_right_of_eq_false (eq_false hnot)

/-- Pushforward of locally finite chains is independent of the proof arguments `hf` and `hMap`
when the underlying vertex map `f` agrees. -/
theorem LocallyFiniteChain.pushforward_congr {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f₁ f₂ : ι₁ → ι₂} (hfeq : f₁ = f₂)
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hMap₁ : ∀ s ∈ K₁.faces, Finset.map ⟨f₁, hf₁⟩ s ∈ K₂.faces)
    (hMap₂ : ∀ s ∈ K₁.faces, Finset.map ⟨f₂, hf₂⟩ s ∈ K₂.faces)
    (R : Type v) [Ring R] (p : ℕ) (c : K₁.LocallyFiniteChain R p) :
    LocallyFiniteChain.pushforward hf₁ hMap₁ R p c =
      LocallyFiniteChain.pushforward hf₂ hMap₂ R p c := by
  subst hfeq
  rfl

/-- Pushforward of locally finite chains along the identity map is the identity. -/
theorem LocallyFiniteChain.pushforward_id {ι₁ : Type u} (K : AbstractSimplicialComplex ι₁)
    (R : Type v) [Ring R] (p : ℕ) (c : K.LocallyFiniteChain R p) :
    LocallyFiniteChain.pushforward (Function.injective_id)
      (fun s hs ↦ by simpa using hs) R p c = c := by
  ext σ
  have hid : OrientedSimplex.mapInjective (K₁ := K) (K₂ := K) Function.injective_id
      (fun s hs ↦ by simpa using hs) σ = σ := by
    obtain ⟨o, ho⟩ := σ.exists_ofOrdering
    rw [← ho, ofOrdering_eq_ofMap, mapInjective_ofMap]
    rfl
  conv_lhs => rw [← hid]
  rw [LocallyFiniteChain.pushforward_apply_mapInjective]

/-- Pushforward of locally finite chains is functorial under composition of injective simplicial
maps. -/
theorem LocallyFiniteChain.pushforward_comp {ι₁ ι₂ ι₃ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {K₃ : AbstractSimplicialComplex ι₃}
    {f : ι₁ → ι₂} {g : ι₂ → ι₃} (hf : Function.Injective f) (hg : Function.Injective g)
    (hMap₁ : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces)
    (hMap₂ : ∀ s ∈ K₂.faces, Finset.map ⟨g, hg⟩ s ∈ K₃.faces)
    (R : Type v) [Ring R] (p : ℕ) (c : K₁.LocallyFiniteChain R p) :
    LocallyFiniteChain.pushforward hg hMap₂ R p
      (LocallyFiniteChain.pushforward hf hMap₁ R p c) =
      LocallyFiniteChain.pushforward (hg.comp hf)
        (fun s hs ↦ by simpa [Finset.map_map] using hMap₂ _ (hMap₁ s hs)) R p c := by
  classical
  ext τ
  have hmap_comp : ∀ σ : K₁.OrientedSimplex p,
      OrientedSimplex.mapInjective hg hMap₂ (OrientedSimplex.mapInjective hf hMap₁ σ) =
        OrientedSimplex.mapInjective (hg.comp hf)
          (fun s hs ↦ by simpa [Finset.map_map] using hMap₂ _ (hMap₁ s hs)) σ := by
    intro σ
    obtain ⟨o, ho⟩ := σ.exists_ofOrdering
    rw [← ho, ofOrdering_eq_ofMap, mapInjective_ofMap, mapInjective_ofMap, mapInjective_ofMap]
    rfl
  by_cases hex : ∃ σ : K₁.OrientedSimplex p,
      OrientedSimplex.mapInjective (hg.comp hf)
        (fun s hs ↦ by simpa [Finset.map_map] using hMap₂ _ (hMap₁ s hs)) σ = τ
  · obtain ⟨σ, rfl⟩ := hex
    rw [LocallyFiniteChain.pushforward_apply_mapInjective, ← hmap_comp,
      LocallyFiniteChain.pushforward_apply_mapInjective,
      LocallyFiniteChain.pushforward_apply_mapInjective]
  · rw [LocallyFiniteChain.pushforward_apply_of_not_exists _ _ _ _ hex]
    by_cases h₂ : ∃ σ₂ : K₂.OrientedSimplex p, OrientedSimplex.mapInjective hg hMap₂ σ₂ = τ
    · obtain ⟨σ₂, rfl⟩ := h₂
      rw [LocallyFiniteChain.pushforward_apply_mapInjective]
      refine LocallyFiniteChain.pushforward_apply_of_not_exists _ _ _ _ ?_
      rintro ⟨σ₁, rfl⟩
      exact hex ⟨σ₁, (hmap_comp σ₁).symm⟩
    · exact LocallyFiniteChain.pushforward_apply_of_not_exists _ _ _ _ h₂

private theorem elementaryChain_mapInjective_apply {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces) {p : ℕ}
    (α τ : K₁.OrientedSimplex p) :
    (elementaryChain (OrientedSimplex.mapInjective hf hMap α))
        (OrientedSimplex.mapInjective hf hMap τ) =
      (elementaryChain α) τ := by
  rcases eq_or_ne τ α with rfl | hne
  · simp
  · by_cases hopp : α.IsOpposite τ
    · have hp : 1 ≤ p := by
        cases p with
        | zero => exact False.elim (OrientedSimplex.not_isOpposite_zero α τ hopp)
        | succ m => omega
      have hτ : τ = α.opposite hp := (OrientedSimplex.isOpposite_iff_eq_opposite hp α τ).mp hopp
      subst hτ
      rw [mapInjective_opposite hf hMap hp]
      rw [elementaryChain_apply_opposite hp, elementaryChain_apply_opposite hp]
    · have hdiff1 : τ.face ≠ α.face := fun hfeq ↦ hopp ⟨hfeq.symm, hne.symm⟩
      have hdiff2 : (OrientedSimplex.mapInjective hf hMap τ).face ≠
          (OrientedSimplex.mapInjective hf hMap α).face := by
        intro hfeq
        apply hdiff1
        have hv := congrArg (fun c : K₂.RealizationCell p ↦ c.1.1) hfeq
        rw [mapInjective_face_val, mapInjective_face_val] at hv
        exact Subtype.ext (Subtype.ext (Finset.map_injective ⟨f, hf⟩ hv))
      rw [elementaryChain_apply_of_ne_face hdiff1, elementaryChain_apply_of_ne_face hdiff2]

private theorem orientedBoundarySimplex_mapInjective {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces) {p : ℕ}
    (σ : K₁.OrientedSimplex (p + 1)) (τ : K₁.OrientedSimplex p) :
    (orientedBoundarySimplex (OrientedSimplex.mapInjective hf hMap σ))
        (OrientedSimplex.mapInjective hf hMap τ) =
      (orientedBoundarySimplex σ) τ := by
  obtain ⟨o, ho⟩ := σ.exists_ofOrdering
  rw [← ho]
  let g₂ := (embOfOrdering o).trans ⟨f, hf⟩
  have hg₂ : Finset.univ.map g₂ ∈ K₂ := by
    rw [← Finset.map_map, univ_map_embOfOrdering]; exact hMap _ σ.face.1.2
  have hmap_σ : OrientedSimplex.mapInjective hf hMap (OrientedSimplex.ofOrdering K₁ σ.face o) =
      OrientedSimplex.ofMap K₂ g₂ hg₂ := by
    rw [ofOrdering_eq_ofMap, mapInjective_ofMap]
  let c₂ : K₂.RealizationCell (p + 1) := (OrientedSimplex.ofMap K₂ g₂ hg₂).face
  rw [hmap_σ, OrientedSimplex.ofMap_def K₂ g₂ hg₂, orientedBoundarySimplex_ofOrdering,
    orientedBoundarySimplex_ofOrdering, orientedBoundaryOrdering_def, orientedBoundaryOrdering_def]
  have hfd : ∀ i : Fin (p + 2),
      OrientedSimplex.faceDelete K₂ c₂ (SimplexOrdering.ofEmbedding g₂) i =
        OrientedSimplex.mapInjective hf hMap (OrientedSimplex.faceDelete K₁ σ.face o i) := by
    intro i
    have hg₂i : Finset.univ.map ((Fin.succAboveEmb i).trans g₂) ∈ K₂ := by
      have hsub : Finset.univ.map ((Fin.succAboveEmb i).trans g₂) ⊆ Finset.univ.map g₂ := by
        intro x hx
        obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
      exact (K₂.isRelLowerSet_faces hg₂).2 hsub (Finset.univ_nonempty.map)
    rw [OrientedSimplex.faceDelete_ofMap K₂ g₂ hg₂ i hg₂i,
      OrientedSimplex.faceDelete_def, mapInjective_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff]
    refine ⟨1, Subgroup.one_mem _, funext fun _ ↦ rfl⟩
  have hsum : ∀ (l : Finset (Fin (p + 2))),
      (∑ i ∈ l, (-1 : ℤ) ^ (i : ℕ) •
        elementaryChain (OrientedSimplex.faceDelete K₂ c₂
          (SimplexOrdering.ofEmbedding g₂) i))
          (OrientedSimplex.mapInjective hf hMap τ) =
        (∑ i ∈ l, (-1 : ℤ) ^ (i : ℕ) •
          elementaryChain (OrientedSimplex.faceDelete K₁ σ.face o i)) τ := by
    intro l
    induction l using Finset.induction_on with
    | empty => rfl
    | insert a l ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, OrientedChain.add_apply,
        OrientedChain.add_apply, ih]
      congr 1
      rw [hfd a]
      change (-1 : ℤ) ^ (a : ℕ) * _ = (-1 : ℤ) ^ (a : ℕ) * _
      rw [elementaryChain_mapInjective_apply]
  exact hsum Finset.univ

/-- Pushforward of locally finite chains along an injective simplicial map commutes with
`locallyFiniteBoundary`. -/
theorem locallyFiniteBoundary_pushforward {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces)
    (hK₁ : K₁.IsLocallyFinite) (hK₂ : K₂.IsLocallyFinite)
    (R : Type v) [Ring R] (p : ℕ) (c : K₁.LocallyFiniteChain R (p + 1)) :
    locallyFiniteBoundary hK₂ R p (LocallyFiniteChain.pushforward hf hMap R (p + 1) c) =
      LocallyFiniteChain.pushforward hf hMap R p (locallyFiniteBoundary hK₁ R p c) := by
  classical
  ext τ₂
  let ω₁ := Classical.choice (K₁.nonempty_orientationChoice (p + 1))
  let c' := LocallyFiniteChain.pushforward hf hMap R (p + 1) c
  by_cases hexτ : ∃ τ₁ : K₁.OrientedSimplex p, OrientedSimplex.mapInjective hf hMap τ₁ = τ₂
  · obtain ⟨τ₁, rfl⟩ := hexτ
    rw [LocallyFiniteChain.pushforward_apply_mapInjective]
    let cellMap : K₁.RealizationCell (p + 1) → K₂.RealizationCell (p + 1) := fun s ↦
      ⟨⟨Finset.map ⟨f, hf⟩ s.1.1, hMap s.1.1 s.1.2⟩, by simp [s.2]⟩
    have hcellInj : Function.Injective cellMap := fun _ _ h ↦
      Subtype.ext (Subtype.ext (Finset.map_injective ⟨f, hf⟩
        (congrArg (fun z : K₂.RealizationCell (p + 1) ↦ z.1.1) h)))
    let A₁ := (hK₁.finite_coboundaryCells τ₁).toFinset
    let A₂ := (hK₂.finite_coboundaryCells (OrientedSimplex.mapInjective hf hMap τ₁)).toFinset
    change ∑ s₂ ∈ A₂, cellTerm c' s₂ (OrientedSimplex.mapInjective hf hMap τ₁) =
      ∑ s₁ ∈ A₁, cellTerm c s₁ τ₁
    have himgSub : A₁.image cellMap ⊆ A₂ := by
      intro s₂ hs₂
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hs₂
      have hsub₁ := (hK₁.finite_coboundaryCells τ₁).mem_toFinset.mp hs₁
      refine (hK₂.finite_coboundaryCells _).mem_toFinset.mpr ?_
      rw [mapInjective_face_val]
      exact Finset.map_subset_map.mpr hsub₁
    rw [← Finset.sum_subset himgSub]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ hcellInj h]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      let σ₁ : K₁.OrientedSimplex (p + 1) := ⟨s₁, ω₁ s₁⟩
      have hσ₂face : (OrientedSimplex.mapInjective hf hMap σ₁).face = cellMap s₁ :=
        Subtype.ext (Subtype.ext (mapInjective_face_val hf hMap σ₁))
      rw [cellTerm_eq_of_orient c' (cellMap s₁)
          (hσ₂face ▸ (OrientedSimplex.mapInjective hf hMap σ₁).orient),
        cellTerm_eq_of_orient c s₁ (ω₁ s₁)]
      have hσ₂eq : ∀ (x : K₂.OrientedSimplex (p + 1)) (hx : x.face = cellMap s₁),
          (⟨cellMap s₁, hx ▸ x.orient⟩ : K₂.OrientedSimplex (p + 1)) = x := by
        rintro ⟨a, b⟩ hx; dsimp only at hx; subst hx; rfl
      rw [hσ₂eq _ hσ₂face]
      change ((orientedBoundarySimplex (OrientedSimplex.mapInjective hf hMap σ₁))
          (OrientedSimplex.mapInjective hf hMap τ₁)) •
        c' (OrientedSimplex.mapInjective hf hMap σ₁) = _
      rw [orientedBoundarySimplex_mapInjective, LocallyFiniteChain.pushforward_apply_mapInjective]
    · intro s₂ hs₂A₂ hnot
      dsimp only [cellTerm]
      set ω₂s := (Classical.choice (K₂.nonempty_orientationChoice (p + 1))) s₂
      have hnot_pre : ¬ ∃ σ₁ : K₁.OrientedSimplex (p + 1),
          OrientedSimplex.mapInjective hf hMap σ₁ = ⟨s₂, ω₂s⟩ := by
        rintro ⟨σ₁, hσ₁⟩
        apply hnot
        refine Finset.mem_image.mpr ⟨σ₁.face, ?_, ?_⟩
        · refine (hK₁.finite_coboundaryCells τ₁).mem_toFinset.mpr ?_
          have hsub₂ : (OrientedSimplex.mapInjective hf hMap τ₁).face.1.1 ⊆ s₂.1.1 :=
            (hK₂.finite_coboundaryCells _).mem_toFinset.mp hs₂A₂
          have hval : s₂.1.1 = Finset.map ⟨f, hf⟩ σ₁.face.1.1 := by
            have := congrArg (fun z : K₂.OrientedSimplex (p + 1) ↦ z.face.1.1) hσ₁
            simpa [mapInjective_face_val] using this.symm
          rw [hval, mapInjective_face_val, Finset.map_subset_map] at hsub₂
          exact hsub₂
        · apply Subtype.ext; apply Subtype.ext
          have := congrArg (fun z : K₂.OrientedSimplex (p + 1) ↦ z.face.1.1) hσ₁
          simpa [cellMap, mapInjective_face_val] using this
      have h0 : c' ⟨s₂, ω₂s⟩ = 0 :=
        LocallyFiniteChain.pushforward_apply_of_not_exists hf hMap c ⟨s₂, ω₂s⟩ hnot_pre
      change _ • c' ⟨s₂, ω₂s⟩ = 0
      rw [h0, smul_zero]
  · rw [LocallyFiniteChain.pushforward_apply_of_not_exists hf hMap _ τ₂ hexτ]
    change ∑ s₂ ∈ (hK₂.finite_coboundaryCells τ₂).toFinset, cellTerm c' s₂ τ₂ = 0
    refine Finset.sum_eq_zero fun s₂ hs₂ ↦ ?_
    dsimp only [cellTerm]
    set ω₂s := (Classical.choice (K₂.nonempty_orientationChoice (p + 1))) s₂
    have hnot_pre : ¬ ∃ σ₁ : K₁.OrientedSimplex (p + 1),
        OrientedSimplex.mapInjective hf hMap σ₁ = ⟨s₂, ω₂s⟩ := by
      rintro ⟨σ₁, hσ₁⟩
      have hsub₂ : τ₂.face.1.1 ⊆ s₂.1.1 :=
        (hK₂.finite_coboundaryCells τ₂).mem_toFinset.mp hs₂
      have hs₂val : s₂.1.1 = Finset.map ⟨f, hf⟩ σ₁.face.1.1 := by
        have := congrArg (fun z : K₂.OrientedSimplex (p + 1) ↦ z.face.1.1) hσ₁
        simpa [mapInjective_face_val] using this.symm
      rw [hs₂val] at hsub₂
      obtain ⟨o₂, ho₂⟩ := τ₂.exists_ofOrdering
      have hpre : ∀ i : Fin (p + 1), ∃ x : ι₁, f x = (o₂ i).1 := fun i ↦ by
        obtain ⟨x, -, hx⟩ := Finset.mem_map.mp (hsub₂ (o₂ i).2)
        exact ⟨x, hx⟩
      choose g₁ hg₁ using hpre
      have hg₁inj : Function.Injective g₁ := fun i j hij ↦
        o₂.injective (Subtype.ext (by rw [← hg₁ i, ← hg₁ j, hij]))
      have hg₁mem : Finset.univ.map ⟨g₁, hg₁inj⟩ ∈ K₁.faces := by
        have hsubσ₁ : Finset.univ.map ⟨g₁, hg₁inj⟩ ⊆ σ₁.face.1.1 := by
          intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
          have hmem : f (g₁ i) ∈ Finset.map ⟨f, hf⟩ σ₁.face.1.1 := by
            rw [hg₁]; exact hsub₂ (o₂ i).2
          simpa [Finset.mem_map, hf.eq_iff] using hmem
        exact (K₁.isRelLowerSet_faces σ₁.face.1.2).2 hsubσ₁ (Finset.univ_nonempty.map)
      refine hexτ ⟨OrientedSimplex.ofMap K₁ ⟨g₁, hg₁inj⟩ hg₁mem, ?_⟩
      rw [mapInjective_ofMap, ← ho₂, ofOrdering_eq_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff]
      exact ⟨1, Subgroup.one_mem _, funext hg₁⟩
    have h0 : c' ⟨s₂, ω₂s⟩ = 0 :=
      LocallyFiniteChain.pushforward_apply_of_not_exists hf hMap c ⟨s₂, ω₂s⟩ hnot_pre
    change _ • c' ⟨s₂, ω₂s⟩ = 0
    rw [h0, smul_zero]

/-- Induced `R`-linear map on locally finite homology along an injective simplicial map. -/
@[expose]
noncomputable def LocallyFiniteHomology.mapInjective {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces)
    (hK₁ : K₁.IsLocallyFinite) (hK₂ : K₂.IsLocallyFinite)
    (R : Type v) [Ring R] (p : ℕ) :
    LocallyFiniteHomology hK₁ R p →ₗ[R] LocallyFiniteHomology hK₂ R p :=
  Submodule.mapQ (locallyFiniteBoundaries hK₁ R p) (locallyFiniteBoundaries hK₂ R p)
    (LinearMap.restrict (LocallyFiniteChain.pushforward hf hMap R p) fun c hc ↦ by
      cases p with
      | zero => trivial
      | succ m =>
        change locallyFiniteBoundary hK₂ R m
          (LocallyFiniteChain.pushforward hf hMap R (m + 1) c) = 0
        rw [locallyFiniteBoundary_pushforward hf hMap hK₁ hK₂ R m c]
        have hc0 : locallyFiniteBoundary hK₁ R m c = 0 := hc
        rw [hc0, map_zero])
    (by
      rintro ⟨c, hc⟩ hd
      simp only [locallyFiniteBoundaries, Submodule.mem_comap, Submodule.coe_subtype,
        LinearMap.mem_range] at hd ⊢
      obtain ⟨w, rfl⟩ := hd
      exact ⟨LocallyFiniteChain.pushforward hf hMap R (p + 1) w,
        locallyFiniteBoundary_pushforward hf hMap hK₁ hK₂ R p w⟩)

/-- Action of `LocallyFiniteHomology.mapInjective` on a quotient homology class. -/
theorem LocallyFiniteHomology.mapInjective_mk {ι₁ ι₂ : Type u}
    {K₁ : AbstractSimplicialComplex ι₁} {K₂ : AbstractSimplicialComplex ι₂}
    {f : ι₁ → ι₂} (hf : Function.Injective f)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨f, hf⟩ s ∈ K₂.faces)
    (hK₁ : K₁.IsLocallyFinite) (hK₂ : K₂.IsLocallyFinite)
    (R : Type v) [Ring R] (p : ℕ) (c : locallyFiniteCycles hK₁ R p)
    (hc : LocallyFiniteChain.pushforward hf hMap R p c.1 ∈ locallyFiniteCycles hK₂ R p) :
    LocallyFiniteHomology.mapInjective hf hMap hK₁ hK₂ R p
        (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk ⟨LocallyFiniteChain.pushforward hf hMap R p c.1, hc⟩ :=
  rfl

end SimplicialPushforward

section EquivariantAction

variable {G : Type*} [Group G] {ι : Type u} {K : AbstractSimplicialComplex ι} [MulAction G ι]

/-- A simplicial `G`-action on `K` equips `LocallyFiniteHomology hK R p` with a canonical left
`MonoidAlgebra R G`-module structure. -/
@[expose, instance_reducible]
noncomputable def locallyFiniteHomologyModuleMonoidAlgebra
    (hAct : ∀ (g : G), ∀ s ∈ K.faces, Finset.map ⟨(g • ·), MulAction.injective g⟩ s ∈ K.faces)
    (hK : K.IsLocallyFinite) (R : Type v) [CommRing R] (p : ℕ) :
    Module (MonoidAlgebra R G) (LocallyFiniteHomology hK R p) :=
  Module.compHom (LocallyFiniteHomology hK R p)
    (MonoidAlgebra.lift R (Module.End R (LocallyFiniteHomology hK R p)) G
      { toFun := fun g ↦ LocallyFiniteHomology.mapInjective (MulAction.injective g) (hAct g)
          hK hK R p
        map_one' := by
          change Submodule.mapQ _ _ _ _ = LinearMap.id
          rw [← Submodule.mapQ_id]
          congr 1
          refine LinearMap.ext fun ⟨c, _⟩ ↦ Subtype.ext ?_
          change LocallyFiniteChain.pushforward (MulAction.injective (1 : G))
            (hAct 1) R p c = c
          have h1eq : ((1 : G) • · : ι → ι) = id := funext (one_smul G)
          rw [LocallyFiniteChain.pushforward_congr h1eq
            (MulAction.injective (1 : G)) Function.injective_id (hAct 1)
            (fun s hs ↦ by simpa using hs), LocallyFiniteChain.pushforward_id]
        map_mul' := fun g₁ g₂ ↦ by
          change Submodule.mapQ _ _ _ _ =
            (Submodule.mapQ _ _ _ _).comp (Submodule.mapQ _ _ _ _)
          rw [← Submodule.mapQ_comp]
          congr 1
          refine LinearMap.ext fun ⟨c, _⟩ ↦ Subtype.ext ?_
          change LocallyFiniteChain.pushforward (MulAction.injective (g₁ * g₂))
              (hAct (g₁ * g₂)) R p c =
            LocallyFiniteChain.pushforward (MulAction.injective g₁) (hAct g₁) R p
              (LocallyFiniteChain.pushforward (MulAction.injective g₂) (hAct g₂) R p c)
          rw [LocallyFiniteChain.pushforward_comp (MulAction.injective g₂)
            (MulAction.injective g₁) (hAct g₂) (hAct g₁)]
          exact LocallyFiniteChain.pushforward_congr (funext fun y ↦ mul_smul g₁ g₂ y)
            (MulAction.injective (g₁ * g₂))
            ((MulAction.injective g₁).comp (MulAction.injective g₂))
            (hAct (g₁ * g₂)) _ R p c }).toRingHom

/-- Scalar action of a single group-algebra element `MonoidAlgebra.single g r` on locally finite
homology. -/
theorem locallyFiniteHomologyModuleMonoidAlgebra_single_smul
    (hAct : ∀ (g : G), ∀ s ∈ K.faces, Finset.map ⟨(g • ·), MulAction.injective g⟩ s ∈ K.faces)
    (hK : K.IsLocallyFinite) (R : Type v) [CommRing R] (p : ℕ) (g : G) (r : R)
    (x : LocallyFiniteHomology hK R p) :
    let _ := locallyFiniteHomologyModuleMonoidAlgebra hAct hK R p
    (MonoidAlgebra.single g r : MonoidAlgebra R G) • x =
      r • LocallyFiniteHomology.mapInjective (MulAction.injective g) (hAct g) hK hK R p x := by
  let _ := locallyFiniteHomologyModuleMonoidAlgebra hAct hK R p
  change (MonoidAlgebra.lift R (Module.End R (LocallyFiniteHomology hK R p)) G _)
      (MonoidAlgebra.single g r) x = _
  rw [MonoidAlgebra.lift_single]; rfl

end EquivariantAction

end AbstractSimplicialComplex
