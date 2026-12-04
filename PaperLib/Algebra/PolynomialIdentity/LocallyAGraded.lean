module

public import PaperLib.Algebra.PolynomialIdentity.Defs.Variety
public import PaperLib.Algebra.PolynomialIdentity.StandardIdentity
public import PaperLib.RepresentationTheory.Quiver.AuxiliaryQuiver
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Combinatorics.Quiver.Line
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic

import PaperLib.Algebra.PolynomialIdentity.AmitsurLevitzki

/-!
# Locally A-Graded Algebras and the Standard Identity $S_{2n^2 - n + 1} = 0$

This module formalizes **locally A-graded algebras** of size `n` over an arbitrary commutative
ring `R`, proves closure under algebra isomorphisms, homogeneous subalgebras, and homogeneous
two-sided quotients, establishes canonical matrix and quiver path-algebra families, and proves via
sign-reversing involutions that every locally A-graded algebra of size `n` satisfies
$S_{2n^2 - n + 1} = 0$ and is therefore a `PI`-algebra.

## Main declarations

- `Algebra.LocallyAGradedBasis`, `Algebra.IsLocallyAGraded`, `Algebra.isLocallyAGraded_iff`,
  `Algebra.LocallyAGradedBasis.gradedPiece`, `Algebra.LocallyAGradedBasis.iSup_gradedPiece_eq_top`,
  `Algebra.LocallyAGradedBasis.iSupIndep_gradedPiece`.
- `Algebra.LocallyAGradedBasis.map`, `AlgEquiv.isLocallyAGraded_iff`,
  `Algebra.LocallyAGradedBasis.subalgebra`, `Algebra.IsLocallyAGraded.subalgebra`,
  `Algebra.LocallyAGradedBasis.quotient`, `Algebra.IsLocallyAGraded.quotient`.
- `Algebra.LocallyAGradedBasis.commute_basis_of_diag`,
  `Algebra.LocallyAGradedBasis.prod_map_basis_eq_zero_or_basis`,
  `Algebra.LocallyAGradedBasis.standardIdentity_eq_zero_of_two_diag`,
  `Algebra.LocallyAGradedBasis.standardIdentity_eq_zero_of_three_offDiag`,
  `Algebra.IsLocallyAGraded.standardIdentity_eq_zero`,
  `Algebra.IsLocallyAGraded.satisfiesPoly_standardPoly`, `Algebra.IsLocallyAGraded.isPI`,
  `Algebra.IsLocallyAGraded.mul_comm_of_one`, `Algebra.IsLocallyAGraded.commRingOfOne`,
  `Algebra.isLocallyAGraded_self_one`, `Algebra.isLocallyAGraded_one_sharp`.
- `Matrix.locallyAGradedBasis`, `Matrix.isLocallyAGraded`,
  `Matrix.isLocallyAGraded_blockTriangularSubalgebra`,
  `Algebra.LocallyAGradedBasis.pathAlgebra`, `Algebra.isLocallyAGraded_pathAlgebra`,
  `Algebra.isLocallyAGraded_pathAlgebra_lineQuiver`,
  `Algebra.isLocallyAGraded_pathAlgebra_cyclicQuiver`,
  `Algebra.isLocallyAGraded_pathAlgebra_quotient`, `Algebra.not_isPI_freeAlgebra_fin_two`,
  `Algebra.not_isLocallyAGraded_freeAlgebra_fin_two`.
-/

public section

universe u v w

/-! ### 1. Locally A-Graded Bases and Graded Pieces -/

namespace Algebra

/-- A locally `A`-graded basis of size `n` on an associative `R`-algebra `A`: a support set
`support ⊆ ℤ × Fin n × Fin n` and an `R`-basis `{e_{i,j}^{(d)}}_{(d, i, j) ∈ support}` of `A`
multiplying by $e_{i,j}^{(d_1)} e_{k,l}^{(d_2)} = \delta_{j,k} e_{i,l}^{(d_1 + d_2)}$ whenever
$(d_1 + d_2, i, l) \in \mathrm{support}$ and $0$ otherwise. -/
structure LocallyAGradedBasis (R : Type u) (A : Type v) (n : ℕ)
    [CommRing R] [Ring A] [Algebra R A] where
  /-- Triples `(d, i, j)` indexing nonzero homogeneous pieces $A_{i,j}^{(d)}$. -/
  support : Set (ℤ × Fin n × Fin n)
  /-- Homogeneous `R`-basis of `A` indexed by `support`. -/
  basis : Module.Basis support R A
  /-- Multiplication of composable basis elements whose sum triple lies in `support`. -/
  mul_basis_of_mem : ∀ (a b : support), a.1.2.2 = b.1.2.1 →
    ∀ (h : (a.1.1 + b.1.1, a.1.2.1, b.1.2.2) ∈ support),
      basis a * basis b = basis ⟨(a.1.1 + b.1.1, a.1.2.1, b.1.2.2), h⟩
  /-- Vanishing of basis products that are non-composable or leave `support`. -/
  mul_basis_eq_zero : ∀ (a b : support),
    ¬ (a.1.2.2 = b.1.2.1 ∧ (a.1.1 + b.1.1, a.1.2.1, b.1.2.2) ∈ support) →
      basis a * basis b = 0

/-- An associative `R`-algebra `A` is **locally `A`-graded** of size `n` if it admits a
`LocallyAGradedBasis R A n`. -/
@[expose] def IsLocallyAGraded (R : Type u) (A : Type v) (n : ℕ)
    [CommRing R] [Ring A] [Algebra R A] : Prop :=
  Nonempty (LocallyAGradedBasis R A n)

section Basic

variable {R : Type u} {A : Type v} {n : ℕ} [CommRing R] [Ring A] [Algebra R A]

/-- Definitional unfolding of `Algebra.IsLocallyAGraded`. -/
theorem isLocallyAGraded_def :
    IsLocallyAGraded R A n = Nonempty (LocallyAGradedBasis R A n) := rfl

/-- Characterization of `Algebra.IsLocallyAGraded` via existence of a `LocallyAGradedBasis`. -/
@[grind =] theorem isLocallyAGraded_iff :
    IsLocallyAGraded R A n ↔ Nonempty (LocallyAGradedBasis R A n) := Iff.rfl

/-- A `LocallyAGradedBasis` witnesses `Algebra.IsLocallyAGraded`. -/
theorem LocallyAGradedBasis.isLocallyAGraded (B : LocallyAGradedBasis R A n) :
    IsLocallyAGraded R A n := ⟨B⟩

namespace LocallyAGradedBasis

variable (B : LocallyAGradedBasis R A n)

/-- Basis elements with mismatched inner corners multiply to `0`. -/
theorem mul_basis_of_ne {a b : B.support} (h : a.1.2.2 ≠ b.1.2.1) : B.basis a * B.basis b = 0 :=
  B.mul_basis_eq_zero a b fun hc ↦ h hc.1

/-- Basis elements whose target triple falls outside `B.support` multiply to `0`. -/
theorem mul_basis_of_not_mem {a b : B.support}
    (h : (a.1.1 + b.1.1, a.1.2.1, b.1.2.2) ∉ B.support) : B.basis a * B.basis b = 0 :=
  B.mul_basis_eq_zero a b fun hc ↦ h hc.2

/-- Dependent-conditional form of the basis multiplication rule. -/
theorem mul_basis_eq_dite (a b : B.support)
    [Decidable (a.1.2.2 = b.1.2.1 ∧ (a.1.1 + b.1.1, a.1.2.1, b.1.2.2) ∈ B.support)] :
    B.basis a * B.basis b =
      if h : a.1.2.2 = b.1.2.1 ∧ (a.1.1 + b.1.1, a.1.2.1, b.1.2.2) ∈ B.support then
        B.basis ⟨(a.1.1 + b.1.1, a.1.2.1, b.1.2.2), h.2⟩ else 0 := by
  by_cases h : a.1.2.2 = b.1.2.1 ∧ (a.1.1 + b.1.1, a.1.2.1, b.1.2.2) ∈ B.support
  · rw [dite_eq_left h]; exact B.mul_basis_of_mem a b h.1 h.2
  · rw [dite_eq_right h]; exact B.mul_basis_eq_zero a b h

private lemma sum_support_repr (x : A) :
    ∑ a ∈ (B.basis.repr x).support, (B.basis.repr x a) • B.basis a = x := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using B.basis.linearCombination_repr x

/-- The homogeneous `(d, i, j)`-graded piece $A_{i,j}^{(d)}$ of `A` attached to `B`. -/
@[expose] def gradedPiece (d : ℤ) (i j : Fin n) : Submodule R A :=
  Submodule.span R {x : A | ∃ h : (d, i, j) ∈ B.support, x = B.basis ⟨(d, i, j), h⟩}

/-- Definitional unfolding of `Algebra.LocallyAGradedBasis.gradedPiece`. -/
theorem gradedPiece_def (d : ℤ) (i j : Fin n) :
    B.gradedPiece d i j =
      Submodule.span R {x : A | ∃ h : (d, i, j) ∈ B.support, x = B.basis ⟨(d, i, j), h⟩} := rfl

/-- On `(d, i, j) ∈ B.support`, `B.gradedPiece d i j` is spanned by `B.basis ⟨(d, i, j), h⟩`. -/
theorem gradedPiece_of_mem {d : ℤ} {i j : Fin n} (h : (d, i, j) ∈ B.support) :
    B.gradedPiece d i j = Submodule.span R {B.basis ⟨(d, i, j), h⟩} := by
  rw [gradedPiece_def]; congr 1; ext x; simp [h]

/-- Outside `B.support`, `B.gradedPiece d i j` is `⊥`. -/
theorem gradedPiece_of_not_mem {d : ℤ} {i j : Fin n} (h : (d, i, j) ∉ B.support) :
    B.gradedPiece d i j = ⊥ := by
  rw [gradedPiece_def, show {x : A | ∃ hm : (d, i, j) ∈ B.support,
    x = B.basis ⟨(d, i, j), hm⟩} = ∅ from by ext x; simp [h], Submodule.span_empty]

/-- Every homogeneous basis element belongs to its own graded piece. -/
theorem basis_mem_gradedPiece (a : B.support) :
    B.basis a ∈ B.gradedPiece a.1.1 a.1.2.1 a.1.2.2 :=
  Submodule.subset_span ⟨a.2, rfl⟩

/-- Composable graded pieces multiply into the summed-degree outer corner piece. -/
theorem mul_mem_gradedPiece {d₁ d₂ : ℤ} {i j l : Fin n} {x y : A}
    (hx : x ∈ B.gradedPiece d₁ i j) (hy : y ∈ B.gradedPiece d₂ j l) :
    x * y ∈ B.gradedPiece (d₁ + d₂) i l := by
  by_cases h₁ : (d₁, i, j) ∈ B.support
  · by_cases h₂ : (d₂, j, l) ∈ B.support
    · rw [B.gradedPiece_of_mem h₁, Submodule.mem_span_singleton] at hx
      rw [B.gradedPiece_of_mem h₂, Submodule.mem_span_singleton] at hy
      obtain ⟨r₁, rfl⟩ := hx; obtain ⟨r₂, rfl⟩ := hy
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
      by_cases hm : (d₁ + d₂, i, l) ∈ B.support
      · rw [B.mul_basis_of_mem ⟨(d₁, i, j), h₁⟩ ⟨(d₂, j, l), h₂⟩ rfl hm]
        exact B.basis_mem_gradedPiece ⟨(d₁ + d₂, i, l), hm⟩
      · rw [B.mul_basis_of_not_mem hm]; exact Submodule.zero_mem _
    · rw [B.gradedPiece_of_not_mem h₂, Submodule.mem_bot] at hy; simp [hy]
  · rw [B.gradedPiece_of_not_mem h₁, Submodule.mem_bot] at hx; simp [hx]

/-- Non-composable graded pieces annihilate each other under multiplication. -/
theorem mul_eq_zero_of_mem_gradedPiece_ne {d₁ d₂ : ℤ} {i j k l : Fin n} (hjk : j ≠ k) {x y : A}
    (hx : x ∈ B.gradedPiece d₁ i j) (hy : y ∈ B.gradedPiece d₂ k l) : x * y = 0 := by
  by_cases h₁ : (d₁, i, j) ∈ B.support
  · by_cases h₂ : (d₂, k, l) ∈ B.support
    · rw [B.gradedPiece_of_mem h₁, Submodule.mem_span_singleton] at hx
      rw [B.gradedPiece_of_mem h₂, Submodule.mem_span_singleton] at hy
      obtain ⟨r₁, rfl⟩ := hx; obtain ⟨r₂, rfl⟩ := hy
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        B.mul_basis_of_ne (a := ⟨(d₁, i, j), h₁⟩) (b := ⟨(d₂, k, l), h₂⟩) hjk]; simp
    · rw [B.gradedPiece_of_not_mem h₂, Submodule.mem_bot] at hy; simp [hy]
  · rw [B.gradedPiece_of_not_mem h₁, Submodule.mem_bot] at hx; simp [hx]

/-- The graded pieces `B.gradedPiece d i j` span the entire algebra `A`. -/
theorem iSup_gradedPiece_eq_top :
    ⨆ p : ℤ × Fin n × Fin n, B.gradedPiece p.1 p.2.1 p.2.2 = ⊤ :=
  le_antisymm le_top <| by
    rw [← B.basis.span_eq, Submodule.span_le]; rintro _ ⟨a, rfl⟩
    exact le_iSup (fun p : ℤ × Fin n × Fin n ↦ B.gradedPiece p.1 p.2.1 p.2.2) a.1
      (B.basis_mem_gradedPiece a)

/-- The graded pieces `B.gradedPiece d i j` are `iSupIndep` (internal direct sum). -/
theorem iSupIndep_gradedPiece :
    iSupIndep (fun p : ℤ × Fin n × Fin n ↦ B.gradedPiece p.1 p.2.1 p.2.2) := by
  rw [iSupIndep_def]; intro p; rw [Submodule.disjoint_def]; intro x hxp hxne
  apply B.basis.repr.injective; ext a; simp only [map_zero, Finsupp.zero_apply]
  have hker : ∀ q : ℤ × Fin n × Fin n, q ≠ a.1 → B.gradedPiece q.1 q.2.1 q.2.2 ≤
      LinearMap.ker ((Finsupp.lapply a).comp B.basis.repr.toLinearMap) := fun q hqa ↦ by
    rw [gradedPiece_def, Submodule.span_le]; rintro _ ⟨hq, rfl⟩
    change B.basis.repr (B.basis ⟨q, hq⟩) a = 0
    rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    exact fun hEq ↦ hqa (congrArg Subtype.val hEq).symm
  by_cases hap : a.1 = p
  · exact (iSup₂_le fun q hqp ↦ hker q (hap.symm ▸ hqp)) hxne
  · exact hker p (Ne.symm hap) hxp

end LocallyAGradedBasis

end Basic

/-! ### 2. Algebra Isomorphisms, Homogeneous Subalgebras, and Quotients -/

section Permanence

variable {R : Type u} {A : Type v} {C : Type w} {n : ℕ}
  [CommRing R] [Ring A] [Algebra R A] [Ring C] [Algebra R C]

/-- Pushforward of a `LocallyAGradedBasis` along an `R`-algebra isomorphism `e : A ≃ₐ[R] C`. -/
@[expose] noncomputable def LocallyAGradedBasis.map (B : LocallyAGradedBasis R A n)
    (e : A ≃ₐ[R] C) : LocallyAGradedBasis R C n where
  support := B.support
  basis := B.basis.map e.toLinearEquiv
  mul_basis_of_mem a b hab hmem := by
    simp only [Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, ← map_mul]
    exact congrArg e (B.mul_basis_of_mem a b hab hmem)
  mul_basis_eq_zero a b h := by
    simp only [Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, ← map_mul]
    rw [B.mul_basis_eq_zero a b h, map_zero]

/-- `LocallyAGradedBasis.map` preserves `support`. -/
theorem LocallyAGradedBasis.map_support (B : LocallyAGradedBasis R A n) (e : A ≃ₐ[R] C) :
    (B.map e).support = B.support := rfl

/-- `LocallyAGradedBasis.map` applies `e` to each basis element. -/
@[simp] theorem LocallyAGradedBasis.map_basis (B : LocallyAGradedBasis R A n) (e : A ≃ₐ[R] C)
    (a : B.support) : (B.map e).basis a = e (B.basis a) := rfl

private theorem repr_eq_zero_of_mem_span_basis_image (B : LocallyAGradedBasis R A n)
    (T : Set B.support) {x : A} (hx : x ∈ Submodule.span R (B.basis '' T)) {a : B.support}
    (ha : a ∉ T) : B.basis.repr x a = 0 := by
  induction hx using Submodule.span_induction with
  | mem _ hy => obtain ⟨_, ht, rfl⟩ := hy; rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
                exact fun h ↦ ha (h ▸ ht)
  | zero => simp
  | add _ _ _ _ h1 h2 => simp [h1, h2]
  | smul _ _ _ h1 => simp [h1]

/-- A subalgebra `S : Subalgebra R A` spanned as an `R`-module by `B.basis '' T` inherits a
`LocallyAGradedBasis R S n`. -/
noncomputable def LocallyAGradedBasis.subalgebra (B : LocallyAGradedBasis R A n)
    (S : Subalgebra R A) (T : Set B.support)
    (hS : Subalgebra.toSubmodule S = Submodule.span R (B.basis '' T)) :
    LocallyAGradedBasis R S n := by
  let S' : Set (ℤ × Fin n × Fin n) := Subtype.val '' T
  have hmemS : ∀ a : S', ∃ ha : a.1 ∈ B.support, ⟨a.1, ha⟩ ∈ T := by
    rintro ⟨_, a, haT, rfl⟩; exact ⟨a.2, haT⟩
  have hvec : ∀ a : S', B.basis ⟨a.1, (hmemS a).1⟩ ∈ S := fun a ↦ by
    change B.basis ⟨a.1, (hmemS a).1⟩ ∈ Subalgebra.toSubmodule S
    rw [hS]; exact Submodule.subset_span ⟨⟨a.1, (hmemS a).1⟩, (hmemS a).2, rfl⟩
  let v : S' → S := fun a ↦ ⟨B.basis ⟨a.1, (hmemS a).1⟩, hvec a⟩
  let f : S' → B.support := fun a ↦ ⟨a.1, (hmemS a).1⟩
  have hv_li : LinearIndependent R v :=
    (B.basis.linearIndependent.comp f (fun a b hab ↦
      Subtype.ext (congrArg (fun x : B.support ↦ x.1) hab))).of_comp S.toSubmodule.subtype
  have hv_span : ⊤ ≤ Submodule.span R (Set.range v) := fun x _ ↦ by
    have hx : x.1 ∈ Submodule.span R (B.basis '' T) := hS ▸ x.2
    have hrange : S.toSubmodule.subtype '' Set.range v = B.basis '' T := by
      ext y; constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨f a, (hmemS a).2, rfl⟩
      · rintro ⟨a, haT, rfl⟩; exact ⟨v ⟨a.1, a, haT, rfl⟩, ⟨_, rfl⟩, rfl⟩
    rw [← hrange, ← Submodule.map_span] at hx
    obtain ⟨y, hy, hyx⟩ := hx; exact (Subtype.ext hyx) ▸ hy
  let bS : Module.Basis S' R S := Module.Basis.mk hv_li hv_span
  have hbS : ∀ a : S', (bS a : A) = B.basis (f a) := fun a ↦ by simp [bS, v, f]
  exact
    { support := S', basis := bS
      mul_basis_of_mem := fun a b hab hc ↦ Subtype.ext <| by
        rw [Subalgebra.coe_mul, hbS, hbS, hbS]
        exact B.mul_basis_of_mem (f a) (f b) hab (hmemS ⟨_, hc⟩).1
      mul_basis_eq_zero := fun a b hnot ↦ Subtype.ext <| by
        rcases subsingleton_or_nontrivial R with hR | hR
        · have : Subsingleton A := Module.subsingleton R A; exact Subsingleton.elim _ _
        · rw [Subalgebra.coe_mul, hbS, hbS, ZeroMemClass.coe_zero]
          by_cases hc : a.1.2.2 = b.1.2.1 ∧ (a.1.1 + b.1.1, a.1.2.1, b.1.2.2) ∈ B.support
          · exfalso
            have hmul : B.basis ⟨(a.1.1 + b.1.1, a.1.2.1, b.1.2.2), hc.2⟩ ∈
                Submodule.span R (B.basis '' T) := by
              rw [← B.mul_basis_of_mem (f a) (f b) hc.1 hc.2, ← hS]
              exact S.mul_mem (hvec a) (hvec b)
            have h0 := repr_eq_zero_of_mem_span_basis_image B T hmul
              (fun hT ↦ hnot ⟨hc.1, ⟨⟨_, hc.2⟩, hT, rfl⟩⟩)
            rw [Module.Basis.repr_self, Finsupp.single_eq_same] at h0; exact one_ne_zero h0
          · exact B.mul_basis_eq_zero (f a) (f b) hc }

/-- A subalgebra spanned over `R` by a subset of a locally `A`-graded basis is locally
`A`-graded. -/
theorem IsLocallyAGraded.subalgebra (B : LocallyAGradedBasis R A n) (S : Subalgebra R A)
    (T : Set B.support) (hS : Subalgebra.toSubmodule S = Submodule.span R (B.basis '' T)) :
    IsLocallyAGraded R S n := ⟨B.subalgebra S T hS⟩

/-- A quotient `A ⧸ I` by a two-sided ideal `I` spanned over `R` by `B.basis '' T` inherits a
`LocallyAGradedBasis R (A ⧸ I) n`. -/
noncomputable def LocallyAGradedBasis.quotient (B : LocallyAGradedBasis R A n)
    (I : Ideal A) [I.IsTwoSided] (T : Set B.support)
    (hI : (I : Set A) = (Submodule.span R (B.basis '' T) : Set A)) :
    LocallyAGradedBasis R (A ⧸ I) n := by
  let S' : Set (ℤ × Fin n × Fin n) := Subtype.val '' Tᶜ
  have hmemQ : ∀ a : S', ∃ ha : a.1 ∈ B.support, ⟨a.1, ha⟩ ∉ T := by
    rintro ⟨_, a, haT, rfl⟩; exact ⟨a.2, haT⟩
  let f : S' → B.support := fun a ↦ ⟨a.1, (hmemQ a).1⟩
  let v : S' → A ⧸ I := fun a ↦ Ideal.Quotient.mk I (B.basis (f a))
  have hv_li : LinearIndependent R v := by
    rw [linearIndependent_iff']; intro s g hsum i his
    let liftSum : A := ∑ j ∈ s, g j • B.basis (f j)
    have hmk : Ideal.Quotient.mk I liftSum = 0 := by
      have h1 : Ideal.Quotient.mkₐ R I liftSum = ∑ j ∈ s, g j • v j := by
        simp only [liftSum, map_sum, map_smul, Ideal.Quotient.mkₐ_eq_mk, v]
      simpa only [Ideal.Quotient.mkₐ_eq_mk] using h1.trans hsum
    have hmemI : liftSum ∈ Submodule.span R (B.basis '' T) := by
      have hm : liftSum ∈ (I : Set A) := Ideal.Quotient.eq_zero_iff_mem.mp hmk; rwa [hI] at hm
    have h0 := repr_eq_zero_of_mem_span_basis_image B T hmemI (hmemQ i).2
    have hcalc : B.basis.repr liftSum (f i) = g i := by
      let coord : A →ₗ[R] R := (Finsupp.lapply (f i)).comp B.basis.repr.toLinearMap
      change coord liftSum = g i
      simp only [liftSum, map_sum, map_smul, smul_eq_mul, coord, LinearMap.comp_apply,
        LinearEquiv.coe_coe, Finsupp.lapply_apply, Module.Basis.repr_self]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        have hne : f j ≠ f i := fun h ↦ hji (Subtype.ext (congrArg (fun x : B.support ↦ x.1) h))
        simp [Finsupp.single_eq_of_ne hne.symm]) (fun hi ↦ absurd his hi)]
      simp [Finsupp.single_eq_same]
    exact hcalc.symm.trans h0
  have hv_span : ⊤ ≤ Submodule.span R (Set.range v) := fun y _ ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← B.sum_support_repr x]
    have hmap : Ideal.Quotient.mk I (∑ a ∈ (B.basis.repr x).support,
        (B.basis.repr x a) • B.basis a) =
        ∑ a ∈ (B.basis.repr x).support, (B.basis.repr x a) • Ideal.Quotient.mk I (B.basis a) := by
      simpa only [Ideal.Quotient.mkₐ_eq_mk] using
        (map_sum (Ideal.Quotient.mkₐ R I) (fun a ↦ (B.basis.repr x a) • B.basis a) _).trans
          (Finset.sum_congr rfl fun _ _ ↦ by simp [map_smul])
    rw [hmap]; refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_
    by_cases haT : a ∈ T
    · have haI : B.basis a ∈ I := by
        change B.basis a ∈ (I : Set A); rw [hI]; exact Submodule.subset_span ⟨a, haT, rfl⟩
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr haI]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨a.1, a, haT, rfl⟩, rfl⟩
  let bQ : Module.Basis S' R (A ⧸ I) := Module.Basis.mk hv_li hv_span
  have hbQ : ∀ a : S', bQ a = Ideal.Quotient.mk I (B.basis (f a)) := fun a ↦ by simp [bQ, v]
  exact
    { support := S', basis := bQ
      mul_basis_of_mem := fun a b hab hc ↦ by
        rw [hbQ, hbQ, hbQ, ← map_mul, B.mul_basis_of_mem (f a) (f b) hab (hmemQ ⟨_, hc⟩).1]
      mul_basis_eq_zero := fun a b hnot ↦ by
        rw [hbQ, hbQ, ← map_mul]
        by_cases hc : a.1.2.2 = b.1.2.1 ∧ (a.1.1 + b.1.1, a.1.2.1, b.1.2.2) ∈ B.support
        · rw [B.mul_basis_of_mem (f a) (f b) hc.1 hc.2, Ideal.Quotient.eq_zero_iff_mem]
          have hT : (⟨(a.1.1 + b.1.1, a.1.2.1, b.1.2.2), hc.2⟩ : B.support) ∈ T := by
            by_contra hnotT; exact hnot ⟨hc.1, ⟨⟨_, hc.2⟩, hnotT, rfl⟩⟩
          change B.basis ⟨(a.1.1 + b.1.1, a.1.2.1, b.1.2.2), hc.2⟩ ∈ (I : Set A)
          rw [hI]; exact Submodule.subset_span ⟨_, hT, rfl⟩
        · rw [B.mul_basis_eq_zero (f a) (f b) hc, map_zero] }

/-- A quotient by a two-sided ideal spanned over `R` by a subset of a locally `A`-graded basis is
locally `A`-graded. -/
theorem IsLocallyAGraded.quotient (B : LocallyAGradedBasis R A n) (I : Ideal A) [I.IsTwoSided]
    (T : Set B.support) (hI : (I : Set A) = (Submodule.span R (B.basis '' T) : Set A)) :
    IsLocallyAGraded R (A ⧸ I) n := ⟨B.quotient I T hI⟩

end Permanence

end Algebra

namespace AlgEquiv

/-- `Algebra.IsLocallyAGraded` is invariant under `R`-algebra isomorphism. -/
theorem isLocallyAGraded_iff {R : Type u} {A : Type v} {C : Type w}
    [CommRing R] [Ring A] [Algebra R A] [Ring C] [Algebra R C] (e : A ≃ₐ[R] C) (n : ℕ) :
    Algebra.IsLocallyAGraded R A n ↔ Algebra.IsLocallyAGraded R C n :=
  ⟨fun ⟨B⟩ ↦ ⟨B.map e⟩, fun ⟨B⟩ ↦ ⟨B.map e.symm⟩⟩

end AlgEquiv

/-! ### 3. Diagonal Commutativity and Involution Proof of $S_{2n^2 - n + 1} = 0$ -/

namespace Algebra

section StandardIdentity

variable {R : Type u} {A : Type v} {n : ℕ} [CommRing R] [Ring A] [Algebra R A]

namespace LocallyAGradedBasis

/-- Any two basis elements in the same diagonal corner `(v, v)` commute. -/
theorem commute_basis_of_diag (B : LocallyAGradedBasis R A n) {v : Fin n} {a b : B.support}
    (ha₁ : a.1.2.1 = v) (ha₂ : a.1.2.2 = v) (hb₁ : b.1.2.1 = v) (hb₂ : b.1.2.2 = v) :
    Commute (B.basis a) (B.basis b) := by
  change B.basis a * B.basis b = B.basis b * B.basis a
  have htrip : (a.1.1 + b.1.1, a.1.2.1, b.1.2.2) = (b.1.1 + a.1.1, b.1.2.1, a.1.2.2) := by
    rw [add_comm, ha₁, hb₁, ha₂, hb₂]
  by_cases hmem : (a.1.1 + b.1.1, a.1.2.1, b.1.2.2) ∈ B.support
  · rw [B.mul_basis_of_mem a b (ha₂.trans hb₁.symm) hmem,
      B.mul_basis_of_mem b a (hb₂.trans ha₁.symm) (htrip ▸ hmem)]
    exact congrArg B.basis (Subtype.ext htrip)
  · rw [B.mul_basis_of_not_mem hmem, B.mul_basis_of_not_mem (htrip ▸ hmem)]

/-- **Corner product lemma**: the product of any nonempty list `L` of basis elements equals either
`0` or the unique basis element at `(∑ deg, firstRow, lastCol)`. -/
theorem prod_map_basis_eq_zero_or_basis (B : LocallyAGradedBasis R A n) {L : List B.support}
    (hL : L ≠ []) :
    (L.map B.basis).prod = 0 ∨
      ∃ hmem : ((L.map fun x ↦ x.1.1).sum, (L.head hL).1.2.1, (L.getLast hL).1.2.2) ∈ B.support,
        (L.map B.basis).prod =
          B.basis ⟨((L.map fun x ↦ x.1.1).sum, (L.head hL).1.2.1, (L.getLast hL).1.2.2), hmem⟩ := by
  match L with
  | [] => exact absurd rfl hL
  | [a] => exact Or.inr ⟨by simp [a.2], by simp⟩
  | a :: b :: t =>
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    rcases prod_map_basis_eq_zero_or_basis B hbt with h0 | ⟨hm, hprod⟩
    · exact Or.inl (by rw [List.map_cons, List.prod_cons, h0, mul_zero])
    · rw [List.map_cons, List.prod_cons, hprod]; let c : B.support := ⟨_, hm⟩
      by_cases hc : a.1.2.2 = c.1.2.1 ∧ (a.1.1 + c.1.1, a.1.2.1, c.1.2.2) ∈ B.support
      · have htrip : (a.1.1 + c.1.1, a.1.2.1, c.1.2.2) =
            (((a :: b :: t).map fun x ↦ x.1.1).sum, ((a :: b :: t).head hL).1.2.1,
              ((a :: b :: t).getLast hL).1.2.2) := by simp [c]
        exact Or.inr ⟨htrip ▸ hc.2,
          (B.mul_basis_of_mem a c hc.1 hc.2).trans (congrArg B.basis (Subtype.ext htrip))⟩
      · exact Or.inl (B.mul_basis_eq_zero a c hc)

/-- Diagonal elements `a, b` at `(v, v)` commute across any intermediate basis-word product `M`. -/
theorem basis_mul_mid_mul_basis_comm_of_diag (B : LocallyAGradedBasis R A n) {v : Fin n}
    {a b : B.support} (ha₁ : a.1.2.1 = v) (ha₂ : a.1.2.2 = v) (hb₁ : b.1.2.1 = v)
    (hb₂ : b.1.2.2 = v) (M : List B.support) :
    B.basis a * (M.map B.basis).prod * B.basis b =
      B.basis b * (M.map B.basis).prod * B.basis a := by
  by_cases hM : M = []
  · subst hM; simpa using (B.commute_basis_of_diag ha₁ ha₂ hb₁ hb₂).eq
  · rcases B.prod_map_basis_eq_zero_or_basis hM with h0 | ⟨hm, hprod⟩
    · simp [h0]
    · rw [hprod]; let c : B.support := ⟨_, hm⟩
      by_cases hc₁ : c.1.2.1 = v
      · by_cases hc₂ : c.1.2.2 = v
        · have hab := (B.commute_basis_of_diag ha₁ ha₂ hb₁ hb₂).eq
          have hac := (B.commute_basis_of_diag ha₁ ha₂ hc₁ hc₂).eq
          have hbc := (B.commute_basis_of_diag hb₁ hb₂ hc₁ hc₂).eq
          calc B.basis a * B.basis c * B.basis b
              = B.basis a * (B.basis b * B.basis c) := by rw [mul_assoc, hbc]
            _ = B.basis b * (B.basis a * B.basis c) := by rw [← mul_assoc, hab, mul_assoc]
            _ = B.basis b * B.basis c * B.basis a := by rw [hac, mul_assoc]
        · rw [mul_assoc, B.mul_basis_of_ne (by rw [hb₁]; exact hc₂), mul_zero,
            mul_assoc, B.mul_basis_of_ne (by rw [ha₁]; exact hc₂), mul_zero]
      · rw [B.mul_basis_of_ne (by rw [ha₂]; exact Ne.symm hc₁), zero_mul,
          B.mul_basis_of_ne (by rw [hb₂]; exact Ne.symm hc₁), zero_mul]

private def IsDiagAt (B : LocallyAGradedBasis R A n) (v : Fin n) (x : A) : Prop :=
  x = 0 ∨ ∃ (d : ℤ) (h : (d, v, v) ∈ B.support), x = B.basis ⟨(d, v, v), h⟩

private theorem commute_of_isDiagAt (B : LocallyAGradedBasis R A n) {v : Fin n} {x y : A}
    (hx : B.IsDiagAt v x) (hy : B.IsDiagAt v y) : x * y = y * x := by
  rcases hx with rfl | ⟨_, _, rfl⟩
  · simp
  · rcases hy with rfl | ⟨_, _, rfl⟩
    · simp
    · exact (B.commute_basis_of_diag (v := v) rfl rfl rfl rfl).eq

private theorem isDiagAt_mul_corners (B : LocallyAGradedBasis R A n) {u v : Fin n}
    {a m : B.support} (ha₁ : a.1.2.1 = u) (ha₂ : a.1.2.2 = v) (hm₁ : m.1.2.1 = v)
    (hm₂ : m.1.2.2 = u) : B.IsDiagAt u (B.basis a * B.basis m) := by
  by_cases hm : (a.1.1 + m.1.1, a.1.2.1, m.1.2.2) ∈ B.support
  · have htrip : (a.1.1 + m.1.1, a.1.2.1, m.1.2.2) = (a.1.1 + m.1.1, u, u) := by rw [ha₁, hm₂]
    exact Or.inr ⟨_, htrip ▸ hm,
      (B.mul_basis_of_mem a m (ha₂.trans hm₁.symm) hm).trans (congrArg B.basis (Subtype.ext htrip))⟩
  · exact Or.inl (B.mul_basis_of_not_mem hm)

private theorem mul_five_swap_basis (B : LocallyAGradedBasis R A n) {u v : Fin n}
    {a₁ a₂ a₃ m₁ m₂ : B.support} (h1₁ : a₁.1.2.1 = u) (h1₂ : a₁.1.2.2 = v)
    (h2₁ : a₂.1.2.1 = u) (h2₂ : a₂.1.2.2 = v) (h3₁ : a₃.1.2.1 = u) (h3₂ : a₃.1.2.2 = v)
    (hm1₁ : m₁.1.2.1 = v) (hm1₂ : m₁.1.2.2 = u) (hm2₁ : m₂.1.2.1 = v) (hm2₂ : m₂.1.2.2 = u) :
    B.basis a₁ * B.basis m₁ * B.basis a₂ * B.basis m₂ * B.basis a₃ =
      B.basis a₁ * B.basis m₁ * B.basis a₃ * B.basis m₂ * B.basis a₂ := by
  have haux : ∀ (x₁ x₂ x₃ : B.support),
      x₁.1.2.1 = u → x₁.1.2.2 = v → x₂.1.2.1 = u → x₂.1.2.2 = v → x₃.1.2.1 = u → x₃.1.2.2 = v →
      B.basis x₁ * B.basis m₁ * B.basis x₂ * B.basis m₂ * B.basis x₃ ≠ 0 →
      B.basis x₁ * B.basis m₁ * B.basis x₂ * B.basis m₂ * B.basis x₃ =
        B.basis x₁ * B.basis m₁ * B.basis x₃ * B.basis m₂ * B.basis x₂ := by
    intro x₁ x₂ x₃ hx1₁ hx1₂ hx2₁ hx2₂ hx3₁ hx3₂ hne
    have hc1 := B.commute_of_isDiagAt
      (B.isDiagAt_mul_corners hx1₁ hx1₂ hm1₁ hm1₂) (B.isDiagAt_mul_corners hx2₁ hx2₂ hm2₁ hm2₂)
    have hc2 := B.commute_of_isDiagAt
      (B.isDiagAt_mul_corners hm2₁ hm2₂ hx1₁ hx1₂) (B.isDiagAt_mul_corners hm1₁ hm1₂ hx3₁ hx3₂)
    have hc3 := B.commute_of_isDiagAt
      (B.isDiagAt_mul_corners hx2₁ hx2₂ hm1₁ hm1₂) (B.isDiagAt_mul_corners hx3₁ hx3₂ hm2₁ hm2₂)
    have hcycle : B.basis x₁ * B.basis m₁ * B.basis x₂ * B.basis m₂ * B.basis x₃ =
        (B.basis x₃ * B.basis m₂ * B.basis x₂) * (B.basis m₁ * B.basis x₁) := by
      calc B.basis x₁ * B.basis m₁ * B.basis x₂ * B.basis m₂ * B.basis x₃
          = ((B.basis x₁ * B.basis m₁) * (B.basis x₂ * B.basis m₂)) * B.basis x₃ := by
              simp only [mul_assoc]
        _ = B.basis x₂ * ((B.basis m₂ * B.basis x₁) * (B.basis m₁ * B.basis x₃)) := by
              rw [hc1]; simp only [mul_assoc]
        _ = ((B.basis x₂ * B.basis m₁) * (B.basis x₃ * B.basis m₂)) * B.basis x₁ := by
              rw [hc2]; simp only [mul_assoc]
        _ = (B.basis x₃ * B.basis m₂ * B.basis x₂) * (B.basis m₁ * B.basis x₁) := by
              rw [hc3]; simp only [mul_assoc]
    have h23 : B.basis x₂ * B.basis m₂ * B.basis x₃ = ([x₂, m₂, x₃].map B.basis).prod := by
      simp [mul_assoc]
    have h32 : B.basis x₃ * B.basis m₂ * B.basis x₂ = ([x₃, m₂, x₂].map B.basis).prod := by
      simp [mul_assoc]
    rcases B.prod_map_basis_eq_zero_or_basis (L := [x₂, m₂, x₃]) (by simp) with h0 | ⟨_, heq1⟩
    · exact absurd (by rw [← h23] at h0; simp only [mul_assoc] at h0 ⊢; rw [h0, mul_zero, mul_zero])
        hne
    · rcases B.prod_map_basis_eq_zero_or_basis (L := [x₃, m₂, x₂]) (by simp) with h0 | ⟨_, heq2⟩
      · exact absurd (by rw [hcycle, h32, h0, zero_mul]) hne
      · have hsw : B.basis x₂ * B.basis m₂ * B.basis x₃ = B.basis x₃ * B.basis m₂ * B.basis x₂ := by
          rw [h23, heq1, h32, heq2]; congr 1; apply Subtype.ext
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            List.head_cons, List.getLast_cons_cons, List.getLast_singleton, hx2₁, hx2₂, hx3₁, hx3₂]
          exact Prod.ext (by omega) rfl
        calc B.basis x₁ * B.basis m₁ * B.basis x₂ * B.basis m₂ * B.basis x₃
            = (B.basis x₁ * B.basis m₁) * (B.basis x₂ * B.basis m₂ * B.basis x₃) := by
                simp only [mul_assoc]
          _ = B.basis x₁ * B.basis m₁ * B.basis x₃ * B.basis m₂ * B.basis x₂ := by
                rw [hsw]; simp only [mul_assoc]
  by_cases hne : B.basis a₁ * B.basis m₁ * B.basis a₂ * B.basis m₂ * B.basis a₃ ≠ 0
  · exact haux a₁ a₂ a₃ h1₁ h1₂ h2₁ h2₂ h3₁ h3₂ hne
  · push Not at hne; rw [hne]; by_contra hne'
    exact hne' ((haux a₁ a₃ a₂ h1₁ h1₂ h3₁ h3₂ h2₁ h2₂ (Ne.symm hne')).trans hne).symm

/-- For three basis elements `a₁, a₂, a₃` in the same off-diagonal corner `(u, v)` (`u ≠ v`),
swapping `a₂` and `a₃` leaves `a₁ * M₁.prod * a₂ * M₂.prod * a₃` invariant for all basis words
`M₁, M₂`. -/
theorem basis_mul_five_swap_of_offDiag (B : LocallyAGradedBasis R A n) {u v : Fin n}
    (huv : u ≠ v) {a₁ a₂ a₃ : B.support} (h1₁ : a₁.1.2.1 = u) (h1₂ : a₁.1.2.2 = v)
    (h2₁ : a₂.1.2.1 = u) (h2₂ : a₂.1.2.2 = v) (h3₁ : a₃.1.2.1 = u) (h3₂ : a₃.1.2.2 = v)
    (M₁ M₂ : List B.support) :
    B.basis a₁ * (M₁.map B.basis).prod * B.basis a₂ * (M₂.map B.basis).prod * B.basis a₃ =
      B.basis a₁ * (M₁.map B.basis).prod * B.basis a₃ * (M₂.map B.basis).prod * B.basis a₂ := by
  by_cases hM₁ : M₁ = []
  · subst hM₁; simp only [List.map_nil, List.prod_nil, mul_one]
    rw [B.mul_basis_of_ne (by rw [h1₂, h2₁]; exact huv.symm),
      B.mul_basis_of_ne (by rw [h1₂, h3₁]; exact huv.symm)]; simp
  · by_cases hM₂ : M₂ = []
    · subst hM₂; simp only [List.map_nil, List.prod_nil, mul_one]
      have h23 := B.mul_basis_of_ne (a := a₂) (b := a₃) (by rw [h2₂, h3₁]; exact huv.symm)
      have h32 := B.mul_basis_of_ne (a := a₃) (b := a₂) (by rw [h3₂, h2₁]; exact huv.symm)
      rw [mul_assoc (B.basis a₁ * (M₁.map B.basis).prod), h23, mul_zero,
        mul_assoc (B.basis a₁ * (M₁.map B.basis).prod), h32, mul_zero]
    · rcases B.prod_map_basis_eq_zero_or_basis hM₁ with h0₁ | ⟨hm₁, hp₁⟩
      · simp [h0₁]
      · rcases B.prod_map_basis_eq_zero_or_basis hM₂ with h0₂ | ⟨hm₂, hp₂⟩
        · simp [h0₂]
        · rw [hp₁, hp₂]; let m₁ : B.support := ⟨_, hm₁⟩; let m₂ : B.support := ⟨_, hm₂⟩
          by_cases hm1₁ : m₁.1.2.1 = v
          · by_cases hm1₂ : m₁.1.2.2 = u
            · by_cases hm2₁ : m₂.1.2.1 = v
              · by_cases hm2₂ : m₂.1.2.2 = u
                · exact B.mul_five_swap_basis h1₁ h1₂ h2₁ h2₂ h3₁ h3₂ hm1₁ hm1₂ hm2₁ hm2₂
                · rw [mul_assoc _ (B.basis m₂),
                    B.mul_basis_of_ne (a := m₂) (b := a₃) (by rw [h3₁]; exact hm2₂), mul_zero,
                    mul_assoc _ (B.basis m₂),
                    B.mul_basis_of_ne (a := m₂) (b := a₂) (by rw [h2₁]; exact hm2₂), mul_zero]
              · rw [mul_assoc (B.basis a₁ * B.basis m₁) (B.basis a₂),
                  B.mul_basis_of_ne (a := a₂) (b := m₂) (by rw [h2₂]; exact Ne.symm hm2₁),
                  mul_zero, zero_mul, mul_assoc (B.basis a₁ * B.basis m₁) (B.basis a₃),
                  B.mul_basis_of_ne (a := a₃) (b := m₂) (by rw [h3₂]; exact Ne.symm hm2₁),
                  mul_zero, zero_mul]
            · rw [mul_assoc (B.basis a₁) (B.basis m₁),
                B.mul_basis_of_ne (a := m₁) (b := a₂) (by rw [h2₁]; exact hm1₂), mul_zero,
                zero_mul, zero_mul, mul_assoc (B.basis a₁) (B.basis m₁),
                B.mul_basis_of_ne (a := m₁) (b := a₃) (by rw [h3₁]; exact hm1₂), mul_zero,
                zero_mul, zero_mul]
          · rw [B.mul_basis_of_ne (a := a₁) (b := m₁) (by rw [h1₂]; exact Ne.symm hm1₁)]; simp

end LocallyAGradedBasis

private def ofFnSlice {α : Type*} {m : ℕ} (f : Fin m → α) (a b : ℕ) : List α :=
  ((List.ofFn f).drop a).take (b - a)

private lemma ofFnSlice_map {α β : Type*} {m : ℕ} (φ : α → β) (f : Fin m → α) (a b : ℕ) :
    (ofFnSlice f a b).map φ = ofFnSlice (φ ∘ f) a b := by
  simp [ofFnSlice, List.map_take, List.map_drop, List.map_ofFn]

private lemma ofFnSlice_comp_swap {α : Type*} {m : ℕ} (f : Fin m → α) {k l : Fin m} {a b : ℕ}
    (hk : k.1 < a ∨ b ≤ k.1) (hl : l.1 < a ∨ b ≤ l.1) :
    ofFnSlice (f ∘ Equiv.swap k l) a b = ofFnSlice f a b := by
  refine List.ext_getElem (by simp [ofFnSlice]) fun j hj₁ _ ↦ ?_
  simp only [ofFnSlice, List.length_take, List.length_drop, List.length_ofFn, lt_min_iff] at hj₁
  rcases hj₁ with ⟨hjb, hjm⟩
  simp only [ofFnSlice, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
    Function.comp_apply]
  exact congrArg f (Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega)))

private lemma ofFnSlice_split {α : Type*} {m : ℕ} (f : Fin m → α) {a b : ℕ} {k : Fin m}
    (hak : a ≤ k.1) (hkb : k.1 < b) :
    ofFnSlice f a b = ofFnSlice f a k.1 ++ f k :: ofFnSlice f (k.1 + 1) b := by
  have h1 : ofFnSlice f a b = ((List.ofFn f).drop a).take (k.1 - a) ++
      ((((List.ofFn f).drop a).drop (k.1 - a)).take (b - k.1)) := by
    simp only [ofFnSlice]; rw [show b - a = (k.1 - a) + (b - k.1) by omega, List.take_add]
  have h2 : ((List.ofFn f).drop a).drop (k.1 - a) = f k :: (List.ofFn f).drop (k.1 + 1) := by
    rw [List.drop_drop, Nat.add_sub_of_le hak, List.drop_eq_getElem_cons (by simp)]; simp
  rw [h1, h2, show b - k.1 = (b - (k.1 + 1)) + 1 by omega, List.take_succ_cons]; rfl

private lemma prod_ofFn_split_two {α : Type*} [Monoid α] {m : ℕ} (f : Fin m → α)
    {k₁ k₂ : Fin m} (h12 : k₁ < k₂) :
    (List.ofFn f).prod = (ofFnSlice f 0 k₁.1).prod *
      (f k₁ * (ofFnSlice f (k₁.1 + 1) k₂.1).prod * f k₂) * (ofFnSlice f (k₂.1 + 1) m).prod := by
  have hs : List.ofFn f = ofFnSlice f 0 k₁.1 ++ f k₁ :: ofFnSlice f (k₁.1 + 1) k₂.1 ++
      f k₂ :: ofFnSlice f (k₂.1 + 1) m := by
    rw [show List.ofFn f = ofFnSlice f 0 m from by simp [ofFnSlice],
      ofFnSlice_split f (Nat.zero_le _) k₁.2, ofFnSlice_split f (Nat.succ_le_of_lt h12) k₂.2]
    simp only [List.append_assoc, List.cons_append]
  rw [hs]; simp only [List.prod_append, List.prod_cons, mul_assoc]

private lemma prod_ofFn_split_three {α : Type*} [Monoid α] {m : ℕ} (f : Fin m → α)
    {k₁ k₂ k₃ : Fin m} (h12 : k₁ < k₂) (h23 : k₂ < k₃) :
    (List.ofFn f).prod = (ofFnSlice f 0 k₁.1).prod *
      (f k₁ * (ofFnSlice f (k₁.1 + 1) k₂.1).prod * f k₂ *
        (ofFnSlice f (k₂.1 + 1) k₃.1).prod * f k₃) * (ofFnSlice f (k₃.1 + 1) m).prod := by
  have hs : List.ofFn f = ofFnSlice f 0 k₁.1 ++ f k₁ :: ofFnSlice f (k₁.1 + 1) k₂.1 ++
      f k₂ :: ofFnSlice f (k₂.1 + 1) k₃.1 ++ f k₃ :: ofFnSlice f (k₃.1 + 1) m := by
    rw [show List.ofFn f = ofFnSlice f 0 m from by simp [ofFnSlice],
      ofFnSlice_split f (Nat.zero_le _) k₁.2, ofFnSlice_split f (Nat.succ_le_of_lt h12) k₂.2,
      ofFnSlice_split f (Nat.succ_le_of_lt h23) k₃.2]
    simp only [List.append_assoc, List.cons_append]
  rw [hs]; simp only [List.prod_append, List.prod_cons, mul_assoc]

private def sortThree {α : Type*} [LinearOrder α] (x y z : α) : α × α × α :=
  (min x (min y z), max (min x y) (min (max x y) z), max x (max y z))

private lemma sortThree_spec {α : Type*} [LinearOrder α] {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    let t := sortThree x y z; let τ := Equiv.swap t.2.1 t.2.2
    (t.1 < t.2.1 ∧ t.2.1 < t.2.2) ∧
    (t.1 = x ∨ t.1 = y ∨ t.1 = z) ∧ (t.2.1 = x ∨ t.2.1 = y ∨ t.2.1 = z) ∧
    (t.2.2 = x ∨ t.2.2 = y ∨ t.2.2 = z) ∧ sortThree (τ x) (τ y) (τ z) = t := by
  rcases hxy.lt_or_gt with h1 | h1 <;> rcases hyz.lt_or_gt with h2 | h2 <;>
    rcases hxz.lt_or_gt with h3 | h3
  · simp [sortThree, le_of_lt h1, le_of_lt h2, le_of_lt h3, h1, h2,
      Equiv.swap_apply_of_ne_of_ne hxy hxz]
  · exact absurd (h1.trans h2) (not_lt_of_gt h3)
  · simp [sortThree, le_of_lt h1, le_of_lt h2, le_of_lt h3, h2, h3,
      Equiv.swap_apply_of_ne_of_ne hxz hxy]
  · simp [sortThree, le_of_lt h1, le_of_lt h2, le_of_lt h3, h1, h3,
      Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
  · simp [sortThree, le_of_lt h1, le_of_lt h2, le_of_lt h3, h1, h3,
      Equiv.swap_apply_of_ne_of_ne hxy.symm hyz]
  · simp [sortThree, le_of_lt h1, le_of_lt h2, le_of_lt h3, h2, h3,
      Equiv.swap_apply_of_ne_of_ne hyz hxy.symm]
  · exact absurd (h2.trans h1) (not_lt_of_gt h3)
  · simp [sortThree, le_of_lt h1, le_of_lt h2, le_of_lt h3, h1, h2,
      Equiv.swap_apply_of_ne_of_ne hyz.symm hxz.symm]

namespace LocallyAGradedBasis

/-- **Two-diagonal cancellation**: if two distinct arguments of `Algebra.standardIdentity m` are
homogeneous basis elements in the same diagonal corner `(v, v)`, the standard identity vanishes. -/
theorem standardIdentity_eq_zero_of_two_diag (B : LocallyAGradedBasis R A n) {m : ℕ}
    {b : Fin m → B.support} {v : Fin n} {p q : Fin m} (hpq : p ≠ q)
    (hp₁ : (b p).1.2.1 = v) (hp₂ : (b p).1.2.2 = v)
    (hq₁ : (b q).1.2.1 = v) (hq₂ : (b q).1.2.2 = v) :
    Algebra.standardIdentity m (fun k ↦ B.basis (b k)) = 0 := by
  rw [Algebra.standardIdentity_def]
  refine Finset.sum_involution (fun σ _ ↦ Equiv.swap p q * σ)
    (fun σ _ ↦ ?_) (fun σ _ _ ↦ (not_congr Equiv.swap_mul_eq_iff).mpr hpq)
    (fun σ _ ↦ Finset.mem_univ _) (fun σ _ ↦ Equiv.swap_mul_involutive p q σ)
  have hsign : Equiv.Perm.sign (Equiv.swap p q * σ) = -Equiv.Perm.sign σ := by
    rw [map_mul, Equiv.Perm.sign_swap hpq]; simp
  rw [hsign, Units.neg_smul]
  suffices hprod : (List.ofFn fun i : Fin m ↦ B.basis (b ((Equiv.swap p q * σ) i))).prod =
      (List.ofFn fun i : Fin m ↦ B.basis (b (σ i))).prod by rw [hprod, add_neg_cancel]
  let i₁ := σ.symm p; let i₂ := σ.symm q
  have hi : i₁ ≠ i₂ := fun h ↦ hpq (σ.symm.injective h)
  set k₁ := min i₁ i₂; set k₂ := max i₁ i₂
  have h12 : k₁ < k₂ := by rcases hi.lt_or_gt with h | h <;> simp [k₁, k₂, le_of_lt h, h]
  have hsw : Equiv.swap p q * σ = σ * Equiv.swap k₁ k₂ := by
    have hkeq : Equiv.swap k₁ k₂ = Equiv.swap i₁ i₂ := by
      rcases hi.lt_or_gt with h | h
      · simp [k₁, k₂, le_of_lt h]
      · simp [k₁, k₂, le_of_lt h, Equiv.swap_comm]
    ext i; rw [hkeq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rcases eq_or_ne i i₁ with rfl | h1
    · simp [i₁, i₂]
    · rcases eq_or_ne i i₂ with rfl | h2
      · simp [i₁, i₂]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ h1 (by dsimp [i₁]; rw [← h, Equiv.symm_apply_apply]))
          (fun h ↦ h2 (by dsimp [i₂]; rw [← h, Equiv.symm_apply_apply]))]
  have hdiag : ∀ k : Fin m, (k = i₁ ∨ k = i₂) → (b (σ k)).1.2.1 = v ∧ (b (σ k)).1.2.2 = v := by
    rintro k (rfl | rfl) <;> simp [i₁, i₂, hp₁, hp₂, hq₁, hq₂]
  have hk₁ := hdiag k₁ (by rcases hi.lt_or_gt with h | h <;> simp [k₁, le_of_lt h])
  have hk₂ := hdiag k₂ (by rcases hi.lt_or_gt with h | h <;> simp [k₂, le_of_lt h])
  let g := fun i : Fin m ↦ b (σ i)
  have hfun : (fun i : Fin m ↦ B.basis (b ((Equiv.swap p q * σ) i))) =
      (B.basis ∘ g) ∘ Equiv.swap k₁ k₂ := funext fun i ↦ by simp [g, hsw]
  rw [hfun, show (fun i : Fin m ↦ B.basis (b (σ i))) = B.basis ∘ g from rfl,
    prod_ofFn_split_two ((B.basis ∘ g) ∘ Equiv.swap k₁ k₂) h12,
    prod_ofFn_split_two (B.basis ∘ g) h12,
    ofFnSlice_comp_swap (B.basis ∘ g) (Or.inr le_rfl) (Or.inr (le_of_lt h12)),
    ofFnSlice_comp_swap (B.basis ∘ g) (Or.inl (Nat.lt_succ_self _)) (Or.inr le_rfl),
    ofFnSlice_comp_swap (B.basis ∘ g)
      (Or.inl (Nat.lt_succ_of_lt h12)) (Or.inl (Nat.lt_succ_self _)),
    ← ofFnSlice_map B.basis g (k₁.1 + 1) k₂.1]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [B.basis_mul_mid_mul_basis_comm_of_diag hk₂.1 hk₂.2 hk₁.1 hk₁.2]

/-- **Three-off-diagonal cancellation**: if three pairwise distinct arguments of
`Algebra.standardIdentity m` are homogeneous basis elements in the same off-diagonal corner
`(u, v)` (`u ≠ v`), the standard identity vanishes. -/
theorem standardIdentity_eq_zero_of_three_offDiag (B : LocallyAGradedBasis R A n) {m : ℕ}
    {b : Fin m → B.support} {u v : Fin n} (huv : u ≠ v) {p q r : Fin m}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp₁ : (b p).1.2.1 = u) (hp₂ : (b p).1.2.2 = v)
    (hq₁ : (b q).1.2.1 = u) (hq₂ : (b q).1.2.2 = v)
    (hr₁ : (b r).1.2.1 = u) (hr₂ : (b r).1.2.2 = v) :
    Algebra.standardIdentity m (fun k ↦ B.basis (b k)) = 0 := by
  let T : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) := fun σ ↦
    let t := sortThree (σ.symm p) (σ.symm q) (σ.symm r)
    σ * Equiv.swap t.2.1 t.2.2
  have hspec : ∀ σ : Equiv.Perm (Fin m),
      let t := sortThree (σ.symm p) (σ.symm q) (σ.symm r); let τ := Equiv.swap t.2.1 t.2.2
      (t.1 < t.2.1 ∧ t.2.1 < t.2.2) ∧
      (t.1 = σ.symm p ∨ t.1 = σ.symm q ∨ t.1 = σ.symm r) ∧
      (t.2.1 = σ.symm p ∨ t.2.1 = σ.symm q ∨ t.2.1 = σ.symm r) ∧
      (t.2.2 = σ.symm p ∨ t.2.2 = σ.symm q ∨ t.2.2 = σ.symm r) ∧
      sortThree (τ (σ.symm p)) (τ (σ.symm q)) (τ (σ.symm r)) = t := fun σ ↦
    sortThree_spec (fun h ↦ hpq (σ.symm.injective h))
      (fun h ↦ hpr (σ.symm.injective h)) (fun h ↦ hqr (σ.symm.injective h))
  rw [Algebra.standardIdentity_def]
  refine Finset.sum_involution (fun σ _ ↦ T σ) (fun σ _ ↦ ?_) (fun σ _ _ ↦ ?_)
    (fun σ _ ↦ Finset.mem_univ _) (fun σ _ ↦ ?_)
  · have hs := hspec σ
    generalize ht : sortThree (σ.symm p) (σ.symm q) (σ.symm r) = t at hs
    rcases t with ⟨k₁, k₂, k₃⟩
    have h12 : k₁ < k₂ := hs.1.1; have h23 : k₂ < k₃ := hs.1.2
    have hTσ : T σ = σ * Equiv.swap k₂ k₃ := by simp [T, ht]
    have hsign : Equiv.Perm.sign (T σ) = -Equiv.Perm.sign σ := by
      rw [hTσ, map_mul, Equiv.Perm.sign_swap (ne_of_lt h23)]; simp
    rw [hsign, Units.neg_smul]
    suffices hprod : (List.ofFn fun i : Fin m ↦ B.basis (b (T σ i))).prod =
        (List.ofFn fun i : Fin m ↦ B.basis (b (σ i))).prod by rw [hprod, add_neg_cancel]
    have hcorner : ∀ k : Fin m, (k = σ.symm p ∨ k = σ.symm q ∨ k = σ.symm r) →
        (b (σ k)).1.2.1 = u ∧ (b (σ k)).1.2.2 = v := by
      rintro k (rfl | rfl | rfl) <;> simp [hp₁, hp₂, hq₁, hq₂, hr₁, hr₂]
    have hc₁ := hcorner k₁ hs.2.1; have hc₂ := hcorner k₂ hs.2.2.1
    have hc₃ := hcorner k₃ hs.2.2.2.1
    let g := fun i : Fin m ↦ b (σ i)
    have hfun : (fun i : Fin m ↦ B.basis (b (T σ i))) =
        (B.basis ∘ g) ∘ Equiv.swap k₂ k₃ := funext fun i ↦ by simp [g, hTσ]
    have hfix1 : Equiv.swap k₂ k₃ k₁ = k₁ :=
      Equiv.swap_apply_of_ne_of_ne (ne_of_lt h12) (ne_of_lt (h12.trans h23))
    rw [hfun, show (fun i : Fin m ↦ B.basis (b (σ i))) = B.basis ∘ g from rfl,
      prod_ofFn_split_three ((B.basis ∘ g) ∘ Equiv.swap k₂ k₃) h12 h23,
      prod_ofFn_split_three (B.basis ∘ g) h12 h23,
      ofFnSlice_comp_swap (B.basis ∘ g) (Or.inr (le_of_lt h12)) (Or.inr (le_of_lt (h12.trans h23))),
      ofFnSlice_comp_swap (B.basis ∘ g) (Or.inr le_rfl) (Or.inr (le_of_lt h23)),
      ofFnSlice_comp_swap (B.basis ∘ g) (Or.inl (Nat.lt_succ_self _)) (Or.inr le_rfl),
      ofFnSlice_comp_swap (B.basis ∘ g)
        (Or.inl (Nat.lt_succ_of_lt h23)) (Or.inl (Nat.lt_succ_self _)),
      ← ofFnSlice_map B.basis g (k₁.1 + 1) k₂.1, ← ofFnSlice_map B.basis g (k₂.1 + 1) k₃.1]
    simp only [Function.comp_apply, hfix1, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [B.basis_mul_five_swap_of_offDiag huv hc₁.1 hc₁.2 hc₃.1 hc₃.2 hc₂.1 hc₂.2]
  · intro hEq
    have hsw : Equiv.swap (sortThree (σ.symm p) (σ.symm q) (σ.symm r)).2.1
        (sortThree (σ.symm p) (σ.symm q) (σ.symm r)).2.2 = 1 :=
      mul_left_cancel (hEq.trans (mul_one σ).symm)
    have hval := congrArg (fun e : Equiv.Perm (Fin m) ↦ e (sortThree (σ.symm p) (σ.symm q)
      (σ.symm r)).2.1) hsw
    simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at hval
    exact (ne_of_lt (hspec σ).1.2) hval.symm
  · have hT_sort : sortThree ((T σ).symm p) ((T σ).symm q) ((T σ).symm r) =
        sortThree (σ.symm p) (σ.symm q) (σ.symm r) := by
      simpa [T, Equiv.Perm.mul_def] using (hspec σ).2.2.2.2
    dsimp only [T]; rw [hT_sort, mul_assoc, Equiv.swap_mul_self, mul_one]

/-- On basis tuples of length `2 * n ^ 2 - n + 1`, the standard identity vanishes by pigeonhole
over the `n` diagonal and `n ^ 2 - n` off-diagonal corners. -/
theorem standardIdentity_basis_eq_zero (B : LocallyAGradedBasis R A n)
    (b : Fin (2 * n ^ 2 - n + 1) → B.support) :
    Algebra.standardIdentity (2 * n ^ 2 - n + 1) (fun k ↦ B.basis (b k)) = 0 := by
  classical
  let m := 2 * n ^ 2 - n + 1
  let fiber : Fin n × Fin n → Finset (Fin m) := fun c ↦ Finset.univ.filter fun k ↦ (b k).1.2 = c
  by_cases hdiag : ∃ c : Fin n × Fin n, c.1 = c.2 ∧ 2 ≤ (fiber c).card
  · obtain ⟨c, hc, hcard⟩ := hdiag
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (fiber c).card)
    have hbp := (Finset.mem_filter.mp hp).2; have hbq := (Finset.mem_filter.mp hq).2
    exact B.standardIdentity_eq_zero_of_two_diag hpq
      (by rw [hbp]) (by rw [hbp, hc]) (by rw [hbq]) (by rw [hbq, hc])
  · by_cases hoff : ∃ c : Fin n × Fin n, c.1 ≠ c.2 ∧ 3 ≤ (fiber c).card
    · obtain ⟨c, hc, hcard⟩ := hoff
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (fiber c).card)
      obtain ⟨q, hq', r, hr', hqr⟩ := Finset.one_lt_card.mp
        (by rw [Finset.card_erase_of_mem hp]; omega : 1 < ((fiber c).erase p).card)
      have hbp := (Finset.mem_filter.mp hp).2
      have hbq := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq')).2
      have hbr := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr')).2
      exact B.standardIdentity_eq_zero_of_three_offDiag hc (Finset.ne_of_mem_erase hq').symm
        (Finset.ne_of_mem_erase hr').symm hqr
        (by rw [hbp]) (by rw [hbp]) (by rw [hbq]) (by rw [hbq]) (by rw [hbr]) (by rw [hbr])
    · exfalso; push Not at hdiag hoff
      let diagSet : Finset (Fin n × Fin n) := Finset.univ.filter fun c ↦ c.1 = c.2
      let offSet : Finset (Fin n × Fin n) := Finset.univ.filter fun c ↦ c.1 ≠ c.2
      have hsum : m = ∑ c : Fin n × Fin n, (fiber c).card := by
        simpa [m, fiber] using Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin n × Fin n)))
          (f := fun k : Fin m ↦ (b k).1.2) (fun _ _ ↦ Finset.mem_univ _)
      have hsplit : ∑ c : Fin n × Fin n, (fiber c).card =
          ∑ c ∈ diagSet, (fiber c).card + ∑ c ∈ offSet, (fiber c).card := by
        simpa [diagSet, offSet] using (Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (Fin n × Fin n)) (fun c ↦ c.1 = c.2) (fun c ↦ (fiber c).card)).symm
      have hdiag_le : ∑ c ∈ diagSet, (fiber c).card ≤ diagSet.card :=
        (Finset.sum_le_sum fun c hc ↦
          Nat.lt_succ_iff.mp (hdiag c (Finset.mem_filter.mp hc).2)).trans
          (by rw [Finset.sum_const, smul_eq_mul, mul_one])
      have hoff_le : ∑ c ∈ offSet, (fiber c).card ≤ 2 * offSet.card :=
        (Finset.sum_le_sum fun c hc ↦ Nat.lt_succ_iff.mp (hoff c (Finset.mem_filter.mp hc).2)).trans
          (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
      have hdiag_card : diagSet.card = n := by
        have himg : diagSet = Finset.univ.image (fun v : Fin n ↦ (v, v)) := by
          ext ⟨u, v⟩; simp [diagSet, eq_comm]
        rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]; simp
      have htotal : diagSet.card + offSet.card = n * n := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
          show diagSet ∪ offSet = Finset.univ by ext c; simp [diagSet, offSet, em]]; simp
      have hn_le : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
      have hsq : n * n = n ^ 2 := (sq n).symm
      omega

/-- Every algebra with a `LocallyAGradedBasis` of size `n` satisfies $S_{2n^2 - n + 1} = 0$. -/
theorem standardIdentity_eq_zero (B : LocallyAGradedBasis R A n)
    (x : Fin (2 * n ^ 2 - n + 1) → A) :
    Algebra.standardIdentity (2 * n ^ 2 - n + 1) x = 0 := by
  classical
  let m := 2 * n ^ 2 - n + 1
  let F : Finset B.support := Finset.univ.biUnion fun k : Fin m ↦ (B.basis.repr (x k)).support
  have hx : x = fun k : Fin m ↦ ∑ a : F, (B.basis.repr (x k) a.1) • B.basis a.1 := by
    ext k; conv_lhs => rw [← B.sum_support_repr (x k)]
    rw [Finset.sum_coe_sort F (fun a ↦ (B.basis.repr (x k) a) • B.basis a)]
    exact Finset.sum_subset (Finset.subset_biUnion_of_mem
      (u := fun k : Fin m ↦ (B.basis.repr (x k)).support) (Finset.mem_univ k))
      fun _ _ ha ↦ by simp [Finsupp.notMem_support_iff.mp ha]
  rw [← Algebra.standardMultilinearMap_apply R A m x, hx, MultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, Algebra.standardMultilinearMap_apply,
    B.standardIdentity_basis_eq_zero (fun k ↦ (r k).1), smul_zero]

end LocallyAGradedBasis

/-- **Main PI theorem for locally A-graded algebras**: every locally `A`-graded `R`-algebra `A` of
size `n` satisfies $S_{2n^2 - n + 1} = 0$ over any commutative ring `R`. -/
theorem IsLocallyAGraded.standardIdentity_eq_zero (hA : IsLocallyAGraded R A n)
    (x : Fin (2 * n ^ 2 - n + 1) → A) : Algebra.standardIdentity (2 * n ^ 2 - n + 1) x = 0 := by
  obtain ⟨B⟩ := hA; exact B.standardIdentity_eq_zero x

/-- Every locally `A`-graded `R`-algebra `A` of size `n` satisfies `FreeAlgebra.standardPoly R
(2 * n ^ 2 - n + 1)`. -/
theorem IsLocallyAGraded.satisfiesPoly_standardPoly (hA : IsLocallyAGraded R A n) :
    SatisfiesPoly R A (FreeAlgebra.standardPoly R (2 * n ^ 2 - n + 1)) := fun x ↦ by
  rw [FreeAlgebra.lift_standardPoly]; exact hA.standardIdentity_eq_zero x

/-- Every locally `A`-graded `R`-algebra `A` of size `n` is a polynomial-identity (`PI`) algebra. -/
theorem IsLocallyAGraded.isPI (hA : IsLocallyAGraded R A n) : IsPI R A :=
  IsPI.of_satisfiesPoly_fin
    (PaperLib.FreeAlgebra.hasUnitWordCoeff_standardPoly R (2 * n ^ 2 - n + 1))
    hA.satisfiesPoly_standardPoly

/-- Sharpness at `n = 1`: every locally `A`-graded algebra of size `1` is commutative. -/
theorem IsLocallyAGraded.mul_comm_of_one (hA : IsLocallyAGraded R A 1) (x y : A) :
    x * y = y * x := by
  simpa [standardIdentity_two, sub_eq_zero] using hA.standardIdentity_eq_zero ![x, y]

/-- Commutative ring structure on any locally `A`-graded algebra of size `1`. -/
@[instance_reducible] def IsLocallyAGraded.commRingOfOne (hA : IsLocallyAGraded R A 1) :
    CommRing A :=
  { ‹Ring A› with mul_comm := hA.mul_comm_of_one }

end StandardIdentity

/-- Any commutative ring `R` is locally `A`-graded of size `1` over itself. -/
theorem isLocallyAGraded_self_one (R : Type u) [CommRing R] : IsLocallyAGraded R R 1 := by
  let S : Set (ℤ × Fin 1 × Fin 1) := {(0, 0, 0)}
  have : Unique S := ⟨⟨⟨(0, 0, 0), rfl⟩⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
  refine ⟨{
    support := S, basis := Module.Basis.singleton S R
    mul_basis_of_mem := fun _ _ _ _ ↦ by simp [Module.Basis.singleton_apply]
    mul_basis_eq_zero := fun a b hnot ↦ by
      exfalso; have ha : a.1 = (0, 0, 0) := a.2; have hb : b.1 = (0, 0, 0) := b.2
      exact hnot ⟨by rw [ha, hb],
        by change (a.1.1 + b.1.1, a.1.2.1, b.1.2.2) = (0, 0, 0); simp [ha, hb]⟩ }⟩

/-- Sharpness witness at `n = 1`: over any nontrivial commutative ring `R`, `R` is locally
`A`-graded of size `1` (hence satisfies $S_2 = 0$), while $S_1(1) = 1 \neq 0$. -/
theorem isLocallyAGraded_one_sharp (R : Type u) [CommRing R] [Nontrivial R] :
    IsLocallyAGraded R R 1 ∧ ∃ x : Fin 1 → R, Algebra.standardIdentity 1 x ≠ 0 :=
  ⟨isLocallyAGraded_self_one R, ⟨![1], by simp⟩⟩

end Algebra

/-! ### 4. Canonical Examples and Non-PI Separation -/

namespace Matrix

private def matrixSupportEquiv (n : ℕ) : (Fin n × Fin n) ≃ {p : ℤ × Fin n × Fin n | p.1 = 0} :=
  ⟨fun p ↦ ⟨(0, p.1, p.2), rfl⟩, fun a ↦ a.1.2, fun _ ↦ rfl,
    fun ⟨⟨_, _, _⟩, hd⟩ ↦ by cases hd; rfl⟩

/-- Full matrix algebras `Matrix (Fin n) (Fin n) R` carry a canonical degree-`0`
`LocallyAGradedBasis` of size `n`. -/
noncomputable def locallyAGradedBasis (R : Type u) [CommRing R] (n : ℕ) :
    Algebra.LocallyAGradedBasis R (Matrix (Fin n) (Fin n) R) n where
  support := {p | p.1 = 0}
  basis := (Matrix.stdBasis R (Fin n) (Fin n)).reindex (matrixSupportEquiv n)
  mul_basis_of_mem := by
    rintro ⟨⟨d₁, i, j⟩, hd₁⟩ ⟨⟨d₂, k, l⟩, hd₂⟩ hab _
    have h1 : d₁ = 0 := hd₁; have h2 : d₂ = 0 := hd₂; dsimp only at hab
    subst h1; subst h2; subst hab
    simp [matrixSupportEquiv, Module.Basis.reindex_apply, Matrix.stdBasis_eq_single]
  mul_basis_eq_zero := by
    rintro ⟨⟨d₁, i, j⟩, hd₁⟩ ⟨⟨d₂, k, l⟩, hd₂⟩ hnot
    have h1 : d₁ = 0 := hd₁; have h2 : d₂ = 0 := hd₂
    subst h1; subst h2
    have hne : j ≠ k := fun h ↦ hnot ⟨h, by simp⟩
    simp [matrixSupportEquiv, Module.Basis.reindex_apply, Matrix.stdBasis_eq_single, hne]

/-- Evaluation of `Matrix.locallyAGradedBasis` on each support triple `(0, i, j)`. -/
@[simp] theorem locallyAGradedBasis_basis (R : Type u) [CommRing R] (n : ℕ)
    (a : (locallyAGradedBasis R n).support) :
    (locallyAGradedBasis R n).basis a = Matrix.single a.1.2.1 a.1.2.2 (1 : R) := by
  rcases a with ⟨⟨_, i, j⟩, hd⟩; cases hd
  change ((Matrix.stdBasis R (Fin n) (Fin n)).reindex (matrixSupportEquiv n)) ⟨(0, i, j), rfl⟩ = _
  rw [Module.Basis.reindex_apply]; exact Matrix.stdBasis_eq_single R i j

/-- Every matrix algebra `Matrix (Fin n) (Fin n) R` is locally `A`-graded of size `n`. -/
theorem isLocallyAGraded (R : Type u) [CommRing R] (n : ℕ) :
    Algebra.IsLocallyAGraded R (Matrix (Fin n) (Fin n) R) n := ⟨locallyAGradedBasis R n⟩

/-- The upper-triangular matrix algebra `Matrix.blockTriangularSubalgebra R R (id : Fin n → Fin n)`
is locally `A`-graded of size `n`. -/
theorem isLocallyAGraded_blockTriangularSubalgebra (R : Type u) [CommRing R] (n : ℕ) :
    Algebra.IsLocallyAGraded R (Matrix.blockTriangularSubalgebra R R (id : Fin n → Fin n)) n := by
  let B := locallyAGradedBasis R n
  let T : Set B.support := {a | a.1.2.1 ≤ a.1.2.2}
  refine Algebra.IsLocallyAGraded.subalgebra B _ T (le_antisymm (fun M hM ↦ ?_) ?_)
  · have htri : M.BlockTriangular (id : Fin n → Fin n) := hM
    have hsum : ∑ a ∈ (B.basis.repr M).support, (B.basis.repr M a) • B.basis a = M := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using B.basis.linearCombination_repr M
    rw [← hsum]; refine Submodule.sum_mem _ fun a _ ↦ ?_
    by_cases hij : a.1.2.1 ≤ a.1.2.2
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, hij, rfl⟩)
    · have h0 : M a.1.2.1 a.1.2.2 = 0 := htri (lt_of_not_ge hij)
      have hre : B.basis.repr M a = M a.1.2.1 a.1.2.2 := by
        have hpt := congrArg (fun N : Matrix (Fin n) (Fin n) R ↦ N a.1.2.1 a.1.2.2) hsum
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, B, locallyAGradedBasis_basis,
          Matrix.single_apply] at hpt
        rw [← hpt, Finset.sum_eq_single a (fun c _ hca ↦ by
          have hne : ¬ (c.1.2.1 = a.1.2.1 ∧ c.1.2.2 = a.1.2.2) := fun ⟨h1, h2⟩ ↦
            hca (Subtype.ext (Prod.ext (c.2.trans a.2.symm) (Prod.ext h1 h2)))
          simp [hne]) (fun ha ↦ by simp [Finsupp.notMem_support_iff.mp ha])]
        simp [B]
      rw [hre, h0, zero_smul]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]; rintro _ ⟨a, haT, rfl⟩
    change (B.basis a).BlockTriangular (id : Fin n → Fin n)
    rw [show B.basis a = Matrix.single a.1.2.1 a.1.2.2 (1 : R) from locallyAGradedBasis_basis R n a]
    exact Matrix.blockTriangular_single haT (1 : R)

end Matrix

namespace Algebra

section PathAlgebraExamples

private def pathTriple {Q : Type v} [Quiver.{w} Q] {n : ℕ} (e : Q ≃ Fin n)
    (x : TauCeti.Quiver.TotalPath Q) : ℤ × Fin n × Fin n :=
  ((x.2.2.length : ℤ), e x.2.1, e x.1)

private lemma pathTriple_injective {Q : Type v} [Quiver.{w} Q] {n : ℕ} (e : Q ≃ Fin n)
    (huniq : ∀ {a b : Q} (p q : Quiver.Path a b), p.length = q.length → p = q) :
    Function.Injective (pathTriple e) := by
  rintro ⟨s₁, t₁, p₁⟩ ⟨s₂, t₂, p₂⟩ h
  simp only [pathTriple, Prod.mk.injEq, Nat.cast_inj] at h
  have hs := e.injective h.2.2; have ht := e.injective h.2.1
  subst hs; subst ht; rw [huniq p₁ p₂ h.1]

/-- Any finite-vertex quiver `Q` equipped with a vertex bijection `e : Q ≃ Fin n` and at most one
directed path of each length between any two vertices gives `TauCeti.pathAlgebra R Q` a canonical
`LocallyAGradedBasis R (TauCeti.pathAlgebra R Q) n` graded by path length. -/
noncomputable def LocallyAGradedBasis.pathAlgebra (R : Type u) [CommRing R]
    {Q : Type v} [Quiver.{w} Q] [Finite Q] {n : ℕ} (e : Q ≃ Fin n)
    (huniq : ∀ {a b : Q} (p q : Quiver.Path a b), p.length = q.length → p = q) :
    LocallyAGradedBasis R (TauCeti.pathAlgebra R Q) n := by
  let eqv := Equiv.ofInjective (pathTriple e) (pathTriple_injective e huniq)
  let bP : Module.Basis (Set.range (pathTriple e)) R (TauCeti.pathAlgebra R Q) :=
    (TauCeti.pathAlgebraBasis R Q).reindex eqv
  have hbP : ∀ x : TauCeti.Quiver.TotalPath Q,
      bP ⟨pathTriple e x, ⟨x, rfl⟩⟩ = TauCeti.PathAlgebra.ofPath x := fun x ↦ by
    have hsym : eqv.symm ⟨pathTriple e x, ⟨x, rfl⟩⟩ = x := eqv.injective (by simp [eqv])
    simp [bP, hsym]
  exact
    { support := Set.range (pathTriple e), basis := bP
      mul_basis_of_mem := by
        rintro ⟨_, ⟨s₁, t₁, p₁⟩, rfl⟩ ⟨_, ⟨s₂, t₂, p₂⟩, rfl⟩ hab hmem
        have hs : s₁ = t₂ := e.injective hab; subst hs
        have hcomp : pathTriple e ⟨s₂, t₁, p₂.comp p₁⟩ =
            ((p₁.length : ℤ) + (p₂.length : ℤ), e t₁, e s₂) := by
          simp [pathTriple, Quiver.Path.length_comp, add_comm]
        rw [hbP, hbP, TauCeti.PathAlgebra.ofPath_mul_ofPath_of_comp]
        rw [← hbP ⟨s₂, t₁, p₂.comp p₁⟩]
        exact congrArg bP (Subtype.ext hcomp)
      mul_basis_eq_zero := by
        rintro ⟨_, ⟨s₁, t₁, p₁⟩, rfl⟩ ⟨_, ⟨s₂, t₂, p₂⟩, rfl⟩ hnot
        have hne : t₂ ≠ s₁ := fun hs ↦ by
          subst hs
          exact hnot ⟨rfl, ⟨⟨s₂, t₁, p₂.comp p₁⟩, by
            simp [pathTriple, Quiver.Path.length_comp, add_comm]⟩⟩
        rw [hbP, hbP, TauCeti.PathAlgebra.ofPath_mul_ofPath_of_not_composable hne] }

/-- Membership in `(LocallyAGradedBasis.pathAlgebra R e huniq).support`: a triple `(d, i, j)` lies
in the support if and only if it is `((x.2.2.length : ℤ), e x.2.1, e x.1)` for some total path `x`.
-/
@[simp] theorem LocallyAGradedBasis.mem_pathAlgebra_support (R : Type u) [CommRing R]
    {Q : Type v} [Quiver.{w} Q] [Finite Q] {n : ℕ} (e : Q ≃ Fin n)
    (huniq : ∀ {a b : Q} (p q : Quiver.Path a b), p.length = q.length → p = q)
    (t : ℤ × Fin n × Fin n) :
    t ∈ (LocallyAGradedBasis.pathAlgebra R e huniq).support ↔
      ∃ x : TauCeti.Quiver.TotalPath Q, ((x.2.2.length : ℤ), e x.2.1, e x.1) = t :=
  Iff.rfl

/-- Evaluation of `LocallyAGradedBasis.pathAlgebra` on the triple of any basis path `x`. -/
theorem LocallyAGradedBasis.pathAlgebra_basis (R : Type u) [CommRing R]
    {Q : Type v} [Quiver.{w} Q] [Finite Q] {n : ℕ} (e : Q ≃ Fin n)
    (huniq : ∀ {a b : Q} (p q : Quiver.Path a b), p.length = q.length → p = q)
    (x : TauCeti.Quiver.TotalPath Q)
    (hx : ((x.2.2.length : ℤ), e x.2.1, e x.1) ∈
      (LocallyAGradedBasis.pathAlgebra R e huniq).support) :
    (LocallyAGradedBasis.pathAlgebra R e huniq).basis ⟨_, hx⟩ =
      TauCeti.PathAlgebra.ofPath x := by
  let eqv := Equiv.ofInjective (pathTriple e) (pathTriple_injective e huniq)
  change ((TauCeti.pathAlgebraBasis R Q).reindex eqv) ⟨pathTriple e x, hx⟩ = _
  rw [Module.Basis.reindex_apply, TauCeti.coe_pathAlgebraBasis]
  exact congrArg TauCeti.PathAlgebra.ofPath (eqv.injective (by rw [Equiv.apply_symm_apply]; rfl))

/-- Path algebras of finite-vertex quivers with unique paths per `(length, source, target)` are
locally `A`-graded. -/
theorem isLocallyAGraded_pathAlgebra (R : Type u) [CommRing R]
    {Q : Type v} [Quiver.{w} Q] [Finite Q] {n : ℕ} (e : Q ≃ Fin n)
    (huniq : ∀ {a b : Q} (p q : Quiver.Path a b), p.length = q.length → p = q) :
    IsLocallyAGraded R (TauCeti.pathAlgebra R Q) n :=
  ⟨LocallyAGradedBasis.pathAlgebra R e huniq⟩

/-- The path algebra `TauCeti.pathAlgebra R (TauCeti.LineQuiver n)` of the linearly oriented
type-$A_n$ quiver is locally `A`-graded of size `n`. -/
theorem isLocallyAGraded_pathAlgebra_lineQuiver (R : Type u) [CommRing R] (n : ℕ) :
    IsLocallyAGraded R (TauCeti.pathAlgebra R (TauCeti.LineQuiver n)) n :=
  isLocallyAGraded_pathAlgebra R
    (TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph n)
      (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)).symm
    fun p q _ ↦ Subsingleton.elim p q

/-- The path algebra of the `n`-cycle quiver `TauCeti.CyclicMcKayQuiver n (fun _ : Unit ↦ 1)`
(`n ≥ 1`) is locally `A`-graded of size `n`. -/
theorem isLocallyAGraded_pathAlgebra_cyclicQuiver (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    IsLocallyAGraded R
      (TauCeti.pathAlgebra R (TauCeti.CyclicMcKayQuiver n (fun _ : Unit ↦ (1 : ZMod n)))) n := by
  refine isLocallyAGraded_pathAlgebra R
    ((TauCeti.CyclicMcKayQuiver.equivZMod n (fun _ : Unit ↦ (1 : ZMod n))).trans
      (ZMod.finEquiv n).symm.toEquiv) ?_
  intro a b p q hlen
  induction p with
  | nil => cases q with | nil => rfl | cons _ _ => simp at hlen
  | @cons m₁ _ p' e₁ ih =>
    cases q with
    | nil => simp at hlen
    | @cons m₂ _ q' e₂ =>
      have hm : m₁ = m₂ := TauCeti.CyclicMcKayQuiver.ext (add_right_cancel (e₁.2.trans e₂.2.symm))
      subst hm; have he : e₁ = e₂ := Subtype.ext (Subsingleton.elim e₁.1 e₂.1); subst he
      simp only [Quiver.Path.length_cons, Nat.add_right_cancel_iff] at hlen; rw [ih q' hlen]

/-- Any quotient of a locally `A`-graded path algebra `TauCeti.pathAlgebra R Q` by a two-sided
monomial ideal (spanned over `R` by a subset `M` of basis paths) is locally `A`-graded of size
`n`. -/
theorem isLocallyAGraded_pathAlgebra_quotient (R : Type u) [CommRing R]
    {Q : Type v} [Quiver.{w} Q] [Finite Q] {n : ℕ} (e : Q ≃ Fin n)
    (huniq : ∀ {a b : Q} (p q : Quiver.Path a b), p.length = q.length → p = q)
    (I : Ideal (TauCeti.pathAlgebra R Q)) [I.IsTwoSided] (M : Set (TauCeti.Quiver.TotalPath Q))
    (hI : (I : Set (TauCeti.pathAlgebra R Q)) =
      (Submodule.span R (TauCeti.PathAlgebra.ofPath (k := R) '' M) :
        Set (TauCeti.pathAlgebra R Q))) :
    IsLocallyAGraded R (TauCeti.pathAlgebra R Q ⧸ I) n := by
  let B := LocallyAGradedBasis.pathAlgebra R e huniq
  let T : Set B.support := {a | ∃ x ∈ M, pathTriple e x = a.1}
  have himg : B.basis '' T = TauCeti.PathAlgebra.ofPath (k := R) '' M := by
    ext y; constructor
    · rintro ⟨⟨_, hp⟩, ⟨x, hxM, rfl⟩, rfl⟩
      exact ⟨x, hxM, (LocallyAGradedBasis.pathAlgebra_basis R e huniq x hp).symm⟩
    · rintro ⟨x, hxM, rfl⟩
      have hx : pathTriple e x ∈ B.support := ⟨x, rfl⟩
      exact ⟨⟨_, hx⟩, ⟨x, hxM, rfl⟩, LocallyAGradedBasis.pathAlgebra_basis R e huniq x hx⟩
  exact IsLocallyAGraded.quotient B I T (by rw [hI, himg])

end PathAlgebraExamples

section NonPISeparation

private def encodeNatWord : List ℕ → List (Fin 2)
  | [] => []
  | k :: l => List.replicate k (1 : Fin 2) ++ (0 : Fin 2) :: encodeNatWord l

private lemma encodeNatWord_append (l₁ l₂ : List ℕ) :
    encodeNatWord (l₁ ++ l₂) = encodeNatWord l₁ ++ encodeNatWord l₂ := by
  induction l₁ with
  | nil => rfl
  | cons _ _ ih => simp [encodeNatWord, ih, List.append_assoc]

private lemma encodeNatWord_injective : Function.Injective encodeNatWord := by
  have hnotlt : ∀ {a b : ℕ} {t₁ t₂ : List ℕ}, a < b →
      encodeNatWord (a :: t₁) ≠ encodeNatWord (b :: t₂) := fun {a b t₁ t₂} hlt h ↦ by
    have hget := congrArg (fun l : List (Fin 2) ↦ l[a]?) h
    have hl : (encodeNatWord (a :: t₁))[a]? = some (0 : Fin 2) := by simp [encodeNatWord]
    have hr : (encodeNatWord (b :: t₂))[a]? = some (1 : Fin 2) := by
      simp [encodeNatWord, List.getElem?_append_left, hlt]
    rw [hl, hr] at hget; exact absurd (Option.some.inj hget) (by decide)
  intro l₁; induction l₁ with
  | nil =>
    rintro (_ | ⟨_, _⟩) h
    · rfl
    · have := congrArg List.length h; simp [encodeNatWord] at this
  | cons k₁ t₁ ih =>
    rintro (_ | ⟨k₂, t₂⟩) h
    · have := congrArg List.length h; simp [encodeNatWord] at this
    · have hk : k₁ = k₂ := by
        rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
        · exact absurd h (hnotlt hlt)
        · exact heq
        · exact absurd h.symm (hnotlt hgt)
      subst hk
      simp only [encodeNatWord, List.append_cancel_left_eq, List.cons.injEq, true_and] at h
      rw [ih h]

/-- Over any nontrivial commutative ring `R`, the 2-generator free associative algebra
`FreeAlgebra R (Fin 2)` is **not** a `PI`-algebra. -/
theorem not_isPI_freeAlgebra_fin_two (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsPI R (FreeAlgebra R (Fin 2)) := by
  let ψ : FreeMonoid ℕ →* FreeMonoid (Fin 2) :=
    ⟨⟨fun w ↦ FreeMonoid.ofList (encodeNatWord w.toList), rfl⟩,
      fun x y ↦ FreeMonoid.ext (encodeNatWord_append x.toList y.toList)⟩
  have hψ_inj : Function.Injective ψ := fun x y h ↦
    FreeMonoid.ext <| encodeNatWord_injective <| congrArg FreeMonoid.toList h
  let φ : FreeAlgebra R ℕ →ₐ[R] FreeAlgebra R (Fin 2) :=
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.toAlgHom).comp <|
      (MonoidAlgebra.mapDomainAlgHom R R ψ).comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAlgHom
  have hmap_inj : Function.Injective (MonoidAlgebra.mapDomainAlgHom R R ψ) := fun a b hab ↦ by
    have hc : a.coeff = b.coeff := Finsupp.mapDomain_injective hψ_inj
      (by simpa [MonoidAlgebra.mapDomainAlgHom, MonoidAlgebra.mapDomain] using hab)
    exact (MonoidAlgebra.ofCoeff_coeff a).symm.trans (hc ▸ MonoidAlgebra.ofCoeff_coeff b)
  have hφ_inj : Function.Injective φ :=
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := Fin 2)).symm.injective.comp <|
      hmap_inj.comp (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := ℕ)).injective
  intro hPI; exact not_isPI_freeAlgebra_nat (IsPI.of_injective φ hφ_inj)

/-- Non-membership / separation witness: over any nontrivial commutative ring `R`,
`FreeAlgebra R (Fin 2)` is not locally `A`-graded of any size `n`. -/
theorem not_isLocallyAGraded_freeAlgebra_fin_two (R : Type u) [CommRing R] [Nontrivial R] (n : ℕ) :
    ¬ IsLocallyAGraded R (FreeAlgebra R (Fin 2)) n := fun h ↦
  not_isPI_freeAlgebra_fin_two R h.isPI

end NonPISeparation

end Algebra
