module

public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.Anticanonical
public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.Basic
public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.PolarizedModel
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
public import PaperLib.Meta.Megatheorem

/-!
# Mori's Theorem, Andreatta–Wiśniewski's Ample Tangent Subsheaf Theorem, and Wahl's Theorem

This module declares the two canonical proved `megatheorem` pillars of projective-space
characterization by tangent-bundle positivity—Mori's proof of the Hartshorne conjecture in
arbitrary characteristic (`AlgebraicGeometry.mori_hartshorne_projectiveSpace`) and the
Andreatta–Wiśniewski classification of ample locally free subsheaves of the tangent bundle in
characteristic zero (`AlgebraicGeometry.andreatta_wisniewski_ample_tangent_subsheaf`)—and proves
Wahl's ample tangent line-subsheaf theorem (`AlgebraicGeometry.wahl_ample_tangent_lineSubsheaf`)
together with standard structural `@[megatheorem_corollary]` consequences. It also establishes
unmarked (under standard Lean axioms) base-case witnesses on $\mathbb{P}^1_K$ and $\mathbb{P}^n_K$
realizing every
branch of both theorems, as well as sharpness under standard Lean axioms counterexamples on
$\mathbb{A}^1_K$ (failure
without properness) and elliptic Weierstrass curves (failure without ampleness).

## Main declarations

* `AlgebraicGeometry.mori_hartshorne_projectiveSpace`: canonical arbitrary-characteristic
  `megatheorem` pillar (Mori 1979) characterizing smooth projective varieties of positive dimension
  with ample tangent bundle over an algebraically closed field as projective space $\mathbb{P}^n_K$.
* `AlgebraicGeometry.andreatta_wisniewski_ample_tangent_subsheaf`: canonical characteristic-zero
  `megatheorem` pillar (Andreatta–Wiśniewski 2001) classifying smooth projective varieties $X$
  over an algebraically closed field of characteristic zero carrying an ample constant-rank-$r$
  subsheaf $\mathcal{E} \hookrightarrow \mathcal{T}_{X/K}$ into
  $(\mathbb{P}^n_K, \mathcal{O}_{\mathbb{P}^n_K}(1)^{\oplus r})$ or
  $(\mathbb{P}^n_K, \mathcal{T}_{\mathbb{P}^n_K/K})$ ($r = n$).
* `AlgebraicGeometry.isAmple_relativeTangentSheaf_of_isProjectiveSpaceOver_one`,
  `AlgebraicGeometry.isSmoothProjectiveVarietyOver_projectiveSpace`: unmarked (Lean with standard
  axioms) helpers for
  smoothness, projectivity, and dimension-$1$ tangent ampleness of projective space.
* `AlgebraicGeometry.topologicalKrullDim_eq_of_isAmple_relativeTangentSheaf`,
  `AlgebraicGeometry.eq_of_isAmple_relativeTangentSheaf_and_isProjectiveSpaceOver`,
  `AlgebraicGeometry.isProjectiveSpaceOver_iff_eq_of_isAmple_relativeTangentSheaf`,
  `AlgebraicGeometry.not_isAmple_relativeTangentSheaf_of_not_isProjectiveSpaceOver`,
  `AlgebraicGeometry.isAmple_relativeTangentSheaf_iff_isProjectiveSpaceOver_of_dim_one`:
  `@[megatheorem_corollary]` consequences of Mori's theorem.
* `AlgebraicGeometry.isPolarizedProjectiveSpaceSplitOver_of_ne_dim`,
  `AlgebraicGeometry.isProjectiveSpaceOver_of_ample_tangent_subsheaf`,
  `AlgebraicGeometry.not_exists_ample_tangent_subsheaf_of_not_isProjectiveSpaceOver`,
  `AlgebraicGeometry.wahl_ample_tangent_lineSubsheaf`,
  `AlgebraicGeometry.wahl_ample_tangent_lineSubsheaf_or`,
  `AlgebraicGeometry.isPolarizedProjectiveSpaceOver_of_ample_tangent_lineSubsheaf_of_two_le_dim`,
  `AlgebraicGeometry.isProjectiveSpaceOver_of_ample_tangent_lineSubsheaf`,
  `AlgebraicGeometry.not_exists_ample_tangent_lineSubsheaf_of_not_isProjectiveSpaceOver`:
  `@[megatheorem_corollary]` consequences of Andreatta–Wiśniewski's theorem, including Wahl's
  theorem as the rank-$1$ specialization.
* `AlgebraicGeometry.mori_witness_projectiveLine`,
  `AlgebraicGeometry.mori_witness_projectiveSpace_one`,
  `AlgebraicGeometry.mori_witness_projectiveSpace`,
  `AlgebraicGeometry.andreatta_wisniewski_witness_projectiveLine_split`,
  `AlgebraicGeometry.andreatta_wisniewski_witness_projectiveLine_tangent`,
  `AlgebraicGeometry.mori_sharpness_affineLine_not_proper`,
  `AlgebraicGeometry.andreatta_wisniewski_sharpness_affineLine_not_proper`,
  `AlgebraicGeometry.andreatta_wisniewski_sharpness_elliptic_not_ample`:
  unmarked (under standard Lean axioms) base-case witnesses and hypothesis-sharpness
  counterexamples.
-/

public section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

/-! ### 1. standard Lean axioms Projective-Space Smoothness and Dimension-One Tangent Ampleness
-/

section PureHelpers

/-- Over any field `K`, projective `n`-space `projectiveSpace K n` is a smooth projective variety
over `K`. -/
theorem isSmoothProjectiveVarietyOver_projectiveSpace (K : Type u) [Field K] (n : ℕ) :
    (projectiveSpace K n).IsSmoothProjectiveVarietyOver K := by
  let e : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin (n + 1) → K)) ≅
      projectiveSpace K n :=
    projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin (n + 1)))
  have : e.symm.hom.IsOver (Spec (.of K)) := ⟨by
    change e.inv ≫ _ = _
    exact comp_over e.inv (Spec (.of K))⟩
  exact (Scheme.isSmoothProjectiveVarietyOver_iff_of_iso K e.symm).mpr inferInstance

/-- Over any field `K`, every smooth `K`-scheme isomorphic to $\mathbb{P}^1_K$ has ample relative
tangent sheaf. -/
theorem isAmple_relativeTangentSheaf_of_isProjectiveSpaceOver_one
    (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] (hX : X.IsProjectiveSpaceOver K 1) :
    (relativeTangentSheaf K X).IsAmple := by
  obtain ⟨e, he⟩ := hX
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of K)) := by
    rw [← he.comp_over]
    simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + 1)
      (e.hom ≫ (projectiveSpace K 1 ↘ Spec (.of K))))
  let eP : projectiveLine K ≅ projectiveSpace K 1 :=
    projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin 2))
  let e' : X ≅ projectiveLine K := e ≪≫ eP.symm
  have : e'.hom.IsOver (Spec (.of K)) := ⟨by
    simp only [e', Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [comp_over eP.inv (Spec (.of K)), he.comp_over]⟩
  have hA : (anticanonicalSheaf K X).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, mk_anticanonicalSheaf,
      ← pullback_anticanonicalClass_of_iso K e']
    exact (instIsSmoothFanoOverProjectiveLine K).isAmple_anticanonicalClass.pullback_of_isAffineHom
      e'.hom
  exact FiniteLocallyFreeSheaf.isAmple_of_iso_invertible
    (relativeTangentSheafIsoAnticanonicalSheaf K X) hA

end PureHelpers

/-! ### 2. Canonical Mori and Andreatta–Wiśniewski Megatheorems -/

section Pillars

/-- **Mori's Proof of the Hartshorne Conjecture** (Mori 1979, *Ann. of Math.* 110, 593–606):
over an algebraically closed field `K` of arbitrary characteristic, every smooth projective
variety `X` of positive dimension `n ≥ 1` whose relative tangent bundle $\mathcal{T}_{X/K}$ is
ample is $K$-isomorphic to projective $n$-space $\mathbb{P}^n_K$. -/
megatheorem mori_hartshorne_projectiveSpace
    (K : Type u) [Field K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (hT : (relativeTangentSheaf K X).IsAmple) :
    X.IsProjectiveSpaceOver K n

/-- **Andreatta–Wiśniewski Ample Tangent Subsheaf Theorem** (Andreatta–Wiśniewski 2001,
*Invent. Math.* 146, 209–217): over an algebraically closed field `K` of characteristic
zero, let `X` be a smooth projective variety of dimension `n ≥ 1`, and let `E` be an ample finite
locally free sheaf of constant rank `r ≥ 1` on `X` admitting a monomorphism
$\mathcal{E} \hookrightarrow \mathcal{T}_{X/K}$. Then either
$(X, \mathcal{E}) \cong (\mathbb{P}^n_K, \mathcal{O}_{\mathbb{P}^n_K}(1)^{\oplus r})$, or
$r = n$ and $(X, \mathcal{E}) \cong (\mathbb{P}^n_K, \mathcal{T}_{\mathbb{P}^n_K/K})$. -/
megatheorem andreatta_wisniewski_ample_tangent_subsheaf
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n r : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))]
    (hn : 1 ≤ n) (hr : 1 ≤ r)
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X r)
    (hE : E.obj.IsAmple)
    (hSub : ∃ φ : E.obj ⟶ relativeTangentSheaf K X, Mono φ) :
    X.IsPolarizedProjectiveSpaceSplitOver K n r E.obj ∨
      (r = n ∧ X.IsPolarizedProjectiveSpaceTangentOver K n E.obj)

end Pillars

/-! ### 3. Corollaries of Mori's Theorem -/

section MoriCorollaries

/-- A smooth projective variety of relative dimension `n ≥ 1` over an algebraically closed field
with ample relative tangent sheaf has topological Krull dimension `n`. -/
@[megatheorem_corollary]
theorem topologicalKrullDim_eq_of_isAmple_relativeTangentSheaf
    (K : Type u) [Field K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (hT : (relativeTangentSheaf K X).IsAmple) :
    topologicalKrullDim X = n :=
  (mori_hartshorne_projectiveSpace K X n hn hT).topologicalKrullDim_eq

/-- If a smooth projective variety `X` of relative dimension `n ≥ 1` over an algebraically closed
field has ample relative tangent sheaf and is $K$-isomorphic to $\mathbb{P}^m_K$, then `n = m`. -/
@[megatheorem_corollary]
theorem eq_of_isAmple_relativeTangentSheaf_and_isProjectiveSpaceOver
    (K : Type u) [Field K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n m : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (hT : (relativeTangentSheaf K X).IsAmple) (hP : X.IsProjectiveSpaceOver K m) :
    n = m :=
  Scheme.IsProjectiveSpaceOver.eq_of_isProjectiveSpaceOver K
    (mori_hartshorne_projectiveSpace K X n hn hT) hP

/-- Dimension uniqueness biconditional for Mori's theorem: if a smooth projective variety `X` of
relative dimension `n ≥ 1` over an algebraically closed field has ample relative tangent sheaf,
then `X` is $K$-isomorphic to $\mathbb{P}^m_K$ if and only if `m = n`. -/
@[megatheorem_corollary]
theorem isProjectiveSpaceOver_iff_eq_of_isAmple_relativeTangentSheaf
    (K : Type u) [Field K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n m : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (hT : (relativeTangentSheaf K X).IsAmple) :
    X.IsProjectiveSpaceOver K m ↔ m = n :=
  ⟨fun hP ↦ (eq_of_isAmple_relativeTangentSheaf_and_isProjectiveSpaceOver
      K X n m hn hT hP).symm,
    fun hmn ↦ hmn ▸ mori_hartshorne_projectiveSpace K X n hn hT⟩

/-- Contrapositive of Mori's theorem: a smooth projective variety of relative dimension `n ≥ 1`
over an algebraically closed field that is not $K$-isomorphic to $\mathbb{P}^n_K$ does not have an
ample relative tangent sheaf. -/
@[megatheorem_corollary]
theorem not_isAmple_relativeTangentSheaf_of_not_isProjectiveSpaceOver
    (K : Type u) [Field K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (hnot : ¬ X.IsProjectiveSpaceOver K n) :
    ¬ (relativeTangentSheaf K X).IsAmple :=
  fun hT ↦ hnot (mori_hartshorne_projectiveSpace K X n hn hT)

/-- On a smooth projective curve `X` over an algebraically closed field `K`, the relative tangent
sheaf $\mathcal{T}_{X/K}$ is ample if and only if `X` is $K$-isomorphic to $\mathbb{P}^1_K$. -/
@[megatheorem_corollary]
theorem isAmple_relativeTangentSheaf_iff_isProjectiveSpaceOver_of_dim_one
    (K : Type u) [Field K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] :
    (relativeTangentSheaf K X).IsAmple ↔ X.IsProjectiveSpaceOver K 1 :=
  ⟨fun hT ↦ mori_hartshorne_projectiveSpace K X 1 le_rfl hT,
    isAmple_relativeTangentSheaf_of_isProjectiveSpaceOver_one K X⟩

end MoriCorollaries

/-! ### 4. Corollaries of Andreatta–Wiśniewski's Theorem and Wahl's Theorem -/

section AndreattaWisniewskiWahlCorollaries

/-- When `r ≠ n`, the tangent-bundle branch of Andreatta–Wiśniewski is excluded and `(X, E)` is
strictly isomorphic to $(\mathbb{P}^n_K, \mathcal{O}_{\mathbb{P}^n_K}(1)^{\oplus r})$. -/
@[megatheorem_corollary]
theorem isPolarizedProjectiveSpaceSplitOver_of_ne_dim
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n r : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))]
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hne : r ≠ n)
    (E : FiniteLocallyFreeSheaf.FixedRank X r) (hE : E.obj.IsAmple)
    (hSub : ∃ φ : E.obj ⟶ relativeTangentSheaf K X, Mono φ) :
    X.IsPolarizedProjectiveSpaceSplitOver K n r E.obj := by
  rcases andreatta_wisniewski_ample_tangent_subsheaf K X n r hn hr E hE hSub with
    hsplit | ⟨heq, -⟩
  · exact hsplit
  · exact (hne heq).elim

/-- Unpolarized form of Andreatta–Wiśniewski's theorem: any smooth projective variety of
dimension `n ≥ 1` over an algebraically closed field of characteristic zero whose tangent bundle
contains an ample constant-rank-`r` (`r ≥ 1`) locally free subsheaf is $K$-isomorphic to
$\mathbb{P}^n_K$. -/
@[megatheorem_corollary]
theorem isProjectiveSpaceOver_of_ample_tangent_subsheaf
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n r : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))]
    (hn : 1 ≤ n) (hr : 1 ≤ r)
    (E : FiniteLocallyFreeSheaf.FixedRank X r) (hE : E.obj.IsAmple)
    (hSub : ∃ φ : E.obj ⟶ relativeTangentSheaf K X, Mono φ) :
    X.IsProjectiveSpaceOver K n := by
  rcases andreatta_wisniewski_ample_tangent_subsheaf K X n r hn hr E hE hSub with
    hsplit | ⟨-, htan⟩
  · exact hsplit.isProjectiveSpaceOver
  · exact htan.isProjectiveSpaceOver

/-- Contrapositive of Andreatta–Wiśniewski's theorem: a smooth projective variety of dimension
`n ≥ 1` over an algebraically closed field of characteristic zero that is not $K$-isomorphic to
$\mathbb{P}^n_K$ admits no ample constant-rank-`r` (`r ≥ 1`) locally free subsheaf of
$\mathcal{T}_{X/K}$. -/
@[megatheorem_corollary]
theorem not_exists_ample_tangent_subsheaf_of_not_isProjectiveSpaceOver
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n r : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))]
    (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hnot : ¬ X.IsProjectiveSpaceOver K n) :
    ¬ ∃ E : FiniteLocallyFreeSheaf.FixedRank X r,
      E.obj.IsAmple ∧ ∃ φ : E.obj ⟶ relativeTangentSheaf K X, Mono φ := by
  rintro ⟨E, hE, hSub⟩
  exact hnot (isProjectiveSpaceOver_of_ample_tangent_subsheaf K X n r hn hr E hE hSub)

/-- **Wahl's Ample Tangent Line-Subsheaf Theorem** (Wahl 1983, *Invent. Math.* 72, 315–322):
over an algebraically closed field `K` of characteristic zero, if a smooth projective variety `X`
of dimension `n ≥ 1` admits an ample invertible sheaf `L` with a monomorphism
$\mathcal{L} \hookrightarrow \mathcal{T}_{X/K}$, then either
$(X, \mathcal{L}) \cong (\mathbb{P}^n_K, \mathcal{O}_{\mathbb{P}^n_K}(1))$, or $n = 1$ and
$(X, \mathcal{L}) \cong (\mathbb{P}^1_K, \mathcal{O}_{\mathbb{P}^1_K}(2))$.
Proved as the rank-$1$ specialization of `andreatta_wisniewski_ample_tangent_subsheaf`. -/
@[megatheorem_corollary]
theorem wahl_ample_tangent_lineSubsheaf
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (hSub : ∃ φ : (InvertibleSheaf.toFiniteLocallyFree X).obj L ⟶ relativeTangentSheaf K X,
      Mono φ) :
    X.IsPolarizedProjectiveSpaceOver K n L ∨
      (n = 1 ∧ X.IsPolarizedProjectiveLineQuadricOver K L) := by
  have hE : ((InvertibleSheaf.toFixedRankOne X).obj L).obj.IsAmple := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj,
      FiniteLocallyFreeSheaf.isAmple_toFiniteLocallyFree_iff]
    exact hL
  have hSub' : ∃ φ : ((InvertibleSheaf.toFixedRankOne X).obj L).obj ⟶
      relativeTangentSheaf K X, Mono φ := by
    obtain ⟨φ, _⟩ := hSub
    exact ⟨(eqToIso (InvertibleSheaf.toFixedRankOne_obj_obj X L)).hom ≫ φ, mono_comp _ _⟩
  rcases andreatta_wisniewski_ample_tangent_subsheaf K X n 1 hn le_rfl
      ((InvertibleSheaf.toFixedRankOne X).obj L) hE hSub' with hsplit | ⟨h1n, htan⟩
  · left
    rw [InvertibleSheaf.toFixedRankOne_obj_obj] at hsplit
    exact hsplit.isPolarizedProjectiveSpaceOver_of_rank_one
  · right
    have hn1 : n = 1 := h1n.symm
    subst hn1
    rw [InvertibleSheaf.toFixedRankOne_obj_obj] at htan
    exact ⟨rfl, htan.isPolarizedProjectiveLineQuadricOver_of_rank_one⟩

/-- Disjunctive form of Wahl's theorem without the explicit `n = 1` side equality in the conic
branch. -/
@[megatheorem_corollary]
theorem wahl_ample_tangent_lineSubsheaf_or
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (hSub : ∃ φ : (InvertibleSheaf.toFiniteLocallyFree X).obj L ⟶ relativeTangentSheaf K X,
      Mono φ) :
    X.IsPolarizedProjectiveSpaceOver K n L ∨ X.IsPolarizedProjectiveLineQuadricOver K L :=
  (wahl_ample_tangent_lineSubsheaf K X n hn L hL hSub).imp_right And.right

/-- In dimension `n ≥ 2`, Wahl's theorem collapses strictly to
$(X, \mathcal{L}) \cong (\mathbb{P}^n_K, \mathcal{O}_{\mathbb{P}^n_K}(1))$. -/
@[megatheorem_corollary]
theorem isPolarizedProjectiveSpaceOver_of_ample_tangent_lineSubsheaf_of_two_le_dim
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 2 ≤ n)
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (hSub : ∃ φ : (InvertibleSheaf.toFiniteLocallyFree X).obj L ⟶ relativeTangentSheaf K X,
      Mono φ) :
    X.IsPolarizedProjectiveSpaceOver K n L := by
  rcases wahl_ample_tangent_lineSubsheaf K X n (le_trans (by decide) hn) L hL hSub with
    hP | ⟨hn1, -⟩
  · exact hP
  · omega

/-- Unpolarized form of Wahl's theorem: any smooth projective variety of dimension `n ≥ 1` over an
algebraically closed field of characteristic zero whose tangent bundle contains an ample line
subsheaf is $K$-isomorphic to $\mathbb{P}^n_K$. -/
@[megatheorem_corollary]
theorem isProjectiveSpaceOver_of_ample_tangent_lineSubsheaf
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (hSub : ∃ φ : (InvertibleSheaf.toFiniteLocallyFree X).obj L ⟶ relativeTangentSheaf K X,
      Mono φ) :
    X.IsProjectiveSpaceOver K n := by
  rcases wahl_ample_tangent_lineSubsheaf K X n hn L hL hSub with hP | ⟨rfl, hQ⟩
  · exact hP.isProjectiveSpaceOver
  · exact hQ.isProjectiveSpaceOver

/-- Contrapositive of Wahl's theorem: a smooth projective variety of dimension `n ≥ 1` over an
algebraically closed field of characteristic zero that is not $K$-isomorphic to $\mathbb{P}^n_K$
admits no ample line subsheaf of $\mathcal{T}_{X/K}$. -/
@[megatheorem_corollary]
theorem not_exists_ample_tangent_lineSubsheaf_of_not_isProjectiveSpaceOver
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsSmoothProjectiveVarietyOver K]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of K))] (hn : 1 ≤ n)
    (hnot : ¬ X.IsProjectiveSpaceOver K n) :
    ¬ ∃ L : InvertibleSheaf X, L.IsAmple ∧
      ∃ φ : (InvertibleSheaf.toFiniteLocallyFree X).obj L ⟶ relativeTangentSheaf K X,
        Mono φ := by
  rintro ⟨L, hL, hSub⟩
  exact hnot (isProjectiveSpaceOver_of_ample_tangent_lineSubsheaf K X n hn L hL hSub)

end AndreattaWisniewskiWahlCorollaries

/-! ### 5. Unmarked Base-Case (under standard Lean axioms) Witnesses and Sharpness Counterexamples
-/

section PureWitnessesAndSharpness

variable (K : Type u) [Field K]

/-- Base-case (under standard Lean axioms) witness for Mori's theorem on `projectiveLine K`:
$\mathbb{P}^1_K$ is a
smooth projective variety of relative dimension $1$ with ample relative tangent sheaf and
satisfies `IsProjectiveSpaceOver K 1`. -/
theorem mori_witness_projectiveLine :
    (projectiveLine K).IsSmoothProjectiveVarietyOver K ∧
      SmoothOfRelativeDimension 1 (projectiveLine K ↘ Spec (.of K)) ∧
      (relativeTangentSheaf K (projectiveLine K)).IsAmple ∧
      (projectiveLine K).IsProjectiveSpaceOver K 1 :=
  ⟨inferInstance, inferInstance, isAmple_relativeTangentSheaf_projectiveLine K,
    Scheme.isProjectiveSpaceOver_projectiveLine K⟩

/-- Base-case (under standard Lean axioms) witness for Mori's theorem on `projectiveSpace K 1`: the
standard coordinate
projective line $\mathbb{P}^1_K$ is a smooth projective variety of relative dimension $1$ with
ample relative tangent sheaf and satisfies `IsProjectiveSpaceOver K 1`. -/
theorem mori_witness_projectiveSpace_one :
    (projectiveSpace K 1).IsSmoothProjectiveVarietyOver K ∧
      SmoothOfRelativeDimension 1 (projectiveSpace K 1 ↘ Spec (.of K)) ∧
      (relativeTangentSheaf K (projectiveSpace K 1)).IsAmple ∧
      (projectiveSpace K 1).IsProjectiveSpaceOver K 1 :=
  ⟨isSmoothProjectiveVarietyOver_projectiveSpace K 1, inferInstance,
    isAmple_relativeTangentSheaf_of_isProjectiveSpaceOver_one K (projectiveSpace K 1)
      (Scheme.isProjectiveSpaceOver_self K 1),
    Scheme.isProjectiveSpaceOver_self K 1⟩

/-- Under standard Lean axioms, witness verifying that for every dimension `n`, `projectiveSpace K
n` is a smooth
projective variety of relative dimension `n` satisfying `IsProjectiveSpaceOver K n`. -/
theorem mori_witness_projectiveSpace (n : ℕ) :
    (projectiveSpace K n).IsSmoothProjectiveVarietyOver K ∧
      SmoothOfRelativeDimension n (projectiveSpace K n ↘ Spec (.of K)) ∧
      (projectiveSpace K n).IsProjectiveSpaceOver K n :=
  ⟨isSmoothProjectiveVarietyOver_projectiveSpace K n, inferInstance,
    Scheme.isProjectiveSpaceOver_self K n⟩

/-- Base-case (under standard Lean axioms) witness realizing the split branch $(\mathbb{P}^n_K,
\mathcal{O}(1)^{\oplus
r})$ of Andreatta–Wiśniewski and Wahl on `projectiveLine K` with
$\mathcal{L} = \mathcal{O}_{\mathbb{P}^1_K}(1)$. -/
theorem andreatta_wisniewski_witness_projectiveLine_split :
    let L := symTwistingOne K (Fin 2 → K)
    let E := (InvertibleSheaf.toFixedRankOne (projectiveLine K)).obj L
    (projectiveLine K).IsSmoothProjectiveVarietyOver K ∧
      L.IsAmple ∧ E.obj.IsAmple ∧
      (∃ φ : E.obj ⟶ relativeTangentSheaf K (projectiveLine K), Mono φ) ∧
      (projectiveLine K).IsPolarizedProjectiveSpaceSplitOver K 1 1 E.obj ∧
      (projectiveLine K).IsPolarizedProjectiveSpaceOver K 1 L := by
  dsimp only
  have hpol : (projectiveLine K).IsPolarizedProjectiveSpaceOver K 1
      (symTwistingOne K (Fin 2 → K)) :=
    Scheme.isPolarizedProjectiveSpaceOver_projectiveLine K
  have hL : (symTwistingOne K (Fin 2 → K)).IsAmple := hpol.isAmple
  have hE : ((InvertibleSheaf.toFixedRankOne (projectiveLine K)).obj
      (symTwistingOne K (Fin 2 → K))).obj.IsAmple := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj,
      FiniteLocallyFreeSheaf.isAmple_toFiniteLocallyFree_iff]
    exact hL
  have hSub : ∃ φ : ((InvertibleSheaf.toFixedRankOne (projectiveLine K)).obj
      (symTwistingOne K (Fin 2 → K))).obj ⟶ relativeTangentSheaf K (projectiveLine K),
      Mono φ := by
    obtain ⟨φ, _⟩ := nonempty_mono_twistingOne_relativeTangentSheaf_projectiveLine K
    exact ⟨(eqToIso (InvertibleSheaf.toFixedRankOne_obj_obj (projectiveLine K)
      (symTwistingOne K (Fin 2 → K)))).hom ≫ φ, mono_comp _ _⟩
  have hSplit : (projectiveLine K).IsPolarizedProjectiveSpaceSplitOver K 1 1
      ((InvertibleSheaf.toFixedRankOne (projectiveLine K)).obj
        (symTwistingOne K (Fin 2 → K))).obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj]
    exact hpol.isPolarizedProjectiveSpaceSplitOver_one
  exact ⟨inferInstance, hL, hE, hSub, hSplit, hpol⟩

/-- Base-case (under standard Lean axioms) witness realizing the tangent-bundle / conic branch
$(\mathbb{P}^1_K, \mathcal{T}_{\mathbb{P}^1_K/K}) \cong (\mathbb{P}^1_K, \mathcal{O}(2))$ of
Andreatta–Wiśniewski and Wahl on `projectiveLine K`. -/
theorem andreatta_wisniewski_witness_projectiveLine_tangent :
    let L := anticanonicalSheaf K (projectiveLine K)
    let E := (InvertibleSheaf.toFixedRankOne (projectiveLine K)).obj L
    (projectiveLine K).IsSmoothProjectiveVarietyOver K ∧
      L.IsAmple ∧ E.obj.IsAmple ∧
      (∃ φ : E.obj ⟶ relativeTangentSheaf K (projectiveLine K), Mono φ) ∧
      (projectiveLine K).IsPolarizedProjectiveSpaceTangentOver K 1 E.obj ∧
      (projectiveLine K).IsPolarizedProjectiveLineQuadricOver K L := by
  dsimp only
  have hQ : (projectiveLine K).IsPolarizedProjectiveLineQuadricOver K
      (anticanonicalSheaf K (projectiveLine K)) :=
    Scheme.isPolarizedProjectiveLineQuadricOver_projectiveLine K
  have hL : (anticanonicalSheaf K (projectiveLine K)).IsAmple := hQ.isAmple
  have hE : ((InvertibleSheaf.toFixedRankOne (projectiveLine K)).obj
      (anticanonicalSheaf K (projectiveLine K))).obj.IsAmple := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj,
      FiniteLocallyFreeSheaf.isAmple_toFiniteLocallyFree_iff]
    exact hL
  let iso : ((InvertibleSheaf.toFixedRankOne (projectiveLine K)).obj
      (anticanonicalSheaf K (projectiveLine K))).obj ≅
      relativeTangentSheaf K (projectiveLine K) :=
    eqToIso (InvertibleSheaf.toFixedRankOne_obj_obj (projectiveLine K)
        (anticanonicalSheaf K (projectiveLine K))) ≪≫
      ObjectProperty.isoMk _ (relativeTangentSheafIsoAnticanonicalSheaf K (projectiveLine K)).symm
  have hTan : (projectiveLine K).IsPolarizedProjectiveSpaceTangentOver K 1
      ((InvertibleSheaf.toFixedRankOne (projectiveLine K)).obj
        (anticanonicalSheaf K (projectiveLine K))).obj := by
    obtain ⟨e, he, ⟨isoT⟩⟩ := Scheme.isPolarizedProjectiveSpaceTangentOver_projectiveLine K
    exact ⟨e, he, ⟨isoT ≪≫ iso.symm⟩⟩
  exact ⟨inferInstance, hL, hE, ⟨iso.hom, inferInstance⟩, hTan, hQ⟩

/-- Sharpness (under standard Lean axioms) counterexample for projectivity/properness in Mori's
theorem: on the affine
line $\mathbb{A}^1_K = \mathrm{Spec}(K[T_0])$, the scheme is smooth of relative dimension $1$ with
ample relative tangent sheaf, yet is neither proper over `K` nor $K$-isomorphic to
$\mathbb{P}^1_K$. -/
theorem mori_sharpness_affineLine_not_proper :
    let X := Spec (.of (MvPolynomial (Fin 1) K))
    SmoothOfRelativeDimension 1 (X ↘ Spec (.of K)) ∧
      (relativeTangentSheaf K X).IsAmple ∧
      ¬ IsProper (X ↘ Spec (.of K)) ∧
      ¬ X.IsProjectiveSpaceOver K 1 :=
  ⟨inferInstance, isAmple_relativeTangentSheaf_mvPolynomial_one K,
    not_isProper_mvPolynomial_of_one_le K le_rfl,
    Scheme.not_isProjectiveSpaceOver_mvPolynomial K le_rfl 1⟩

/-- Sharpness (under standard Lean axioms) counterexample for projectivity/properness in
Andreatta–Wiśniewski's and
Wahl's theorems: on $\mathbb{A}^1_K = \mathrm{Spec}(K[T_0])$, the anticanonical bundle is an ample
rank-$1$ locally free sheaf injecting into $\mathcal{T}_{\mathbb{A}^1_K/K}$, yet properness and
all projective-space / polarized projective-space conclusions fail. -/
theorem andreatta_wisniewski_sharpness_affineLine_not_proper :
    let X := Spec (.of (MvPolynomial (Fin 1) K))
    let L := anticanonicalSheaf K X
    let E := (InvertibleSheaf.toFixedRankOne X).obj L
    SmoothOfRelativeDimension 1 (X ↘ Spec (.of K)) ∧
      L.IsAmple ∧ E.obj.IsAmple ∧
      (∃ φ : E.obj ⟶ relativeTangentSheaf K X, Mono φ) ∧
      ¬ IsProper (X ↘ Spec (.of K)) ∧
      ¬ X.IsProjectiveSpaceOver K 1 ∧
      ¬ X.IsPolarizedProjectiveSpaceSplitOver K 1 1 E.obj ∧
      ¬ X.IsPolarizedProjectiveSpaceTangentOver K 1 E.obj ∧
      ¬ X.IsPolarizedProjectiveSpaceOver K 1 L ∧
      ¬ X.IsPolarizedProjectiveLineQuadricOver K L := by
  dsimp only
  let X := Spec (.of (MvPolynomial (Fin 1) K))
  have hL : (anticanonicalSheaf K X).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, mk_anticanonicalSheaf]
    exact isAmple_anticanonicalClass_mvPolynomial K 1
  have hE : ((InvertibleSheaf.toFixedRankOne X).obj (anticanonicalSheaf K X)).obj.IsAmple := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj,
      FiniteLocallyFreeSheaf.isAmple_toFiniteLocallyFree_iff]
    exact hL
  let iso : ((InvertibleSheaf.toFixedRankOne X).obj (anticanonicalSheaf K X)).obj ≅
      relativeTangentSheaf K X :=
    eqToIso (InvertibleSheaf.toFixedRankOne_obj_obj X (anticanonicalSheaf K X)) ≪≫
      ObjectProperty.isoMk _ (relativeTangentSheafIsoAnticanonicalSheaf K X).symm
  have hnotP : ¬ X.IsProjectiveSpaceOver K 1 :=
    Scheme.not_isProjectiveSpaceOver_mvPolynomial K le_rfl 1
  exact ⟨inferInstance, hL, hE, ⟨iso.hom, inferInstance⟩,
    not_isProper_mvPolynomial_of_one_le K le_rfl, hnotP,
    fun h ↦ hnotP h.isProjectiveSpaceOver,
    fun h ↦ hnotP h.isProjectiveSpaceOver,
    fun h ↦ hnotP h.isProjectiveSpaceOver,
    fun h ↦ hnotP h.isProjectiveSpaceOver⟩

/-- Sharpness (under standard Lean axioms) counterexample for ampleness in Mori's,
Andreatta–Wiśniewski's, and Wahl's
theorems: on the smooth proper projective model $W.\mathrm{projModel}$ of any elliptic Weierstrass
curve $W / K$, the anticanonical line bundle injects into $\mathcal{T}_{W.\mathrm{projModel}/K}$,
yet neither the anticanonical bundle nor the tangent bundle is ample, and
$W.\mathrm{projModel}$ is not $K$-isomorphic to $\mathbb{P}^1_K$. -/
theorem andreatta_wisniewski_sharpness_elliptic_not_ample
    (W : WeierstrassCurve K) [W.IsElliptic] :
    let X := W.projModel
    let L := anticanonicalSheaf K X
    let E := (InvertibleSheaf.toFixedRankOne X).obj L
    IsProper (X ↘ Spec (.of K)) ∧
      SmoothOfRelativeDimension 1 (X ↘ Spec (.of K)) ∧
      (∃ φ : E.obj ⟶ relativeTangentSheaf K X, Mono φ) ∧
      ¬ L.IsAmple ∧
      ¬ E.obj.IsAmple ∧
      ¬ (relativeTangentSheaf K X).IsAmple ∧
      ¬ X.IsProjectiveSpaceOver K 1 := by
  dsimp only
  let X := W.projModel
  let iso : ((InvertibleSheaf.toFixedRankOne X).obj (anticanonicalSheaf K X)).obj ≅
      relativeTangentSheaf K X :=
    eqToIso (InvertibleSheaf.toFixedRankOne_obj_obj X (anticanonicalSheaf K X)) ≪≫
      ObjectProperty.isoMk _ (relativeTangentSheafIsoAnticanonicalSheaf K X).symm
  have hnotT : ¬ (relativeTangentSheaf K X).IsAmple :=
    not_isAmple_relativeTangentSheaf_projModel K W
  have hnotL : ¬ (anticanonicalSheaf K X).IsAmple := fun hL ↦
    hnotT (FiniteLocallyFreeSheaf.isAmple_of_iso_invertible
      (relativeTangentSheafIsoAnticanonicalSheaf K X) hL)
  have hnotE : ¬ ((InvertibleSheaf.toFixedRankOne X).obj
      (anticanonicalSheaf K X)).obj.IsAmple := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj,
      FiniteLocallyFreeSheaf.isAmple_toFiniteLocallyFree_iff]
    exact hnotL
  exact ⟨inferInstance, inferInstance, ⟨iso.hom, inferInstance⟩,
    hnotL, hnotE, hnotT, Scheme.not_isProjectiveSpaceOver_projModel K W 1⟩

end PureWitnessesAndSharpness

end AlgebraicGeometry
