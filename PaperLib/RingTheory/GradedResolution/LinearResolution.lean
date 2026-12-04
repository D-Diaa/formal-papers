module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.Algebra.Category.GradedModuleCat.Projective
public import TauCeti.Algebra.Category.GradedModuleCat.Resolution
public import TauCeti.Algebra.Category.GradedModuleCat.RestrictScalars
public import TauCeti.Algebra.Module.GradedModule.Prod
import Mathlib.Algebra.Module.Shrink
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Logic.Small.List
import Mathlib.Logic.Small.Set
import TauCeti.Algebra.Module.GradedModule.Trivial

/-!
# Linear Graded Projective Resolutions

Let `k` be a commutative ring and `A` a `ℤ`-graded `k`-algebra with homogeneous pieces
`𝒜 : ℤ → Submodule k A`. A graded `𝒜`-module `M : TauCeti.GradedModuleCat 𝒜` **has a linear
resolution** (`PaperLib.KoszulModule.HasLinearResolution M`) when it admits a graded projective
resolution `⋯ ⟶ P₂ ⟶ P₁ ⟶ P₀ ⟶ M ⟶ 0` whose `n`-th term `Pₙ` is generated as an `A`-module by its
homogeneous component of internal degree `n`.

This module develops the general, universe-polymorphic theory of linear resolutions under standard
Lean axioms:

* **Predicate and closure properties**: invariance under graded isomorphisms and homogeneous linear
  equivalences, universe-independent realization via a downward Löwenheim--Skolem shrinking
  construction for linear graded projective resolutions, linear resolutions for subsingleton
  modules and the regular graded module, and closure under arbitrary indexed direct sums.
* **Graded Horseshoe Lemma**: given a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of graded
  `𝒜`-modules and graded projective resolutions of `M₁` and `M₃`, constructs a graded projective
  resolution of `M₂` with `n`-th term `P₁,ₙ × P₃,ₙ`; it is linear whenever the resolutions of `M₁`
  and `M₃` are linear, whence `HasLinearResolution` is closed under extensions.
* **Base change along graded algebra isomorphisms**: restriction of scalars along a graded
  `k`-algebra equivalence `e : A ≃ₐ[k] B` preserves and reflects `HasLinearResolution`, even when
  `A` and `B` live in distinct universes.
* **Projective-versus-free equivalence over connected algebras over a field**: when `k` is a field
  and `𝒜 0 = k · 1`, every graded projective `𝒜`-module generated in a single degree `d` is
  graded-isomorphic to a free graded module generated in degree `d`; consequently a graded module
  has a linear projective resolution if and only if it has a linear free resolution.
* **Concrete witnesses over `ℚ[x]`**: on the standard `ℤ`-graded polynomial ring
  `MvPolynomial (Fin 1) ℚ`, the regular module has a linear resolution whereas its shift by `1`
  does not.

## Main declarations

* `PaperLib.KoszulModule.HasLinearResolution`, `PaperLib.KoszulModule.hasLinearResolution_iff`,
  `PaperLib.KoszulModule.HasLinearResolution.of_resolution`,
  `PaperLib.KoszulModule.HasLinearResolution.isGeneratedInDegree_zero`: predicate, unfolding,
  universe-independent introduction, and degree-zero generation.
* `PaperLib.KoszulModule.HasLinearResolution.of_iso`,
  `PaperLib.KoszulModule.hasLinearResolution_of_iso_iff`,
  `PaperLib.KoszulModule.hasLinearResolution_of_linearEquiv`,
  `PaperLib.KoszulModule.hasLinearResolution_of_subsingleton`,
  `PaperLib.KoszulModule.hasLinearResolution_regular`,
  `PaperLib.KoszulModule.hasLinearResolution_directSum`: closure under isomorphisms, zero/regular
  base cases, and arbitrary direct sums.
* `PaperLib.KoszulModule.horseshoeResolution`,
  `PaperLib.KoszulModule.isLinear_horseshoeResolution`,
  `PaperLib.KoszulModule.HasLinearResolution.of_shortExact`: the graded Horseshoe Lemma and
  extension closure of `HasLinearResolution`.
* `PaperLib.KoszulModule.hasLinearResolution_restrictScalars_iff_of_algEquiv`: invariance under
  graded `k`-algebra isomorphisms.
* `PaperLib.KoszulModule.resolutionTermObj`,
  `PaperLib.KoszulModule.exists_gradedIso_free_of_projective_isGeneratedInDegree`,
  `PaperLib.KoszulModule.hasLinearResolution_iff_exists_free`: equivalence of linear projective
  and linear free resolutions over connected graded algebras over a field.
* `PaperLib.KoszulModule.hasLinearResolution_regular_mvPolynomial_fin_one_rat`,
  `PaperLib.KoszulModule.not_hasLinearResolution_shiftObj_one_mvPolynomial_fin_one_rat`: concrete
  nontriviality and sharpness witnesses over `ℚ[x]`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press (1994),
  Lemma 2.2.8 (Horseshoe Lemma).
* A. Beilinson, V. Ginzburg, and W. Soergel, "Koszul duality patterns in representation theory",
  *Journal of the AMS* **9** (1996), Section 1.2.
* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics
  **1836**, Springer (2004), Section 2.3.
-/

public section

noncomputable section

namespace PaperLib.KoszulModule

open CategoryTheory TauCeti
open scoped DirectSum

universe uk uA uB v w w' uI

/-! ### 1. Definition of `HasLinearResolution` and Universe Shrinking -/

section Basic

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A}

/-- A graded `𝒜`-module `M` **has a linear resolution** if it admits a graded projective resolution
in `Type (max uA v)` whose `n`-th term is generated as an `A`-module by its homogeneous piece of
internal degree `n`. -/
def HasLinearResolution (M : GradedModuleCat.{v} 𝒜) : Prop :=
  ∃ r : GradedProjectiveResolution.{uk, uA, v, max uA v} 𝒜 M.grading, r.IsLinear

/-- Unfolding of `HasLinearResolution`. -/
theorem hasLinearResolution_iff (M : GradedModuleCat.{v} 𝒜) :
    HasLinearResolution M ↔
      ∃ r : GradedProjectiveResolution.{uk, uA, v, max uA v} 𝒜 M.grading, r.IsLinear :=
  Iff.rfl

/-- The `n`-th term of a graded projective resolution bundled as an object of
`TauCeti.GradedModuleCat.{w} 𝒜`, allowing the resolution universe `w` to differ from the module
universe `v`. -/
abbrev resolutionTermObj {M : Type v} [AddCommGroup M] [Module k M] [Module A M]
    {G : InternalGrading k M ℤ} (r : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 G) (n : ℕ) :
    GradedModuleCat.{w} 𝒜 where
  carrier := r.X n
  grading := r.grading n

/-- Every graded module admitting a linear resolution is generated as an `A`-module by its
degree-zero homogeneous piece. -/
theorem HasLinearResolution.isGeneratedInDegree_zero {M : GradedModuleCat.{v} 𝒜}
    (hM : HasLinearResolution M) : M.grading.IsGeneratedInDegree A 0 := by
  obtain ⟨r, hr⟩ := hM
  exact hr.isGeneratedInDegree_zero

/-! #### Downward Löwenheim--Skolem shrinking for linear graded projective resolutions -/

private theorem list_sum_smul_mem_span {P : Type w} [AddCommGroup P] [Module A P]
    {S : Set P} (l : List (S × A)) :
    (l.map fun p ↦ p.2 • (p.1 : P)).sum ∈ Submodule.span A S := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons hd tl ih =>
    exact Submodule.add_mem _ (Submodule.smul_mem _ hd.2 (Submodule.subset_span hd.1.2)) ih

private theorem list_sum_map_mul {P : Type w} [AddCommGroup P] [Module A P]
    {S : Set P} (a : A) (l : List (S × A)) :
    ((l.map fun p ↦ (p.1, a * p.2)).map fun p ↦ p.2 • (p.1 : P)).sum =
      a • (l.map fun p ↦ p.2 • (p.1 : P)).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, smul_add, mul_smul, ih]

private theorem small_submodule_span {P : Type w} [AddCommGroup P] [Module A P]
    {S : Set P} [Small.{max uA v} S] : Small.{max uA v} (Submodule.span A S : Set P) := by
  have : Small.{max uA v} A := small_max.{v} A
  let φ : List (S × A) → (Submodule.span A S : Set P) := fun l ↦
    ⟨(l.map fun p ↦ p.2 • (p.1 : P)).sum, list_sum_smul_mem_span l⟩
  refine small_of_surjective (f := φ) fun ⟨x, hx⟩ ↦ ?_
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨[(⟨y, hy⟩, 1)], Subtype.ext (by simp [φ])⟩
  | zero => exact ⟨[], Subtype.ext (by simp [φ])⟩
  | add y z _ _ hy hz =>
    obtain ⟨l₁, hl₁⟩ := hy
    obtain ⟨l₂, hl₂⟩ := hz
    have h₁ : (l₁.map fun p : S × A ↦ p.2 • (p.1 : P)).sum = y := congrArg Subtype.val hl₁
    have h₂ : (l₂.map fun p : S × A ↦ p.2 • (p.1 : P)).sum = z := congrArg Subtype.val hl₂
    exact ⟨l₁ ++ l₂, Subtype.ext (by simp [φ, h₁, h₂])⟩
  | smul a y _ hy =>
    obtain ⟨l, hl⟩ := hy
    have h₁ : (l.map fun p : S × A ↦ p.2 • (p.1 : P)).sum = y := congrArg Subtype.val hl
    refine ⟨l.map (fun p ↦ (p.1, a * p.2)), Subtype.ext ?_⟩
    exact (list_sum_map_mul a l).trans (congrArg (a • ·) h₁)

private theorem projective_of_support_subset {P : Type w} [AddCommGroup P] [Module A P]
    (U : Submodule A P) (s : P →ₗ[A] (P →₀ A))
    (hs : Function.LeftInverse (Finsupp.linearCombination A id) s)
    (hU : ∀ x : U, ∀ z ∈ (s x.1).support, z ∈ U) : Module.Projective A U := by
  let sU : U →ₗ[A] (U →₀ A) :=
    { toFun := fun x ↦ (s x.1).subtypeDomain (· ∈ U)
      map_add' := fun x y ↦ by ext z; simp [Finsupp.subtypeDomain_apply]
      map_smul' := fun a x ↦ by ext z; simp [Finsupp.subtypeDomain_apply] }
  refine ⟨sU, fun x ↦ Subtype.ext ?_⟩
  have hsum : ((Finsupp.linearCombination A id (sU x) : U) : P) =
      Finsupp.linearCombination A id (s x.1) := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_bij (fun (z : U) _ ↦ (z : P))
      (fun z hz ↦ by
        rw [Finsupp.mem_support_iff] at hz ⊢
        simpa [sU, Finsupp.subtypeDomain_apply] using hz)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ⟨⟨z, hU x z hz⟩, by
        rw [Finsupp.mem_support_iff] at hz ⊢
        simpa [sU, Finsupp.subtypeDomain_apply] using hz, rfl⟩)
      (fun z _ ↦ by simp [sU, Finsupp.subtypeDomain_apply])
  exact hsum.trans (hs x.1)

private theorem isGeneratedInDegree_submodule_of_subset
    {P : Type w} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    {G : InternalGrading k P ℤ} (U : Submodule A P)
    (hU : DirectSum.SetLike.IsHomogeneous G.piece U) (d : ℤ)
    (hgen : ∀ x ∈ U, ∃ S : Set P, S ⊆ (G.piece d : Set P) ∧ S ⊆ (U : Set P) ∧
      x ∈ Submodule.span A S) :
    (G.submodule U hU).IsGeneratedInDegree A d := by
  rw [InternalGrading.isGeneratedInDegree_iff]
  intro ⟨x, hx⟩
  obtain ⟨S, hSd, hSU, hxS⟩ := hgen x hx
  have hle : Submodule.span A S ≤
      (Submodule.span A ((G.submodule U hU).piece d : Set U)).map U.subtype := by
    rw [Submodule.span_le]
    intro y hy
    refine ⟨⟨y, hSU hy⟩, Submodule.subset_span ?_, rfl⟩
    rw [SetLike.mem_coe, InternalGrading.mem_submodule_piece]
    exact hSd hy
  obtain ⟨y, hy, hyx⟩ := hle hxS
  exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy

private theorem shrinkLinearResolution {M : GradedModuleCat.{v} 𝒜}
    (r : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M.grading) (hr : r.IsLinear) :
    HasLinearResolution M := by
  classical
  have hSmallA : Small.{max uA v} A := small_max.{v} A
  have hSmallM : Small.{max uA v} M := small_max.{uA} M
  choose sProj hsProj using fun n ↦ (r.projective n).out
  have hgen_ex : ∀ (n : ℕ) (x : r.X n),
      ∃ (m : ℕ) (c : Fin m → A) (g : Fin m → (r.grading n).piece n),
        ∑ i, c i • (g i : r.X n) = x := fun n x ↦
    Submodule.mem_span_set'.mp
      (((r.grading n).isGeneratedInDegree_iff n).mp (r.isLinear_iff.mp hr n) x)
  choose genLen genCoeff genElem hgenElem using hgen_ex
  choose preπ hpreπ using r.surjective_π
  let pre0 : r.X 0 → r.X 1 := fun x ↦
    if h : r.π x = 0 then Classical.choose ((r.exact_d_π x).mp h) else 0
  have hpre0 : ∀ x : r.X 0, r.π x = 0 → r.d 0 (pre0 x) = x := fun x hx ↦ by
    dsimp only [pre0]
    split_ifs
    exact Classical.choose_spec ((r.exact_d_π x).mp hx)
  let preD : (n : ℕ) → r.X (n + 1) → r.X (n + 2) := fun n x ↦
    if h : r.d n x = 0 then Classical.choose ((r.exact_d_d n x).mp h) else 0
  have hpreD : ∀ (n : ℕ) (x : r.X (n + 1)), r.d n x = 0 → r.d (n + 1) (preD n x) = x :=
    fun n x hx ↦ by
      dsimp only [preD]
      split_ifs
      exact Classical.choose_spec ((r.exact_d_d n x).mp hx)
  let S : ℕ → (n : ℕ) → Set (r.X n) := Nat.rec
    (fun n ↦ match n with | 0 => Set.range preπ | _ + 1 => ∅)
    (fun _ prev n ↦
      (Submodule.span A (prev n) : Set (r.X n)) ∪
      (⋃ x ∈ prev n, Set.range fun p : ℤ ↦ (DirectSum.decompose (r.grading n).piece x p : r.X n)) ∪
      (⋃ x ∈ prev n, ((sProj n x).support : Set (r.X n))) ∪
      (⋃ x ∈ prev n, Set.range fun i : Fin (genLen n x) ↦ (genElem n x i : r.X n)) ∪
      (r.d n '' prev (n + 1)) ∪
      (match n with | 0 => ∅ | 1 => pre0 '' prev 0 | m + 2 => preD m '' prev (m + 1)))
  have hS_step : ∀ (t n : ℕ), S t n ⊆ S (t + 1) n := fun _ _ _ hx ↦
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Submodule.subset_span hx)))))
  have hS_mono : ∀ (n : ℕ) {t₁ t₂ : ℕ}, t₁ ≤ t₂ → S t₁ n ⊆ S t₂ n := by
    intro n t₁ t₂ hle
    induction hle with
    | refl => exact Set.Subset.rfl
    | @step m _ ih => exact ih.trans (hS_step m n)
  let preSet : (t : ℕ) → (n : ℕ) → Set (r.X n) := fun t n ↦
    match n with
    | 0 => ∅
    | 1 => pre0 '' S t 0
    | m + 2 => preD m '' S t (m + 1)
  have hS_small : ∀ (t n : ℕ), Small.{max uA v} ↥(S t n) := by
    intro t
    induction t with
    | zero =>
      intro n
      cases n with
      | zero => exact small_range preπ
      | succ m => exact inferInstanceAs (Small.{max uA v} ↥(∅ : Set (r.X (m + 1))))
    | succ t ih =>
      intro n
      have := ih n
      have := ih (n + 1)
      have h1 : Small.{max uA v} ↥(Submodule.span A (S t n) : Set (r.X n)) :=
        @small_submodule_span.{uA, v, w} A _ (r.X n) _ _ (S t n) (ih n)
      have h2_each : ∀ x ∈ S t n, Small.{max uA v}
          ↥(Set.range fun p : ℤ ↦ (DirectSum.decompose (r.grading n).piece x p : r.X n)) :=
        fun _ _ ↦ small_range _
      have h2 : Small.{max uA v}
          ↥(⋃ x ∈ S t n, Set.range fun p : ℤ ↦
            (DirectSum.decompose (r.grading n).piece x p : r.X n)) :=
        @small_biUnion.{max uA v} _ _ (S t n) (ih n) _ h2_each
      have h3_each : ∀ x ∈ S t n, Small.{max uA v} ↥((sProj n x).support : Set (r.X n)) :=
        fun x _ ↦ small_map ((sProj n x).support.equivFin)
      have h3 : Small.{max uA v} ↥(⋃ x ∈ S t n, ((sProj n x).support : Set (r.X n))) :=
        @small_biUnion.{max uA v} _ _ (S t n) (ih n) _ h3_each
      have h4_each : ∀ x ∈ S t n, Small.{max uA v}
          ↥(Set.range fun i : Fin (genLen n x) ↦ (genElem n x i : r.X n)) :=
        fun _ _ ↦ small_range _
      have h4 : Small.{max uA v}
          ↥(⋃ x ∈ S t n, Set.range fun i : Fin (genLen n x) ↦ (genElem n x i : r.X n)) :=
        @small_biUnion.{max uA v} _ _ (S t n) (ih n) _ h4_each
      have h5 : Small.{max uA v} ↥(r.d n '' S t (n + 1)) :=
        @small_image.{max uA v} _ _ (r.d n) (S t (n + 1)) (ih (n + 1))
      have h6 : Small.{max uA v} ↥(preSet t n) := by
        cases n with
        | zero => exact inferInstanceAs (Small.{max uA v} ↥(∅ : Set (r.X 0)))
        | succ m =>
          cases m with
          | zero => exact @small_image.{max uA v} _ _ pre0 (S t 0) (ih 0)
          | succ m => exact @small_image.{max uA v} _ _ (preD m) (S t (m + 1)) (ih (m + 1))
      exact small_union _ _
  let U : (n : ℕ) → Submodule A (r.X n) := fun n ↦
    { carrier := ⋃ t : ℕ, S t n
      zero_mem' := Set.mem_iUnion.mpr ⟨1,
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Submodule.zero_mem _)))))⟩
      add_mem' := fun {x y} hx hy ↦ by
        obtain ⟨t₁, hx₁⟩ := Set.mem_iUnion.mp hx
        obtain ⟨t₂, hy₂⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨max t₁ t₂ + 1,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Submodule.add_mem _
            (Submodule.subset_span (hS_mono n (le_max_left t₁ t₂) hx₁))
            (Submodule.subset_span (hS_mono n (le_max_right t₁ t₂) hy₂)))))))⟩
      smul_mem' := fun a x hx ↦ by
        obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨t + 1,
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Submodule.smul_mem _ a (Submodule.subset_span hxt))))))⟩ }
  have hU_small : ∀ n, Small.{max uA v} (U n) := fun n ↦ by
    have := fun t ↦ hS_small t n
    exact small_iUnion.{max uA v} (fun t ↦ S t n)
  have hU_hom : ∀ n, DirectSum.SetLike.IsHomogeneous (r.grading n).piece (U n) := by
    intro n p x hx
    obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨t + 1,
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_biUnion hxt ⟨p, rfl⟩)))))⟩
  have hU_proj : ∀ n, Module.Projective A (U n) := fun n ↦
    projective_of_support_subset (U n) (sProj n) (hsProj n) fun ⟨x, hx⟩ z hz ↦ by
      obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨t + 1,
        Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_biUnion hxt hz))))⟩
  have hU_gen : ∀ n, ((r.grading n).submodule (U n) (hU_hom n)).IsGeneratedInDegree A n := by
    intro n
    refine isGeneratedInDegree_submodule_of_subset (U n) (hU_hom n) n fun x hx ↦ ?_
    obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp hx
    refine ⟨Set.range fun i : Fin (genLen n x) ↦ (genElem n x i : r.X n),
      by rintro _ ⟨i, rfl⟩; exact (genElem n x i).property,
      by rintro _ ⟨i, rfl⟩
         exact Set.mem_iUnion.mpr ⟨t + 1,
           Or.inl (Or.inl (Or.inr (Set.mem_biUnion hxt ⟨i, rfl⟩)))⟩, ?_⟩
    have hxsum : (∑ i, genCoeff n x i • (genElem n x i : r.X n)) ∈
        Submodule.span A (Set.range fun i : Fin (genLen n x) ↦ (genElem n x i : r.X n)) :=
      Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    rwa [hgenElem n x] at hxsum
  have hd_mem : ∀ (n : ℕ) (x : U (n + 1)), r.d n x.1 ∈ U n := fun n ⟨x, hx⟩ ↦ by
    obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨t + 1, Or.inl (Or.inr ⟨x, hxt, rfl⟩)⟩
  let dU : (n : ℕ) → U (n + 1) →ₗ[A] U n := fun n ↦
    ((r.d n).comp (U (n + 1)).subtype).codRestrict (U n) (hd_mem n)
  let πU : U 0 →ₗ[A] M := r.π.comp (U 0).subtype
  let eA : (n : ℕ) → Shrink.{max uA v} (U n) ≃ₗ[A] U n := fun n ↦
    let := hU_small n; Shrink.linearEquiv A (U n)
  let ek : (n : ℕ) → Shrink.{max uA v} (U n) ≃ₗ[k] U n := fun n ↦
    let := hU_small n; Shrink.linearEquiv k (U n)
  have he_eq : ∀ (n : ℕ) (x : Shrink.{max uA v} (U n)), eA n x = ek n x := fun _ _ ↦ rfl
  let r' : GradedProjectiveResolution.{uk, uA, v, max uA v} 𝒜 M.grading :=
    { X := fun n ↦ let := hU_small n; Shrink.{max uA v} (U n)
      addCommGroup := fun n ↦ let := hU_small n; inferInstance
      module := fun n ↦ let := hU_small n; inferInstance
      moduleBase := fun n ↦ let := hU_small n; inferInstance
      isScalarTower := fun n ↦
        let := hU_small n
        ⟨fun c a x ↦ (eA n).injective (by
          rw [LinearEquiv.map_smul, he_eq n (c • (a • x)), LinearEquiv.map_smul,
            ← he_eq n (a • x), LinearEquiv.map_smul, smul_assoc])⟩
      grading := fun n ↦ ((r.grading n).submodule (U n) (hU_hom n)).map (ek n).symm
      gradedSMul := fun n ↦
        let := hU_small n
        ⟨fun {_ _} a x ha hx ↦ by
          rw [InternalGrading.mem_map_piece_iff, LinearEquiv.symm_symm,
            InternalGrading.mem_submodule_piece] at hx ⊢
          change ((eA n (a • x) : U n) : r.X n) ∈ (r.grading n).piece _
          rw [map_smul, Submodule.coe_smul]
          exact SetLike.GradedSMul.smul_mem (B := (r.grading n).piece) ha hx⟩
      projective := fun n ↦
        let := hU_small n; let := hU_proj n; inferInstance
      d := fun n ↦ (eA n).symm.toLinearMap ∘ₗ dU n ∘ₗ (eA (n + 1)).toLinearMap
      «π» := πU ∘ₗ (eA 0).toLinearMap
      isHomogeneous_d := fun n ↦ LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [InternalGrading.mem_map_piece_iff, LinearEquiv.symm_symm,
          InternalGrading.mem_submodule_piece] at hx
        rw [add_zero, InternalGrading.mem_map_piece_iff, LinearEquiv.symm_symm,
          InternalGrading.mem_submodule_piece]
        have hval : (ek n ((eA n).symm (dU n (eA (n + 1) x))) : r.X n) =
            r.d n (ek (n + 1) x).1 := by
          rw [← he_eq, LinearEquiv.apply_symm_apply, he_eq]
          rfl
        change (ek n ((eA n).symm (dU n (eA (n + 1) x))) : r.X n) ∈ (r.grading n).piece p
        rw [hval]
        simpa only [add_zero] using (r.isHomogeneous_d n).map_mem hx
      isHomogeneous_π := LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [InternalGrading.mem_map_piece_iff, LinearEquiv.symm_symm,
          InternalGrading.mem_submodule_piece] at hx
        change r.π (eA 0 x).1 ∈ M.grading.piece (p + 0)
        rw [he_eq]
        exact r.isHomogeneous_π.map_mem hx
      surjective_π := fun m ↦
        ⟨(eA 0).symm ⟨preπ m, Set.mem_iUnion.mpr ⟨0, ⟨m, rfl⟩⟩⟩, by simp [πU, hpreπ m]⟩
      exact_d_π := fun x ↦ by
        constructor
        · intro hx
          obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp (eA 0 x).2
          let y : U 1 := ⟨pre0 (eA 0 x).1,
            Set.mem_iUnion.mpr ⟨t + 1, Or.inr ⟨(eA 0 x).1, hxt, rfl⟩⟩⟩
          refine ⟨(eA 1).symm y, (eA 0).injective ?_⟩
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearEquiv.apply_symm_apply]
          exact Subtype.ext (hpre0 _ hx)
        · rintro ⟨y, rfl⟩
          change r.π (eA 0 ((eA 0).symm (dU 0 (eA 1 y)))).1 = 0
          rw [LinearEquiv.apply_symm_apply]
          exact (r.exact_d_π _).mpr ⟨(eA 1 y).1, rfl⟩
      exact_d_d := fun n x ↦ by
        constructor
        · intro hx
          have hx0 : r.d n (eA (n + 1) x).1 = 0 := by
            have h := congrArg (fun z ↦ (eA n z).1) hx
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              LinearEquiv.apply_symm_apply, map_zero, ZeroMemClass.coe_zero] at h
            exact h
          obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp (eA (n + 1) x).2
          let y : U (n + 2) := ⟨preD n (eA (n + 1) x).1,
            Set.mem_iUnion.mpr ⟨t + 1, Or.inr ⟨(eA (n + 1) x).1, hxt, rfl⟩⟩⟩
          refine ⟨(eA (n + 2)).symm y, (eA (n + 1)).injective ?_⟩
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearEquiv.apply_symm_apply]
          exact Subtype.ext (hpreD n _ hx0)
        · rintro ⟨y, rfl⟩
          apply (eA n).injective
          apply Subtype.ext
          rw [map_zero, ZeroMemClass.coe_zero]
          change (eA n ((eA n).symm (dU n (eA (n + 1) ((eA (n + 1)).symm
            (dU (n + 1) (eA (n + 2) y)))))) : r.X n) = 0
          rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
          exact (r.exact_d_d n _).mpr ⟨(eA (n + 2) y).1, rfl⟩ }
  refine ⟨r', r'.isLinear_iff.mpr fun n ↦ ?_⟩
  let := hU_small n
  rw [InternalGrading.isGeneratedInDegree_iff]
  intro x
  have hx := (((r.grading n).submodule (U n) (hU_hom n)).isGeneratedInDegree_iff n).mp
    (hU_gen n) (eA n x)
  have hmap := Submodule.apply_mem_span_image_of_mem_span (eA n).symm.toLinearMap hx
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨y, hy, rfl⟩
  rw [SetLike.mem_coe, InternalGrading.mem_map_piece_iff, LinearEquiv.symm_symm,
    ← he_eq, LinearEquiv.apply_symm_apply]
  exact hy

/-- Universe-independent introduction rule for `HasLinearResolution`: if a graded module
`M : GradedModuleCat.{v} 𝒜` admits a linear graded projective resolution in *any* universe `w`,
then `HasLinearResolution M` holds. -/
theorem HasLinearResolution.of_resolution {M : GradedModuleCat.{v} 𝒜}
    (r : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M.grading) (hr : r.IsLinear) :
    HasLinearResolution M :=
  shrinkLinearResolution r hr

/-- Transport a graded projective resolution across a graded module isomorphism, keeping the same
terms and differentials while postcomposing the augmentation. -/
@[expose]
def transportResolutionOfIso {M N : GradedModuleCat.{v} 𝒜} (e : M ≅ N)
    (r : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M.grading) :
    GradedProjectiveResolution.{uk, uA, v, w} 𝒜 N.grading where
  X := r.X
  grading := r.grading
  projective := r.projective
  d := r.d
  «π» := e.hom.hom ∘ₗ r.π
  isHomogeneous_d := r.isHomogeneous_d
  isHomogeneous_π := by
    simpa only [add_zero] using e.hom.isHomogeneous.comp r.isHomogeneous_π
  surjective_π := ((GradedModuleCat.epi_iff_surjective e.hom).mp inferInstance).comp r.surjective_π
  exact_d_π := fun x ↦ by
    have hinj : Function.Injective e.hom.hom :=
      (GradedModuleCat.mono_iff_injective e.hom).mp inferInstance
    rw [LinearMap.comp_apply, ← map_zero e.hom.hom, hinj.eq_iff]
    exact r.exact_d_π x
  exact_d_d := r.exact_d_d

/-- Transporting a resolution across an isomorphism preserves linearity identically. -/
@[simp]
theorem isLinear_transportResolutionOfIso_iff {M N : GradedModuleCat.{v} 𝒜} (e : M ≅ N)
    (r : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M.grading) :
    (transportResolutionOfIso e r).IsLinear ↔ r.IsLinear := by
  rw [GradedProjectiveResolution.isLinear_iff, GradedProjectiveResolution.isLinear_iff]
  rfl

/-- `HasLinearResolution` is preserved under graded module isomorphisms. -/
theorem HasLinearResolution.of_iso {M N : GradedModuleCat.{v} 𝒜} (e : M ≅ N)
    (hM : HasLinearResolution M) : HasLinearResolution N := by
  obtain ⟨r, hr⟩ := hM
  exact ⟨transportResolutionOfIso e r, (isLinear_transportResolutionOfIso_iff e r).mpr hr⟩

/-- `HasLinearResolution` is invariant under graded module isomorphisms. -/
theorem hasLinearResolution_of_iso_iff {M N : GradedModuleCat.{v} 𝒜} (e : M ≅ N) :
    HasLinearResolution M ↔ HasLinearResolution N :=
  ⟨HasLinearResolution.of_iso e, HasLinearResolution.of_iso e.symm⟩

/-- `HasLinearResolution` is invariant under degree-preserving `A`-linear equivalences. -/
theorem hasLinearResolution_of_linearEquiv {M N : GradedModuleCat.{v} 𝒜} (e : M ≃ₗ[A] N)
    (he : ∀ p x, x ∈ M.grading.piece p ↔ e x ∈ N.grading.piece p) :
    HasLinearResolution M ↔ HasLinearResolution N :=
  hasLinearResolution_of_iso_iff (GradedModuleCat.isoMk e he)

private abbrev zeroGradedObj : GradedModuleCat.{w} 𝒜 where
  carrier := ULift.{w} PUnit
  grading := InternalGrading.ofDecomposition (trivialGrading k (ULift.{w} PUnit))
  gradedSMul := ⟨fun _ _ _ _ _ _ ↦ by
    rw [Subsingleton.elim (_ • _) (0 : ULift.{w} PUnit)]
    exact Submodule.zero_mem _⟩

/-- Every subsingleton (zero) graded module has a linear resolution. -/
theorem hasLinearResolution_of_subsingleton (M : GradedModuleCat.{v} 𝒜) [Subsingleton M] :
    HasLinearResolution M := by
  let Z : GradedModuleCat.{max uA v} 𝒜 := zeroGradedObj
  let r : GradedProjectiveResolution.{uk, uA, v, max uA v} 𝒜 M.grading :=
    { X := fun _ ↦ Z
      grading := fun _ ↦ Z.grading
      gradedSMul := fun _ ↦ Z.gradedSMul
      projective := fun _ ↦ ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
      d := fun _ ↦ 0
      «π» := 0
      isHomogeneous_d := fun _ ↦ LinearMap.isHomogeneous_zero _ _ 0
      isHomogeneous_π := LinearMap.isHomogeneous_zero _ _ 0
      surjective_π := fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
      exact_d_π := fun x ↦ by simp [Subsingleton.elim x 0]
      exact_d_d := fun _ x ↦ by simp [Subsingleton.elim x 0] }
  refine ⟨r, r.isLinear_iff.mpr fun n ↦ ?_⟩
  rw [InternalGrading.isGeneratedInDegree_iff]
  intro x
  have : Subsingleton (r.X n) := inferInstanceAs (Subsingleton (ULift.{max uA v} PUnit))
  rw [Subsingleton.elim x 0]
  exact Submodule.zero_mem _

/-- The regular graded module `A` over a graded algebra `𝒜` has a length-zero linear resolution. -/
theorem hasLinearResolution_regular [GradedAlgebra 𝒜] :
    HasLinearResolution (GradedModuleCat.regular (𝒜 := 𝒜)) := by
  let P : ℕ → GradedModuleCat.{uA} 𝒜
    | 0 => GradedModuleCat.regular (𝒜 := 𝒜)
    | _ + 1 => zeroGradedObj
  let r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜
      (GradedModuleCat.regular (𝒜 := 𝒜)).grading :=
    { X := fun n ↦ P n
      addCommGroup := fun n ↦ (P n).isAddCommGroup
      module := fun n ↦ (P n).isModule
      moduleBase := fun n ↦ (P n).isModuleBase
      isScalarTower := fun n ↦ (P n).isScalarTower
      grading := fun n ↦ (P n).grading
      gradedSMul := fun n ↦ (P n).gradedSMul
      projective := fun n ↦ by
        cases n with
        | zero => exact inferInstanceAs (Module.Projective A A)
        | succ _ => exact ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
      d := fun n ↦
        let := (P n).isAddCommGroup
        let := (P (n + 1)).isAddCommGroup
        let := (P n).isModule
        let := (P (n + 1)).isModule
        0
      «π» := LinearMap.id
      isHomogeneous_d := fun _ ↦ LinearMap.isHomogeneous_zero _ _ 0
      isHomogeneous_π := LinearMap.isHomogeneous_id _
      surjective_π := Function.surjective_id
      exact_d_π := fun x ↦ by simp [eq_comm]
      exact_d_d := fun n x ↦ by
        change (0 : P (n + 1) →ₗ[A] P n) x = 0 ↔ _
        have : Subsingleton (P (n + 1)) := inferInstanceAs (Subsingleton (ULift.{uA} PUnit))
        simp [Subsingleton.elim x 0] }
  refine ⟨r, r.isLinear_iff.mpr fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [InternalGrading.isGeneratedInDegree_iff, Nat.cast_zero]
    intro a
    have h1 : (1 : A) ∈ (r.grading 0).piece 0 := by
      change (1 : A) ∈ (InternalGrading.ofDecomposition 𝒜).piece 0
      rw [InternalGrading.ofDecomposition_piece]
      exact SetLike.one_mem_graded 𝒜
    have hmem : a • (1 : A) ∈ Submodule.span A ((r.grading 0).piece 0 : Set A) :=
      Submodule.smul_mem _ a (Submodule.subset_span h1)
    simpa only [smul_eq_mul, mul_one] using hmem
  | succ m =>
    rw [InternalGrading.isGeneratedInDegree_iff]
    intro x
    have : Subsingleton (r.X (m + 1)) := inferInstanceAs (Subsingleton (ULift.{uA} PUnit))
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _

/-- `HasLinearResolution` is closed under arbitrary indexed direct sums. -/
theorem hasLinearResolution_directSum {ι : Type w} (M : ι → GradedModuleCat.{v} 𝒜)
    (hM : ∀ i, HasLinearResolution (M i)) :
    HasLinearResolution (GradedModuleCat.directSumObj M) := by
  choose r hr using hM
  exact ⟨GradedProjectiveResolution.directSum (fun i ↦ (M i).grading) r,
    (GradedProjectiveResolution.isLinear_directSum_iff ..).mpr hr⟩

end Basic

/-! ### 2. Graded Horseshoe Lemma -/

section Horseshoe

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A}

omit [Algebra k A] in
/-- A product of two internally graded modules is generated in degree `d` if and only if both
factors are generated in degree `d`. -/
theorem isGeneratedInDegree_prod_iff
    {M : Type w} [AddCommMonoid M] [Module k M] [Module A M]
    {N : Type w'} [AddCommMonoid N] [Module k N] [Module A N]
    (G : InternalGrading k M ℤ) (H : InternalGrading k N ℤ) (d : ℤ) :
    (G.prod H).IsGeneratedInDegree A d ↔
      G.IsGeneratedInDegree A d ∧ H.IsGeneratedInDegree A d := by
  constructor
  · intro h
    constructor
    · rw [InternalGrading.isGeneratedInDegree_iff]
      intro x
      have hx := ((G.prod H).isGeneratedInDegree_iff d).mp h (x, 0)
      refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span
        (LinearMap.fst A M N) hx)
      rintro _ ⟨⟨y, z⟩, hyz, rfl⟩
      rw [SetLike.mem_coe, InternalGrading.prod_piece] at hyz
      exact hyz.1
    · rw [InternalGrading.isGeneratedInDegree_iff]
      intro y
      have hy := ((G.prod H).isGeneratedInDegree_iff d).mp h (0, y)
      refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span
        (LinearMap.snd A M N) hy)
      rintro _ ⟨⟨x, z⟩, hxz, rfl⟩
      rw [SetLike.mem_coe, InternalGrading.prod_piece] at hxz
      exact hxz.2
  · rintro ⟨hG, hH⟩
    rw [InternalGrading.isGeneratedInDegree_iff]
    rintro ⟨x, y⟩
    have hx : (x, (0 : N)) ∈ Submodule.span A ((G.prod H).piece d : Set (M × N)) := by
      refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span
        (LinearMap.inl A M N) ((G.isGeneratedInDegree_iff d).mp hG x))
      rintro _ ⟨z, hz, rfl⟩
      rw [SetLike.mem_coe, InternalGrading.prod_piece]
      exact ⟨hz, (H.piece d).zero_mem⟩
    have hy : ((0 : M), y) ∈ Submodule.span A ((G.prod H).piece d : Set (M × N)) := by
      refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span
        (LinearMap.inr A M N) ((H.isGeneratedInDegree_iff d).mp hH y))
      rintro _ ⟨z, hz, rfl⟩
      rw [SetLike.mem_coe, InternalGrading.prod_piece]
      exact ⟨(G.piece d).zero_mem, hz⟩
    rw [show (x, y) = (x, (0 : N)) + ((0 : M), y) by simp]
    exact Submodule.add_mem _ hx hy

private def resSyzygy {M : Type v} [AddCommGroup M] [Module k M] [Module A M]
    {G : InternalGrading k M ℤ} (r : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 G) :
    (n : ℕ) → Submodule A (r.X n)
  | 0 => LinearMap.ker r.π
  | n + 1 => LinearMap.ker (r.d n)

private theorem isHomogeneous_resSyzygy {M : Type v} [AddCommGroup M] [Module k M] [Module A M]
    {G : InternalGrading k M ℤ} (r : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 G) (n : ℕ) :
    DirectSum.SetLike.IsHomogeneous (r.grading n).piece (resSyzygy r n) := by
  cases n with
  | zero => exact r.isHomogeneous_π.isHomogeneous_ker
  | succ n => exact (r.isHomogeneous_d n).isHomogeneous_ker

private theorem d_mem_resSyzygy {M : Type v} [AddCommGroup M] [Module k M] [Module A M]
    {G : InternalGrading k M ℤ} (r : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 G) (n : ℕ)
    (y : r.X (n + 1)) : r.d n y ∈ resSyzygy r n := by
  cases n with
  | zero => exact (r.exact_d_π (r.d 0 y)).mpr ⟨y, rfl⟩
  | succ n => exact (r.exact_d_d n (r.d (n + 1) y)).mpr ⟨y, rfl⟩

private theorem exists_d_eq_of_mem_resSyzygy {M : Type v} [AddCommGroup M] [Module k M]
    [Module A M] {G : InternalGrading k M ℤ} (r : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 G)
    (n : ℕ) {x : r.X n} (hx : x ∈ resSyzygy r n) : ∃ y : r.X (n + 1), r.d n y = x := by
  cases n with
  | zero => exact (r.exact_d_π x).mp hx
  | succ n => exact (r.exact_d_d n x).mp hx

variable [DirectSum.Decomposition 𝒜]

private theorem exists_homogeneous_lift
    {P : Type w} [AddCommGroup P] [Module k P] [Module A P]
    {GP : InternalGrading k P ℤ} [SetLike.GradedSMul 𝒜 GP.piece] [Module.Projective A P]
    {M₂ : Type w'} [AddCommGroup M₂] [Module k M₂] [Module A M₂]
    {G₂ : InternalGrading k M₂ ℤ} [SetLike.GradedSMul 𝒜 G₂.piece]
    {M₃ : Type w'} [AddCommGroup M₃] [Module k M₃] [Module A M₃]
    {G₃ : InternalGrading k M₃ ℤ} [SetLike.GradedSMul 𝒜 G₃.piece]
    {g : M₂ →ₗ[A] M₃} (hg_hom : LinearMap.IsHomogeneous g G₂.piece G₃.piece 0)
    (hg_surj : Function.Surjective g)
    {p₃ : P →ₗ[A] M₃} (hp₃_hom : LinearMap.IsHomogeneous p₃ GP.piece G₃.piece 0) :
    ∃ s : P →ₗ[A] M₂, LinearMap.IsHomogeneous s GP.piece G₂.piece 0 ∧ g.comp s = p₃ := by
  obtain ⟨u, hu⟩ := Module.projective_lifting_property g p₃ hg_surj
  refine ⟨GP.homogeneousPartOfGradedSMul G₂ 𝒜 u 0,
    GP.isHomogeneous_homogeneousPartOfGradedSMul G₂ 𝒜 u 0, ?_⟩
  simpa using (GP.comp_homogeneousPartOfGradedSMul G₂ 𝒜 G₃ u 0 hg_hom).trans
    ((congrArg (fun h ↦ GP.homogeneousPartOfGradedSMul G₃ 𝒜 h 0) hu).trans
      (GP.homogeneousPartOfGradedSMul_eq_self G₃ 𝒜 p₃ 0 hp₃_hom))

private structure HorseshoeState
    {M₁ M₃ : GradedModuleCat.{v} 𝒜}
    (r₁ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₁.grading)
    (r₃ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₃.grading) (n : ℕ) where
  K₂ : Submodule A (r₁.X n × r₃.X n)
  isHomogeneous_K₂ : DirectSum.SetLike.IsHomogeneous ((r₁.grading n).prod (r₃.grading n)).piece K₂
  inl_mem : ∀ x₁, x₁ ∈ resSyzygy r₁ n → (x₁, (0 : r₃.X n)) ∈ K₂
  snd_mem : ∀ x₁ x₃, (x₁, x₃) ∈ K₂ → x₃ ∈ resSyzygy r₃ n
  exact_K : ∀ x₁, (x₁, (0 : r₃.X n)) ∈ K₂ → x₁ ∈ resSyzygy r₁ n
  surj_K : ∀ x₃, x₃ ∈ resSyzygy r₃ n → ∃ x₁, (x₁, x₃) ∈ K₂

private structure HorseshoeStepOut
    {M₁ M₃ : GradedModuleCat.{v} 𝒜}
    (r₁ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₁.grading)
    (r₃ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₃.grading)
    {n : ℕ} (st : HorseshoeState r₁ r₃ n) where
  d : (r₁.X (n + 1) × r₃.X (n + 1)) →ₗ[A] (r₁.X n × r₃.X n)
  isHomogeneous_d : LinearMap.IsHomogeneous d
    ((r₁.grading (n + 1)).prod (r₃.grading (n + 1))).piece
    ((r₁.grading n).prod (r₃.grading n)).piece 0
  mem_K₂_iff : ∀ z, z ∈ st.K₂ ↔ ∃ y, d y = z
  nextState : HorseshoeState r₁ r₃ (n + 1)
  nextState_K₂ : nextState.K₂ = LinearMap.ker d

private def horseshoeStep
    {M₁ M₃ : GradedModuleCat.{v} 𝒜}
    (r₁ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₁.grading)
    (r₃ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₃.grading)
    {n : ℕ} (st : HorseshoeState r₁ r₃ n) : HorseshoeStepOut r₁ r₃ st := by
  let Gprod := (r₁.grading n).prod (r₃.grading n)
  have hprodSMul : SetLike.GradedSMul 𝒜 Gprod.piece :=
    ⟨fun {_ _} _ _ ha hx ↦ by
      rw [InternalGrading.prod_piece] at hx ⊢
      exact ⟨SetLike.GradedSMul.smul_mem ha hx.1, SetLike.GradedSMul.smul_mem ha hx.2⟩⟩
  let GK₂ := Gprod.submodule st.K₂ st.isHomogeneous_K₂
  let GK₃ := (r₃.grading n).submodule (resSyzygy r₃ n) (isHomogeneous_resSyzygy r₃ n)
  have hK₂SMul : SetLike.GradedSMul 𝒜 GK₂.piece :=
    ⟨fun {_ _} _ _ ha hx ↦ by
      rw [InternalGrading.mem_submodule_piece] at hx ⊢
      exact SetLike.GradedSMul.smul_mem (B := Gprod.piece) ha hx⟩
  have hK₃SMul : SetLike.GradedSMul 𝒜 GK₃.piece :=
    ⟨fun {_ _} _ _ ha hx ↦ by
      rw [InternalGrading.mem_submodule_piece] at hx ⊢
      exact SetLike.GradedSMul.smul_mem (B := (r₃.grading n).piece) ha hx⟩
  let πK : st.K₂ →ₗ[A] resSyzygy r₃ n :=
    ((LinearMap.snd A (r₁.X n) (r₃.X n)).comp st.K₂.subtype).codRestrict
      (resSyzygy r₃ n) fun ⟨⟨x₁, x₃⟩, hx⟩ ↦ st.snd_mem x₁ x₃ hx
  have hπK_hom : LinearMap.IsHomogeneous πK GK₂.piece GK₃.piece 0 :=
    LinearMap.isHomogeneous_def.mpr fun p ⟨⟨x₁, x₃⟩, hx⟩ hpx ↦ by
      rw [InternalGrading.mem_submodule_piece, InternalGrading.prod_piece] at hpx
      rw [add_zero, InternalGrading.mem_submodule_piece]
      exact hpx.2
  have hπK_surj : Function.Surjective πK := fun ⟨x₃, hx₃⟩ ↦ by
    obtain ⟨x₁, hx₁₃⟩ := st.surj_K x₃ hx₃
    exact ⟨⟨(x₁, x₃), hx₁₃⟩, Subtype.ext rfl⟩
  let p₃ : r₃.X (n + 1) →ₗ[A] resSyzygy r₃ n :=
    (r₃.d n).codRestrict (resSyzygy r₃ n) (d_mem_resSyzygy r₃ n)
  have hp₃_hom : LinearMap.IsHomogeneous p₃ (r₃.grading (n + 1)).piece GK₃.piece 0 :=
    LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
      rw [add_zero, InternalGrading.mem_submodule_piece]
      change r₃.d n y ∈ (r₃.grading n).piece p
      simpa only [add_zero] using (r₃.isHomogeneous_d n).map_mem hy
  have hproj : Module.Projective A (r₃.X (n + 1)) := r₃.projective (n + 1)
  have hlift := exists_homogeneous_lift (𝒜 := 𝒜) hπK_hom hπK_surj hp₃_hom
  let sSub : r₃.X (n + 1) →ₗ[A] st.K₂ := Classical.choose hlift
  have hsSub_spec := Classical.choose_spec hlift
  let s : r₃.X (n + 1) →ₗ[A] (r₁.X n × r₃.X n) := st.K₂.subtype.comp sSub
  have hs_hom : LinearMap.IsHomogeneous s (r₃.grading (n + 1)).piece Gprod.piece 0 :=
    LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
      have h := hsSub_spec.1.map_mem hy
      rw [add_zero, InternalGrading.mem_submodule_piece] at h
      simpa only [s, LinearMap.comp_apply, Submodule.subtype_apply, add_zero] using h
  have hs_mem : ∀ y₃, s y₃ ∈ st.K₂ := fun y₃ ↦ (sSub y₃).2
  have hs_snd : ∀ y₃, (s y₃).2 = r₃.d n y₃ := fun y₃ ↦
    congrArg Subtype.val (LinearMap.congr_fun hsSub_spec.2 y₃)
  let d : (r₁.X (n + 1) × r₃.X (n + 1)) →ₗ[A] (r₁.X n × r₃.X n) :=
    ((LinearMap.inl A (r₁.X n) (r₃.X n)).comp (r₁.d n)).coprod s
  have hd_apply : ∀ y₁ y₃, d (y₁, y₃) = (r₁.d n y₁, (0 : r₃.X n)) + s y₃ := fun _ _ ↦ rfl
  have hd_hom : LinearMap.IsHomogeneous d
      ((r₁.grading (n + 1)).prod (r₃.grading (n + 1))).piece Gprod.piece 0 :=
    LinearMap.isHomogeneous_def.mpr fun p ⟨y₁, y₃⟩ hy ↦ by
      rw [InternalGrading.prod_piece, Submodule.mem_prod] at hy
      rw [add_zero, hd_apply]
      have h1 : (r₁.d n y₁, (0 : r₃.X n)) ∈ Gprod.piece p := by
        rw [InternalGrading.prod_piece, Submodule.mem_prod]
        exact ⟨by simpa only [add_zero] using (r₁.isHomogeneous_d n).map_mem hy.1,
          ((r₃.grading n).piece p).zero_mem⟩
      exact (Gprod.piece p).add_mem h1 (by simpa only [add_zero] using hs_hom.map_mem hy.2)
  have hmem_iff : ∀ z, z ∈ st.K₂ ↔ ∃ y, d y = z := fun ⟨x₁, x₃⟩ ↦ by
    constructor
    · intro hx
      obtain ⟨y₃, hy₃⟩ := exists_d_eq_of_mem_resSyzygy r₃ n (st.snd_mem x₁ x₃ hx)
      have hdiff_mem : (x₁, x₃) - s y₃ ∈ st.K₂ := st.K₂.sub_mem hx (hs_mem y₃)
      have hdiff_eq : (x₁, x₃) - s y₃ = (x₁ - (s y₃).1, (0 : r₃.X n)) := by
        ext
        · rfl
        · change x₃ - (s y₃).2 = 0
          rw [hs_snd y₃, hy₃, sub_self]
      rw [hdiff_eq] at hdiff_mem
      obtain ⟨y₁, hy₁⟩ := exists_d_eq_of_mem_resSyzygy r₁ n (st.exact_K _ hdiff_mem)
      refine ⟨(y₁, y₃), ?_⟩
      rw [hd_apply]
      ext
      · change r₁.d n y₁ + (s y₃).1 = x₁
        rw [hy₁, sub_add_cancel]
      · change (0 : r₃.X n) + (s y₃).2 = x₃
        rw [zero_add, hs_snd y₃, hy₃]
    · rintro ⟨⟨y₁, y₃⟩, hy⟩
      rw [← hy, hd_apply]
      exact st.K₂.add_mem (st.inl_mem _ (d_mem_resSyzygy r₁ n y₁)) (hs_mem y₃)
  refine
    { d := d
      isHomogeneous_d := hd_hom
      mem_K₂_iff := hmem_iff
      nextState :=
        { K₂ := LinearMap.ker d
          isHomogeneous_K₂ := hd_hom.isHomogeneous_ker
          inl_mem := fun y₁ hy₁ ↦ by
            rw [LinearMap.mem_ker, hd_apply, hy₁, map_zero, add_zero]; rfl
          snd_mem := fun y₁ y₃ hy ↦ by
            rw [LinearMap.mem_ker, hd_apply] at hy
            have h2 := congrArg Prod.snd hy
            change (0 : r₃.X n) + (s y₃).2 = 0 at h2
            rwa [zero_add, hs_snd y₃] at h2
          exact_K := fun y₁ hy ↦ by
            rw [LinearMap.mem_ker, hd_apply, map_zero, add_zero] at hy
            exact congrArg Prod.fst hy
          surj_K := fun y₃ hy₃ ↦ by
            have hs0 : (s y₃).2 = 0 := (hs_snd y₃).trans hy₃
            have hsmem : ((s y₃).1, (0 : r₃.X n)) ∈ st.K₂ := by
              rw [show ((s y₃).1, (0 : r₃.X n)) = s y₃ from Prod.ext rfl hs0.symm]
              exact hs_mem y₃
            obtain ⟨y₁, hy₁⟩ := exists_d_eq_of_mem_resSyzygy r₁ n (st.exact_K _ hsmem)
            refine ⟨-y₁, ?_⟩
            rw [LinearMap.mem_ker, hd_apply, map_neg, hy₁]
            ext
            · change -(s y₃).1 + (s y₃).1 = 0; exact neg_add_cancel _
            · change (0 : r₃.X n) + (s y₃).2 = 0; rw [zero_add, hs0] }
      nextState_K₂ := rfl }

private def horseshoeBase
    {M₁ M₂ M₃ : GradedModuleCat.{v} 𝒜} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (hf : Function.Injective f.hom) (hfg : Function.Exact f.hom g.hom)
    (hg : Function.Surjective g.hom)
    (r₁ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₁.grading)
    (r₃ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₃.grading) :
    { p : ((r₁.X 0 × r₃.X 0) →ₗ[A] M₂) × HorseshoeState r₁ r₃ 0 //
      LinearMap.IsHomogeneous p.1 ((r₁.grading 0).prod (r₃.grading 0)).piece M₂.grading.piece 0 ∧
      Function.Surjective p.1 ∧ p.2.K₂ = LinearMap.ker p.1 } := by
  have hproj : Module.Projective A (r₃.X 0) := r₃.projective 0
  have hlift := exists_homogeneous_lift (𝒜 := 𝒜) g.isHomogeneous hg r₃.isHomogeneous_π
  let s₀ : r₃.X 0 →ₗ[A] M₂ := Classical.choose hlift
  have hs₀_spec := Classical.choose_spec hlift
  let π₂ : (r₁.X 0 × r₃.X 0) →ₗ[A] M₂ := (f.hom.comp r₁.π).coprod s₀
  have hπ₂_apply : ∀ x₁ x₃, π₂ (x₁, x₃) = f.hom (r₁.π x₁) + s₀ x₃ := fun _ _ ↦ rfl
  have hπ₂_hom : LinearMap.IsHomogeneous π₂
      ((r₁.grading 0).prod (r₃.grading 0)).piece M₂.grading.piece 0 :=
    LinearMap.isHomogeneous_def.mpr fun p ⟨x₁, x₃⟩ hx ↦ by
      rw [InternalGrading.prod_piece] at hx
      rw [add_zero, hπ₂_apply]
      have h1 : f.hom (r₁.π x₁) ∈ M₂.grading.piece p :=
        GradedModuleCat.map_mem f (by simpa only [add_zero] using r₁.isHomogeneous_π.map_mem hx.1)
      exact (M₂.grading.piece p).add_mem h1 (by simpa only [add_zero] using hs₀_spec.1.map_mem hx.2)
  have hπ₂_surj : Function.Surjective π₂ := fun m₂ ↦ by
    obtain ⟨x₃, hx₃⟩ := r₃.surjective_π (g.hom m₂)
    have hker : g.hom (m₂ - s₀ x₃) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, hs₀_spec.2, hx₃, sub_self]
    obtain ⟨m₁, hm₁⟩ := (hfg _).mp hker
    obtain ⟨x₁, hx₁⟩ := r₁.surjective_π m₁
    exact ⟨(x₁, x₃), by rw [hπ₂_apply, hx₁, hm₁, sub_add_cancel]⟩
  have hgf : ∀ m₁, g.hom (f.hom m₁) = 0 := fun m₁ ↦ (hfg _).mpr ⟨m₁, rfl⟩
  let st₀ : HorseshoeState r₁ r₃ 0 :=
    { K₂ := LinearMap.ker π₂
      isHomogeneous_K₂ := hπ₂_hom.isHomogeneous_ker
      inl_mem := fun x₁ hx₁ ↦ by
        rw [LinearMap.mem_ker, hπ₂_apply, hx₁, map_zero, map_zero, add_zero]
      snd_mem := fun x₁ x₃ hx ↦ by
        rw [LinearMap.mem_ker, hπ₂_apply] at hx
        have h := congrArg g.hom hx
        rw [map_add, hgf, zero_add, ← LinearMap.comp_apply, hs₀_spec.2, map_zero] at h
        exact h
      exact_K := fun x₁ hx ↦ by
        rw [LinearMap.mem_ker, hπ₂_apply, map_zero, add_zero] at hx
        exact hf (hx.trans (map_zero f.hom).symm)
      surj_K := fun x₃ hx₃ ↦ by
        have hker : g.hom (s₀ x₃) = 0 := by rw [← LinearMap.comp_apply, hs₀_spec.2]; exact hx₃
        obtain ⟨m₁, hm₁⟩ := (hfg _).mp hker
        obtain ⟨x₁, hx₁⟩ := r₁.surjective_π m₁
        refine ⟨-x₁, ?_⟩
        rw [LinearMap.mem_ker, hπ₂_apply, map_neg, map_neg, hx₁, hm₁, neg_add_cancel] }
  exact ⟨⟨π₂, st₀⟩, hπ₂_hom, hπ₂_surj, rfl⟩

/-- Existence of homogeneous differentials and augmentation realizing the graded Horseshoe
resolution on the product terms `r₁.X n × r₃.X n`. -/
theorem exists_horseshoe_maps
    {M₁ M₂ M₃ : GradedModuleCat.{v} 𝒜} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (hf : Function.Injective f.hom) (hfg : Function.Exact f.hom g.hom)
    (hg : Function.Surjective g.hom)
    (r₁ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₁.grading)
    (r₃ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₃.grading) :
    ∃ (d : (n : ℕ) → (r₁.X (n + 1) × r₃.X (n + 1)) →ₗ[A] (r₁.X n × r₃.X n))
      (π : (r₁.X 0 × r₃.X 0) →ₗ[A] M₂),
      (∀ n, LinearMap.IsHomogeneous (d n)
        ((r₁.grading (n + 1)).prod (r₃.grading (n + 1))).piece
        ((r₁.grading n).prod (r₃.grading n)).piece 0) ∧
      LinearMap.IsHomogeneous π
        ((r₁.grading 0).prod (r₃.grading 0)).piece M₂.grading.piece 0 ∧
      Function.Surjective π ∧
      Function.Exact (d 0) π ∧
      (∀ n, Function.Exact (d (n + 1)) (d n)) := by
  let base := horseshoeBase f g hf hfg hg r₁ r₃
  let state : (n : ℕ) → HorseshoeState r₁ r₃ n :=
    Nat.rec base.1.2 fun _ st ↦ (horseshoeStep r₁ r₃ st).nextState
  refine ⟨fun n ↦ (horseshoeStep r₁ r₃ (state n)).d, base.1.1,
    fun n ↦ (horseshoeStep r₁ r₃ (state n)).isHomogeneous_d,
    base.2.1, base.2.2.1, fun x ↦ ?_, fun n x ↦ ?_⟩
  · have hx : x ∈ base.1.2.K₂ ↔ base.1.1 x = 0 := by rw [base.2.2.2, LinearMap.mem_ker]
    exact hx.symm.trans ((horseshoeStep r₁ r₃ base.1.2).mem_K₂_iff x)
  · have hx : x ∈ (state (n + 1)).K₂ ↔ (horseshoeStep r₁ r₃ (state n)).d x = 0 := by
      rw [(horseshoeStep r₁ r₃ (state n)).nextState_K₂, LinearMap.mem_ker]
    exact hx.symm.trans ((horseshoeStep r₁ r₃ (state (n + 1))).mem_K₂_iff x)

/-- **Graded Horseshoe Lemma** (Weibel, Lemma 2.2.8): given a short exact sequence
`0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` in `TauCeti.GradedModuleCat 𝒜` and graded projective resolutions `r₁` of
`M₁` and `r₃` of `M₃`, constructs a graded projective resolution of `M₂` whose `n`-th term is
`r₁.X n × r₃.X n` with the componentwise product grading `(r₁.grading n).prod (r₃.grading n)`. -/
@[expose]
def horseshoeResolution
    {M₁ M₂ M₃ : GradedModuleCat.{v} 𝒜} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (hf : Function.Injective f.hom) (hfg : Function.Exact f.hom g.hom)
    (hg : Function.Surjective g.hom)
    (r₁ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₁.grading)
    (r₃ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₃.grading) :
    GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₂.grading where
  X n := r₁.X n × r₃.X n
  grading n := (r₁.grading n).prod (r₃.grading n)
  gradedSMul n := ⟨fun {_ _} _ _ ha hx ↦ by
    rw [InternalGrading.prod_piece] at hx ⊢
    exact ⟨SetLike.GradedSMul.smul_mem ha hx.1, SetLike.GradedSMul.smul_mem ha hx.2⟩⟩
  projective n :=
    let := r₁.projective n
    let := r₃.projective n
    inferInstance
  d := Classical.choose (exists_horseshoe_maps f g hf hfg hg r₁ r₃)
  «π» := Classical.choose (Classical.choose_spec (exists_horseshoe_maps f g hf hfg hg r₁ r₃))
  isHomogeneous_d :=
    (Classical.choose_spec (Classical.choose_spec (exists_horseshoe_maps f g hf hfg hg r₁ r₃))).1
  isHomogeneous_π :=
    (Classical.choose_spec (Classical.choose_spec (exists_horseshoe_maps f g hf hfg hg r₁ r₃))).2.1
  surjective_π :=
    (Classical.choose_spec
      (Classical.choose_spec (exists_horseshoe_maps f g hf hfg hg r₁ r₃))).2.2.1
  exact_d_π :=
    (Classical.choose_spec
      (Classical.choose_spec (exists_horseshoe_maps f g hf hfg hg r₁ r₃))).2.2.2.1
  exact_d_d :=
    (Classical.choose_spec
      (Classical.choose_spec (exists_horseshoe_maps f g hf hfg hg r₁ r₃))).2.2.2.2

/-- The `n`-th term of the Horseshoe resolution is `r₁.X n × r₃.X n`. -/
@[simp]
theorem horseshoeResolution_X
    {M₁ M₂ M₃ : GradedModuleCat.{v} 𝒜} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (hf : Function.Injective f.hom) (hfg : Function.Exact f.hom g.hom)
    (hg : Function.Surjective g.hom)
    (r₁ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₁.grading)
    (r₃ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₃.grading) (n : ℕ) :
    (horseshoeResolution f g hf hfg hg r₁ r₃).X n = (r₁.X n × r₃.X n) :=
  rfl

/-- The internal grading on the `n`-th term of the Horseshoe resolution is the componentwise
product grading `(r₁.grading n).prod (r₃.grading n)`. -/
@[simp]
theorem horseshoeResolution_grading
    {M₁ M₂ M₃ : GradedModuleCat.{v} 𝒜} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (hf : Function.Injective f.hom) (hfg : Function.Exact f.hom g.hom)
    (hg : Function.Surjective g.hom)
    (r₁ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₁.grading)
    (r₃ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₃.grading) (n : ℕ) :
    (horseshoeResolution f g hf hfg hg r₁ r₃).grading n =
      (r₁.grading n).prod (r₃.grading n) :=
  rfl

/-- The Horseshoe resolution is linear whenever both input resolutions are linear. -/
theorem isLinear_horseshoeResolution
    {M₁ M₂ M₃ : GradedModuleCat.{v} 𝒜} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (hf : Function.Injective f.hom) (hfg : Function.Exact f.hom g.hom)
    (hg : Function.Surjective g.hom)
    {r₁ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₁.grading}
    {r₃ : GradedProjectiveResolution.{uk, uA, v, w} 𝒜 M₃.grading}
    (hr₁ : r₁.IsLinear) (hr₃ : r₃.IsLinear) :
    (horseshoeResolution f g hf hfg hg r₁ r₃).IsLinear :=
  (horseshoeResolution f g hf hfg hg r₁ r₃).isLinear_iff.mpr fun n ↦
    (isGeneratedInDegree_prod_iff (r₁.grading n) (r₃.grading n) n).mpr
      ⟨r₁.isLinear_iff.mp hr₁ n, r₃.isLinear_iff.mp hr₃ n⟩

/-- **Extension closure of linear resolutions**: in a short exact sequence
`0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of graded `𝒜`-modules, if `M₁` and `M₃` have linear resolutions then so
does `M₂`. -/
theorem HasLinearResolution.of_shortExact
    {M₁ M₂ M₃ : GradedModuleCat.{v} 𝒜} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃)
    (hf : Function.Injective f.hom) (hfg : Function.Exact f.hom g.hom)
    (hg : Function.Surjective g.hom)
    (h₁ : HasLinearResolution M₁) (h₃ : HasLinearResolution M₃) :
    HasLinearResolution M₂ := by
  obtain ⟨r₁, hr₁⟩ := h₁
  obtain ⟨r₃, hr₃⟩ := h₃
  exact ⟨horseshoeResolution f g hf hfg hg r₁ r₃,
    isLinear_horseshoeResolution f g hf hfg hg hr₁ hr₃⟩

/-- Categorical `ShortComplex.ShortExact` wrapper for `HasLinearResolution.of_shortExact`. -/
theorem HasLinearResolution.of_shortComplex_shortExact
    {S : ShortComplex (GradedModuleCat.{v} 𝒜)} (hS : S.ShortExact)
    (h₁ : HasLinearResolution S.X₁) (h₃ : HasLinearResolution S.X₃) :
    HasLinearResolution S.X₂ :=
  HasLinearResolution.of_shortExact S.f S.g
    ((GradedModuleCat.mono_iff_injective S.f).mp hS.mono_f)
    (GradedModuleCat.exact_iff.mp hS.exact)
    ((GradedModuleCat.epi_iff_surjective S.g).mp hS.epi_g) h₁ h₃

end Horseshoe

/-! ### 3. Transfer Along a Graded `k`-Algebra Isomorphism -/

section AlgEquivTransfer

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {B : Type uB} [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}

private theorem restrictScalars_hasLinearResolution_of_algEquiv
    (e : A ≃ₐ[k] B) (he : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, e a ∈ ℬ i ↔ a ∈ 𝒜 i)
    (M : GradedModuleCat.{v} ℬ) (hM : HasLinearResolution M) :
    HasLinearResolution
      (GradedModuleCat.restrictScalarsObj e.toAlgHom
        (GradedModuleCat.map_mem_of_algEquiv he) M) := by
  obtain ⟨r, hr⟩ := hM
  let hf := GradedModuleCat.map_mem_of_algEquiv he
  let Mres := GradedModuleCat.restrictScalarsObj e.toAlgHom hf M
  let XObj : ℕ → GradedModuleCat.{max uB v} 𝒜 := fun n ↦
    GradedModuleCat.restrictScalarsObj e.toAlgHom hf (resolutionTermObj r n)
  let := (XObj 0).isAddCommGroup
  let := (XObj 0).isModule
  let πRes : XObj 0 →ₗ[A] Mres :=
    { toFun := r.π
      map_add' := r.π.map_add
      map_smul' := fun a x ↦ r.π.map_smul (e a) x }
  let rRes : GradedProjectiveResolution.{uk, uA, v, max uB v} 𝒜 Mres.grading :=
    { X := fun n ↦ XObj n
      addCommGroup := fun n ↦ (XObj n).isAddCommGroup
      module := fun n ↦ (XObj n).isModule
      moduleBase := fun n ↦ (XObj n).isModuleBase
      isScalarTower := fun n ↦ (XObj n).isScalarTower
      grading := fun n ↦ (XObj n).grading
      gradedSMul := fun n ↦ (XObj n).gradedSMul
      projective := fun n ↦
        (GradedModuleCat.projective_restrictScalarsObj_iff e he (resolutionTermObj r n)).mpr
          (r.projective n)
      d := fun n ↦
        ((GradedModuleCat.restrictScalars e.toAlgHom hf).map
          (GradedModuleCat.ofHom (M := resolutionTermObj r (n + 1)) (N := resolutionTermObj r n)
            (r.d n) (r.isHomogeneous_d n))).hom
      «π» := πRes
      isHomogeneous_d := fun n ↦
        ((GradedModuleCat.restrictScalars e.toAlgHom hf).map
          (GradedModuleCat.ofHom (M := resolutionTermObj r (n + 1)) (N := resolutionTermObj r n)
            (r.d n) (r.isHomogeneous_d n))).isHomogeneous
      isHomogeneous_π :=
        LinearMap.isHomogeneous_def.mpr fun p x hx ↦ r.isHomogeneous_π.map_mem hx
      surjective_π := r.surjective_π
      exact_d_π := r.exact_d_π
      exact_d_d := r.exact_d_d }
  refine HasLinearResolution.of_resolution rRes (rRes.isLinear_iff.mpr fun n ↦ ?_)
  let := (XObj n).isAddCommGroup
  let := (XObj n).isModule
  rw [InternalGrading.isGeneratedInDegree_iff]
  intro x
  have hx := ((r.grading n).isGeneratedInDegree_iff n).mp (r.isLinear_iff.mp hr n) (x : r.X n)
  change (x : XObj n) ∈ Submodule.span A ((XObj n).grading.piece n : Set (XObj n))
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul b y _ hy =>
    have hsmul : (e.symm b • (y : XObj n) : XObj n) = b • y := by
      change e (e.symm b) • y = b • y
      rw [e.apply_symm_apply]
    rw [← hsmul]
    exact Submodule.smul_mem _ (e.symm b) hy

/-- **Base-change invariance along a graded `k`-algebra isomorphism**: restriction of scalars
along `e : A ≃ₐ[k] B` preserving and reflecting homogeneous pieces preserves and reflects
`HasLinearResolution`. -/
theorem hasLinearResolution_restrictScalars_iff_of_algEquiv
    (e : A ≃ₐ[k] B) (he : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, e a ∈ ℬ i ↔ a ∈ 𝒜 i)
    (M : GradedModuleCat.{v} ℬ) :
    HasLinearResolution
      (GradedModuleCat.restrictScalarsObj e.toAlgHom
        (GradedModuleCat.map_mem_of_algEquiv he) M) ↔
      HasLinearResolution M := by
  constructor
  · intro hRes
    have he_symm : ∀ ⦃i : ℤ⦄ ⦃b : B⦄, e.symm b ∈ 𝒜 i ↔ b ∈ ℬ i := fun i b ↦ by
      rw [← he (i := i) (a := e.symm b), e.apply_symm_apply]
    let iso : M ≅ GradedModuleCat.restrictScalarsObj e.symm.toAlgHom
        (GradedModuleCat.map_mem_of_algEquiv he_symm)
        (GradedModuleCat.restrictScalarsObj e.toAlgHom
          (GradedModuleCat.map_mem_of_algEquiv he) M) :=
      GradedModuleCat.isoMk
        { toFun := id
          invFun := id
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun b x ↦ (congrArg (· • x) (e.apply_symm_apply b)).symm
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
        fun _ _ ↦ Iff.rfl
    have hBack := restrictScalars_hasLinearResolution_of_algEquiv e.symm he_symm _ hRes
    exact HasLinearResolution.of_iso iso.symm hBack
  · exact restrictScalars_hasLinearResolution_of_algEquiv e he M

end AlgEquivTransfer

/-! ### 4. Equivalence of Linear Projective and Linear Free Resolutions -/

section ConnectedField

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- Over a connected graded algebra (`∀ a ∈ 𝒜 0, ∃ c : k, algebraMap k A c = a`) over a field `k`,
every graded projective `𝒜`-module generated in a single degree `d` is graded-isomorphic to a free
graded module with basis in degree `d`. -/
theorem exists_gradedIso_free_of_projective_isGeneratedInDegree
    (h𝒜₀ : ∀ a ∈ 𝒜 0, ∃ c : k, algebraMap k A c = a)
    (P : GradedModuleCat.{max uA v} 𝒜) [Module.Projective A P] (d : ℤ)
    (hP : P.grading.IsGeneratedInDegree A d) :
    ∃ (I : Type (max uA v)), Nonempty (P ≅ GradedModuleCat.free 𝒜 (fun _ : I ↦ d)) := by
  classical
  let I : Type (max uA v) := Module.Basis.ofVectorSpaceIndex k (P.grading.piece d)
  let b : Module.Basis I k (P.grading.piece d) := Module.Basis.ofVectorSpace k (P.grading.piece d)
  let F : GradedModuleCat.{max uA v} 𝒜 := GradedModuleCat.free 𝒜 (fun _ : I ↦ d)
  let f : F ⟶ P := GradedModuleCat.freeLift (fun i : I ↦ b i)
  have hf_surj : Function.Surjective f.hom := by
    rw [GradedModuleCat.freeLift_surjective_iff]
    have hPspan : Submodule.span A (P.grading.piece d : Set P) = ⊤ :=
      Submodule.eq_top_iff'.mpr ((P.grading.isGeneratedInDegree_iff d).mp hP)
    apply top_unique
    rw [← hPspan, Submodule.span_le]
    intro x hx
    have hxk : (⟨x, hx⟩ : P.grading.piece d) ∈ Submodule.span k (Set.range b) := by
      rw [b.span_eq]
      exact Submodule.mem_top
    have hle : Submodule.span k (Set.range fun i : I ↦ (b i : P)) ≤
        (Submodule.span A (Set.range fun i : I ↦ (b i : P))).restrictScalars k :=
      Submodule.span_le.mpr fun _ hy ↦ Submodule.subset_span hy
    have hmap : x ∈ Submodule.span k (Set.range fun i : I ↦ (b i : P)) := by
      refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span
        (P.grading.piece d).subtype hxk)
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    exact hle hmap
  have hf_epi : Epi f := (GradedModuleCat.epi_iff_surjective f).mpr hf_surj
  let s : P ⟶ F := Projective.factorThru (𝟙 P) f
  have hsf : s ≫ f = 𝟙 P := Projective.factorThru_comp (𝟙 P) f
  have hker_d : ∀ y : F, y ∈ F.grading.piece d → f.hom y = 0 → y = 0 := by
    intro y hy hfy
    have hy_coord : ∀ i : I, y i ∈ 𝒜 0 := fun i ↦ by
      simpa only [sub_self] using (GradedModuleCat.mem_free_piece_iff 𝒜 (fun _ : I ↦ d) d y).mp hy i
    choose c hc using fun i : I ↦ h𝒜₀ (y i) (hy_coord i)
    have hsum_y : y = ∑ i ∈ y.support, DirectSum.lof A I (fun _ ↦ A) i (y i) := by
      ext j
      rw [DFinsupp.finsetSum_apply]
      by_cases hj : j ∈ y.support
      · rw [Finset.sum_eq_single j]
        · simp [DirectSum.lof_eq_of, DirectSum.of_eq_same]
        · intro i _ hij
          simp [DirectSum.lof_eq_of, DirectSum.of_apply, hij]
        · exact fun hnot ↦ False.elim (hnot hj)
      · rw [DFinsupp.notMem_support_iff.mp hj]
        refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp [DirectSum.lof_eq_of, DirectSum.of_apply, hij]
    have hsum_zero : (∑ i ∈ y.support, c i • b i : P.grading.piece d) = 0 := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← hfy]
      conv_rhs => rw [hsum_y, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [GradedModuleCat.freeLift_lof, ← hc i, algebraMap_smul]
      rfl
    have hc0 : ∀ i ∈ y.support, c i = 0 :=
      (linearIndependent_iff'.mp b.linearIndependent) y.support c hsum_zero
    ext i
    by_cases hi : i ∈ y.support
    · rw [← hc i, hc0 i hi, map_zero, DFinsupp.zero_apply]
    · exact DFinsupp.notMem_support_iff.mp hi
  have hfs : f ≫ s = 𝟙 F := by
    have he : 𝟙 F - f ≫ s = 0 := by
      apply GradedModuleCat.free_hom_ext
      intro i
      have hg_mem : GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := fun _ : I ↦ d) i ∈
          F.grading.piece d :=
        GradedModuleCat.freeGenerator_mem_free_piece i
      have he_mem : (𝟙 F - f ≫ s).hom (GradedModuleCat.freeGenerator i) ∈ F.grading.piece d :=
        GradedModuleCat.map_mem (𝟙 F - f ≫ s) hg_mem
      have hef : f.hom ((𝟙 F - f ≫ s).hom (GradedModuleCat.freeGenerator i)) = 0 := by
        have hcomp : (𝟙 F - f ≫ s) ≫ f = 0 := by
          rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hsf, Category.comp_id,
            sub_self]
        simpa only [GradedModuleCat.hom_comp, LinearMap.comp_apply, GradedModuleCat.hom_zero,
          LinearMap.zero_apply] using
          LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom hcomp)
            (GradedModuleCat.freeGenerator i)
      exact hker_d _ he_mem hef
    exact (sub_eq_zero.mp he).symm
  exact ⟨I, ⟨⟨s, f, hsf, hfs⟩⟩⟩

/-- **Equivalence of linear projective and linear free resolutions**: over a connected graded
algebra (`∀ a ∈ 𝒜 0, ∃ c : k, algebraMap k A c = a`) over a field `k`, a graded module `M` has a
linear projective resolution if and only if it has a linear resolution whose `n`-th term is
graded-isomorphic to a free graded module generated in degree `n`. -/
theorem hasLinearResolution_iff_exists_free
    (h𝒜₀ : ∀ a ∈ 𝒜 0, ∃ c : k, algebraMap k A c = a)
    (M : GradedModuleCat.{v} 𝒜) :
    HasLinearResolution M ↔
      ∃ r : GradedProjectiveResolution.{uk, uA, v, max uA v} 𝒜 M.grading,
        r.IsLinear ∧
        ∀ n : ℕ, ∃ (I : Type (max uA v)),
          Nonempty (resolutionTermObj r n ≅ GradedModuleCat.free 𝒜 (fun _ : I ↦ (n : ℤ))) := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, hr, fun n ↦ ?_⟩
    have := r.projective n
    exact exists_gradedIso_free_of_projective_isGeneratedInDegree.{uk, uA, v} h𝒜₀
      (resolutionTermObj r n) (n : ℤ) (r.isLinear_iff.mp hr n)
  · rintro ⟨r, hr, _⟩
    exact ⟨r, hr⟩

end ConnectedField

/-! ### 5. Concrete Nontriviality and Sharpness Witnesses over `ℚ[x]` -/

section MvPolynomialWitness

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- **Concrete positive witness**: the regular graded module over the standard `ℤ`-graded
polynomial ring `MvPolynomial (Fin 1) ℚ` has a linear resolution. -/
theorem hasLinearResolution_regular_mvPolynomial_fin_one_rat :
    HasLinearResolution
      (GradedModuleCat.regular
        (𝒜 := MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Fin 1 ↦ (1 : ℤ)))) :=
  hasLinearResolution_regular

/-- **Concrete sharpness witness**: shifting the regular graded module of standard `ℤ`-graded
`MvPolynomial (Fin 1) ℚ` by `1` destroys `HasLinearResolution`, since the shifted module vanishes
in internal degree `0` and is therefore not generated in degree `0`. -/
theorem not_hasLinearResolution_shiftObj_one_mvPolynomial_fin_one_rat :
    ¬ HasLinearResolution
      ((GradedModuleCat.regular
        (𝒜 := MvPolynomial.weightedHomogeneousSubmodule ℚ
          (fun _ : Fin 1 ↦ (1 : ℤ)))).shiftObj 1) := by
  intro h
  have hgen := h.isGeneratedInDegree_zero
  have hbot :
      ((GradedModuleCat.regular
        (𝒜 := MvPolynomial.weightedHomogeneousSubmodule ℚ
          (fun _ : Fin 1 ↦ (1 : ℤ)))).shiftObj 1).grading.piece 0 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro p hp
    rw [GradedModuleCat.mem_shiftObj_piece_iff, InternalGrading.ofDecomposition_piece,
      zero_sub, MvPolynomial.mem_weightedHomogeneousSubmodule] at hp
    refine hp.eq_zero_of_no_monomials fun d ↦ ?_
    have hnonneg : (0 : ℤ) ≤ Finsupp.weight (fun _ : Fin 1 ↦ (1 : ℤ)) d := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      exact Finset.sum_nonneg fun _ _ ↦ nsmul_nonneg (by norm_num) _
    omega
  have h1 := (InternalGrading.isGeneratedInDegree_iff _ 0).mp hgen (1 : MvPolynomial (Fin 1) ℚ)
  rw [hbot, Submodule.bot_coe, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at h1
  exact one_ne_zero h1

end MvPolynomialWitness

end PaperLib.KoszulModule

end
