module

public import PaperLib.Combinatorics.Quiver.Subpath
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Basic
import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-!
# Monomial Ideals, Quotient Path Bases, First-Arrow Independence, and Maximal Paths

Monomial ideals in path algebras `TauCeti.pathAlgebra k Q` and quotients `pathAlgebra k Q ⧸ I`:
1. First-arrow extraction (`PaperLib.Quiver.Path.firstArrow?`,
   `PaperLib.Quiver.TotalPath.firstArrow?`).
2. Monomial ideals (`PaperLib.StringAlgebra.IsMonomialIdeal`), subpath membership in two-sided
   spans, containment in `arrowIdeal k Q ^ 2`, and subpath nonmembership
   (`PaperLib.StringAlgebra.ofPath_notMem_of_isSubpath`).
3. Quotient path basis (`PaperLib.StringAlgebra.IsMonomialIdeal.quotientPathBasis`) indexed by
   surviving paths.
4. First-arrow directness and splitting of `Ring.jacobson (kQ ⧸ I) • ⊤` on `P(v)`.
5. Maximal paths (`PaperLib.StringAlgebra.IsMaximalPath`), right completions
   (`PaperLib.StringAlgebra.IsRightCompletion`), existence in admissible quotients, and a fork
   quiver witness (`PaperLib.StringAlgebra.StringMonomialWitness`).

## Main definitions

* `PaperLib.Quiver.Path.firstArrow?`, `PaperLib.Quiver.TotalPath.firstArrow?`
* `PaperLib.StringAlgebra.IsMonomialIdeal`
* `PaperLib.StringAlgebra.IsMonomialIdeal.quotientPathEquiv`,
  `PaperLib.StringAlgebra.IsMonomialIdeal.quotientPathBasis`
* `PaperLib.StringAlgebra.IsMaximalPath`, `PaperLib.StringAlgebra.IsRightCompletion`

## Main results

* `PaperLib.StringAlgebra.mem_twoSidedIdeal_span_ofPath_iff`,
  `PaperLib.StringAlgebra.ofPath_mem_twoSidedIdeal_span_iff`,
  `PaperLib.StringAlgebra.ofPath_notMem_of_isSubpath`,
  `PaperLib.StringAlgebra.IsMonomialIdeal.le_arrowIdeal_sq`,
  `PaperLib.StringAlgebra.IsMonomialIdeal.mem_iff_forall_ofPath_mem`
* `PaperLib.StringAlgebra.IsMonomialIdeal.quotientPathBasis_apply`,
  `PaperLib.StringAlgebra.IsMonomialIdeal.quotientPathBasis_repr_mk_ofPath`,
  `PaperLib.StringAlgebra.IsMonomialIdeal.sum_mul_mk_ofPath_eq_zero_iff`,
  `PaperLib.StringAlgebra.IsMonomialIdeal.add_mul_mk_ofPath_eq_zero_iff`
* `PaperLib.StringAlgebra.IsAdmissibleIdeal.jacobson_smul_top_span_singleton_eq_iSup`,
  `PaperLib.StringAlgebra.IsMonomialIdeal.iSupIndep_span_singleton_ofArrow`,
  `PaperLib.StringAlgebra.IsMonomialIdeal.isInternal_jacobson_smul_top_span_singleton`
* `PaperLib.StringAlgebra.IsAdmissibleIdeal.exists_isRightCompletion`,
  `PaperLib.StringAlgebra.IsAdmissibleIdeal.exists_isSubpath_isMaximalPath`,
  `PaperLib.StringAlgebra.IsMaximalPath.ofPath_notMem_of_isSubpath`

## References

* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1: Techniques of Representation Theory*, LMS Student Texts 65, Cambridge
  University Press, 2006 (ISBN 978-0-521-58423-4).
* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics 36, Cambridge University Press, 1995
  (DOI: 10.1017/cbo9780511623608).
* M. C. R. Butler, C. M. Ringel, *Auslander–Reiten sequences with few middle terms and
  applications to string algebras*, Comm. Algebra 15 (1987), 145–179
  (DOI: 10.1080/00927878708823416).
* E. L. Green, *Graphs with relations, coverings and group-graded algebras*, Trans. Amer. Math.
  Soc. 279 (1983), 297–310 (DOI: 10.1090/s0002-9947-1983-0704617-0).
-/
public section
universe u v w
/-! ### First arrow of a path -/
namespace PaperLib.Quiver.Path
open _root_.Quiver _root_.Quiver.Path
variable {V : Type u} [_root_.Quiver.{v} V]
/-- The first arrow (with its target vertex) of a quiver path, or `none` if trivial. -/
def firstArrow? {a b : V} (p : Path a b) : Option (Σ c : V, a ⟶ c) :=
  match TauCeti.pathFirstArrowEquiv a b p with
  | .inl _ => none | .inr ⟨c, e, _⟩ => some ⟨c, e⟩

/-- Defining equation for `PaperLib.Quiver.Path.firstArrow?`. -/
theorem firstArrow?_def {a b : V} (p : Path a b) : firstArrow? p =
    match TauCeti.pathFirstArrowEquiv a b p with
    | .inl _ => none | .inr ⟨c, e, _⟩ => some ⟨c, e⟩ := (rfl)

@[simp, grind =] theorem firstArrow?_nil {a : V} : firstArrow? (nil : Path a a) = none := by
  rw [firstArrow?_def, TauCeti.pathFirstArrowEquiv_nil]

@[simp, grind =] theorem firstArrow?_toPath_comp {a b c : V} (e : a ⟶ b) (q : Path b c) :
    firstArrow? (e.toPath.comp q) = some ⟨b, e⟩ := by
  rw [firstArrow?_def, TauCeti.pathFirstArrowEquiv_toPath_comp]

@[simp, grind =] theorem firstArrow?_toPath {a b : V} (e : a ⟶ b) :
    firstArrow? e.toPath = some ⟨b, e⟩ := by simpa using firstArrow?_toPath_comp e (nil : Path b b)

/-- Concatenating any path after a positive-length path preserves its first arrow. -/
theorem firstArrow?_comp_of_length_pos {a b c : V} {p : Path a b} (q : Path b c)
    (hp : 0 < p.length) : firstArrow? (p.comp q) = firstArrow? p := by
  have hsymm := (TauCeti.pathFirstArrowEquiv a b).symm_apply_apply p
  cases hs : TauCeti.pathFirstArrowEquiv a b p with
  | inl h => obtain ⟨rfl⟩ := h; rw [hs, TauCeti.pathFirstArrowEquiv_symm_inl] at hsymm
             subst hsymm; simp at hp
  | inr w => rw [hs, TauCeti.pathFirstArrowEquiv_symm_inr] at hsymm
             rw [← hsymm, comp_assoc, firstArrow?_toPath_comp, firstArrow?_toPath_comp]

/-- A path has no first arrow iff its length is zero. -/
theorem firstArrow?_eq_none_iff {a b : V} {p : Path a b} : firstArrow? p = none ↔ p.length = 0 := by
  have hsymm := (TauCeti.pathFirstArrowEquiv a b).symm_apply_apply p
  cases hs : TauCeti.pathFirstArrowEquiv a b p with
  | inl h => obtain ⟨rfl⟩ := h; rw [hs, TauCeti.pathFirstArrowEquiv_symm_inl] at hsymm
             subst hsymm; simp [firstArrow?_def, hs]
  | inr w => rw [hs, TauCeti.pathFirstArrowEquiv_symm_inr] at hsymm
             rw [← hsymm, firstArrow?_toPath_comp, length_comp, Hom.toPath]; simp

/-- A path has a first arrow iff its length is positive. -/
theorem isSome_firstArrow?_iff {a b : V} {p : Path a b} :
    (firstArrow? p).isSome ↔ 0 < p.length := by
  rw [Option.isSome_iff_ne_none, ne_eq, firstArrow?_eq_none_iff, Nat.pos_iff_ne_zero]
end PaperLib.Quiver.Path

namespace PaperLib.Quiver.TotalPath
open _root_.Quiver
open TauCeti.Quiver (TotalPath)
open TauCeti.Quiver.TotalPath
variable {V : Type u} [_root_.Quiver.{v} V]
/-- The first bundled arrow traversed along `x : TotalPath V`, or `none` if stationary. -/
def firstArrow? (x : TotalPath V) : Option (_root_.Quiver.Total V) :=
  (Path.firstArrow? x.2.2).map fun e => ⟨x.1, e.1, e.2⟩

/-- Defining equation for `PaperLib.Quiver.TotalPath.firstArrow?`. -/
theorem firstArrow?_def (x : TotalPath V) :
    firstArrow? x = (Path.firstArrow? x.2.2).map fun e => ⟨x.1, e.1, e.2⟩ := (rfl)

@[simp, grind =] theorem firstArrow?_nil (v : V) : firstArrow? (nil v) = none := by
  rw [firstArrow?_def, nil_def, Path.firstArrow?_nil, Option.map_none]

@[simp, grind =] theorem firstArrow?_ofHom {a b : V} (e : a ⟶ b) :
    firstArrow? (ofHom e) = some ⟨a, b, e⟩ := by
  rw [firstArrow?_def, ofHom_def, Path.firstArrow?_toPath, Option.map_some]

@[simp, grind =] theorem firstArrow?_mk {a b : V} (p : Path a b) :
    firstArrow? (⟨a, b, p⟩ : TotalPath V) = (Path.firstArrow? p).map fun e => ⟨a, e.1, e.2⟩ := (rfl)

/-- An indexed path has no first arrow iff its length is zero. -/
theorem firstArrow?_eq_none_iff {x : TotalPath V} : firstArrow? x = none ↔ x.2.2.length = 0 := by
  rw [firstArrow?_def, Option.map_eq_none_iff, Path.firstArrow?_eq_none_iff]

/-- An indexed path has a first arrow iff its length is positive. -/
theorem isSome_firstArrow?_iff {x : TotalPath V} : (firstArrow? x).isSome ↔ 0 < x.2.2.length := by
  rw [Option.isSome_iff_ne_none, ne_eq, firstArrow?_eq_none_iff, Nat.pos_iff_ne_zero]

/-- Two paths starting at `v` have equal bundled first arrows iff their path-level first arrows
agree. -/
theorem firstArrow?_mk_eq_iff {v b₁ b₂ : V} {p₁ : Path v b₁} {p₂ : Path v b₂} :
    firstArrow? (⟨v, b₁, p₁⟩ : TotalPath V) = firstArrow? (⟨v, b₂, p₂⟩ : TotalPath V) ↔
      Path.firstArrow? p₁ = Path.firstArrow? p₂ := by
  simp only [firstArrow?_mk]; refine ⟨fun h => ?_, fun h => by rw [h]⟩
  cases h₁ : Path.firstArrow? p₁ <;> cases h₂ : Path.firstArrow? p₂
  · rfl
  · simp [h₁, h₂] at h
  · simp [h₁, h₂] at h
  · rename_i v₁ v₂; rcases v₁ with ⟨c₁, e₁⟩; rcases v₂ with ⟨c₂, e₂⟩
    simp only [h₁, h₂, Option.map_some, Option.some.injEq] at h
    obtain ⟨_, rfl, hhe⟩ := _root_.Quiver.Total.mk.inj h; obtain rfl := eq_of_heq hhe; rfl

/-- Extending a positive-length path on the right preserves its first arrow. -/
theorem firstArrow?_eq_of_mul?_eq_some {x y z : TotalPath V} (hy : 0 < y.2.2.length)
    (h : x.mul? y = some z) : firstArrow? z = firstArrow? y := by
  obtain ⟨hyx, rfl⟩ := mul?_eq_some_iff.mp h
  obtain ⟨a, b, p⟩ := y; obtain ⟨c, d, q⟩ := x; dsimp only at hyx hy; subst hyx
  rw [firstArrow?_mk, firstArrow?_mk, Path.firstArrow?_comp_of_length_pos q hy]

/-- Every prefix of positive length determines the first arrow of an indexed path. -/
theorem firstArrow?_eq_of_isPrefix {y z : TotalPath V} (hy : 0 < y.2.2.length)
    (h : IsPrefix y z) : firstArrow? z = firstArrow? y :=
  let ⟨_, hu⟩ := isPrefix_iff.mp h; firstArrow?_eq_of_mul?_eq_some hy hu
end PaperLib.Quiver.TotalPath

namespace PaperLib.StringAlgebra
open TauCeti PathAlgebra
open TauCeti.Quiver (TotalPath)
/-! ### Monomial ideals -/
section MonomialIdeal
variable {k : Type w} {Q : Type u} [_root_.Quiver.{v} Q]
/-- In any two-sided ideal `I`, if `ofPath x ∉ I` and `r` is a subpath of `x`,
then `ofPath r ∉ I`. -/
theorem ofPath_notMem_of_isSubpath [Semiring k] [Finite Q] {I : Ideal (pathAlgebra k Q)}
    [I.IsTwoSided] {r x : TotalPath Q} (hx : (ofPath x : pathAlgebra k Q) ∉ I)
    (hsub : TotalPath.IsSubpath r x) : (ofPath r : pathAlgebra k Q) ∉ I := by
  intro hr; apply hx
  obtain ⟨u, v, huv⟩ := TotalPath.isSubpath_iff.mp hsub
  obtain ⟨w, hur, hwv⟩ := Option.bind_eq_some_iff.mp huv
  rw [show (ofPath x : pathAlgebra k Q) = ofPath u * ofPath r * ofPath v by
    rw [ofPath_mul_ofPath, hur, Option.elim_some, ofPath_mul_ofPath, hwv, Option.elim_some]]
  exact Ideal.mul_mem_right _ I (Ideal.mul_mem_left I _ hr)

/-- Any path containing a path in a two-sided ideal `I` also lies in `I`. -/
theorem ofPath_mem_of_isSubpath [Semiring k] [Finite Q] {I : Ideal (pathAlgebra k Q)}
    [I.IsTwoSided] {r x : TotalPath Q} (hr : (ofPath r : pathAlgebra k Q) ∈ I)
    (hsub : TotalPath.IsSubpath r x) : (ofPath x : pathAlgebra k Q) ∈ I :=
  by_contra fun hx => ofPath_notMem_of_isSubpath hx hsub hr

private theorem eq_sum_single [Semiring k] (f : pathAlgebra k Q) :
    f = ∑ x ∈ ((pathAlgebraBasis k Q).repr f).support,
      single x ((pathAlgebraBasis k Q).repr f x) := by
  conv_lhs => rw [← (pathAlgebraBasis k Q).linearCombination_repr f]
  rw [Finsupp.linearCombination_apply]
  exact Finset.sum_congr rfl fun x _ => by rw [coe_pathAlgebraBasis, single_eq_smul_ofPath]

private theorem single_mul_single_mem_subpathSet [Semiring k] (S : Set (TotalPath Q))
    {y z : TotalPath Q} (hsub : (∃ s ∈ S, TotalPath.IsSubpath s y) ∨
      (∃ s ∈ S, TotalPath.IsSubpath s z)) (c d : k) :
    ∀ x : TotalPath Q, (pathAlgebraBasis k Q).repr (single y c * single z d) x ≠ 0 →
      ∃ s ∈ S, TotalPath.IsSubpath s x := fun x hx => by
  rw [single_mul_single] at hx
  cases hyz : y.mul? z with
  | none => rw [hyz, Option.elim_none, map_zero, Finsupp.coe_zero] at hx; exact False.elim (hx rfl)
  | some w =>
    rw [hyz, Option.elim_some, pathAlgebraBasis_repr_single] at hx
    obtain rfl : x = w := by by_contra hxw; exact hx (Finsupp.single_eq_of_ne hxw)
    rcases hsub with ⟨s, hs, hsy⟩ | ⟨s, hs, hsz⟩
    · exact ⟨s, hs, TotalPath.isSubpath_of_mul?_eq_some_left hsy hyz⟩
    · exact ⟨s, hs, TotalPath.isSubpath_of_mul?_eq_some_right hsz hyz⟩
variable [CommRing k] [Finite Q]
/-- A two-sided ideal `I` of a path algebra is **monomial** when it is generated as a two-sided
ideal by a set of paths of length at least two. -/
structure IsMonomialIdeal (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] : Prop where
  /-- `I` equals the two-sided ideal generated by `ofPath '' S` for paths `s` with `2 ≤ len s`. -/
  exists_path_set : ∃ S : Set (TotalPath Q), (∀ s ∈ S, 2 ≤ s.2.2.length) ∧
    I = (TwoSidedIdeal.span (ofPath '' S : Set (pathAlgebra k Q))).asIdeal

/-- Characterization of `PaperLib.StringAlgebra.IsMonomialIdeal` via path generators of length at
least `2`. -/
theorem isMonomialIdeal_iff {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] :
    IsMonomialIdeal I ↔ ∃ S : Set (TotalPath Q), (∀ s ∈ S, 2 ≤ s.2.2.length) ∧
      I = (TwoSidedIdeal.span (ofPath '' S : Set (pathAlgebra k Q))).asIdeal :=
  ⟨fun h => h.exists_path_set, fun h => ⟨h⟩⟩

private noncomputable def subpathTwoSidedIdeal (S : Set (TotalPath Q)) :
    TwoSidedIdeal (pathAlgebra k Q) :=
  let carrier : Set (pathAlgebra k Q) := {f | ∀ x : TotalPath Q,
    (pathAlgebraBasis k Q).repr f x ≠ 0 → ∃ s ∈ S, TotalPath.IsSubpath s x}
  let H : AddSubgroup (pathAlgebra k Q) :=
    { carrier := carrier, zero_mem' := by simp [carrier]
      add_mem' := fun {f g} hf hg x hx => by
        rw [map_add, Finsupp.add_apply] at hx
        by_cases hfx : (pathAlgebraBasis k Q).repr f x = 0
        · rw [hfx, zero_add] at hx; exact hg x hx
        · exact hf x hfx
      neg_mem' := fun {f} hf x hx => by
        rw [map_neg, Finsupp.neg_apply, neg_ne_zero] at hx; exact hf x hx }
  TwoSidedIdeal.mk' carrier H.zero_mem H.add_mem H.neg_mem
    (fun {u f} hf => by
      rw [eq_sum_single u, eq_sum_single f, Finset.sum_mul_sum]
      exact H.sum_mem fun y _ => H.sum_mem fun z hz =>
        single_mul_single_mem_subpathSet S (.inr (hf z (Finsupp.mem_support_iff.mp hz))) _ _)
    (fun {f v} hf => by
      rw [eq_sum_single f, eq_sum_single v, Finset.sum_mul_sum]
      exact H.sum_mem fun y hy => H.sum_mem fun z _ =>
        single_mul_single_mem_subpathSet S (.inl (hf y (Finsupp.mem_support_iff.mp hy))) _ _)

/-- **Membership in a two-sided monomial span**: `f` lies in
`(TwoSidedIdeal.span (ofPath '' S)).asIdeal` iff every path in its support has a subpath in `S`. -/
theorem mem_twoSidedIdeal_span_ofPath_iff (S : Set (TotalPath Q)) (f : pathAlgebra k Q) :
    f ∈ (TwoSidedIdeal.span (ofPath '' S : Set (pathAlgebra k Q))).asIdeal ↔
      ∀ x : TotalPath Q, (pathAlgebraBasis k Q).repr f x ≠ 0 →
        ∃ s ∈ S, TotalPath.IsSubpath s x := by
  classical
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · have hle : TwoSidedIdeal.span (ofPath '' S : Set (pathAlgebra k Q)) ≤
        subpathTwoSidedIdeal S := TwoSidedIdeal.span_le.mpr <| by
      rintro _ ⟨s, hs, rfl⟩; rw [SetLike.mem_coe, subpathTwoSidedIdeal, TwoSidedIdeal.mem_mk']
      intro x hx; rw [ofPath_eq_single, pathAlgebraBasis_repr_single] at hx
      have hxs : x = s := by by_contra hxs; exact hx (Finsupp.single_eq_of_ne hxs)
      exact ⟨s, hs, hxs ▸ TotalPath.IsSubpath.refl s⟩
    have hmem : f ∈ subpathTwoSidedIdeal S := hle (TwoSidedIdeal.mem_asIdeal.mp hf)
    rw [subpathTwoSidedIdeal, TwoSidedIdeal.mem_mk'] at hmem; exact hmem
  · rw [← (pathAlgebraBasis k Q).linearCombination_repr f, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun x hx => ?_
    obtain ⟨s, hs, hsub⟩ := hf x (Finsupp.mem_support_iff.mp hx)
    dsimp only; rw [coe_pathAlgebraBasis, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ <| ofPath_mem_of_isSubpath
      (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (Set.mem_image_of_mem ofPath hs)))
      hsub

/-- **Basis-path membership in a two-sided monomial span**: over a nontrivial ring, `ofPath x`
belongs to `TwoSidedIdeal.span (ofPath '' S)` iff `x` has some `s ∈ S` as a subpath. -/
theorem ofPath_mem_twoSidedIdeal_span_iff [Nontrivial k] (S : Set (TotalPath Q))
    (x : TotalPath Q) :
    (ofPath x : pathAlgebra k Q) ∈ TwoSidedIdeal.span (ofPath '' S : Set (pathAlgebra k Q)) ↔
      ∃ s ∈ S, TotalPath.IsSubpath s x := by
  rw [← TwoSidedIdeal.mem_asIdeal, mem_twoSidedIdeal_span_ofPath_iff]
  refine ⟨fun h => h x ?_, fun ⟨s, hs, hsub⟩ y hy => ?_⟩
  · rw [ofPath_eq_single, pathAlgebraBasis_repr_single, Finsupp.single_eq_same]; exact one_ne_zero
  · rw [ofPath_eq_single, pathAlgebraBasis_repr_single] at hy
    obtain rfl : y = x := by by_contra hyx; exact hy (Finsupp.single_eq_of_ne hyx)
    exact ⟨s, hs, hsub⟩

/-- Basis-path membership in the left ideal `(TwoSidedIdeal.span (ofPath '' S)).asIdeal`. -/
theorem ofPath_mem_asIdeal_twoSidedIdeal_span_iff [Nontrivial k] (S : Set (TotalPath Q))
    (x : TotalPath Q) : (ofPath x : pathAlgebra k Q) ∈
      (TwoSidedIdeal.span (ofPath '' S : Set (pathAlgebra k Q))).asIdeal ↔
        ∃ s ∈ S, TotalPath.IsSubpath s x :=
  TwoSidedIdeal.mem_asIdeal.trans (ofPath_mem_twoSidedIdeal_span_iff S x)

namespace IsMonomialIdeal
variable {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
/-- Every monomial ideal is contained in the square of the arrow ideal. -/
theorem le_arrowIdeal_sq (hI : IsMonomialIdeal I) : I ≤ arrowIdeal k Q ^ 2 := by
  obtain ⟨S, hlen, rfl⟩ := hI.exists_path_set; intro f hf; rw [mem_arrowIdeal_pow, mem_pathSpan_iff]
  intro x hx; obtain ⟨s, hs, hsub⟩ := (mem_twoSidedIdeal_span_ofPath_iff S f).mp hf x hx
  exact (hlen s hs).trans hsub.length_le

/-- Every monomial ideal is contained in the arrow ideal. -/
theorem le_arrowIdeal (hI : IsMonomialIdeal I) : I ≤ arrowIdeal k Q :=
  hI.le_arrowIdeal_sq.trans (Ideal.pow_le_self two_ne_zero)

/-- An element belongs to a monomial ideal `I` iff every basis path in its support is in `I`. -/
theorem mem_iff_forall_ofPath_mem (hI : IsMonomialIdeal I) (f : pathAlgebra k Q) :
    f ∈ I ↔ ∀ x : TotalPath Q,
      (pathAlgebraBasis k Q).repr f x ≠ 0 → (ofPath x : pathAlgebra k Q) ∈ I := by
  rcases subsingleton_or_nontrivial k with hsub | _
  · refine ⟨fun _ x hx => False.elim (hx (hsub.elim _ 0)), fun _ => ?_⟩
    have hf0 : f = 0 := (pathAlgebraBasis k Q).repr.injective (Finsupp.ext fun x => hsub.elim _ _)
    rw [hf0]; exact I.zero_mem
  · obtain ⟨S, _, rfl⟩ := hI.exists_path_set
    rw [mem_twoSidedIdeal_span_ofPath_iff]; simp_rw [ofPath_mem_asIdeal_twoSidedIdeal_span_iff]

/-- Over a nontrivial coefficient ring, no path of length `< 2` lies in a monomial ideal. -/
theorem ofPath_notMem_of_length_lt_two [Nontrivial k] (hI : IsMonomialIdeal I)
    {x : TotalPath Q} (hx : x.2.2.length < 2) : (ofPath x : pathAlgebra k Q) ∉ I := by
  intro hmem; have hx2 := ofPath_mem_arrowIdeal_pow_iff.mp (hI.le_arrowIdeal_sq hmem); omega

/-- Over a nontrivial coefficient ring, no vertex idempotent lies in a monomial ideal. -/
theorem vertexIdempotent_notMem [Nontrivial k] (hI : IsMonomialIdeal I) (v : Q) :
    (vertexIdempotent k v : pathAlgebra k Q) ∉ I := by
  rw [vertexIdempotent_eq_ofPath]; exact hI.ofPath_notMem_of_length_lt_two (by simp)

/-- Over a nontrivial coefficient ring, no arrow lies in a monomial ideal. -/
theorem ofArrow_notMem [Nontrivial k] (hI : IsMonomialIdeal I) {a b : Q} (e : a ⟶ b) :
    (ofArrow e : pathAlgebra k Q) ∉ I := by
  rw [ofArrow_eq_ofPath]
  exact hI.ofPath_notMem_of_length_lt_two (by simp [_root_.Quiver.Path.length_toPath])

/-- A monomial ideal is admissible iff it contains all paths of length at least some bound `N`. -/
theorem isAdmissibleIdeal_iff (hI : IsMonomialIdeal I) : IsAdmissibleIdeal I ↔
    ∃ N : ℕ, ∀ x : TotalPath Q, N ≤ x.2.2.length → (ofPath x : pathAlgebra k Q) ∈ I :=
  ⟨fun h => h.exists_ofPath_mem,
    fun h => TauCeti.isAdmissibleIdeal_iff.mpr ⟨h, hI.le_arrowIdeal_sq⟩⟩
end IsMonomialIdeal
/-- A two-sided ideal spanned by paths of length at least two is monomial. -/
theorem isMonomialIdeal_twoSidedSpan (S : Set (TotalPath Q))
    (hS : ∀ s ∈ S, 2 ≤ s.2.2.length) :
    IsMonomialIdeal (TwoSidedIdeal.span (ofPath '' S : Set (pathAlgebra k Q))).asIdeal :=
  ⟨⟨S, hS, rfl⟩⟩

/-- The zero ideal of a path algebra is a monomial ideal. -/
theorem isMonomialIdeal_bot : IsMonomialIdeal (⊥ : Ideal (pathAlgebra k Q)) := by
  refine ⟨⟨∅, fun _ h => False.elim h, ?_⟩⟩
  ext f; simp only [Submodule.mem_bot, mem_twoSidedIdeal_span_ofPath_iff,
    Set.mem_empty_iff_false, false_and, exists_false, imp_false, not_not]
  exact ⟨fun hf x => by simp [hf],
    fun hf => (pathAlgebraBasis k Q).repr.injective (Finsupp.ext fun x => by simpa using hf x)⟩

/-- Every power `(arrowIdeal k Q) ^ n` with `2 ≤ n` is a monomial ideal. -/
theorem isMonomialIdeal_arrowIdeal_pow {n : ℕ} (hn : 2 ≤ n) :
    IsMonomialIdeal (arrowIdeal k Q ^ n) := by
  refine ⟨⟨{s : TotalPath Q | n ≤ s.2.2.length}, fun _ hs => hn.trans hs, ?_⟩⟩
  ext f; rw [mem_arrowIdeal_pow, mem_pathSpan_iff, mem_twoSidedIdeal_span_ofPath_iff]
  exact ⟨fun hf x hx => ⟨x, hf x hx, TotalPath.IsSubpath.refl x⟩,
    fun hf x hx => let ⟨_, hs, hsub⟩ := hf x hx; hs.trans hsub.length_le⟩

/-- The supremum of two monomial ideals (when two-sided) is a monomial ideal. -/
theorem IsMonomialIdeal.sup {I J : Ideal (pathAlgebra k Q)} [I.IsTwoSided] [J.IsTwoSided]
    [(I ⊔ J).IsTwoSided] (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) :
    IsMonomialIdeal (I ⊔ J) := by
  obtain ⟨S₁, h₁, rfl⟩ := hI.exists_path_set; obtain ⟨S₂, h₂, rfl⟩ := hJ.exists_path_set
  refine ⟨⟨S₁ ∪ S₂, fun s hs => hs.elim (h₁ s) (h₂ s), le_antisymm (sup_le ?_ ?_) ?_⟩⟩
  · exact TwoSidedIdeal.asIdeal.monotone
      (TwoSidedIdeal.span_mono (Set.image_mono Set.subset_union_left))
  · exact TwoSidedIdeal.asIdeal.monotone
      (TwoSidedIdeal.span_mono (Set.image_mono Set.subset_union_right))
  · rw [← Ideal.asIdeal_toTwoSided (_ ⊔ _)]
    refine TwoSidedIdeal.asIdeal.monotone (TwoSidedIdeal.span_le.mpr ?_)
    rintro _ ⟨s, hs | hs, rfl⟩
    · exact Ideal.mem_toTwoSided.mpr (Ideal.mem_sup_left
        (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span ⟨s, hs, rfl⟩)))
    · exact Ideal.mem_toTwoSided.mpr (Ideal.mem_sup_right
        (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span ⟨s, hs, rfl⟩)))
end MonomialIdeal
/-! ### Quotient path basis -/
section QuotientPathBasis
variable {k : Type w} {Q : Type u} [CommRing k] [_root_.Quiver.{v} Q] [Finite Q]
variable {I : Ideal (pathAlgebra k Q)}
/-- A basis path vanishes in `pathAlgebra k Q ⧸ I` iff it belongs to `I`. -/
theorem mk_ofPath_eq_zero_iff [I.IsTwoSided] (x : TotalPath Q) :
    Ideal.Quotient.mk I (ofPath x) = 0 ↔ (ofPath x : pathAlgebra k Q) ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem

/-- A basis path survives in `pathAlgebra k Q ⧸ I` iff it does not belong to `I`. -/
theorem mk_ofPath_ne_zero_iff [I.IsTwoSided] (x : TotalPath Q) :
    Ideal.Quotient.mk I (ofPath x) ≠ 0 ↔ (ofPath x : pathAlgebra k Q) ∉ I :=
  (mk_ofPath_eq_zero_iff x).not

private noncomputable def monomialQuotientCoords (I : Ideal (pathAlgebra k Q)) :
    pathAlgebra k Q →ₗ[k] {x : TotalPath Q // (ofPath x : pathAlgebra k Q) ∉ I} →₀ k :=
  (Finsupp.lsubtypeDomain {x : TotalPath Q | (ofPath x : pathAlgebra k Q) ∉ I}).comp
    (pathAlgebraBasis k Q).repr.toLinearMap

private theorem monomialQuotientCoords_apply (f : pathAlgebra k Q)
    (x : {x : TotalPath Q // (ofPath x : pathAlgebra k Q) ∉ I}) :
    monomialQuotientCoords I f x = (pathAlgebraBasis k Q).repr f x.1 := rfl

private theorem monomialQuotientCoords_surjective :
    Function.Surjective (monomialQuotientCoords (k := k) (Q := Q) I) := fun y =>
  let e : {x : TotalPath Q // (ofPath x : pathAlgebra k Q) ∉ I} ↪ TotalPath Q :=
    Function.Embedding.subtype _
  ⟨(pathAlgebraBasis k Q).repr.symm (Finsupp.embDomain e y), by
    ext x; rw [monomialQuotientCoords_apply, LinearEquiv.apply_symm_apply]
    exact Finsupp.embDomain_apply_self e y x⟩
variable [I.IsTwoSided]
private theorem ker_monomialQuotientCoords (hI : IsMonomialIdeal I) :
    LinearMap.ker (monomialQuotientCoords I) = I.restrictScalars k := by
  ext f; rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, hI.mem_iff_forall_ofPath_mem,
    Finsupp.ext_iff]
  simp only [monomialQuotientCoords_apply, Finsupp.coe_zero, Pi.zero_apply, Subtype.forall]
  exact ⟨fun h x hx => by by_contra hxI; exact hx (h x hxI),
    fun h x hxI => by by_contra hx; exact hxI (h x hx)⟩
namespace IsMonomialIdeal
/-- For a monomial ideal `I`, `pathAlgebra k Q ⧸ I` is `k`-linearly equivalent to the free module
on paths `x` with `ofPath x ∉ I`. -/
noncomputable def quotientPathEquiv (hI : IsMonomialIdeal I) : (pathAlgebra k Q ⧸ I) ≃ₗ[k]
    ({x : TotalPath Q // (ofPath x : pathAlgebra k Q) ∉ I} →₀ k) :=
  ((Submodule.Quotient.restrictScalarsEquiv k I).symm.trans
    (Submodule.quotEquivOfEq _ _ (ker_monomialQuotientCoords hI).symm)).trans
    ((monomialQuotientCoords I).quotKerEquivOfSurjective monomialQuotientCoords_surjective)

@[simp] theorem quotientPathEquiv_mk_apply (hI : IsMonomialIdeal I) (f : pathAlgebra k Q)
    (x : {x : TotalPath Q // (ofPath x : pathAlgebra k Q) ∉ I}) :
    hI.quotientPathEquiv (Ideal.Quotient.mk I f) x = (pathAlgebraBasis k Q).repr f x.1 := by
  simp only [quotientPathEquiv, ← Ideal.Quotient.mk_eq_mk, LinearEquiv.trans_apply,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, monomialQuotientCoords_apply]

/-- **Monomial quotient path basis**: for a monomial ideal `I`, the quotient classes of paths
`x` with `ofPath x ∉ I` form a `k`-basis of `pathAlgebra k Q ⧸ I`. -/
noncomputable def quotientPathBasis (hI : IsMonomialIdeal I) :
    Module.Basis {x : TotalPath Q // (ofPath x : pathAlgebra k Q) ∉ I} k
      (pathAlgebra k Q ⧸ I) :=
  Finsupp.basisSingleOne.map hI.quotientPathEquiv.symm

@[simp] theorem quotientPathBasis_apply (hI : IsMonomialIdeal I)
    (x : {x : TotalPath Q // (ofPath x : pathAlgebra k Q) ∉ I}) :
    hI.quotientPathBasis x = Ideal.Quotient.mk I (ofPath x.1) := by
  apply hI.quotientPathEquiv.injective; ext y
  simp only [quotientPathBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Finsupp.coe_basisSingleOne, quotientPathEquiv_mk_apply, ofPath_eq_single,
    pathAlgebraBasis_repr_single]
  exact (Finsupp.single_apply_left Subtype.val_injective x y (1 : k)).symm

@[simp] theorem quotientPathBasis_repr_mk_apply (hI : IsMonomialIdeal I) (f : pathAlgebra k Q)
    (x : {x : TotalPath Q // (ofPath x : pathAlgebra k Q) ∉ I}) :
    hI.quotientPathBasis.repr (Ideal.Quotient.mk I f) x = (pathAlgebraBasis k Q).repr f x.1 := by
  simp [quotientPathBasis, Module.Basis.map_repr]

/-- Coordinates of a basis path `ofPath y` in `quotientPathBasis hI`. -/
theorem quotientPathBasis_repr_mk_ofPath (hI : IsMonomialIdeal I) (y : TotalPath Q)
    [Decidable ((ofPath y : pathAlgebra k Q) ∈ I)] :
    hI.quotientPathBasis.repr (Ideal.Quotient.mk I (ofPath y)) =
      if h : (ofPath y : pathAlgebra k Q) ∈ I then 0 else Finsupp.single ⟨y, h⟩ 1 := by
  split_ifs with hy
  · rw [Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]
  · rw [← hI.quotientPathBasis_apply ⟨y, hy⟩, Module.Basis.repr_self]

/-- Coordinates of a surviving basis path `ofPath y` in `quotientPathBasis hI`. -/
theorem quotientPathBasis_repr_mk_ofPath_of_notMem (hI : IsMonomialIdeal I) {y : TotalPath Q}
    (hy : (ofPath y : pathAlgebra k Q) ∉ I) :
    hI.quotientPathBasis.repr (Ideal.Quotient.mk I (ofPath y)) = Finsupp.single ⟨y, hy⟩ 1 := by
  rw [← hI.quotientPathBasis_apply ⟨y, hy⟩, Module.Basis.repr_self]

/-- Coordinates of a killed basis path `ofPath y` in `quotientPathBasis hI`. -/
theorem quotientPathBasis_repr_mk_ofPath_of_mem (hI : IsMonomialIdeal I) {y : TotalPath Q}
    (hy : (ofPath y : pathAlgebra k Q) ∈ I) :
    hI.quotientPathBasis.repr (Ideal.Quotient.mk I (ofPath y)) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]

/-- Surviving basis paths are `k`-linearly independent in `pathAlgebra k Q ⧸ I`. -/
theorem linearIndependent_mk_ofPath (hI : IsMonomialIdeal I) :
    LinearIndependent k fun x : {x : TotalPath Q // (ofPath x : pathAlgebra k Q) ∉ I} =>
      Ideal.Quotient.mk I (ofPath x.1) := by
  convert hI.quotientPathBasis.linearIndependent; exact (hI.quotientPathBasis_apply _).symm

/-- The `k`-rank of `pathAlgebra k Q ⧸ I` equals the cardinality of the surviving paths. -/
theorem finrank_quotient [StrongRankCondition k] (hI : IsMonomialIdeal I) :
    Module.finrank k (pathAlgebra k Q ⧸ I) =
      Nat.card {x : TotalPath Q // (ofPath x : pathAlgebra k Q) ∉ I} :=
  Module.finrank_eq_nat_card_basis hI.quotientPathBasis
end IsMonomialIdeal
end QuotientPathBasis

/-! ### First-arrow linear independence and radical of `P(v)` -/

section FirstArrowIndependence
variable {k : Type w} {Q : Type u} [_root_.Quiver.{v} Q]
/-- Every path in the support of `f * ofPath u` admits `u` as a prefix. -/
theorem isPrefix_of_repr_mul_ofPath_ne_zero [Semiring k] {f : pathAlgebra k Q}
    {u x : TotalPath Q} (hx : (pathAlgebraBasis k Q).repr (f * ofPath u) x ≠ 0) :
    TotalPath.IsPrefix u x := by
  induction f using PathAlgebra.induction_linear with
  | zero => simp at hx
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, map_add, Finsupp.add_apply] at hx
    by_cases h₁ : (pathAlgebraBasis k Q).repr (f₁ * ofPath u) x = 0
    · rw [h₁, zero_add] at hx; exact ih₂ hx
    · exact ih₁ h₁
  | single y c =>
    rw [ofPath_eq_single, single_mul_single] at hx
    cases hyu : y.mul? u with
    | none => simp [hyu] at hx
    | some z =>
      rw [hyu, Option.elim_some, pathAlgebraBasis_repr_single] at hx
      obtain rfl : x = z := by by_contra hxz; exact hx (Finsupp.single_eq_of_ne hxz)
      exact TotalPath.isPrefix_iff.mpr ⟨y, hyu⟩

private theorem fst_eq_of_repr_mul_vertexIdempotent_ne_zero [Semiring k] (v : Q)
    {f : pathAlgebra k Q} {p : TotalPath Q}
    (hp : (pathAlgebraBasis k Q).repr (f * vertexIdempotent k v) p ≠ 0) : p.1 = v := by
  classical
  rw [pathAlgebraBasis_repr_mul_vertexIdempotent] at hp
  by_contra hpv; rw [ite_eq_right hpv] at hp; exact hp rfl

private theorem outArrow_eq_of_firstArrow?_eq {v w₁ w₂ : Q} {a₁ : v ⟶ w₁} {a₂ : v ⟶ w₂}
    (h : PaperLib.Quiver.TotalPath.firstArrow? ⟨v, w₁, a₁.toPath⟩ =
      PaperLib.Quiver.TotalPath.firstArrow? ⟨v, w₂, a₂.toPath⟩) :
    (⟨w₁, a₁⟩ : Σ w : Q, v ⟶ w) = ⟨w₂, a₂⟩ := by
  simp only [PaperLib.Quiver.TotalPath.firstArrow?_mk, PaperLib.Quiver.Path.firstArrow?_toPath,
    Option.map_some, Option.some.injEq] at h
  obtain ⟨_, rfl, hhe⟩ := _root_.Quiver.Total.mk.inj h; obtain rfl := eq_of_heq hhe; rfl

section MonomialDirectness
variable [CommRing k] [Finite Q] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

namespace IsMonomialIdeal
/-- Every surviving basis path in `m * mk I (ofPath u)` has the same first arrow as `u`. -/
theorem firstArrow?_eq_of_quotientPathBasis_repr_mul_ne_zero (hI : IsMonomialIdeal I)
    {m : pathAlgebra k Q ⧸ I} {u : TotalPath Q} (hu : 0 < u.2.2.length)
    {x : {x : TotalPath Q // (ofPath x : pathAlgebra k Q) ∉ I}}
    (hx : hI.quotientPathBasis.repr (m * Ideal.Quotient.mk I (ofPath u)) x ≠ 0) :
    PaperLib.Quiver.TotalPath.firstArrow? x.1 = PaperLib.Quiver.TotalPath.firstArrow? u := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective m
  rw [← map_mul, hI.quotientPathBasis_repr_mk_apply] at hx
  exact PaperLib.Quiver.TotalPath.firstArrow?_eq_of_isPrefix hu
    (isPrefix_of_repr_mul_ofPath_ne_zero hx)

/-- **First-arrow directness (Finset form)**: in a monomial quotient,
`∑ i ∈ s, m i * mk I (ofPath (u i)) = 0` iff each summand vanishes, provided the `u i` have
positive length and pairwise distinct first arrows. -/
theorem finset_sum_mul_mk_ofPath_eq_zero_iff (hI : IsMonomialIdeal I) {ι : Type*}
    (s : Finset ι) {u : ι → TotalPath Q} (hu_pos : ∀ i ∈ s, 0 < (u i).2.2.length)
    (hu_inj : Set.Pairwise (s : Set ι) fun i j =>
      PaperLib.Quiver.TotalPath.firstArrow? (u i) ≠ PaperLib.Quiver.TotalPath.firstArrow? (u j))
    (m : ι → pathAlgebra k Q ⧸ I) :
    ∑ i ∈ s, m i * Ideal.Quotient.mk I (ofPath (u i)) = 0 ↔
      ∀ i ∈ s, m i * Ideal.Quotient.mk I (ofPath (u i)) = 0 := by
  classical
  refine ⟨fun hsum i hi => ?_, fun h => Finset.sum_eq_zero h⟩
  refine hI.quotientPathBasis.repr.injective (Finsupp.ext fun x => ?_)
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hx :
      PaperLib.Quiver.TotalPath.firstArrow? x.1 = PaperLib.Quiver.TotalPath.firstArrow? (u i)
  · have hcoord := congrArg (fun a => hI.quotientPathBasis.repr a x) hsum
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single i] at hcoord
    · exact hcoord
    · exact fun j hj hji => by_contra fun hne => hu_inj hj hi hji
        ((hI.firstArrow?_eq_of_quotientPathBasis_repr_mul_ne_zero (hu_pos j hj) hne).symm.trans hx)
    · exact fun hni => absurd hi hni
  · exact by_contra fun hne =>
      hx (hI.firstArrow?_eq_of_quotientPathBasis_repr_mul_ne_zero (hu_pos i hi) hne)

/-- **First-arrow directness (Fintype form)**: `∑ i, m i * mk I (ofPath (u i)) = 0` iff each
summand vanishes, when `u i` have positive length and pairwise distinct first arrows. -/
theorem sum_mul_mk_ofPath_eq_zero_iff (hI : IsMonomialIdeal I) {ι : Type*} [Fintype ι]
    {u : ι → TotalPath Q} (hu_pos : ∀ i, 0 < (u i).2.2.length)
    (hu_inj : Pairwise fun i j =>
      PaperLib.Quiver.TotalPath.firstArrow? (u i) ≠ PaperLib.Quiver.TotalPath.firstArrow? (u j))
    (m : ι → pathAlgebra k Q ⧸ I) :
    ∑ i, m i * Ideal.Quotient.mk I (ofPath (u i)) = 0 ↔
      ∀ i, m i * Ideal.Quotient.mk I (ofPath (u i)) = 0 := by
  simpa using hI.finset_sum_mul_mk_ofPath_eq_zero_iff Finset.univ
    (fun i _ => hu_pos i) (fun i _ j _ hij => hu_inj hij) m

/-- **First-arrow directness (binary form)**: for two positive-length paths with distinct first
arrows, `m₁ * mk I (ofPath u₁) + m₂ * mk I (ofPath u₂) = 0` iff both summands vanish. -/
theorem add_mul_mk_ofPath_eq_zero_iff (hI : IsMonomialIdeal I) {u₁ u₂ : TotalPath Q}
    (hu₁ : 0 < u₁.2.2.length) (hu₂ : 0 < u₂.2.2.length)
    (hne : PaperLib.Quiver.TotalPath.firstArrow? u₁ ≠ PaperLib.Quiver.TotalPath.firstArrow? u₂)
    (m₁ m₂ : pathAlgebra k Q ⧸ I) :
    m₁ * Ideal.Quotient.mk I (ofPath u₁) + m₂ * Ideal.Quotient.mk I (ofPath u₂) = 0 ↔
      m₁ * Ideal.Quotient.mk I (ofPath u₁) = 0 ∧ m₂ * Ideal.Quotient.mk I (ofPath u₂) = 0 := by
  let u : Fin 2 → TotalPath Q := ![u₁, u₂]; let m : Fin 2 → pathAlgebra k Q ⧸ I := ![m₁, m₂]
  have hpos : ∀ i : Fin 2, 0 < (u i).2.2.length := fun i => by fin_cases i <;> assumption
  have hinj : Pairwise fun i j : Fin 2 =>
      PaperLib.Quiver.TotalPath.firstArrow? (u i) ≠ PaperLib.Quiver.TotalPath.firstArrow? (u j) :=
    fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [u, ne_comm]
  simpa [u, m, Fin.sum_univ_two, Fin.forall_fin_two] using
    hI.sum_mul_mk_ofPath_eq_zero_iff hpos hinj m
end IsMonomialIdeal

/-- Every projected vertex idempotent `Ideal.Quotient.mk I (vertexIdempotent k v)` is
idempotent in `pathAlgebra k Q ⧸ I`. -/
theorem isIdempotentElem_mk_vertexIdempotent (v : Q) :
    IsIdempotentElem (Ideal.Quotient.mk I (vertexIdempotent k v)) :=
  IsIdempotentElem.map (vertexIdempotent_mul_self v) (Ideal.Quotient.mk I)

/-- Membership in `P(v) = Ideal.span {mk I (vertexIdempotent k v)}` is equivalent to being fixed
under right multiplication by `mk I (vertexIdempotent k v)`. -/
theorem mem_span_singleton_mk_vertexIdempotent_iff (v : Q) {x : pathAlgebra k Q ⧸ I} :
    x ∈ Ideal.span {(Ideal.Quotient.mk I (vertexIdempotent k v) : pathAlgebra k Q ⧸ I)} ↔
      x * Ideal.Quotient.mk I (vertexIdempotent k v) = x :=
  mem_span_singleton_iff_mul_eq_self (isIdempotentElem_mk_vertexIdempotent v)

/-- Any quotient path starting at `v` belongs to `P(v)`. -/
theorem mk_ofPath_mem_span_singleton_mk_vertexIdempotent {v : Q} {x : TotalPath Q}
    (hx : x.1 = v) : Ideal.Quotient.mk I (ofPath x) ∈
      Ideal.span {(Ideal.Quotient.mk I (vertexIdempotent k v) : pathAlgebra k Q ⧸ I)} := by
  rw [mem_span_singleton_mk_vertexIdempotent_iff, ← map_mul, ofPath_eq_single, ← hx,
    single_mul_vertexIdempotent]

/-- Any quotient arrow starting at `v` belongs to `P(v)`. -/
theorem mk_ofArrow_mem_span_singleton_mk_vertexIdempotent {v w : Q} (a : v ⟶ w) :
    Ideal.Quotient.mk I (ofArrow a) ∈
      Ideal.span {(Ideal.Quotient.mk I (vertexIdempotent k v) : pathAlgebra k Q ⧸ I)} := by
  rw [ofArrow_eq_ofPath]; exact mk_ofPath_mem_span_singleton_mk_vertexIdempotent rfl

/-- In a monomial quotient, `x ∈ P(v)` iff every surviving basis path in `x` starts at `v`. -/
theorem IsMonomialIdeal.mem_span_singleton_mk_vertexIdempotent_iff_repr (hI : IsMonomialIdeal I)
    (v : Q) {x : pathAlgebra k Q ⧸ I} :
    x ∈ Ideal.span {(Ideal.Quotient.mk I (vertexIdempotent k v) : pathAlgebra k Q ⧸ I)} ↔
      ∀ p : {p : TotalPath Q // (ofPath p : pathAlgebra k Q) ∉ I},
        hI.quotientPathBasis.repr x p ≠ 0 → p.1.1 = v := by
  classical
  rw [mem_span_singleton_mk_vertexIdempotent_iff]; refine ⟨fun hx p hp => ?_, fun hp => ?_⟩
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hcoord := congrArg (fun a => hI.quotientPathBasis.repr a p) hx
    rw [← map_mul, hI.quotientPathBasis_repr_mk_apply, hI.quotientPathBasis_repr_mk_apply,
      pathAlgebraBasis_repr_mul_vertexIdempotent] at hcoord
    by_contra hpv; rw [ite_eq_right hpv] at hcoord; exact hp hcoord.symm
  · conv_lhs => rw [← hI.quotientPathBasis.linearCombination_repr x]
    conv_rhs => rw [← hI.quotientPathBasis.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mul]
    refine Finset.sum_congr rfl fun p hps => ?_
    dsimp only; rw [hI.quotientPathBasis_apply, Algebra.smul_def, mul_assoc, ← map_mul]
    rw [show (ofPath p.1 : pathAlgebra k Q) * vertexIdempotent k v = ofPath p.1 by
      rw [ofPath_eq_single, ← hp p (Finsupp.mem_support_iff.mp hps), single_mul_vertexIdempotent]]

open scoped Pointwise in
/-- An element of `P(v)` belongs to `Ring.jacobson (kQ ⧸ I) • ⊤` iff its ambient value belongs
to `Ring.jacobson (kQ ⧸ I)`. -/
theorem mem_jacobson_smul_top_span_singleton_iff (v : Q)
    (x : Ideal.span {(Ideal.Quotient.mk I (vertexIdempotent k v) : pathAlgebra k Q ⧸ I)}) :
    x ∈ Ring.jacobson (pathAlgebra k Q ⧸ I) • (⊤ : Submodule (pathAlgebra k Q ⧸ I)
      (Ideal.span {(Ideal.Quotient.mk I (vertexIdempotent k v) : pathAlgebra k Q ⧸ I)})) ↔
      (x : pathAlgebra k Q ⧸ I) ∈ Ring.jacobson (pathAlgebra k Q ⧸ I) := by
  let A := pathAlgebra k Q ⧸ I; let e : A := Ideal.Quotient.mk I (vertexIdempotent k v)
  refine ⟨fun hx => Submodule.smul_induction_on hx
      (fun r hr y _ => (Ring.jacobson A).mul_mem_right (y : A) hr)
      (fun _ _ ha hb => (Ring.jacobson A).add_mem ha hb), fun hx => ?_⟩
  have heq : (x : A) • spanSingletonGenerator e = x := Subtype.ext (by
    change (x : A) * (spanSingletonGenerator e : A) = (x : A)
    rw [coe_spanSingletonGenerator]; exact (mem_span_singleton_mk_vertexIdempotent_iff v).mp x.2)
  exact heq ▸ Submodule.smul_mem_smul hx
    (show spanSingletonGenerator e ∈ (⊤ : Submodule A (Ideal.span {e})) from Submodule.mem_top)

/-- **Outgoing arrow independence in monomial quotients**: the cyclic submodules
`span {mk I (ofArrow α.2)}` of `P(v)` over outgoing arrows `α : Σ w, v ⟶ w` are `iSupIndep`. -/
theorem IsMonomialIdeal.iSupIndep_span_singleton_ofArrow (hI : IsMonomialIdeal I) (v : Q) :
    iSupIndep fun α : (Σ w : Q, v ⟶ w) => Submodule.span (pathAlgebra k Q ⧸ I)
      {(⟨Ideal.Quotient.mk I (ofArrow α.2),
        mk_ofArrow_mem_span_singleton_mk_vertexIdempotent α.2⟩ :
        Ideal.span {(Ideal.Quotient.mk I (vertexIdempotent k v) : pathAlgebra k Q ⧸ I)})} := by
  classical
  let A := pathAlgebra k Q ⧸ I; let e : A := Ideal.Quotient.mk I (vertexIdempotent k v)
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s x hx hsum α hα
  choose m hm using fun β : s => Submodule.mem_span_singleton.mp (hx β.1 β.2)
  have hval (β : s) : (x β.1 : A) = m β * Ideal.Quotient.mk I (ofArrow β.1.2) := by rw [← hm β]; rfl
  let m' : (Σ w : Q, v ⟶ w) → A := fun β => if h : β ∈ s then m ⟨β, h⟩ else 0
  let u : (Σ w : Q, v ⟶ w) → TotalPath Q := fun β => ⟨v, β.1, β.2.toPath⟩
  have hsumA : ∑ β ∈ s, m' β * Ideal.Quotient.mk I (ofPath (u β)) = 0 := by
    have hcoe := congrArg (fun y : Ideal.span {e} => (y : A)) hsum
    rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero] at hcoe; rw [← hcoe]
    exact Finset.sum_congr rfl fun β hβ => by
      simp only [m', dite_eq_left hβ, u, ← ofArrow_eq_ofPath]; exact (hval ⟨β, hβ⟩).symm
  have hall := (hI.finset_sum_mul_mk_ofPath_eq_zero_iff s
    (fun β _ => by simp [u, _root_.Quiver.Path.length_toPath])
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ hne heq => hne (outArrow_eq_of_firstArrow?_eq heq)) m').mp hsumA α hα
  simp only [m', dite_eq_left hα, u, ← ofArrow_eq_ofPath] at hall
  exact Subtype.ext ((hval ⟨α, hα⟩).trans hall)

/-- Distinct outgoing arrows from `v` generate disjoint submodules in `P(v)`. -/
theorem IsMonomialIdeal.disjoint_span_singleton_ofArrow (hI : IsMonomialIdeal I) {v w₁ w₂ : Q}
    (a₁ : v ⟶ w₁) (a₂ : v ⟶ w₂) (hne : (⟨w₁, a₁⟩ : Σ w : Q, v ⟶ w) ≠ ⟨w₂, a₂⟩) :
    Disjoint
      (Submodule.span (pathAlgebra k Q ⧸ I) {(⟨Ideal.Quotient.mk I (ofArrow a₁),
        mk_ofArrow_mem_span_singleton_mk_vertexIdempotent a₁⟩ :
        Ideal.span {(Ideal.Quotient.mk I (vertexIdempotent k v) : pathAlgebra k Q ⧸ I)})})
      (Submodule.span (pathAlgebra k Q ⧸ I) {(⟨Ideal.Quotient.mk I (ofArrow a₂),
        mk_ofArrow_mem_span_singleton_mk_vertexIdempotent a₂⟩ :
        Ideal.span {(Ideal.Quotient.mk I (vertexIdempotent k v) : pathAlgebra k Q ⧸ I)})}) := by
  rw [Submodule.disjoint_def]; intro x hx₁ hx₂
  obtain ⟨m₁, hm₁⟩ := Submodule.mem_span_singleton.mp hx₁
  obtain ⟨m₂, hm₂⟩ := Submodule.mem_span_singleton.mp hx₂
  have h1 : m₁ * Ideal.Quotient.mk I (ofArrow a₁) = ↑x := congrArg Subtype.val hm₁
  have h2 : m₂ * Ideal.Quotient.mk I (ofArrow a₂) = ↑x := congrArg Subtype.val hm₂
  have hsum : m₁ * Ideal.Quotient.mk I (ofPath ⟨v, w₁, a₁.toPath⟩) +
      (-m₂) * Ideal.Quotient.mk I (ofPath ⟨v, w₂, a₂.toPath⟩) = 0 := by
    rw [← ofArrow_eq_ofPath, ← ofArrow_eq_ofPath, neg_mul, h1, h2, add_neg_cancel]
  have hm0 := ((hI.add_mul_mk_ofPath_eq_zero_iff (by simp [_root_.Quiver.Path.length_toPath])
    (by simp [_root_.Quiver.Path.length_toPath]) (fun h => hne (outArrow_eq_of_firstArrow?_eq h))
    m₁ (-m₂)).mp hsum).1
  rw [← ofArrow_eq_ofPath, h1] at hm0; exact Subtype.ext hm0
end MonomialDirectness

section RadicalSplitting
private theorem isInternal_submoduleOf_of_eq_iSup {A M ι : Type*} [Ring A] [AddCommGroup M]
    [Module A M] [DecidableEq ι] {R : Submodule A M} {S : ι → Submodule A M}
    (hEq : R = ⨆ i, S i) (hInd : iSupIndep S) :
    DirectSum.IsInternal fun i => (S i).submoduleOf R :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mpr fun s x hx hsum i hi => Subtype.ext <|
      (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero S).mp hInd s (fun j => (x j : M))
        (fun j hj => (Submodule.mem_comap).mp (hx j hj))
        (by have hcoe := congrArg (fun y : R => (y : M)) hsum
            simpa only [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero] using hcoe) i hi)
    (top_unique fun ⟨x, hx⟩ _ => by
      have hle : R ≤ Submodule.map R.subtype (⨆ i, (S i).submoduleOf R) := by
        rw [hEq]; refine iSup_le fun i y hy => ⟨⟨y, hEq.symm ▸ Submodule.mem_iSup_of_mem i hy⟩,
          Submodule.mem_iSup_of_mem i ((Submodule.mem_comap).mpr hy), rfl⟩
      obtain ⟨⟨y, hyR⟩, hy_mem, hy_eq⟩ := hle hx
      exact (Subtype.ext hy_eq.symm : (⟨x, hx⟩ : R) = ⟨y, hyR⟩) ▸ hy_mem)

variable {k : Type w} {Q : Type u} [Field k] [_root_.Quiver.{v} Q] [Finite Q]
variable {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

open scoped Pointwise in
/-- **Radical decomposition of `P(v)`**: for any admissible ideal `I` over a field `k`,
`Ring.jacobson (kQ ⧸ I) • ⊤` on `P(v)` equals the supremum of the cyclic submodules generated by
the outgoing arrows from `v`. -/
theorem IsAdmissibleIdeal.jacobson_smul_top_span_singleton_eq_iSup
    (hI : IsAdmissibleIdeal I) (v : Q) :
    Ring.jacobson (pathAlgebra k Q ⧸ I) • (⊤ : Submodule (pathAlgebra k Q ⧸ I)
      (Ideal.span {(Ideal.Quotient.mk I (vertexIdempotent k v) : pathAlgebra k Q ⧸ I)})) =
      ⨆ α : (Σ w : Q, v ⟶ w), Submodule.span (pathAlgebra k Q ⧸ I)
        {(⟨Ideal.Quotient.mk I (ofArrow α.2),
          mk_ofArrow_mem_span_singleton_mk_vertexIdempotent α.2⟩ :
          Ideal.span {(Ideal.Quotient.mk I (vertexIdempotent k v) : pathAlgebra k Q ⧸ I)})} := by
  classical
  let A := pathAlgebra k Q ⧸ I; let e : A := Ideal.Quotient.mk I (vertexIdempotent k v)
  let arrowGen (α : Σ w : Q, v ⟶ w) : Ideal.span {e} :=
    ⟨Ideal.Quotient.mk I (ofArrow α.2), mk_ofArrow_mem_span_singleton_mk_vertexIdempotent α.2⟩
  refine le_antisymm (fun x hx => ?_) (iSup_le fun α => Submodule.span_le.mpr ?_)
  · rw [mem_jacobson_smul_top_span_singleton_iff] at hx
    obtain ⟨f0, hf0⟩ := Ideal.Quotient.mk_surjective (x : A)
    let f : pathAlgebra k Q := f0 * vertexIdempotent k v
    have hx_eq : (x : A) = Ideal.Quotient.mk I f := by
      rw [map_mul, hf0]; exact ((mem_span_singleton_mk_vertexIdempotent_iff v).mp x.2).symm
    have hf_arrow : f ∈ arrowIdeal k Q := (hI.mk_mem_jacobson_iff f).mp (hx_eq ▸ hx)
    have hsub : ∀ p ∈ ((pathAlgebraBasis k Q).repr f).support, ∃ y : Ideal.span {e},
        (y : A) = Ideal.Quotient.mk I (single p ((pathAlgebraBasis k Q).repr f p)) ∧
        y ∈ ⨆ α : (Σ w : Q, v ⟶ w), Submodule.span A {arrowGen α} := fun p hp => by
      have hnz : (pathAlgebraBasis k Q).repr f p ≠ 0 := Finsupp.mem_support_iff.mp hp
      have hp1 : p.1 = v := fst_eq_of_repr_mul_vertexIdempotent_ne_zero v hnz
      obtain ⟨s, t, q⟩ := p; dsimp only at hp1; subst hp1
      obtain ⟨w, a, q', hq_eq, -⟩ :=
        q.length_ne_zero_iff_eq_comp.mp (Nat.ne_of_gt (mem_arrowIdeal_iff.mp hf_arrow _ hnz))
      subst hq_eq; let c := (pathAlgebraBasis k Q).repr f ⟨s, t, a.toPath.comp q'⟩
      refine ⟨Ideal.Quotient.mk I (single ⟨w, t, q'⟩ c) • arrowGen ⟨w, a⟩, ?_,
        Submodule.mem_iSup_of_mem ⟨w, a⟩
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))⟩
      change Ideal.Quotient.mk I (single ⟨w, t, q'⟩ c) * Ideal.Quotient.mk I (ofArrow a) = _
      rw [← map_mul, single_eq_smul_ofPath, single_eq_smul_ofPath, smul_mul_assoc,
        ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
    choose y hy_eq hy_mem using fun p : ((pathAlgebraBasis k Q).repr f).support => hsub p.1 p.2
    have hx_sum : x = ∑ p ∈ ((pathAlgebraBasis k Q).repr f).support.attach, y p := by
      apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum, hx_eq]
      conv_lhs => rw [eq_sum_single f, map_sum, ← Finset.sum_attach
        ((pathAlgebraBasis k Q).repr f).support
          fun p => Ideal.Quotient.mk I (single p ((pathAlgebraBasis k Q).repr f p))]
      exact Finset.sum_congr rfl fun p _ => (hy_eq p).symm
    rw [hx_sum]; exact Submodule.sum_mem _ fun p _ => hy_mem p
  · rintro _ rfl; rw [SetLike.mem_coe, mem_jacobson_smul_top_span_singleton_iff]
    exact (hI.mk_mem_jacobson_iff _).mpr (ofArrow_mem_arrowIdeal α.2)

open scoped Pointwise in
/-- **Direct sum decomposition of the radical of `P(v)`**: for a monomial admissible ideal `I`
over a field `k`, `Ring.jacobson (kQ ⧸ I) • ⊤` on `P(v)` is the internal direct sum of the
submodules generated by the outgoing arrows from `v`. -/
theorem IsMonomialIdeal.isInternal_jacobson_smul_top_span_singleton
    (hM : IsMonomialIdeal I) (hA : IsAdmissibleIdeal I) (v : Q) [DecidableEq (Σ w : Q, v ⟶ w)] :
    DirectSum.IsInternal fun α : (Σ w : Q, v ⟶ w) =>
      (Submodule.span (pathAlgebra k Q ⧸ I) {(⟨Ideal.Quotient.mk I (ofArrow α.2),
        mk_ofArrow_mem_span_singleton_mk_vertexIdempotent α.2⟩ : Ideal.span
          {(Ideal.Quotient.mk I (vertexIdempotent k v) : pathAlgebra k Q ⧸ I)})}).submoduleOf
        (Ring.jacobson (pathAlgebra k Q ⧸ I) • (⊤ : Submodule (pathAlgebra k Q ⧸ I)
          (Ideal.span {(Ideal.Quotient.mk I (vertexIdempotent k v) : pathAlgebra k Q ⧸ I)}))) :=
  isInternal_submoduleOf_of_eq_iSup
    (IsAdmissibleIdeal.jacobson_smul_top_span_singleton_eq_iSup hA v)
    (hM.iSupIndep_span_singleton_ofArrow v)
end RadicalSplitting
end FirstArrowIndependence
/-! ### Maximal paths and right completions -/
section MaximalAndCompletion
/-- A path `w` is **maximal** modulo an ideal `I` if `ofPath w ∉ I`, while extending `w` by any
incoming arrow at `w.1` or any outgoing arrow at `w.2.1` lands in `I`. -/
def IsMaximalPath (k : Type w) (Q : Type u) [Semiring k] [_root_.Quiver.{v} Q] [Finite Q]
    (I : Ideal (pathAlgebra k Q)) (w : TotalPath Q) : Prop :=
  (ofPath w : pathAlgebra k Q) ∉ I ∧
    (∀ {u : Q} (a : u ⟶ w.1), (ofPath ⟨u, w.2.1, a.toPath.comp w.2.2⟩ : pathAlgebra k Q) ∈ I) ∧
    (∀ {v : Q} (b : w.2.1 ⟶ v), (ofPath ⟨w.1, v, w.2.2.cons b⟩ : pathAlgebra k Q) ∈ I)

/-- `r` is a **right completion** of `w` modulo `I` if `w` followed by `r` (`r.mul? w = some wr`)
survives modulo `I` and cannot be extended further on the right without entering `I`. -/
def IsRightCompletion (k : Type w) (Q : Type u) [Semiring k] [_root_.Quiver.{v} Q] [Finite Q]
    (I : Ideal (pathAlgebra k Q)) (w r : TotalPath Q) : Prop :=
  ∃ wr : TotalPath Q, r.mul? w = some wr ∧ (ofPath wr : pathAlgebra k Q) ∉ I ∧
    ∀ {v : Q} (b : wr.2.1 ⟶ v), (ofPath ⟨wr.1, v, wr.2.2.cons b⟩ : pathAlgebra k Q) ∈ I
variable {k : Type w} {Q : Type u} [Semiring k] [_root_.Quiver.{v} Q] [Finite Q]
/-- Defining equation for `PaperLib.StringAlgebra.IsMaximalPath`. -/
theorem isMaximalPath_def (I : Ideal (pathAlgebra k Q)) (w : TotalPath Q) :
    IsMaximalPath k Q I w = ((ofPath w : pathAlgebra k Q) ∉ I ∧
      (∀ {u : Q} (a : u ⟶ w.1), (ofPath ⟨u, w.2.1, a.toPath.comp w.2.2⟩ : pathAlgebra k Q) ∈ I) ∧
      (∀ {v : Q} (b : w.2.1 ⟶ v), (ofPath ⟨w.1, v, w.2.2.cons b⟩ : pathAlgebra k Q) ∈ I)) := (rfl)

theorem isMaximalPath_iff {I : Ideal (pathAlgebra k Q)} {w : TotalPath Q} :
    IsMaximalPath k Q I w ↔ (ofPath w : pathAlgebra k Q) ∉ I ∧
      (∀ {u : Q} (a : u ⟶ w.1), (ofPath ⟨u, w.2.1, a.toPath.comp w.2.2⟩ : pathAlgebra k Q) ∈ I) ∧
      (∀ {v : Q} (b : w.2.1 ⟶ v), (ofPath ⟨w.1, v, w.2.2.cons b⟩ : pathAlgebra k Q) ∈ I) := Iff.rfl

/-- Defining equation for `PaperLib.StringAlgebra.IsRightCompletion`. -/
theorem isRightCompletion_def (I : Ideal (pathAlgebra k Q)) (w r : TotalPath Q) :
    IsRightCompletion k Q I w r = (∃ wr : TotalPath Q, r.mul? w = some wr ∧
      (ofPath wr : pathAlgebra k Q) ∉ I ∧
      ∀ {v : Q} (b : wr.2.1 ⟶ v), (ofPath ⟨wr.1, v, wr.2.2.cons b⟩ : pathAlgebra k Q) ∈ I) := (rfl)

theorem isRightCompletion_iff {I : Ideal (pathAlgebra k Q)} {w r : TotalPath Q} :
    IsRightCompletion k Q I w r ↔ ∃ wr : TotalPath Q, r.mul? w = some wr ∧
      (ofPath wr : pathAlgebra k Q) ∉ I ∧
      ∀ {v : Q} (b : wr.2.1 ⟶ v), (ofPath ⟨wr.1, v, wr.2.2.cons b⟩ : pathAlgebra k Q) ∈ I := Iff.rfl

/-- Any subpath of a maximal path modulo a two-sided ideal survives modulo the ideal. -/
theorem IsMaximalPath.ofPath_notMem_of_isSubpath {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
    {w z : TotalPath Q} (hz : IsMaximalPath k Q I z)
    (hsub : TotalPath.IsSubpath w z) : (ofPath w : pathAlgebra k Q) ∉ I :=
  PaperLib.StringAlgebra.ofPath_notMem_of_isSubpath hz.1 hsub

/-- If `r` is a right completion of `w` modulo `I`, then `ofPath w ∉ I` and `ofPath r ∉ I`. -/
theorem IsRightCompletion.ofPath_notMem {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
    {w r : TotalPath Q} (hr : IsRightCompletion k Q I w r) :
    (ofPath w : pathAlgebra k Q) ∉ I ∧ (ofPath r : pathAlgebra k Q) ∉ I :=
  let ⟨_, hm, hwr, _⟩ := hr
  ⟨ofPath_notMem_of_isSubpath hwr (TotalPath.isSubpath_of_isPrefix
      (TotalPath.isPrefix_iff.mpr ⟨r, hm⟩)),
    ofPath_notMem_of_isSubpath hwr (TotalPath.isSubpath_of_isSuffix
      (TotalPath.isSuffix_iff.mpr ⟨w, hm⟩))⟩
end MaximalAndCompletion
section AdmissibleExistence
variable {k : Type w} {Q : Type u} [CommSemiring k] [_root_.Quiver.{v} Q] [Finite Q]
variable {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
private theorem exists_max_length_bounded {N n₀ : ℕ} (P : ℕ → Prop) (h0 : n₀ < N) (hn₀ : P n₀)
    (hbound : ∀ n, P n → n < N) : ∃ n < N, P n ∧ ∀ m, P m → m ≤ n := by
  classical
  let Qp (d : ℕ) : Prop := P (N - d)
  have hQ0 : Qp (N - n₀) := by simp only [Qp, Nat.sub_sub_self h0.le]; exact hn₀
  let d₀ := Nat.find ⟨N - n₀, hQ0⟩; have hd₀_spec : Qp d₀ := Nat.find_spec ⟨N - n₀, hQ0⟩
  refine ⟨N - d₀, hbound (N - d₀) hd₀_spec, hd₀_spec, fun m hm => by_contra fun hltm => ?_⟩
  exact Nat.find_min ⟨N - n₀, hQ0⟩ (by have := hbound m hm; omega : N - m < d₀)
    (by simp only [Qp, Nat.sub_sub_self (hbound m hm).le]; exact hm)

/-- Every surviving path in an admissible quotient admits a right completion. -/
theorem IsAdmissibleIdeal.exists_isRightCompletion (hI : IsAdmissibleIdeal I)
    {w : TotalPath Q} (hw : (ofPath w : pathAlgebra k Q) ∉ I) :
    ∃ r : TotalPath Q, IsRightCompletion k Q I w r := by
  obtain ⟨N, hN⟩ := hI.exists_ofPath_mem
  let P (n : ℕ) := ∃ r wr : TotalPath Q, r.mul? w = some wr ∧
    (ofPath wr : pathAlgebra k Q) ∉ I ∧ wr.2.2.length = n
  have hbound : ∀ n, P n → n < N := fun _ ⟨_, wr, _, hwr, hl⟩ =>
    by_contra fun hg => hwr (hN wr (hl ▸ Nat.le_of_not_lt hg))
  have hP0 : P w.2.2.length := ⟨TotalPath.nil w.2.1, w, TotalPath.nil_mul? w, hw, rfl⟩
  obtain ⟨n, _, ⟨r, wr, hmul, hwr, hlen⟩, hmax⟩ :=
    exists_max_length_bounded P (hbound _ hP0) hP0 hbound
  refine ⟨r, wr, hmul, hwr, fun {v} b => by_contra fun hnot => ?_⟩
  obtain ⟨aw, bw, pw⟩ := w; obtain ⟨ar, br, pr⟩ := r
  obtain ⟨hwr_eq, hwr_def⟩ := TotalPath.mul?_eq_some_iff.mp hmul
  dsimp only at hwr_eq; subst hwr_eq; subst hwr_def
  let r' : TotalPath Q := ⟨bw, v, pr.cons b⟩
  let wr' : TotalPath Q := ⟨aw, v, (pw.comp pr).cons b⟩
  have hmul' : r'.mul? ⟨aw, bw, pw⟩ = some wr' :=
    TotalPath.mul?_eq_some_iff.mpr ⟨rfl, by simp [r', wr', _root_.Quiver.Path.comp_cons]⟩
  have hle := hmax wr'.2.2.length ⟨r', wr', hmul', hnot, rfl⟩
  have hwr_len : (pw.comp pr).length = n := hlen
  simp only [wr', _root_.Quiver.Path.length_cons] at hle; omega

/-- Every surviving path in an admissible quotient extends to a maximal path. -/
theorem IsAdmissibleIdeal.exists_isSubpath_isMaximalPath (hI : IsAdmissibleIdeal I)
    {w : TotalPath Q} (hw : (ofPath w : pathAlgebra k Q) ∉ I) :
    ∃ z : TotalPath Q, TotalPath.IsSubpath w z ∧ IsMaximalPath k Q I z := by
  obtain ⟨N, hN⟩ := hI.exists_ofPath_mem
  let P (n : ℕ) := ∃ z : TotalPath Q, TotalPath.IsSubpath w z ∧
    (ofPath z : pathAlgebra k Q) ∉ I ∧ z.2.2.length = n
  have hbound : ∀ n, P n → n < N := fun _ ⟨z, _, hz, hl⟩ =>
    by_contra fun hg => hz (hN z (hl ▸ Nat.le_of_not_lt hg))
  have hP0 : P w.2.2.length := ⟨w, TotalPath.IsSubpath.refl w, hw, rfl⟩
  obtain ⟨n, _, ⟨z, hsub, hz, hlen⟩, hmax⟩ := exists_max_length_bounded P (hbound _ hP0) hP0 hbound
  refine ⟨z, hsub, hz, fun {u} a => by_contra fun hnot => ?_, fun {v} b => by_contra fun hnot => ?_⟩
  · let z' : TotalPath Q := ⟨u, z.2.1, a.toPath.comp z.2.2⟩
    have hmul : z.mul? (TotalPath.ofHom a) = some z' := by
      rw [TotalPath.ofHom_def, TotalPath.mul?_eq_some_iff]; exact ⟨rfl, rfl⟩
    have hle := hmax z'.2.2.length
      ⟨z', TotalPath.isSubpath_of_mul?_eq_some_left hsub hmul, hnot, rfl⟩
    simp only [z', _root_.Quiver.Path.length_comp, _root_.Quiver.Hom.toPath,
      _root_.Quiver.Path.length_cons, _root_.Quiver.Path.length_nil] at hle; omega
  · let z' : TotalPath Q := ⟨z.1, v, z.2.2.cons b⟩
    have hmul : (TotalPath.ofHom b).mul? z = some z' := by
      rw [TotalPath.ofHom_def, TotalPath.mul?_eq_some_iff]
      exact ⟨rfl, by simp [z', _root_.Quiver.Hom.toPath, _root_.Quiver.Path.comp_cons]⟩
    have hle := hmax z'.2.2.length
      ⟨z', TotalPath.isSubpath_of_mul?_eq_some_right hsub hmul, hnot, rfl⟩
    simp only [z', _root_.Quiver.Path.length_cons] at hle; omega
end AdmissibleExistence
/-! ### Concrete nontrivial witness -/
namespace StringMonomialWitness
open _root_.Quiver
/-- Three-vertex quiver carrier `{v₀, v₁, v₂}` for the fork monomial witness `0 → 1 ⇉ 2`. -/
inductive ForkQuiver : Type
  | /-- Source vertex `0`. -/ v₀ | /-- Middle vertex `1`. -/ v₁ | /-- Sink vertex `2`. -/ v₂
  deriving DecidableEq

/-- Arrows of `ForkQuiver`: `α : v₀ ⟶ v₁`, `β : v₁ ⟶ v₂`, and `γ : v₁ ⟶ v₂`. -/
inductive ForkArrow : ForkQuiver → ForkQuiver → Type
  | /-- Arrow `α : v₀ ⟶ v₁`. -/ α : ForkArrow .v₀ .v₁
  | /-- Arrow `β : v₁ ⟶ v₂`. -/ β : ForkArrow .v₁ .v₂
  | /-- Arrow `γ : v₁ ⟶ v₂`. -/ γ : ForkArrow .v₁ .v₂
  deriving DecidableEq

/-- `ForkQuiver` has finitely many vertices (`3`). -/
instance instFintypeForkQuiver : Fintype ForkQuiver :=
  ⟨{.v₀, .v₁, .v₂}, by rintro (_ | _ | _) <;> simp⟩

/-- Canonical quiver instance on `ForkQuiver`. -/
instance instQuiverForkQuiver : Quiver ForkQuiver := ⟨ForkArrow⟩

/-- The arrow `α : v₀ ⟶ v₁` in `ForkQuiver`. -/
abbrev arrowAlpha : ForkQuiver.v₀ ⟶ ForkQuiver.v₁ := ForkArrow.α

/-- The arrow `β : v₁ ⟶ v₂` in `ForkQuiver`. -/
abbrev arrowBeta : ForkQuiver.v₁ ⟶ ForkQuiver.v₂ := ForkArrow.β

/-- The arrow `γ : v₁ ⟶ v₂` in `ForkQuiver`. -/
abbrev arrowGamma : ForkQuiver.v₁ ⟶ ForkQuiver.v₂ := ForkArrow.γ

/-- Every hom-type of `ForkQuiver` is finite. -/
instance instFintypeForkArrow : ∀ a b : ForkQuiver, Fintype (a ⟶ b)
  | .v₀, .v₁ => Fintype.ofEquiv Unit ⟨fun _ => arrowAlpha, fun _ => (), fun _ => rfl,
      fun e => by cases e; rfl⟩
  | .v₁, .v₂ => Fintype.ofEquiv Bool ⟨fun b => if b then arrowBeta else arrowGamma,
      fun | .β => true | .γ => false, fun b => by cases b <;> rfl, fun e => by cases e <;> rfl⟩
  | .v₀, .v₀ | .v₀, .v₂ | .v₁, .v₀ | .v₁, .v₁ | .v₂, .v₀ | .v₂, .v₁ | .v₂, .v₂ =>
    ⟨∅, fun e => by cases e⟩

/-- The path `αβ : v₀ → v₂` of length `2`. -/
def pathAlphaBeta : TotalPath ForkQuiver :=
  ⟨.v₀, .v₂, arrowAlpha.toPath.comp arrowBeta.toPath⟩

/-- The path `αγ : v₀ → v₂` of length `2`. -/
def pathAlphaGamma : TotalPath ForkQuiver :=
  ⟨.v₀, .v₂, arrowAlpha.toPath.comp arrowGamma.toPath⟩

/-- The single-arrow path `α : v₀ → v₁`. -/
def pathAlpha : TotalPath ForkQuiver := ⟨.v₀, .v₁, arrowAlpha.toPath⟩

/-- The single-arrow path `β : v₁ → v₂`. -/
def pathBeta : TotalPath ForkQuiver := ⟨.v₁, .v₂, arrowBeta.toPath⟩

/-- The single-arrow path `γ : v₁ → v₂`. -/
def pathGamma : TotalPath ForkQuiver := ⟨.v₁, .v₂, arrowGamma.toPath⟩

/-- The monomial relation ideal `I = ⟨αβ⟩` in `pathAlgebra ℚ ForkQuiver`. -/
noncomputable def forkIdeal : Ideal (pathAlgebra ℚ ForkQuiver) :=
  (TwoSidedIdeal.span (ofPath '' ({pathAlphaBeta} : Set (TotalPath ForkQuiver)) :
    Set (pathAlgebra ℚ ForkQuiver))).asIdeal

instance instIsTwoSidedForkIdeal : forkIdeal.IsTwoSided := by
  change (TwoSidedIdeal.span _).asIdeal.IsTwoSided; infer_instance

private theorem forkPath_length_le_two :
    ∀ {a b : ForkQuiver} (p : _root_.Quiver.Path a b), p.length ≤ 2 := by
  rintro a b (_ | ⟨_ | ⟨_ | ⟨p, e₃⟩, e₂⟩, e₁⟩)
  · simp
  · simp
  · simp
  · cases e₁ <;> cases e₂ <;> cases e₃

/-- `forkIdeal` is a monomial ideal generated by `{pathAlphaBeta}`. -/
theorem isMonomialIdeal_forkIdeal : IsMonomialIdeal forkIdeal :=
  isMonomialIdeal_twoSidedSpan {pathAlphaBeta} fun s hs => by
    rw [Set.mem_singleton_iff.mp hs]; simp [pathAlphaBeta]

/-- `forkIdeal` is an admissible ideal (`arrowIdeal ^ 3 ≤ forkIdeal ≤ arrowIdeal ^ 2`). -/
theorem isAdmissibleIdeal_forkIdeal : IsAdmissibleIdeal forkIdeal :=
  isMonomialIdeal_forkIdeal.isAdmissibleIdeal_iff.mpr
    ⟨3, fun x hx => by have := forkPath_length_le_two x.2.2; omega⟩

/-- The path `αβ` belongs to `forkIdeal`. -/
theorem ofPath_pathAlphaBeta_mem_forkIdeal :
    (ofPath pathAlphaBeta : pathAlgebra ℚ ForkQuiver) ∈ forkIdeal :=
  (ofPath_mem_asIdeal_twoSidedIdeal_span_iff {pathAlphaBeta} pathAlphaBeta).mpr
    ⟨pathAlphaBeta, rfl, TotalPath.IsSubpath.refl _⟩

/-- The path `αγ` does not belong to `forkIdeal`. -/
theorem ofPath_pathAlphaGamma_notMem_forkIdeal :
    (ofPath pathAlphaGamma : pathAlgebra ℚ ForkQuiver) ∉ forkIdeal := by
  intro hmem; rw [forkIdeal, ofPath_mem_asIdeal_twoSidedIdeal_span_iff] at hmem
  obtain ⟨s, hs, hsub⟩ := hmem; rw [Set.mem_singleton_iff.mp hs] at hsub
  have hlist := congrArg TotalPath.toTotalList
    (TotalPath.eq_of_isSubpath_of_length_eq hsub (by simp [pathAlphaBeta, pathAlphaGamma]))
  simp [pathAlphaBeta, pathAlphaGamma] at hlist

/-- `forkIdeal` is strictly larger than `⊥` and strictly smaller than `arrowIdeal ^ 2`. -/
theorem forkIdeal_ne_bot_and_lt_arrowIdeal_sq :
    forkIdeal ≠ ⊥ ∧ forkIdeal < arrowIdeal ℚ ForkQuiver ^ 2 := by
  refine ⟨fun hbot => ?_, lt_of_le_of_ne isMonomialIdeal_forkIdeal.le_arrowIdeal_sq fun heq => ?_⟩
  · have hmem := hbot ▸ ofPath_pathAlphaBeta_mem_forkIdeal; rw [Submodule.mem_bot] at hmem
    have h0 := congrArg (fun f => (pathAlgebraBasis ℚ ForkQuiver).repr f pathAlphaBeta) hmem
    rw [ofPath_eq_single, pathAlgebraBasis_repr_single, Finsupp.single_eq_same, map_zero,
      Finsupp.coe_zero, Pi.zero_apply] at h0; exact one_ne_zero h0
  · refine ofPath_pathAlphaGamma_notMem_forkIdeal ?_
    rw [heq]; exact ofPath_mem_arrowIdeal_pow_iff.mpr (by simp [pathAlphaGamma])

private theorem fork_nil_notMem (v : ForkQuiver) :
    (ofPath ⟨v, v, _root_.Quiver.Path.nil⟩ : pathAlgebra ℚ ForkQuiver) ∉ forkIdeal := by
  rw [← vertexIdempotent_eq_ofPath]; exact isMonomialIdeal_forkIdeal.vertexIdempotent_notMem v

private theorem fork_arrow_notMem {a b : ForkQuiver} (e : a ⟶ b) :
    (ofPath ⟨a, b, e.toPath⟩ : pathAlgebra ℚ ForkQuiver) ∉ forkIdeal := by
  rw [← ofArrow_eq_ofPath]; exact isMonomialIdeal_forkIdeal.ofArrow_notMem e

/-- The surviving paths modulo `forkIdeal` are `nil v₀, nil v₁, nil v₂, α, β, γ, αγ`. -/
noncomputable def survivingPathEquiv :
    {x : TotalPath ForkQuiver // (ofPath x : pathAlgebra ℚ ForkQuiver) ∉ forkIdeal} ≃
      Fin 7 where
  toFun
    | ⟨⟨.v₀, .v₀, .nil⟩, _⟩ => 0 | ⟨⟨.v₁, .v₁, .nil⟩, _⟩ => 1 | ⟨⟨.v₂, .v₂, .nil⟩, _⟩ => 2
    | ⟨⟨.v₀, .v₁, .cons .nil .α⟩, _⟩ => 3 | ⟨⟨.v₁, .v₂, .cons .nil .β⟩, _⟩ => 4
    | ⟨⟨.v₁, .v₂, .cons .nil .γ⟩, _⟩ => 5 | ⟨⟨.v₀, .v₂, .cons (.cons .nil .α) .γ⟩, _⟩ => 6
    | ⟨⟨.v₀, .v₂, .cons (.cons .nil .α) .β⟩, hx⟩ =>
      False.elim (hx ofPath_pathAlphaBeta_mem_forkIdeal)
    | ⟨⟨_, _, .cons (.cons (.cons _ e₃) e₂) e₁⟩, _⟩ =>
      False.elim (by cases e₁ <;> cases e₂ <;> cases e₃)
  invFun
    | 0 => ⟨⟨.v₀, .v₀, .nil⟩, fork_nil_notMem .v₀⟩ | 1 => ⟨⟨.v₁, .v₁, .nil⟩, fork_nil_notMem .v₁⟩
    | 2 => ⟨⟨.v₂, .v₂, .nil⟩, fork_nil_notMem .v₂⟩ | 3 => ⟨pathAlpha, fork_arrow_notMem arrowAlpha⟩
    | 4 => ⟨pathBeta, fork_arrow_notMem arrowBeta⟩ | 5 => ⟨pathGamma, fork_arrow_notMem arrowGamma⟩
    | 6 => ⟨pathAlphaGamma, ofPath_pathAlphaGamma_notMem_forkIdeal⟩
  left_inv := by
    rintro ⟨⟨a, b, _ | ⟨_ | ⟨_ | ⟨p, e₃⟩, e₂⟩, e₁⟩⟩, hx⟩
    · cases a <;> rfl
    · cases e₁ <;> rfl
    · cases e₁ <;> cases e₂ <;>
        first | rfl | exact False.elim (hx ofPath_pathAlphaBeta_mem_forkIdeal)
    · cases e₁ <;> cases e₂ <;> cases e₃
  right_inv i := by fin_cases i <;> rfl

/-- The quotient `pathAlgebra ℚ ForkQuiver ⧸ forkIdeal` has dimension `7`. -/
theorem finrank_quotient_forkIdeal :
    Module.finrank ℚ (pathAlgebra ℚ ForkQuiver ⧸ forkIdeal) = 7 := by
  rw [isMonomialIdeal_forkIdeal.finrank_quotient, Nat.card_congr survivingPathEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `pathAlphaGamma` is maximal modulo `forkIdeal`. -/
theorem isMaximalPath_pathAlphaGamma : IsMaximalPath ℚ ForkQuiver forkIdeal pathAlphaGamma := by
  refine ⟨ofPath_pathAlphaGamma_notMem_forkIdeal, ?_, ?_⟩ <;> intro _ e <;> cases e

/-- `pathBeta` is maximal modulo `forkIdeal`, even though it has length `1`. -/
theorem isMaximalPath_pathBeta : IsMaximalPath ℚ ForkQuiver forkIdeal pathBeta := by
  refine ⟨fork_arrow_notMem arrowBeta, fun {_} a => ?_, fun {_} b => by cases b⟩
  cases a; exact ofPath_pathAlphaBeta_mem_forkIdeal

/-- `pathAlpha` is not maximal modulo `forkIdeal` because `pathAlphaGamma ∉ forkIdeal`. -/
theorem not_isMaximalPath_pathAlpha : ¬ IsMaximalPath ℚ ForkQuiver forkIdeal pathAlpha :=
  fun h => ofPath_pathAlphaGamma_notMem_forkIdeal (h.2.2 arrowGamma)

/-- `pathGamma` is a right completion of `pathAlpha` modulo `forkIdeal`, whereas `pathBeta`
is not. -/
theorem isRightCompletion_alpha_gamma :
    IsRightCompletion ℚ ForkQuiver forkIdeal pathAlpha pathGamma ∧
      ¬ IsRightCompletion ℚ ForkQuiver forkIdeal pathAlpha pathBeta := by
  refine ⟨⟨pathAlphaGamma, ?_, ofPath_pathAlphaGamma_notMem_forkIdeal, fun {_} b => by cases b⟩, ?_⟩
  · rw [pathGamma, pathAlpha, TotalPath.mul?_mk]; rfl
  · rintro ⟨wr, hmul, hwr, -⟩
    rw [pathBeta, pathAlpha, TotalPath.mul?_mk, Option.some.injEq] at hmul
    subst hmul; exact hwr ofPath_pathAlphaBeta_mem_forkIdeal

/-- In `P(v₁)`, the two outgoing arrow submodules generated by `β` and `γ` are disjoint. -/
theorem disjoint_span_beta_gamma_in_proj_v1 : Disjoint
    (Submodule.span (pathAlgebra ℚ ForkQuiver ⧸ forkIdeal)
      {(⟨Ideal.Quotient.mk forkIdeal (ofArrow arrowBeta),
        mk_ofArrow_mem_span_singleton_mk_vertexIdempotent arrowBeta⟩ : Ideal.span
        {(Ideal.Quotient.mk forkIdeal (vertexIdempotent ℚ ForkQuiver.v₁) :
          pathAlgebra ℚ ForkQuiver ⧸ forkIdeal)})})
    (Submodule.span (pathAlgebra ℚ ForkQuiver ⧸ forkIdeal)
      {(⟨Ideal.Quotient.mk forkIdeal (ofArrow arrowGamma),
        mk_ofArrow_mem_span_singleton_mk_vertexIdempotent arrowGamma⟩ : Ideal.span
        {(Ideal.Quotient.mk forkIdeal (vertexIdempotent ℚ ForkQuiver.v₁) :
          pathAlgebra ℚ ForkQuiver ⧸ forkIdeal)})}) :=
  isMonomialIdeal_forkIdeal.disjoint_span_singleton_ofArrow arrowBeta arrowGamma
    fun h => by cases (Sigma.mk.inj h).2
end StringMonomialWitness
end PaperLib.StringAlgebra
