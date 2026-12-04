module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Optimization.Control.StructuralControllability.Gammoid
public import Mathlib.Combinatorics.Digraph.Basic

/-!
# Directed Linking, Gammoids, and Ingleton–Piff Duality

This module introduces directed vertex-disjoint linking in directed graphs
(`PaperLib.Digraph.IsLinkedInto` and `PaperLib.Digraph.IsLinkedOnto`, formulated via
`Digraph.IsDirectedPathFromTo`), strict gammoids (`PaperLib.Matroid.strictGammoid`), general
gammoids (`PaperLib.Matroid.gammoid` and `PaperLib.Matroid.IsGammoid`), **Ingleton–Piff duality**
relating strict gammoids to duals of finite transversal matroids, and converse-digraph bridges
(`Digraph.reverse`) reconciling `PaperLib.Matroid.gammoid` and `PaperLib.Matroid.strictGammoid`
with `PaperLib.Digraph.HasDisjointStemsTo`, `PaperLib.Digraph.gammoid`, and
`PaperLib.Digraph.strictGammoid` from
`PaperLib.Optimization.Control.StructuralControllability.Gammoid`.

## Main definitions

- `PaperLib.Digraph.IsLinkedInto`, `PaperLib.Digraph.IsLinkedOnto`: vertex-disjoint directed path
  linkings into and onto a target subset.
- `PaperLib.Matroid.ingletonPiffFamily`: the transversal set family `v ↦ {v} ∪ N⁺(v)` indexed by
  `V \ T`.
- `PaperLib.Matroid.strictGammoid`, `PaperLib.Matroid.gammoid`, `PaperLib.Matroid.IsGammoid`:
  strict gammoids, gammoids, and isomorphism closure of finite gammoids.

## Main results

- `PaperLib.Digraph.IsLinkedInto.exists_isLinkedOnto`: linking extension into a bijection onto `T`.
- `PaperLib.Digraph.isLinkedInto_iff_reverse_hasDisjointStemsTo`,
  `PaperLib.Matroid.gammoid_eq_reverse_gammoid`,
  `PaperLib.Matroid.strictGammoid_eq_reverse_strictGammoid`: converse-digraph equivalences with
  `PaperLib.Digraph.HasDisjointStemsTo`, `PaperLib.Digraph.gammoid`, and
  `PaperLib.Digraph.strictGammoid`.
- `PaperLib.Matroid.strictGammoid_eq_dual_transversalMatroid`,
  `PaperLib.Matroid.strictGammoid_isBase_iff`, `PaperLib.Matroid.strictGammoid_indep_iff`,
  `PaperLib.Matroid.gammoid_indep_iff`,
  `PaperLib.Matroid.exists_digraph_strictGammoid_eq_of_isBase`: Ingleton–Piff duality and target
  base reindexing.
- `PaperLib.Matroid.exists_gammoid_nonempty_and_not_indep`: non-vacuity and non-tautology witness
  on `Fin 3`.

## References

- H. Perfect, *Applications of Menger's graph theorem*, Journal of Mathematical Analysis and
  Applications, 22(1) (1968), 96–111, `doi:10.1016/0022-247x(68)90163-7`.
- J. H. Mason, *On a Class of Matroids Arising From Paths in Graphs*, Proceedings of the London
  Mathematical Society, s3-25(1) (1972), 55–74, `doi:10.1112/plms/s3-25.1.55`.
- A. W. Ingleton and M. J. Piff, *Gammoids and transversal matroids*, Journal of Combinatorial
  Theory, Series B, 15(1) (1973), 51–68, `doi:10.1016/0095-8956(73)90031-2`.
- J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press (2011),
  `doi:10.1093/acprof:oso/9780198566946.001.0001`.
-/

public section

open Set Function

/-! ### 1. Directed Linking in Digraphs -/

namespace PaperLib.Digraph

open _root_.Digraph

section Linking

variable {V : Type*}

/-- A subset `I : Set V` is *linked into* `T : Set V` in `D : Digraph V` if there exist an
endpoint map `f : I → T` and pairwise vertex-disjoint simple directed paths `P x` from `x` to
`f x` for all `x ∈ I`. -/
@[expose] def IsLinkedInto (D : Digraph V) (I T : Set V) : Prop :=
  ∃ (f : I → T) (P : I → List V),
    (∀ x : I, D.IsDirectedPathFromTo (P x) (x : V) (f x : V)) ∧
    Pairwise fun x y ↦ List.Disjoint (P x) (P y)

/-- Unfolded definition of `PaperLib.Digraph.IsLinkedInto`. -/
theorem isLinkedInto_def (D : Digraph V) (I T : Set V) :
    IsLinkedInto D I T ↔
      ∃ (f : I → T) (P : I → List V),
        (∀ x : I, D.IsDirectedPathFromTo (P x) (x : V) (f x : V)) ∧
        Pairwise fun x y ↦ List.Disjoint (P x) (P y) := Iff.rfl

/-- A subset `B : Set V` is *linked onto* `T : Set V` in `D : Digraph V` if there exist a
bijection `f : B ≃ T` and pairwise vertex-disjoint simple directed paths `P x` from `x` to `f x`
for all `x ∈ B`. -/
@[expose] def IsLinkedOnto (D : Digraph V) (B T : Set V) : Prop :=
  ∃ (f : B ≃ T) (P : B → List V),
    (∀ x : B, D.IsDirectedPathFromTo (P x) (x : V) (f x : V)) ∧
    Pairwise fun x y ↦ List.Disjoint (P x) (P y)

/-- Unfolded definition of `PaperLib.Digraph.IsLinkedOnto`. -/
theorem isLinkedOnto_def (D : Digraph V) (B T : Set V) :
    IsLinkedOnto D B T ↔
      ∃ (f : B ≃ T) (P : B → List V),
        (∀ x : B, D.IsDirectedPathFromTo (P x) (x : V) (f x : V)) ∧
        Pairwise fun x y ↦ List.Disjoint (P x) (P y) := Iff.rfl

/-- Any linking onto `T` is in particular a linking into `T`. -/
theorem IsLinkedOnto.isLinkedInto {D : Digraph V} {B T : Set V}
    (h : IsLinkedOnto D B T) : IsLinkedInto D B T :=
  let ⟨f, P, hP, hdisj⟩ := h
  ⟨f, P, hP, hdisj⟩

/-- The empty set is linked into every target set `T`. -/
@[simp] theorem isLinkedInto_empty (D : Digraph V) (T : Set V) : IsLinkedInto D ∅ T :=
  ⟨fun x ↦ x.2.elim, fun x ↦ x.2.elim, fun x ↦ x.2.elim, fun x ↦ x.2.elim⟩

/-- Hereditary closure of directed linking under subsets of the source set. -/
theorem IsLinkedInto.subset {D : Digraph V} {I J T : Set V}
    (hJ : IsLinkedInto D J T) (hIJ : I ⊆ J) : IsLinkedInto D I T := by
  obtain ⟨f, P, hP, hdisj⟩ := hJ
  refine ⟨fun x ↦ f ⟨x.1, hIJ x.2⟩, fun x ↦ P ⟨x.1, hIJ x.2⟩,
    fun x ↦ hP ⟨x.1, hIJ x.2⟩, fun x y hxy ↦ hdisj fun h ↦ hxy (Subtype.ext (Subtype.mk.inj h))⟩

/-- Monotonicity of directed linking under enlarging the target set. -/
theorem IsLinkedInto.mono_target {D : Digraph V} {I T₁ T₂ : Set V}
    (h : IsLinkedInto D I T₁) (hT : T₁ ⊆ T₂) : IsLinkedInto D I T₂ := by
  obtain ⟨f, P, hP, hdisj⟩ := h
  exact ⟨fun x ↦ ⟨(f x : V), hT (f x).2⟩, P, hP, hdisj⟩

/-- Monotonicity of directed linking under digraph inclusion. -/
theorem IsLinkedInto.mono_digraph {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {I T : Set V}
    (h : IsLinkedInto D₁ I T) : IsLinkedInto D₂ I T :=
  let ⟨f, P, hP, hdisj⟩ := h
  ⟨f, P, fun x ↦ (hP x).mono hle, hdisj⟩

/-- If `I` is linked into `T`, then `I.encard ≤ T.encard`. -/
theorem IsLinkedInto.encard_le {D : Digraph V} {I T : Set V}
    (h : IsLinkedInto D I T) : I.encard ≤ T.encard := by
  obtain ⟨f, P, hP, hdisj⟩ := h
  have hfinj : Injective f := by
    intro x y hxy
    by_contra hne
    have hlastx : (f x : V) ∈ P x := List.mem_of_getLast? (hP x).getLast?_eq
    have hlasty : (f x : V) ∈ P y := hxy ▸ List.mem_of_getLast? (hP y).getLast?_eq
    exact hdisj hne hlastx hlasty
  simpa [ENat.card_coe_set_eq] using ENat.card_le_card_of_injective hfinj

private lemma take_until_first_mem {V : Type*} (T : Set V) :
    ∀ {D : Digraph V} {P : List V} {u t : V},
      P ≠ [] → P.Nodup → P.IsChain D.Adj → P.head? = some u → P.getLast? = some t → t ∈ T →
      ∃ Q : List V, ∃ t' ∈ T,
        Q ≠ [] ∧ Q.Nodup ∧ Q.IsChain D.Adj ∧ Q.head? = some u ∧ Q.getLast? = some t' ∧
        Q.Sublist P ∧ ∀ w ∈ Q, w ∈ T → w = t' := by
  classical
  intro D P
  induction P with
  | nil => intro _ _ hne; exact (hne rfl).elim
  | cons a rest ih =>
    intro u t _ hnd hch hhd hlt htT
    have hau : a = u := by simpa using hhd
    subst hau
    by_cases haT : a ∈ T
    · refine ⟨[a], a, haT, by simp, List.nodup_singleton a, List.isChain_singleton a,
        rfl, rfl, List.cons_sublist_cons.mpr (List.nil_sublist rest),
        fun w hw _ ↦ by simpa using hw⟩
    · cases rest with
      | nil =>
        have hat : a = t := by simpa using hlt
        exact (haT (hat ▸ htT)).elim
      | cons b rest' =>
        have hch' : D.Adj a b ∧ (b :: rest').IsChain D.Adj := by
          simpa [List.isChain_cons_cons] using hch
        have hlt' : (b :: rest').getLast? = some t := by
          simpa [List.getLast?_cons_cons] using hlt
        obtain ⟨Q, t', ht'T, hQne, hQnd, hQch, hQhd, hQlt, hQsub, hQuniq⟩ :=
          ih (List.cons_ne_nil b rest') hnd.of_cons hch'.2 rfl hlt' htT
        cases Q with
        | nil => exact (hQne rfl).elim
        | cons q₀ qt =>
          have hq₀ : q₀ = b := by simpa using hQhd
          rw [hq₀] at hQnd hQch hQlt hQsub hQuniq
          refine ⟨a :: b :: qt, t', ht'T, by simp, ?_, ?_, rfl, ?_,
            List.cons_sublist_cons.mpr hQsub, fun w hw hwT ↦ ?_⟩
          · rw [List.nodup_cons]
            exact ⟨fun hmem ↦ (List.nodup_cons.mp hnd).1 (hQsub.subset hmem), hQnd⟩
          · exact List.isChain_cons_cons.mpr ⟨hch'.1, hQch⟩
          · simpa [List.getLast?_cons_cons] using hQlt
          · rcases List.mem_cons.mp hw with rfl | hmem
            · exact (haT hwT).elim
            · exact hQuniq w hmem hwT

/-- **Linking extension**: if `I` is linked into `T` in a digraph `D`, then there exists
`B ⊇ I` that is linked onto `T`. -/
theorem IsLinkedInto.exists_isLinkedOnto {D : Digraph V} {I T : Set V}
    (h : IsLinkedInto D I T) : ∃ B : Set V, I ⊆ B ∧ IsLinkedOnto D B T := by
  classical
  obtain ⟨f, P, hP, hdisj⟩ := h
  have hQ (x : I) : ∃ Q : List V, ∃ t' ∈ T,
      Q ≠ [] ∧ Q.Nodup ∧ Q.IsChain D.Adj ∧ Q.head? = some (x : V) ∧ Q.getLast? = some t' ∧
      Q.Sublist (P x) ∧ ∀ w ∈ Q, w ∈ T → w = t' :=
    take_until_first_mem T (hP x).1.ne_nil (hP x).1.nodup (hP x).1.isChain
      (hP x).head?_eq (hP x).getLast?_eq (f x).2
  let Q : I → List V := fun x ↦ (hQ x).choose
  let g : I → T := fun x ↦ ⟨(hQ x).choose_spec.choose, (hQ x).choose_spec.choose_spec.1⟩
  have hQ_spec (x : I) := (hQ x).choose_spec.choose_spec.2
  have hg_inj : Injective g := by
    intro x y hxy
    by_contra hne
    have hxmem : (g x : V) ∈ Q x := List.mem_of_getLast? (hQ_spec x).2.2.2.2.1
    have hymem : (g x : V) ∈ Q y := hxy ▸ List.mem_of_getLast? (hQ_spec y).2.2.2.2.1
    exact hdisj hne ((hQ_spec x).2.2.2.2.2.1.subset hxmem)
      ((hQ_spec y).2.2.2.2.2.1.subset hymem)
  let B : Set V := I ∪ (T \ range (fun x : I ↦ (g x : V)))
  refine ⟨B, subset_union_left, ?_⟩
  have hdisj_IB : Disjoint I (T \ range (fun x : I ↦ (g x : V))) := by
    refine disjoint_left.mpr fun t htI ⟨htT, hnot⟩ ↦ hnot ⟨⟨t, htI⟩, ?_⟩
    have hmem : t ∈ Q ⟨t, htI⟩ := List.mem_of_head? (hQ_spec ⟨t, htI⟩).2.2.2.1
    exact ((hQ_spec ⟨t, htI⟩).2.2.2.2.2.2 t hmem htT).symm
  let fB : B → T := fun b ↦
    if hb : (b : V) ∈ I then g ⟨b.1, hb⟩
    else ⟨b.1, (b.2.resolve_left hb).1⟩
  have hfB_bij : Bijective fB := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      by_cases ha : (a : V) ∈ I <;> by_cases hb : (b : V) ∈ I
      · simp only [fB, ha, hb, ↓reduceDIte] at hab
        exact Subtype.ext (Subtype.mk.inj (hg_inj hab))
      · simp only [fB, ha, hb, ↓reduceDIte] at hab
        have hb' := b.2.resolve_left hb
        exact (hb'.2 ⟨⟨a.1, ha⟩, Subtype.mk.inj hab⟩).elim
      · simp only [fB, ha, hb, ↓reduceDIte] at hab
        have ha' := a.2.resolve_left ha
        exact (ha'.2 ⟨⟨b.1, hb⟩, (Subtype.mk.inj hab).symm⟩).elim
      · simp only [fB, ha, hb, ↓reduceDIte] at hab
        exact Subtype.ext (Subtype.mk.inj hab)
    · intro t
      by_cases ht : ∃ x : I, (g x : V) = (t : V)
      · obtain ⟨x, hx⟩ := ht
        refine ⟨⟨x.1, Or.inl x.2⟩, ?_⟩
        simp only [fB, x.2, ↓reduceDIte]
        exact Subtype.ext hx
      · refine ⟨⟨t.1, Or.inr ⟨t.2, ht⟩⟩, ?_⟩
        have htI : (t : V) ∉ I := fun hI ↦ hdisj_IB.le_bot ⟨hI, t.2, ht⟩
        simp only [fB, htI, ↓reduceDIte]
  let PB : B → List V := fun b ↦ if hb : (b : V) ∈ I then Q ⟨b.1, hb⟩ else [b.1]
  refine ⟨Equiv.ofBijective fB hfB_bij, PB, fun b ↦ ?_, fun a b hab ↦ ?_⟩
  · by_cases hb : (b : V) ∈ I
    · simp only [PB, hb, ↓reduceDIte, Equiv.ofBijective_apply, fB]
      exact ⟨⟨(hQ_spec ⟨b.1, hb⟩).1, (hQ_spec ⟨b.1, hb⟩).2.1, (hQ_spec ⟨b.1, hb⟩).2.2.1⟩,
        (hQ_spec ⟨b.1, hb⟩).2.2.2.1, (hQ_spec ⟨b.1, hb⟩).2.2.2.2.1⟩
    · simp only [PB, hb, ↓reduceDIte, Equiv.ofBijective_apply, fB]
      exact ⟨D.isDirectedPath_singleton _, rfl, rfl⟩
  · intro w hwa hwb
    by_cases ha : (a : V) ∈ I <;> by_cases hb : (b : V) ∈ I
    · simp only [PB, ha, hb, ↓reduceDIte] at hwa hwb
      have hne : (⟨a.1, ha⟩ : I) ≠ ⟨b.1, hb⟩ := fun h ↦ hab (Subtype.ext (Subtype.mk.inj h))
      exact hdisj hne ((hQ_spec ⟨a.1, ha⟩).2.2.2.2.2.1.subset hwa)
        ((hQ_spec ⟨b.1, hb⟩).2.2.2.2.2.1.subset hwb)
    · simp only [PB, ha, hb, ↓reduceDIte, List.mem_singleton] at hwa hwb
      subst hwb
      have hb' := b.2.resolve_left hb
      have hEq := (hQ_spec ⟨a.1, ha⟩).2.2.2.2.2.2 b.1 hwa hb'.1
      exact hb'.2 ⟨⟨a.1, ha⟩, hEq.symm⟩
    · simp only [PB, ha, hb, ↓reduceDIte, List.mem_singleton] at hwa hwb
      subst hwa
      have ha' := a.2.resolve_left ha
      have hEq := (hQ_spec ⟨b.1, hb⟩).2.2.2.2.2.2 a.1 hwb ha'.1
      exact ha'.2 ⟨⟨b.1, hb⟩, hEq.symm⟩
    · simp only [PB, ha, hb, ↓reduceDIte, List.mem_singleton] at hwa hwb
      exact hab (Subtype.ext (hwa.symm.trans hwb))

private lemma isDirectedPathFromTo_reverse_iff {D : Digraph V} {P : List V} {u v : V} :
    D.reverse.IsDirectedPathFromTo P.reverse v u ↔ D.IsDirectedPathFromTo P u v := by
  simp only [isDirectedPathFromTo_iff, isDirectedPath_iff, ne_eq, List.reverse_eq_nil_iff,
    List.nodup_reverse, List.isChain_reverse, reverse_adj, List.head?_reverse,
    List.getLast?_reverse]
  tauto

/-- Directed linking from `I` into `L` in `D` holds if and only if `I` admits pairwise
vertex-disjoint directed stems from `L` in the converse digraph `D.reverse`. -/
theorem isLinkedInto_iff_reverse_hasDisjointStemsTo (D : Digraph V) (I L : Finset V) :
    IsLinkedInto D (I : Set V) (L : Set V) ↔ HasDisjointStemsTo D.reverse L I := by
  constructor
  · rintro ⟨f, P, hP, hdisj⟩
    refine ⟨fun x ↦ (P x).reverse, fun x ↦ ⟨(f x).1, (f x).2, ?_⟩, fun x₁ x₂ hne w hw₁ hw₂ ↦ ?_⟩
    · exact isDirectedPathFromTo_reverse_iff.mpr (hP x)
    · exact hdisj hne (List.mem_reverse.mp hw₁) (List.mem_reverse.mp hw₂)
  · rintro ⟨Q, hQ, hdisj⟩
    choose f hfL hfQ using hQ
    refine ⟨fun x ↦ ⟨f x, hfL x⟩, fun x ↦ (Q x).reverse, fun x ↦ ?_, fun x₁ x₂ hne w hw₁ hw₂ ↦ ?_⟩
    · simpa [List.reverse_reverse] using
        (isDirectedPathFromTo_reverse_iff (D := D.reverse) (P := Q x)).mpr (hfQ x)
    · exact hdisj hne (List.mem_reverse.mp hw₁) (List.mem_reverse.mp hw₂)

end Linking

end PaperLib.Digraph

/-! ### 2. Gammoids and Ingleton–Piff Duality -/

namespace PaperLib.Matroid

open _root_.Matroid
open PaperLib.Digraph (IsLinkedInto IsLinkedOnto isLinkedInto_iff_reverse_hasDisjointStemsTo)

section GammoidDefs

variable {V α : Type*}

/-- The Ingleton–Piff transversal family on `V` indexed by `V \ T`, sending `v ∉ T` to
`{v} ∪ {w | D.Adj v w}`. -/
@[expose] def ingletonPiffFamily (D : Digraph V) (T : Set V) (v : ↑(Tᶜ : Set V)) : Set V :=
  insert (v : V) {w : V | D.Adj v.1 w}

/-- Unfolded definition of `PaperLib.Matroid.ingletonPiffFamily`. -/
theorem ingletonPiffFamily_def (D : Digraph V) (T : Set V) (v : ↑(Tᶜ : Set V)) :
    ingletonPiffFamily D T v = insert (v : V) {w : V | D.Adj v.1 w} := rfl

/-- Membership characterization for `PaperLib.Matroid.ingletonPiffFamily`. -/
@[simp, grind =] theorem mem_ingletonPiffFamily_iff (D : Digraph V) (T : Set V)
    (v : ↑(Tᶜ : Set V)) (w : V) :
    w ∈ ingletonPiffFamily D T v ↔ w = v.1 ∨ D.Adj v.1 w := Iff.rfl

/-- Every index vertex belongs to its own Ingleton–Piff set. -/
theorem mem_ingletonPiffFamily_self (D : Digraph V) (T : Set V) (v : ↑(Tᶜ : Set V)) :
    (v : V) ∈ ingletonPiffFamily D T v := Or.inl rfl

/-- The *strict gammoid* $\Gamma(D, T)$ on a finite vertex type `V`, defined via Ingleton–Piff
duality as the dual of the transversal matroid of `ingletonPiffFamily D T`. -/
@[expose] def strictGammoid [Finite V] (D : Digraph V) (T : Set V) : Matroid V :=
  (transversalMatroid univ (ingletonPiffFamily D T))✶

/-- Unfolded definition of `PaperLib.Matroid.strictGammoid`. -/
theorem strictGammoid_def [Finite V] (D : Digraph V) (T : Set V) :
    strictGammoid D T = (transversalMatroid univ (ingletonPiffFamily D T))✶ := rfl

/-- Ingleton–Piff duality identity: `strictGammoid D T` is the dual of
`transversalMatroid univ (ingletonPiffFamily D T)`. -/
theorem strictGammoid_eq_dual_transversalMatroid [Finite V] (D : Digraph V) (T : Set V) :
    strictGammoid D T = (transversalMatroid univ (ingletonPiffFamily D T))✶ := rfl

/-- Ground set of `strictGammoid D T`. -/
@[simp, grind =] theorem strictGammoid_ground [Finite V] (D : Digraph V) (T : Set V) :
    (strictGammoid D T).E = univ := rfl

/-- Every strict gammoid on a finite vertex type is finite. -/
instance instFiniteStrictGammoid [Finite V] (D : Digraph V) (T : Set V) :
    (strictGammoid D T).Finite := ⟨Set.finite_univ⟩

/-- The *gammoid* $\Gamma(D, E, T)$ on vertex set `V` with ground set `E` and target set `T`,
defined as the restriction of `strictGammoid D T` to `E`. -/
@[expose] def gammoid [Finite V] (D : Digraph V) (E T : Set V) : Matroid V :=
  (strictGammoid D T) ↾ E

/-- Unfolded definition of `PaperLib.Matroid.gammoid`. -/
theorem gammoid_def [Finite V] (D : Digraph V) (E T : Set V) :
    gammoid D E T = (strictGammoid D T) ↾ E := rfl

/-- Ground set of `gammoid D E T`. -/
@[simp, grind =] theorem gammoid_ground [Finite V] (D : Digraph V) (E T : Set V) :
    (gammoid D E T).E = E := rfl

/-- Every gammoid on a finite vertex type is finite. -/
instance instFiniteGammoid [Finite V] (D : Digraph V) (E T : Set V) :
    (gammoid D E T).Finite := ⟨Set.toFinite E⟩

/-- Restricting `strictGammoid D T` to `Set.univ` equals `gammoid D univ T`. -/
@[simp] theorem gammoid_univ [Finite V] (D : Digraph V) (T : Set V) :
    gammoid D univ T = strictGammoid D T := by
  rw [gammoid_def, ← strictGammoid_ground D T, restrict_ground_eq_self]

/-- A matroid `M : Matroid α` is a *gammoid* if it is isomorphic to `gammoid D E T` for some
finite digraph `D` and vertex subsets `E, T`. -/
@[expose] def IsGammoid (M : Matroid α) : Prop :=
  ∃ (V : Type) (_ : Finite V) (D : Digraph V) (E T : Set V), M.IsIso (gammoid D E T)

/-- Unfolded definition of `PaperLib.Matroid.IsGammoid`. -/
theorem isGammoid_def (M : Matroid α) :
    IsGammoid M ↔
      ∃ (V : Type) (_ : Finite V) (D : Digraph V) (E T : Set V), M.IsIso (gammoid D E T) :=
  Iff.rfl

/-- Every gammoid has a finite ground set. -/
theorem IsGammoid.finite {M : Matroid α} (h : IsGammoid M) : M.Finite := by
  obtain ⟨V, _, D, E, T, ⟨e⟩⟩ := h
  exact ⟨(Set.toFinite E).of_equiv _ e.toEquiv.symm⟩

end GammoidDefs

/-! ### 3. Ingleton–Piff Duality -/

section IngletonPiff

private lemma ingletonPiff_isBase_iff {V : Type*} [Finite V] (D : Digraph V) (T J : Set V) :
    (transversalMatroid univ (ingletonPiffFamily D T)).IsBase J ↔
      J.encard = (Tᶜ : Set V).encard ∧
        IsPartialTransversal (ingletonPiffFamily D T) J := by
  let N := transversalMatroid univ (ingletonPiffFamily D T)
  have hTc_indep : N.Indep (Tᶜ : Set V) := by
    rw [transversalMatroid_indep_iff]
    refine ⟨subset_univ _, fun x ↦ x, fun _ _ h ↦ h, fun x ↦ mem_ingletonPiffFamily_self D T x⟩
  have hNeRank : N.eRank = (Tᶜ : Set V).encard := by
    refine le_antisymm ?_ (hTc_indep.encard_le_eRank)
    calc N.eRank ≤ Nat.card ↑(Tᶜ : Set V) := transversalMatroid_eRank_le _ _
      _ = (Tᶜ : Set V).encard := by
        rw [Nat.card_coe_set_eq, (Set.toFinite (Tᶜ : Set V)).cast_ncard_eq]
  refine ⟨fun hJ ↦ ⟨hNeRank ▸ hJ.encard_eq_eRank, (transversalMatroid_indep_iff.mp hJ.indep).2⟩,
    fun ⟨hcard, hpt⟩ ↦ ?_⟩
  refine (transversalMatroid_indep_iff.mpr ⟨subset_univ _, hpt⟩).isBase_of_maximal
    fun K hK hJK ↦ ?_
  have hKfin : K.Finite := Set.toFinite K
  have hK_le : K.encard ≤ (Tᶜ : Set V).encard := hNeRank ▸ hK.encard_le_eRank
  exact hKfin.eq_of_subset_of_encard_le' hJK (hK_le.trans_eq hcard.symm)

private lemma isLinkedOnto_of_isBase_dual_transversal {V : Type*} [Finite V]
    {D : Digraph V} {T B : Set V}
    (hB : (transversalMatroid univ (ingletonPiffFamily D T))✶.IsBase B) :
    B.encard = T.encard ∧ IsLinkedOnto D B T := by
  classical
  cases nonempty_fintype V
  have hBc : (transversalMatroid univ (ingletonPiffFamily D T)).IsBase Bᶜ := by
    convert hB.compl_isBase_of_dual using 1
    simp [compl_eq_univ_sdiff]
  obtain ⟨hcard_c, g, hg_inj, hg_mem⟩ := (ingletonPiff_isBase_iff D T Bᶜ).mp hBc
  have hBcard : B.encard = T.encard := by
    have h12 : B.encard + (Tᶜ : Set V).encard = T.encard + (Tᶜ : Set V).encard := by
      have h1 := encard_add_encard_compl B
      have h2 := encard_add_encard_compl T
      rw [hcard_c] at h1
      exact h1.trans h2.symm
    rw [← (Set.toFinite B).cast_ncard_eq, ← (Set.toFinite T).cast_ncard_eq,
      ← (Set.toFinite (Tᶜ : Set V)).cast_ncard_eq] at h12
    norm_cast at h12
    rw [← (Set.toFinite B).cast_ncard_eq, ← (Set.toFinite T).cast_ncard_eq]
    exact congrArg Nat.cast (by omega)
  have hg_bij : Bijective g := by
    have hfin_eq : Fintype.card ↑(Bᶜ : Set V) = Fintype.card ↑(Tᶜ : Set V) := by
      have hc1 : (Bᶜ : Set V).encard = (Fintype.card ↑(Bᶜ : Set V) : ℕ∞) := by
        rw [← (Set.toFinite _).cast_ncard_eq, Set.fintypeCard_eq_ncard]
      have hc2 : (Tᶜ : Set V).encard = (Fintype.card ↑(Tᶜ : Set V) : ℕ∞) := by
        rw [← (Set.toFinite _).cast_ncard_eq, Set.fintypeCard_eq_ncard]
      exact Nat.cast_inj.mp (hc1.symm.trans (hcard_c.trans hc2))
    exact (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hfin_eq⟩
  let σ : ↑(Tᶜ : Set V) ≃ ↑(Bᶜ : Set V) := (Equiv.ofBijective g hg_bij).symm
  have hσ_mem : ∀ v : ↑(Tᶜ : Set V), (σ v : V) ∈ ingletonPiffFamily D T v := fun v ↦ by
    have hv := hg_mem (σ v)
    have hEq : g (σ v) = v := (Equiv.ofBijective g hg_bij).apply_symm_apply v
    rwa [hEq] at hv
  let step : V → Option V := fun u ↦ if hu : u ∈ Tᶜ then some (σ ⟨u, hu⟩).1 else none
  have hstep_inj : ∀ u₁ u₂ w, step u₁ = some w → step u₂ = some w → u₁ = u₂ := by
    intro u₁ u₂ w h₁ h₂
    dsimp only [step] at h₁ h₂
    split_ifs at h₁ h₂ with hu₁ hu₂
    · exact Subtype.mk.inj
        (σ.injective (Subtype.ext (Option.some.inj h₁ |>.trans (Option.some.inj h₂).symm)))
  have hstep_not_B : ∀ u w, step u = some w → w ∉ B := by
    intro u w hw
    dsimp only [step] at hw
    split_ifs at hw with hu
    rw [← Option.some.inj hw]
    exact (σ ⟨u, hu⟩).2
  let iter : V → ℕ → Option V := fun b n ↦ Nat.rec (some b) (fun _ prev ↦ prev.bind step) n
  have hiter_succ : ∀ b n, iter b (n + 1) = (iter b n).bind step := fun _ _ ↦ rfl
  have hiter_inj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ n₁ n₂ w,
      iter b₁ n₁ = some w → iter b₂ n₂ = some w → b₁ = b₂ ∧ n₁ = n₂ := by
    intro b₁ hb₁ b₂ hb₂ n₁
    induction n₁ with
    | zero =>
      intro n₂ w h₁ h₂
      have hw : b₁ = w := by simpa [iter] using h₁
      subst hw
      cases n₂ with
      | zero => exact ⟨by simpa [iter] using h₂.symm, rfl⟩
      | succ k =>
        simp only [hiter_succ] at h₂
        cases hk : iter b₂ k with
        | none => simp [hk] at h₂
        | some u =>
          simp only [hk, Option.bind_some] at h₂
          exact (hstep_not_B u b₁ h₂ hb₁).elim
    | succ k₁ ih =>
      intro n₂ w h₁ h₂
      cases n₂ with
      | zero =>
        have hw : b₂ = w := by simpa [iter] using h₂
        subst hw
        simp only [hiter_succ] at h₁
        cases hk : iter b₁ k₁ with
        | none => simp [hk] at h₁
        | some u =>
          simp only [hk, Option.bind_some] at h₁
          exact (hstep_not_B u b₂ h₁ hb₂).elim
      | succ k₂ =>
        simp only [hiter_succ] at h₁ h₂
        cases hk₁ : iter b₁ k₁ with
        | none => simp [hk₁] at h₁
        | some u₁ =>
          cases hk₂ : iter b₂ k₂ with
          | none => simp [hk₂] at h₂
          | some u₂ =>
            simp only [hk₁, Option.bind_some] at h₁
            simp only [hk₂, Option.bind_some] at h₂
            obtain rfl := hstep_inj u₁ u₂ w h₁ h₂
            obtain ⟨rfl, rfl⟩ := ih k₂ u₁ hk₁ hk₂
            exact ⟨rfl, rfl⟩
  have hterm : ∀ b ∈ B, ∃ n, ∃ t ∈ T, iter b n = some t := by
    intro b hb
    refine Classical.byContradiction fun hno ↦ ?_
    push Not at hno
    have hsome : ∀ n, ∃ u, iter b n = some u := by
      intro n
      induction n with
      | zero => exact ⟨b, rfl⟩
      | succ k ih =>
        obtain ⟨u, hu⟩ := ih
        have huT : u ∉ T := fun hT ↦ hno k u hT hu
        refine ⟨(σ ⟨u, huT⟩).1, ?_⟩
        rw [hiter_succ]
        dsimp only [step]
        rw [hu, Option.bind_some]
        split_ifs with h'
        · rfl
        · exact (h' huT).elim
    let val : ℕ → V := fun n ↦ (hsome n).choose
    have hval_spec : ∀ n, iter b n = some (val n) := fun n ↦ (hsome n).choose_spec
    have hval_inj : Injective val := fun m n hmn ↦
      (hiter_inj b hb b hb m n (val m) (hval_spec m) (hmn ▸ hval_spec n)).2
    exact not_injective_infinite_finite val hval_inj
  let len : B → ℕ := fun b ↦ @Nat.find _ (Classical.decPred _) (hterm b.1 b.2)
  have hlen_spec (b : B) : ∃ t ∈ T, iter b.1 (len b) = some t :=
    @Nat.find_spec _ (Classical.decPred _) (hterm b.1 b.2)
  let tgt : B → T := fun b ↦ ⟨(hlen_spec b).choose, (hlen_spec b).choose_spec.1⟩
  have htgt_spec (b : B) : iter b.1 (len b) = some (tgt b : V) := (hlen_spec b).choose_spec.2
  have hval_of_le (b : B) : ∀ k ≤ len b, ∃ u, iter b.1 k = some u := by
    intro k hk
    induction k with
    | zero => exact ⟨b.1, rfl⟩
    | succ m ih =>
      obtain ⟨u, hu⟩ := ih (Nat.le_of_succ_le hk)
      have huT : u ∉ T := fun huT ↦ by
        have hle := @Nat.find_min' _ (Classical.decPred _) (hterm b.1 b.2) m ⟨u, huT, hu⟩
        change len b ≤ m at hle
        omega
      refine ⟨(σ ⟨u, huT⟩).1, ?_⟩
      rw [hiter_succ]
      dsimp only [step]
      rw [hu, Option.bind_some]
      split_ifs with h'
      · rfl
      · exact (h' huT).elim
  let vert (b : B) (k : Fin (len b + 1)) : V :=
    (hval_of_le b k.1 (Nat.lt_succ_iff.mp k.2)).choose
  have hvert_spec (b : B) (k : Fin (len b + 1)) :
      iter b.1 k.1 = some (vert b k) :=
    (hval_of_le b k.1 (Nat.lt_succ_iff.mp k.2)).choose_spec
  let P : B → List V := fun b ↦ List.ofFn (vert b)
  have hP_ne (b : B) : P b ≠ [] := by simp [P]
  have hP_nodup (b : B) : (P b).Nodup := by
    change (List.ofFn (vert b)).Nodup
    rw [List.nodup_ofFn]
    intro i j hij
    exact Fin.ext (hiter_inj b.1 b.2 b.1 b.2 i.1 j.1 (vert b i) (hvert_spec b i)
      (hij ▸ hvert_spec b j)).2
  have hP_chain (b : B) : (P b).IsChain D.Adj := by
    change (List.ofFn (vert b)).IsChain D.Adj
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_ofFn, List.getElem_ofFn] at hi ⊢
    have _hi_le : i < len b := by omega
    have hu := hvert_spec b ⟨i, by omega⟩
    have hv := hvert_spec b ⟨i + 1, by omega⟩
    have huT : vert b ⟨i, by omega⟩ ∉ T := fun hT ↦ by
      have hle := @Nat.find_min' _ (Classical.decPred _) (hterm b.1 b.2) i ⟨_, hT, hu⟩
      change len b ≤ i at hle
      omega
    rw [hiter_succ, hu] at hv
    dsimp only [step] at hv
    rw [Option.bind_some] at hv
    split_ifs at hv with h'
    · have hveq : (σ ⟨vert b ⟨i, by omega⟩, h'⟩).1 = vert b ⟨i + 1, hi⟩ := Option.some.inj hv
      have hmem := hσ_mem ⟨vert b ⟨i, by omega⟩, h'⟩
      rw [mem_ingletonPiffFamily_iff] at hmem
      rcases hmem with heq | hadj
      · have hvert_eq : vert b ⟨i + 1, hi⟩ = vert b ⟨i, by omega⟩ := hveq.symm.trans heq
        have hv' := hvert_spec b ⟨i + 1, hi⟩
        rw [hvert_eq] at hv'
        have h0 : i = i + 1 :=
          (hiter_inj b.1 b.2 b.1 b.2 i (i + 1) (vert b ⟨i, by omega⟩) hu hv').2
        omega
      · simpa [hveq] using hadj
  have hP_head (b : B) : (P b).head? = some b.1 := by
    rw [List.head?_eq_some_head (hP_ne b), List.head_eq_getElem]
    congr 1
    have h0 : (P b)[0]'(List.length_pos_iff.mpr (hP_ne b)) = vert b 0 := by simp [P]
    rw [h0]
    exact Option.some.inj (hvert_spec b 0).symm
  have hP_last (b : B) : (P b).getLast? = some (tgt b : V) := by
    rw [List.getLast?_eq_some_getLast (hP_ne b), List.getLast_eq_getElem]
    congr 1
    have hlast_idx : (P b)[(P b).length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr (hP_ne b))
        zero_lt_one) = vert b ⟨len b, Nat.lt_succ_self _⟩ := by
      dsimp only [P]
      rw [List.getElem_ofFn]
      congr 1
      simp
    rw [hlast_idx]
    exact Option.some.inj ((hvert_spec b ⟨len b, Nat.lt_succ_self _⟩).symm.trans (htgt_spec b))
  have hdisj : Pairwise fun a b ↦ List.Disjoint (P a) (P b) := by
    intro a b hab w hwa hwb
    change w ∈ List.ofFn (vert a) at hwa
    change w ∈ List.ofFn (vert b) at hwb
    rw [List.mem_ofFn] at hwa hwb
    obtain ⟨i, rfl⟩ := hwa
    obtain ⟨j, hj⟩ := hwb
    exact hab (Subtype.ext (hiter_inj a.1 a.2 b.1 b.2 i.1 j.1 (vert a i) (hvert_spec a i)
      (hj ▸ hvert_spec b j)).1)
  have htgt_inj : Injective tgt := by
    intro a b hab
    by_contra hne
    have hwa : (tgt a : V) ∈ P a := List.mem_of_getLast? (hP_last a)
    have hwb : (tgt a : V) ∈ P b := hab ▸ List.mem_of_getLast? (hP_last b)
    exact hdisj hne hwa hwb
  have htgt_bij : Bijective tgt := by
    have hcard_BT : Fintype.card B = Fintype.card T := by
      have hb1 : B.encard = (Fintype.card B : ℕ∞) := by
        rw [← (Set.toFinite _).cast_ncard_eq, Set.fintypeCard_eq_ncard]
      have ht1 : T.encard = (Fintype.card T : ℕ∞) := by
        rw [← (Set.toFinite _).cast_ncard_eq, Set.fintypeCard_eq_ncard]
      exact Nat.cast_inj.mp (hb1.symm.trans (hBcard.trans ht1))
    exact (Fintype.bijective_iff_injective_and_card tgt).mpr ⟨htgt_inj, hcard_BT⟩
  exact ⟨hBcard, Equiv.ofBijective tgt htgt_bij, P,
    fun b ↦ ⟨⟨hP_ne b, hP_nodup b, hP_chain b⟩, hP_head b, hP_last b⟩, hdisj⟩

private lemma isBase_dual_transversal_of_isLinkedOnto {V : Type*} [Finite V]
    {D : Digraph V} {T B : Set V} (h : IsLinkedOnto D B T) :
    (transversalMatroid univ (ingletonPiffFamily D T)).IsBase Bᶜ := by
  classical
  cases nonempty_fintype V
  obtain ⟨f, P, hP, hdisj⟩ := h
  have hmem_T_of_last (u : V) (b : B) (hu : u ∈ P b) :
      u ∈ T → u = (f b : V) := by
    intro huT
    let b' : B := f.symm ⟨u, huT⟩
    have hu' : u ∈ P b' := by
      have hlast := (hP b').getLast?_eq
      rw [Equiv.apply_symm_apply] at hlast
      exact List.mem_of_getLast? hlast
    have hbb' : b = b' := by_contra fun hne ↦ hdisj hne hu hu'
    subst hbb'
    simp [b']
  have hnot_T_of_succ {u : V} {b : B} {i : ℕ} (hi : i + 1 < (P b).length)
      (hu : (P b)[i]'(Nat.lt_of_succ_lt hi) = u) : u ∉ T := fun huT ↦ by
    have humem : u ∈ P b := hu ▸ List.getElem_mem _
    have hEq := hmem_T_of_last u b humem huT
    have hlast_idx : (P b)[(P b).length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr (hP b).1.ne_nil)
        zero_lt_one) = (f b : V) := by
      have h1 := (hP b).getLast?_eq
      rw [List.getLast?_eq_some_getLast (hP b).1.ne_nil, Option.some.injEq,
        List.getLast_eq_getElem] at h1
      exact h1
    have hij : i = (P b).length - 1 :=
      ((List.nodup_iff_injective_getElem.mp (hP b).1.nodup)
        (a₁ := ⟨i, Nat.lt_of_succ_lt hi⟩)
        (a₂ := ⟨(P b).length - 1, Nat.sub_lt (List.length_pos_iff.mpr (hP b).1.ne_nil)
          zero_lt_one⟩)
        (hu.trans (hEq.trans hlast_idx.symm))) |> Fin.mk.inj
    omega
  have hex_succ : ∀ v : ↑(Tᶜ : Set V),
      ∃ w : V, w ∈ ingletonPiffFamily D T v ∧
        (∀ (b : B) (i : ℕ) (hi : i < (P b).length), (P b)[i] = v.1 →
          ∃ hlt : i + 1 < (P b).length, w = (P b)[i + 1]) ∧
        ((¬ ∃ b : B, v.1 ∈ P b) → w = v.1) := by
    intro v
    by_cases hv : ∃ b : B, v.1 ∈ P b
    · obtain ⟨b, hbv⟩ := hv
      obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hbv
      have hi1 : i + 1 < (P b).length := by
        by_contra hge
        have hi_last : i = (P b).length - 1 := by omega
        have hlast := (hP b).getLast?_eq
        rw [List.getLast?_eq_some_getLast (hP b).1.ne_nil, Option.some.injEq,
          List.getLast_eq_getElem] at hlast
        have hv_last : (P b)[i] = (P b)[(P b).length - 1]'(Nat.sub_lt
            (List.length_pos_iff.mpr (hP b).1.ne_nil) zero_lt_one) := by congr 1
        have hvT : v.1 ∈ T := by
          rw [← hiv, hv_last, hlast]; exact (f b).2
        exact v.2 hvT
      refine ⟨(P b)[i + 1], ?_, ?_, fun hno ↦ (hno ⟨b, hbv⟩).elim⟩
      · rw [mem_ingletonPiffFamily_iff]
        right
        have hadj := (List.isChain_iff_getElem.mp (hP b).1.isChain) i hi1
        simpa [hiv] using hadj
      · intro b' j hj hjv
        have hbb' : b' = b := by_contra fun hne ↦ hdisj hne (hjv ▸ List.getElem_mem _) hbv
        subst hbb'
        have hij : j = i := Fin.mk.inj <|
          (List.nodup_iff_injective_getElem.mp (hP b').1.nodup)
            (a₁ := ⟨j, hj⟩) (a₂ := ⟨i, hi⟩) (hjv.trans hiv.symm)
        subst hij
        exact ⟨hi1, rfl⟩
    · exact ⟨v.1, mem_ingletonPiffFamily_self D T v,
        fun b i hi hiv ↦ (hv ⟨b, hiv ▸ List.getElem_mem hi⟩).elim, fun _ ↦ rfl⟩
  let σ : ↑(Tᶜ : Set V) → V := fun v ↦ (hex_succ v).choose
  have hσ_spec (v : ↑(Tᶜ : Set V)) := (hex_succ v).choose_spec
  have hσ_not_B : ∀ v : ↑(Tᶜ : Set V), σ v ∉ B := by
    intro v hvB
    by_cases hv : ∃ b : B, v.1 ∈ P b
    · obtain ⟨b, hbv⟩ := hv
      obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hbv
      obtain ⟨hi1, hw⟩ := (hσ_spec v).2.1 b i hi hiv
      have hwmem : (P b)[i + 1] ∈ P b := List.getElem_mem hi1
      have hhead : (P ⟨σ v, hvB⟩).head? = some (σ v) := (hP ⟨σ v, hvB⟩).head?_eq
      have hmem2 : σ v ∈ P ⟨σ v, hvB⟩ := List.mem_of_head? hhead
      have hw' : σ v = (P b)[i + 1] := hw
      have hbeq : b = ⟨σ v, hvB⟩ := by_contra fun hne ↦ hdisj hne (hw' ▸ hwmem) hmem2
      have hhd_elem : (P b)[0]'(List.length_pos_iff.mpr (hP b).1.ne_nil) = (b : V) := by
        have h1 := (hP b).head?_eq
        rwa [List.head?_eq_some_head (hP b).1.ne_nil, Option.some.injEq,
          List.head_eq_getElem] at h1
      have hcontra : i + 1 = 0 := Fin.mk.inj <|
        (List.nodup_iff_injective_getElem.mp (hP b).1.nodup)
          (a₁ := ⟨i + 1, hi1⟩) (a₂ := ⟨0, List.length_pos_iff.mpr (hP b).1.ne_nil⟩)
          (hw'.symm.trans (congrArg Subtype.val hbeq.symm |>.trans hhd_elem.symm))
      omega
    · have hEq : σ v = v.1 := (hσ_spec v).2.2 hv
      rw [hEq] at hvB
      exact hv ⟨⟨v.1, hvB⟩, List.mem_of_head? (hP ⟨v.1, hvB⟩).head?_eq⟩
  let σ' : ↑(Tᶜ : Set V) → ↑(Bᶜ : Set V) := fun v ↦ ⟨σ v, hσ_not_B v⟩
  have hσ'_inj : Injective σ' := by
    intro v₁ v₂ h12
    have hEq : σ v₁ = σ v₂ := congrArg Subtype.val h12
    by_cases hv₁ : ∃ b : B, v₁.1 ∈ P b <;> by_cases hv₂ : ∃ b : B, v₂.1 ∈ P b
    · obtain ⟨b₁, hb₁⟩ := hv₁
      obtain ⟨b₂, hb₂⟩ := hv₂
      obtain ⟨i₁, hi₁, hiv₁⟩ := List.mem_iff_getElem.mp hb₁
      obtain ⟨i₂, hi₂, hiv₂⟩ := List.mem_iff_getElem.mp hb₂
      obtain ⟨hi₁', hw₁⟩ := (hσ_spec v₁).2.1 b₁ i₁ hi₁ hiv₁
      obtain ⟨hi₂', hw₂⟩ := (hσ_spec v₂).2.1 b₂ i₂ hi₂ hiv₂
      have hw₁' : σ v₁ = (P b₁)[i₁ + 1] := hw₁
      have hw₂' : σ v₂ = (P b₂)[i₂ + 1] := hw₂
      have hmem₁ : σ v₁ ∈ P b₁ := hw₁'.symm ▸ List.getElem_mem hi₁'
      have hmem₂ : σ v₂ ∈ P b₂ := hw₂'.symm ▸ List.getElem_mem hi₂'
      have hbb : b₁ = b₂ := by_contra fun hne ↦ hdisj hne hmem₁ (hEq ▸ hmem₂)
      subst hbb
      have hij : i₁ + 1 = i₂ + 1 := Fin.mk.inj <|
        (List.nodup_iff_injective_getElem.mp (hP b₁).1.nodup)
          (a₁ := ⟨i₁ + 1, hi₁'⟩) (a₂ := ⟨i₂ + 1, hi₂'⟩)
          (hw₁'.symm.trans (hEq.trans hw₂'))
      have hij' : i₁ = i₂ := by omega
      exact Subtype.ext (hiv₁.symm.trans (hij' ▸ hiv₂))
    · obtain ⟨b₁, hb₁⟩ := hv₁
      obtain ⟨i₁, hi₁, hiv₁⟩ := List.mem_iff_getElem.mp hb₁
      obtain ⟨hi₁', hw₁⟩ := (hσ_spec v₁).2.1 b₁ i₁ hi₁ hiv₁
      have hw₁' : σ v₁ = (P b₁)[i₁ + 1] := hw₁
      have hw₂ : σ v₂ = v₂.1 := (hσ_spec v₂).2.2 hv₂
      exact (hv₂ ⟨b₁, hw₂ ▸ hEq ▸ hw₁'.symm ▸ List.getElem_mem hi₁'⟩).elim
    · obtain ⟨b₂, hb₂⟩ := hv₂
      obtain ⟨i₂, hi₂, hiv₂⟩ := List.mem_iff_getElem.mp hb₂
      obtain ⟨hi₂', hw₂⟩ := (hσ_spec v₂).2.1 b₂ i₂ hi₂ hiv₂
      have hw₂' : σ v₂ = (P b₂)[i₂ + 1] := hw₂
      have hw₁ : σ v₁ = v₁.1 := (hσ_spec v₁).2.2 hv₁
      exact (hv₁ ⟨b₂, hw₁ ▸ hEq.symm ▸ hw₂'.symm ▸ List.getElem_mem hi₂'⟩).elim
    · have hw₁ : σ v₁ = v₁.1 := (hσ_spec v₁).2.2 hv₁
      have hw₂ : σ v₂ = v₂.1 := (hσ_spec v₂).2.2 hv₂
      exact Subtype.ext (hw₁.symm.trans (hEq.trans hw₂))
  have hσ'_surj : Surjective σ' := by
    rintro ⟨w, hwB⟩
    by_cases hw : ∃ b : B, w ∈ P b
    · obtain ⟨b, hbw⟩ := hw
      obtain ⟨i, hi, hiw⟩ := List.mem_iff_getElem.mp hbw
      cases i with
      | zero =>
        have hhd_elem : (P b)[0]'(List.length_pos_iff.mpr (hP b).1.ne_nil) = (b : V) := by
          have h1 := (hP b).head?_eq
          rwa [List.head?_eq_some_head (hP b).1.ne_nil, Option.some.injEq,
            List.head_eq_getElem] at h1
        exact (hwB (hiw ▸ hhd_elem ▸ b.2)).elim
      | succ k =>
        have hk : k < (P b).length := by omega
        have hkT : (P b)[k] ∉ T := hnot_T_of_succ hi rfl
        let v : ↑(Tᶜ : Set V) := ⟨(P b)[k], hkT⟩
        obtain ⟨_, hEq⟩ := (hσ_spec v).2.1 b k hk rfl
        exact ⟨v, Subtype.ext (hEq.trans hiw)⟩
    · have hwT : w ∉ T := fun hwT ↦
        hw ⟨f.symm ⟨w, hwT⟩,
          List.mem_of_getLast? (by simpa using (hP (f.symm ⟨w, hwT⟩)).getLast?_eq)⟩
      exact ⟨⟨w, hwT⟩, Subtype.ext ((hσ_spec ⟨w, hwT⟩).2.2 hw)⟩
  let σe : ↑(Tᶜ : Set V) ≃ ↑(Bᶜ : Set V) := Equiv.ofBijective σ' ⟨hσ'_inj, hσ'_surj⟩
  refine (ingletonPiff_isBase_iff D T Bᶜ).mpr ⟨?_, σe.symm, σe.symm.injective, fun x ↦ ?_⟩
  · have hc1 : (Bᶜ : Set V).encard = (Fintype.card ↑(Bᶜ : Set V) : ℕ∞) := by
      rw [← (Set.toFinite _).cast_ncard_eq, Set.fintypeCard_eq_ncard]
    have hc2 : (Tᶜ : Set V).encard = (Fintype.card ↑(Tᶜ : Set V) : ℕ∞) := by
      rw [← (Set.toFinite _).cast_ncard_eq, Set.fintypeCard_eq_ncard]
    rw [hc1, hc2, Fintype.card_congr σe]
  · have hx := (hσ_spec (σe.symm x)).1
    have hval : (σ' (σe.symm x) : V) = (x : V) := congrArg Subtype.val (σe.apply_symm_apply x)
    rwa [← hval]

/-- **Ingleton–Piff duality (bases)**: the bases of `strictGammoid D T` are precisely the
subsets `B` with `B.encard = T.encard` that are linked onto `T` in `D` (equivalently, linked into
`T` with `B.encard = T.encard`). -/
theorem strictGammoid_isBase_iff {V : Type*} [Finite V] {D : Digraph V} {T B : Set V} :
    (strictGammoid D T).IsBase B ↔ B.encard = T.encard ∧ IsLinkedOnto D B T :=
  ⟨isLinkedOnto_of_isBase_dual_transversal,
    fun ⟨_, h⟩ ↦ by
      rw [strictGammoid_def, dual_isBase_iff (by simp)]
      convert isBase_dual_transversal_of_isLinkedOnto h using 1
      simp [compl_eq_univ_sdiff]⟩

/-- **Ingleton–Piff duality (independent sets)**: a subset `I : Set V` is independent in
`strictGammoid D T` if and only if `I` is linked into `T` in `D`. -/
@[simp, grind =] theorem strictGammoid_indep_iff {V : Type*} [Finite V]
    {D : Digraph V} {T I : Set V} :
    (strictGammoid D T).Indep I ↔ IsLinkedInto D I T := by
  constructor
  · intro hI
    obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
    exact (strictGammoid_isBase_iff.mp hB).2.isLinkedInto.subset hIB
  · intro hlink
    obtain ⟨B, hIB, honto⟩ := hlink.exists_isLinkedOnto
    have hB : (strictGammoid D T).IsBase B := by
      rw [strictGammoid_def, dual_isBase_iff (by simp)]
      convert isBase_dual_transversal_of_isLinkedOnto honto using 1
      simp [compl_eq_univ_sdiff]
    exact hB.indep.subset hIB

/-- Independence characterization of `gammoid D E T`: `I` is independent if and only if `I ⊆ E`
and `I` is linked into `T` in `D`. -/
@[simp, grind =] theorem gammoid_indep_iff {V : Type*} [Finite V]
    {D : Digraph V} {E T I : Set V} :
    (gammoid D E T).Indep I ↔ I ⊆ E ∧ IsLinkedInto D I T := by
  rw [gammoid_def, restrict_indep_iff, strictGammoid_indep_iff, and_comm]

/-- `PaperLib.Matroid.gammoid` coincides with `PaperLib.Digraph.gammoid` on the converse digraph
`D.reverse` with source and target roles swapped. -/
theorem gammoid_eq_reverse_gammoid {V : Type*} [Finite V] (D : Digraph V) (L S : Finset V) :
    gammoid D (S : Set V) (L : Set V) = PaperLib.Digraph.gammoid D.reverse L S := by
  refine ext_indep (by simp) fun I hIE ↦ ?_
  rw [gammoid_ground] at hIE
  have hIfin : I.Finite := (Set.toFinite (S : Set V)).subset hIE
  let If : Finset V := hIfin.toFinset
  have hIf_eq : (If : Set V) = I := hIfin.coe_toFinset
  rw [← hIf_eq, gammoid_indep_iff, PaperLib.Digraph.gammoid_indep_coe_iff, Finset.coe_subset,
    isLinkedInto_iff_reverse_hasDisjointStemsTo]

/-- `PaperLib.Matroid.strictGammoid` coincides with `PaperLib.Digraph.strictGammoid` on the
converse digraph `D.reverse`. -/
theorem strictGammoid_eq_reverse_strictGammoid {V : Type*} [Fintype V] (D : Digraph V)
    (L : Finset V) :
    strictGammoid D (L : Set V) = PaperLib.Digraph.strictGammoid D.reverse L := by
  rw [PaperLib.Digraph.strictGammoid_def, ← gammoid_eq_reverse_gammoid, Finset.coe_univ,
    gammoid_univ]

private lemma isLinkedInto_map_equiv {V W : Type*} (e : V ≃ W)
    {D : Digraph V} {I T : Set V} (h : IsLinkedInto D I T) :
    IsLinkedInto (⟨fun u v ↦ D.Adj (e.symm u) (e.symm v)⟩ : Digraph W) (e '' I) (e '' T) := by
  obtain ⟨f, P, hP, hdisj⟩ := h
  let D' : Digraph W := ⟨fun u v ↦ D.Adj (e.symm u) (e.symm v)⟩
  let eqI : I ≃ ↑(e '' I) := Equiv.Set.image e I e.injective
  let f' : ↑(e '' I) → ↑(e '' T) := fun y ↦ ⟨e (f (eqI.symm y)).1, mem_image_of_mem e (f _).2⟩
  let P' : ↑(e '' I) → List W := fun y ↦ (P (eqI.symm y)).map e
  refine ⟨f', P', fun y ↦ ?_, fun y₁ y₂ hy ↦ ?_⟩
  · obtain ⟨⟨hne, hnd, hch⟩, hhd, hlt⟩ := hP (eqI.symm y)
    refine ⟨⟨by simp [P', hne], hnd.map e.injective, ?_⟩, ?_, ?_⟩
    · rw [List.isChain_map]
      exact hch.imp fun a b hab ↦ by simpa [D'] using hab
    · rw [List.head?_map, hhd]
      exact congrArg some (congrArg Subtype.val (eqI.apply_symm_apply y))
    · rw [List.getLast?_map, hlt]; simp [f']
  · intro w hw₁ hw₂
    obtain ⟨v₁, hv₁, rfl⟩ := List.mem_map.mp hw₁
    obtain ⟨v₂, hv₂, hEq⟩ := List.mem_map.mp hw₂
    have hvEq : v₁ = v₂ := e.injective hEq.symm
    exact hdisj (fun h ↦ hy (eqI.symm.injective h)) hv₁ (hvEq ▸ hv₂)

/-- Every gammoid `gammoid D E T` on any finite vertex type `V : Type*` (in any universe) satisfies
`IsGammoid`. -/
theorem IsGammoid.of_gammoid {V : Type*} [Finite V] (D : Digraph V) (E T : Set V) :
    IsGammoid (gammoid D E T) := by
  classical
  cases nonempty_fintype V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let D' : Digraph (Fin (Fintype.card V)) := ⟨fun u v ↦ D.Adj (e.symm u) (e.symm v)⟩
  let E' : Set (Fin (Fintype.card V)) := e '' E
  let T' : Set (Fin (Fintype.card V)) := e '' T
  let gEq : (gammoid D E T).E ≃ (gammoid D' E' T').E :=
    (Set.equivOfEq (gammoid_ground D E T)).trans
      ((Equiv.Set.image e E e.injective).trans
        (Set.equivOfEq (gammoid_ground D' E' T').symm))
  refine ⟨Fin (Fintype.card V), inferInstance, D', E', T', ⟨Iso.ofForallIndep gEq fun I ↦ ?_⟩⟩
  have hsub1 : ((↑) '' I : Set V) ⊆ E := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have himg' : ((↑) '' (gEq '' I) : Set (Fin (Fintype.card V))) = e '' ((↑) '' I) := by
    have hval : ∀ x : (gammoid D E T).E, (gEq x).1 = e x.1 := fun _ ↦ rfl
    ext y; constructor
    · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
      exact ⟨x, ⟨x, hxI, rfl⟩, (hval x).symm⟩
    · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
      exact ⟨gEq x, ⟨x, hxI, rfl⟩, rfl⟩
  change (gammoid D E T).Indep ((↑) '' I) ↔ (gammoid D' E' T').Indep ((↑) '' (gEq '' I))
  rw [himg', gammoid_indep_iff, gammoid_indep_iff, and_iff_right hsub1,
    and_iff_right (image_mono hsub1)]
  refine ⟨isLinkedInto_map_equiv e, fun h ↦ ?_⟩
  have h1 := isLinkedInto_map_equiv e.symm h
  have hD_eq : (⟨fun u v ↦ D'.Adj (e u) (e v)⟩ : Digraph V) = D := by
    ext u v; simp [D']
  rw [e.symm_image_image, e.symm_image_image] at h1
  simpa [hD_eq] using h1

/-- **Ingleton–Piff target reindexing**: for every base `B₀` of `strictGammoid D T`, there exists
a digraph `D'` on `V` in which every vertex of `B₀` has out-degree `0` such that
`strictGammoid D T = strictGammoid D' B₀`. -/
theorem exists_digraph_strictGammoid_eq_of_isBase {V : Type*} [Finite V]
    {D : Digraph V} {T B₀ : Set V} (hB₀ : (strictGammoid D T).IsBase B₀) :
    ∃ D' : Digraph V, (∀ b ∈ B₀, ∀ w, ¬ D'.Adj b w) ∧
      strictGammoid D T = strictGammoid D' B₀ := by
  classical
  cases nonempty_fintype V
  have hBc : (transversalMatroid univ (ingletonPiffFamily D T)).IsBase B₀ᶜ := by
    convert hB₀.compl_isBase_of_dual using 1
    simp [compl_eq_univ_sdiff]
  obtain ⟨hcard_c, g, hg_inj, hg_mem⟩ := (ingletonPiff_isBase_iff D T B₀ᶜ).mp hBc
  have hfin_eq : Fintype.card ↑(B₀ᶜ : Set V) = Fintype.card ↑(Tᶜ : Set V) := by
    have hc1 : (B₀ᶜ : Set V).encard = (Fintype.card ↑(B₀ᶜ : Set V) : ℕ∞) := by
      rw [← (Set.toFinite _).cast_ncard_eq, Set.fintypeCard_eq_ncard]
    have hc2 : (Tᶜ : Set V).encard = (Fintype.card ↑(Tᶜ : Set V) : ℕ∞) := by
      rw [← (Set.toFinite _).cast_ncard_eq, Set.fintypeCard_eq_ncard]
    exact Nat.cast_inj.mp (hc1.symm.trans (hcard_c.trans hc2))
  let gEquiv : ↑(B₀ᶜ : Set V) ≃ ↑(Tᶜ : Set V) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hfin_eq⟩)
  let D' : Digraph V :=
    ⟨fun u w ↦ ∃ hu : u ∈ B₀ᶜ, w ∈ ingletonPiffFamily D T (gEquiv ⟨u, hu⟩) ∧ w ≠ u⟩
  refine ⟨D', fun b hb w ⟨hb', _⟩ ↦ hb' hb, ?_⟩
  rw [strictGammoid_def, strictGammoid_def]
  congr 1
  refine ext_indep rfl fun I (hI : I ⊆ univ) ↦ ?_
  rw [transversalMatroid_indep_iff, transversalMatroid_indep_iff, and_iff_right hI,
    and_iff_right hI]
  have hfam : ∀ u : ↑(B₀ᶜ : Set V),
      ingletonPiffFamily D' B₀ u = ingletonPiffFamily D T (gEquiv u) :=
    fun u ↦ by
      ext w
      simp only [mem_ingletonPiffFamily_iff, D']
      constructor
      · rintro (rfl | ⟨hu, hw, _⟩)
        · exact hg_mem u
        · exact hw
      · intro hw
        by_cases hwu : w = u.1
        · exact Or.inl hwu
        · exact Or.inr ⟨u.2, hw, hwu⟩
  constructor
  · rintro ⟨f, hf_inj, hf_mem⟩
    refine ⟨fun x ↦ gEquiv.symm (f x), gEquiv.symm.injective.comp hf_inj, fun x ↦ ?_⟩
    rw [hfam, Equiv.apply_symm_apply]
    exact hf_mem x
  · rintro ⟨f, hf_inj, hf_mem⟩
    refine ⟨fun x ↦ gEquiv (f x), gEquiv.injective.comp hf_inj, fun x ↦ ?_⟩
    have hfx := hf_mem x
    rwa [hfam] at hfx

/-- Non-vacuity and non-tautology witness: on `Fin 3`, there exist a digraph `D`, subsets
`E, T`, a nonempty independent set, and a dependent subset of `E` in `gammoid D E T`. -/
theorem exists_gammoid_nonempty_and_not_indep :
    ∃ (D : Digraph (Fin 3)) (E T I₁ I₂ : Set (Fin 3)),
      I₁.Nonempty ∧ (gammoid D E T).Indep I₁ ∧ I₂ ⊆ E ∧ ¬ (gammoid D E T).Indep I₂ := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ u = 0 ∧ v = 2⟩
  refine ⟨D, {0, 1}, {2}, {0}, {0, 1}, singleton_nonempty 0, ?_, Subset.rfl, ?_⟩
  · rw [gammoid_indep_iff]
    refine ⟨singleton_subset_iff.mpr (Or.inl rfl),
      fun _ ↦ ⟨2, rfl⟩, fun _ ↦ [0, 2], fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · have hx : (x : Fin 3) = 0 := x.2
      exact ⟨⟨by simp, List.nodup_cons.mpr ⟨by decide, List.nodup_singleton 2⟩,
        by simp [D]⟩, by simp [hx], by simp⟩
    · exact (hxy (Subtype.ext (x.2.trans y.2.symm))).elim
  · rw [gammoid_indep_iff]
    rintro ⟨_, hlink⟩
    have hle := hlink.encard_le
    rw [encard_pair (by decide : (0 : Fin 3) ≠ 1), encard_singleton] at hle
    exact absurd hle (by decide)

end IngletonPiff

end PaperLib.Matroid
