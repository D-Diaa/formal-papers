module

public import PaperLib.GroupTheory.GroupAction.PropertyFW.Basic

import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Bass–Serre Oriented Dart Half-Spaces and Cornulier's Property (FW) ⇒ Property (FA)

Building on `PaperLib.GroupTheory.GroupAction.PropertyFW.Basic`, this module develops oriented
dart half-spaces `TauCeti.SerreGraph.dartHalfSpace` on Serre trees and `G`-trees, proves the
exact Bass–Serre half-space distance formula `(A_u ∆ A_v).ncard = 2 * d_T(u, v)`, deduces the
tree-center fixed-point theorem for bounded `G`-invariant vertex sets, proves Cornulier's theorem
that Property (FW) implies Serre's Property (FA) across arbitrary universes, and provides
nontrivial separation witnesses for Properties (FW), (PW), and (FA).

## Main declarations

* `TauCeti.SerreGraph.dartHalfSpace`, `TauCeti.SerreGraph.IsTree.ncard_dartHalfSpace_symmDiff`:
  oriented dart half-spaces `A_v = {e | d_T(v, tgt e) < d_T(v, src e)}` with
  `(A_u ∆ A_v).ncard = 2 * d_T(u, v)`.
* `TauCeti.GTree.smul_dartHalfSpace`, `TauCeti.GTree.isCommensurated_dartHalfSpace`,
  `TauCeti.GTree.commensuratingLength_dartHalfSpace`: `G`-equivariance, commensuration, and exact
  commensurating length `2 * T.dist v₀ (g • v₀)` of `T.dartHalfSpace v₀`.
* `TauCeti.GTree.exists_fixed_vertex_of_bdd_invariant`: tree-center fixed-point theorem for
  nonempty bounded `G`-invariant vertex sets.
* `Subgroup.HasRelPropertyFW.isEllipticSubgroup`, `Group.HasPropertyFW.hasPropertyFA`,
  `Group.hasPropertyFA_of_finite`: Cornulier's theorem that Property (FW) implies Serre's Property
  (FA) across arbitrary universes, and finite-group corollary.
* `Group.exists_hasPropertyFW_and_not_hasPropertyFW`,
  `Group.exists_hasPropertyPW_and_not_hasPropertyPW`,
  `Group.exists_hasPropertyFA_and_not_hasPropertyFA`: non-vacuity and separation witnesses on
  nontrivial groups.
-/

@[expose] public section

open scoped symmDiff Pointwise

universe u v w

/-! ### Bass–Serre oriented dart half-spaces and Property (FW) ⇒ Serre's Property (FA) -/

namespace TauCeti.SerreGraph

section DartHalfSpace

variable (Γ : SerreGraph.{u, v})

/-- The oriented dart half-space `A_v = {e : Γ.E | Γ.dist v (Γ.tgt e) < Γ.dist v (Γ.src e)}` of
darts pointing strictly toward `v`. -/
def dartHalfSpace (v : Γ.V) : Set Γ.E :=
  {e : Γ.E | Γ.dist v (Γ.tgt e) < Γ.dist v (Γ.src e)}

variable {Γ}

/-- Definitional unfolding of `Γ.dartHalfSpace v` as darts pointing closer to `v`. -/
theorem dartHalfSpace_def (v : Γ.V) :
    Γ.dartHalfSpace v = {e : Γ.E | Γ.dist v (Γ.tgt e) < Γ.dist v (Γ.src e)} := rfl

/-- A dart `e` lies in `Γ.dartHalfSpace v` iff `dist v (tgt e) < dist v (src e)`. -/
@[simp, grind =]
theorem mem_dartHalfSpace_iff {v : Γ.V} {e : Γ.E} :
    e ∈ Γ.dartHalfSpace v ↔ Γ.dist v (Γ.tgt e) < Γ.dist v (Γ.src e) := Iff.rfl

/-- Graph automorphisms act equivariantly on oriented dart half-spaces:
`φ • Γ.dartHalfSpace v = Γ.dartHalfSpace (φ • v)`. -/
@[simp, grind =]
theorem Aut.smul_dartHalfSpace (φ : Γ.Aut) (v : Γ.V) :
    φ • Γ.dartHalfSpace v = Γ.dartHalfSpace (φ • v) := by
  ext e
  simp only [Set.mem_smul_set_iff_inv_smul_mem, mem_dartHalfSpace_iff, Aut.tgt_smul, Aut.src_smul]
  rw [← Aut.dist_smul φ v (φ⁻¹ • Γ.tgt e), ← Aut.dist_smul φ v (φ⁻¹ • Γ.src e),
    smul_inv_smul, smul_inv_smul]

/-- In a Serre tree, the distances from any base vertex `v` to the source and target of any dart
`e` differ by `1`. -/
theorem IsTree.dist_tgt_eq_add_one_or_dist_src_eq_add_one (hT : Γ.IsTree) (v : Γ.V) (e : Γ.E) :
    Γ.dist v (Γ.tgt e) = Γ.dist v (Γ.src e) + 1 ∨
      Γ.dist v (Γ.src e) = Γ.dist v (Γ.tgt e) + 1 := by
  obtain ⟨p, hp, -⟩ := hT.existsUnique_isReduced v (Γ.src e)
  obtain ⟨q, hq, -⟩ := hT.existsUnique_isReduced v (Γ.tgt e)
  have hdp : Γ.dist v (Γ.src e) = p.length := hT.isAcyclic.dist_eq_length hp
  have hdq : Γ.dist v (Γ.tgt e) = q.length := hT.isAcyclic.dist_eq_length hq
  by_cases hred : Path.IsReduced Γ (p.cons (Γ.dart e))
  · exact Or.inl (by rw [hdp, hdq, hT.isAcyclic.eq_of_isReduced hq hred, Quiver.Path.length_cons])
  · right
    cases p with
    | nil => exact absurd (Path.isReduced_toPath Γ (Γ.dart e)) hred
    | @cons w _ p' f =>
      have hfe : (Γ.dart e).1 = Γ.rev f.1 := by
        by_contra hne
        exact hred ((Path.isReduced_cons_cons Γ p' f (Γ.dart e)).mpr ⟨hp, hne⟩)
      have hw : w = Γ.tgt e := by
        calc w = Γ.src f.1 := f.2.1.symm
          _ = Γ.tgt (Γ.rev f.1) := (Γ.tgt_rev f.1).symm
          _ = Γ.tgt e := by rw [← hfe, Γ.dart_val]
      subst hw
      rw [hdp, hdq, hT.isAcyclic.eq_of_isReduced hq (hp.of_cons Γ), Quiver.Path.length_cons]

/-- In a Serre tree, `Γ.dartHalfSpace v` is an orientation (`e ∈ A_v ↔ Γ.rev e ∉ A_v`). -/
theorem IsTree.isOrientation_dartHalfSpace (hT : Γ.IsTree) (v : Γ.V) :
    Γ.IsOrientation (Γ.dartHalfSpace v) :=
  (Γ.isOrientation_iff _).mpr fun e ↦ by
    simp only [mem_dartHalfSpace_iff, src_rev, tgt_rev]
    have := hT.dist_tgt_eq_add_one_or_dist_src_eq_add_one v e
    omega

private theorem mem_dartHalfSpace_iff_exists_reduced (hT : Γ.IsTree) (v : Γ.V) (e : Γ.E) :
    e ∈ Γ.dartHalfSpace v ↔
      ∃ q : Γ.Path v (Γ.tgt e),
        Path.IsReduced Γ (q.cons ⟨Γ.rev e, Γ.src_rev e, Γ.tgt_rev e⟩) := by
  let re : Γ.tgt e ⟶ Γ.src e := ⟨Γ.rev e, Γ.src_rev e, Γ.tgt_rev e⟩
  obtain ⟨p₀, hp₀, -⟩ := hT.existsUnique_isReduced v (Γ.src e)
  obtain ⟨q₀, hq₀, -⟩ := hT.existsUnique_isReduced v (Γ.tgt e)
  have hdp : Γ.dist v (Γ.src e) = p₀.length := hT.isAcyclic.dist_eq_length hp₀
  have hdq : Γ.dist v (Γ.tgt e) = q₀.length := hT.isAcyclic.dist_eq_length hq₀
  change Γ.dist v (Γ.tgt e) < Γ.dist v (Γ.src e) ↔
    ∃ q : Γ.Path v (Γ.tgt e), Path.IsReduced Γ (q.cons re)
  refine ⟨fun hlt ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · have hnot_red : ¬ Path.IsReduced Γ (p₀.cons (Γ.dart e)) := fun hred ↦ by
      rw [hdp, hdq, hT.isAcyclic.eq_of_isReduced hq₀ hred, Quiver.Path.length_cons] at hlt; omega
    cases p₀ with
    | nil => exact absurd (Path.isReduced_toPath Γ (Γ.dart e)) hnot_red
    | @cons w _ p₁ f =>
      have hfe : f.1 = Γ.rev e := by
        by_contra hne
        refine hnot_red ((Path.isReduced_cons_cons Γ p₁ f (Γ.dart e)).mpr ⟨hp₀, ?_⟩)
        rw [Γ.dart_val]; exact fun h ↦ hne (by simpa using congrArg Γ.rev h.symm)
      have hw : w = Γ.tgt e := by rw [← f.2.1, hfe, Γ.src_rev]
      subst hw
      exact ⟨p₁, (Subtype.ext hfe : f = re) ▸ hp₀⟩
  · rw [hdp, hdq, hT.isAcyclic.eq_of_isReduced hp₀ hq,
      hT.isAcyclic.eq_of_isReduced hq₀ (hq.of_cons Γ), Quiver.Path.length_cons]
    omega

private theorem nonempty_isReduced_ne_eq (hT : Γ.IsTree) {a b : Γ.V} {p : Γ.Path a b}
    (hp : Path.IsReduced Γ p) (hlen : p.length ≠ 0) : a ≠ b := by
  rintro rfl; exact hlen (by rw [hT.eq_nil_of_isReduced Γ p hp]; rfl)

private theorem isReduced_comp_cons_iff_of_cons {u v w₀ x y : Γ.V} (f : u ⟶ v)
    {q : Γ.Path v w₀} (g : w₀ ⟶ x) (re : x ⟶ y)
    (hfq : Path.IsReduced Γ (f.toPath.comp (q.cons g))) :
    Path.IsReduced Γ (f.toPath.comp ((q.cons g).cons re)) ↔
      Path.IsReduced Γ ((q.cons g).cons re) := by
  rw [Path.isReduced_comp_iff]
  refine ⟨fun h ↦ h.2.1, fun h ↦ ⟨Path.isReduced_toPath Γ f, h, fun d hd d' hd' ↦ ?_⟩⟩
  rw [Path.darts_cons, List.head?_append_of_ne_nil _ (by simp)] at hd'
  exact ((Path.isReduced_comp_iff Γ f.toPath (q.cons g)).mp hfq).2.2 d hd d' hd'

private theorem dartHalfSpace_sdiff_hom (hT : Γ.IsTree) {w v : Γ.V} (f : w ⟶ v) {e : Γ.E} :
    e ∈ Γ.dartHalfSpace w \ Γ.dartHalfSpace v ↔ e = Γ.rev f.1 := by
  rw [Set.mem_sdiff, mem_dartHalfSpace_iff_exists_reduced hT,
    mem_dartHalfSpace_iff_exists_reduced hT]
  let re : Γ.tgt e ⟶ Γ.src e := ⟨Γ.rev e, Γ.src_rev e, Γ.tgt_rev e⟩
  obtain ⟨qw, hqw, -⟩ := hT.existsUnique_isReduced w (Γ.tgt e)
  obtain ⟨qv, hqv, -⟩ := hT.existsUnique_isReduced v (Γ.tgt e)
  have hiff (u : Γ.V) (qu : Γ.Path u (Γ.tgt e)) (hqu : Path.IsReduced Γ qu) :
      (∃ q : Γ.Path u (Γ.tgt e), Path.IsReduced Γ (q.cons re)) ↔ Path.IsReduced Γ (qu.cons re) :=
    ⟨fun ⟨q, hq⟩ ↦ hT.isAcyclic.eq_of_isReduced hqu (hq.of_cons Γ) ▸ hq, fun h ↦ ⟨qu, h⟩⟩
  rw [hiff w qw hqw, hiff v qv hqv]
  by_cases hfqv : Path.IsReduced Γ (f.toPath.comp qv)
  · rw [hT.isAcyclic.eq_of_isReduced hqw hfqv, ← Quiver.Path.comp_cons]
    refine ⟨fun ⟨h1, h2⟩ ↦ False.elim (h2 (h1.of_comp_right Γ)), fun he ↦ ?_⟩
    cases qv with
    | nil =>
      exact False.elim (hT.isAcyclic.src_ne_tgt f.1 (f.2.1.trans
        ((by rw [tgt_rev, f.2.1] : w = Γ.tgt (Γ.rev f.1)).trans
          ((congrArg Γ.tgt he).symm.trans f.2.2.symm))))
    | cons qv' g =>
      exact False.elim (nonempty_isReduced_ne_eq hT hfqv (by simp)
        ((by rw [tgt_rev, f.2.1] : w = Γ.tgt (Γ.rev f.1)).trans (congrArg Γ.tgt he).symm))
  · have hqv_ne : qv.length ≠ 0 := fun h0 ↦ by
      obtain rfl : v = Γ.tgt e := Quiver.Path.eq_of_length_zero qv h0
      rw [hT.eq_nil_of_isReduced Γ qv hqv, Quiver.Path.comp_nil] at hfqv
      exact hfqv (Path.isReduced_toPath Γ f)
    obtain ⟨u, g, qv', rfl, _⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp qv).mp hqv_ne
    have hgf : g.1 = Γ.rev f.1 := by
      by_contra hne
      refine hfqv ((Path.isReduced_comp_iff Γ f.toPath (g.toPath.comp qv')).mpr
        ⟨Path.isReduced_toPath Γ f, hqv, fun d hd d' hd' ↦ ?_⟩)
      simp only [Path.darts_toPath, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at hd
      rw [Path.darts_comp, Path.darts_toPath, List.cons_append, List.nil_append,
        List.head?_cons, Option.mem_def, Option.some.injEq] at hd'
      subst hd hd'; exact hne
    have hu : u = w := by rw [← g.2.2, hgf, Γ.tgt_rev, f.2.1]
    subst hu
    obtain rfl : qw = qv' := hT.isAcyclic.eq_of_isReduced hqw (hqv.of_comp_right Γ)
    rw [← Quiver.Path.comp_cons]
    cases qw with
    | nil =>
      change Path.IsReduced Γ re.toPath ∧ ¬ Path.IsReduced Γ (g.toPath.comp re.toPath) ↔ _
      rw [Path.isReduced_comp_iff]
      simp only [Path.isReduced_toPath, true_and, Path.darts_toPath, List.getLast?_singleton,
        List.head?_singleton, Option.mem_def, Option.some.injEq, re]
      refine ⟨fun hnot ↦ ?_, fun he hall ↦ hall g.1 rfl (Γ.rev e) rfl
        ((congrArg Γ.rev he).trans (congrArg Γ.rev hgf.symm))⟩
      push Not at hnot; obtain ⟨_, rfl, _, rfl, hrev⟩ := hnot
      rw [hgf, Γ.rev_rev] at hrev
      simpa using congrArg Γ.rev hrev
    | cons qw' k =>
      rw [isReduced_comp_cons_iff_of_cons g k re hqv]
      exact ⟨fun ⟨h1, h2⟩ ↦ False.elim (h2 h1), fun he ↦
        False.elim (nonempty_isReduced_ne_eq hT hqw (by simp)
          ((by rw [tgt_rev, f.2.1] : u = Γ.tgt (Γ.rev f.1)).trans (congrArg Γ.tgt he).symm))⟩

private theorem dartHalfSpace_symmDiff_hom (hT : Γ.IsTree) {w v : Γ.V} (f : w ⟶ v) :
    Γ.dartHalfSpace w ∆ Γ.dartHalfSpace v = {f.1, Γ.rev f.1} := by
  ext e
  rw [Set.symmDiff_def, Set.mem_union, dartHalfSpace_sdiff_hom hT f,
    dartHalfSpace_sdiff_hom hT (Quiver.reverse f), reverse_val, Γ.rev_rev,
    Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]

private theorem dartHalfSpace_symmDiff_of_isReduced (hT : Γ.IsTree) {u v : Γ.V}
    {p : Γ.Path u v} (hp : Path.IsReduced Γ p) :
    Γ.dartHalfSpace u ∆ Γ.dartHalfSpace v =
        {e : Γ.E | e ∈ Path.darts Γ p ∨ Γ.rev e ∈ Path.darts Γ p} ∧
      (Γ.dartHalfSpace u ∆ Γ.dartHalfSpace v).Finite ∧
      (Γ.dartHalfSpace u ∆ Γ.dartHalfSpace v).ncard = 2 * p.length := by
  induction p with
  | nil => simp
  | @cons w z p f ih =>
    obtain ⟨hset, hfin, hcard⟩ := ih (hp.of_cons Γ)
    have hdisj : Disjoint (Γ.dartHalfSpace u ∆ Γ.dartHalfSpace w) {f.1, Γ.rev f.1} := by
      rw [hset, Set.disjoint_iff_forall_ne]
      rintro e he d hd rfl
      have hmem : f.1 ∈ Path.darts Γ p ∨ Γ.rev f.1 ∈ Path.darts Γ p := by
        rcases Set.mem_insert_iff.mp hd with rfl | hd'
        · exact he
        · obtain rfl : e = Γ.rev f.1 := Set.mem_singleton_iff.mp hd'
          simpa [or_comm] using he
      rcases hmem with hf_in | hrf_in
      · obtain ⟨q, r, hqr⟩ := Path.exists_eq_cons_comp_of_mem_darts Γ p hf_in
        have hp' : Path.IsReduced Γ (((q.cons (Γ.dart f.1)).comp r).cons f) := hqr ▸ hp
        rw [← Quiver.Path.comp_cons] at hp'
        exact nonempty_isReduced_ne_eq hT (hp'.of_comp_right Γ) (by simp) f.2.2
      · obtain ⟨q, r, hqr⟩ := Path.exists_eq_cons_comp_of_mem_darts Γ p hrf_in
        have hp' : Path.IsReduced Γ (((q.cons (Γ.dart (Γ.rev f.1))).comp r).cons f) := hqr ▸ hp
        rw [← Quiver.Path.comp_toPath_eq_cons q, Quiver.Path.comp_assoc,
          ← Quiver.Path.comp_cons] at hp'
        exact nonempty_isReduced_ne_eq hT (hp'.of_comp_right Γ) (by simp)
          (by rw [src_rev, f.2.2])
    have hsymm_eq : Γ.dartHalfSpace u ∆ Γ.dartHalfSpace z =
        (Γ.dartHalfSpace u ∆ Γ.dartHalfSpace w) ∪ {f.1, Γ.rev f.1} := by
      rw [show Γ.dartHalfSpace u ∆ Γ.dartHalfSpace z =
          (Γ.dartHalfSpace u ∆ Γ.dartHalfSpace w) ∆ (Γ.dartHalfSpace w ∆ Γ.dartHalfSpace z) by
            rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left],
        dartHalfSpace_symmDiff_hom hT f, Disjoint.symmDiff_eq_sup hdisj]
    refine ⟨?_, hsymm_eq ▸ hfin.union (Set.toFinite _), ?_⟩
    · rw [hsymm_eq, hset]
      ext e
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Path.darts_cons, List.mem_append, List.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inl))
          (fun h2 ↦ h2.elim (fun he ↦ Or.inl (Or.inr he))
            (fun he ↦ Or.inr (Or.inr (he ▸ Γ.rev_rev _)))),
        fun h ↦ h.elim (fun h1 ↦ h1.elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inl))
          (fun h2 ↦ h2.elim (Or.inl ∘ Or.inr)
            (fun he ↦ Or.inr (Or.inr (by simpa using congrArg Γ.rev he))))⟩
    · rw [hsymm_eq, Set.ncard_union_eq hdisj hfin (Set.toFinite _), hcard,
        Set.ncard_pair (Γ.rev_ne f.1).symm, Quiver.Path.length_cons]
      omega

/-- In a Serre tree, the symmetric difference `Γ.dartHalfSpace u ∆ Γ.dartHalfSpace v` is finite for
all vertices `u, v : Γ.V`. -/
theorem IsTree.finite_dartHalfSpace_symmDiff (hT : Γ.IsTree) (u v : Γ.V) :
    (Γ.dartHalfSpace u ∆ Γ.dartHalfSpace v).Finite := by
  obtain ⟨p, hp, -⟩ := hT.existsUnique_isReduced u v
  exact (dartHalfSpace_symmDiff_of_isReduced hT hp).2.1

/-- Exact Bass–Serre half-space distance formula: in a Serre tree `Γ`,
`(Γ.dartHalfSpace u ∆ Γ.dartHalfSpace v).ncard = 2 * Γ.dist u v`. -/
@[simp, grind =]
theorem IsTree.ncard_dartHalfSpace_symmDiff (hT : Γ.IsTree) (u v : Γ.V) :
    (Γ.dartHalfSpace u ∆ Γ.dartHalfSpace v).ncard = 2 * Γ.dist u v := by
  obtain ⟨p, hp, -⟩ := hT.existsUnique_isReduced u v
  rw [(dartHalfSpace_symmDiff_of_isReduced hT hp).2.2, hT.isAcyclic.dist_eq_length hp]

end DartHalfSpace

end TauCeti.SerreGraph

namespace TauCeti.GTree

section DartHalfSpace

variable {G : Type w} [Group G] (T : GTree.{u, v} G)

/-- For any `G`-tree `T` and vertex `v : T.V`, `G` acts equivariantly on `T.dartHalfSpace v`:
`g • T.dartHalfSpace v = T.dartHalfSpace (g • v)`. -/
@[simp, grind =]
theorem smul_dartHalfSpace (g : G) (v : T.V) :
    g • T.dartHalfSpace v = T.dartHalfSpace (g • v) :=
  SerreGraph.Aut.smul_dartHalfSpace (T.action g) v

/-- For any `G`-tree `T` and base vertex `v₀ : T.V`, `G` commensurates `T.dartHalfSpace v₀`. -/
theorem isCommensurated_dartHalfSpace (v₀ : T.V) :
    MulAction.IsCommensurated G (T.dartHalfSpace v₀) :=
  MulAction.isCommensurated_iff.mpr fun g ↦ by
    rw [T.smul_dartHalfSpace g v₀]
    exact T.isTree.finite_dartHalfSpace_symmDiff (g • v₀) v₀

/-- Exact commensurating length of `T.dartHalfSpace v₀`:
`commensuratingLength (T.dartHalfSpace v₀) g = 2 * T.dist v₀ (g • v₀)`. -/
@[simp, grind =]
theorem commensuratingLength_dartHalfSpace (v₀ : T.V) (g : G) :
    MulAction.commensuratingLength (T.dartHalfSpace v₀) g = 2 * T.dist v₀ (g • v₀) := by
  rw [MulAction.commensuratingLength_apply, T.smul_dartHalfSpace g v₀,
    T.isTree.ncard_dartHalfSpace_symmDiff, SerreGraph.dist_comm]

end DartHalfSpace

end TauCeti.GTree

section PropertyFWImpliesFA

open TauCeti SerreGraph

private theorem isReduced_comp_or_reverse_comp {Γ : SerreGraph.{u, v}} {u m w z : Γ.V}
    {p₁ : Γ.Path u m} {p₂ : Γ.Path m w} (hp : Path.IsReduced Γ (p₁.comp p₂))
    {q : Γ.Path m z} (hq : Path.IsReduced Γ q) :
    Path.IsReduced Γ (p₁.comp q) ∨ Path.IsReduced Γ (p₂.reverse.comp q) := by
  by_cases h1 : Path.IsReduced Γ (p₁.comp q)
  · exact Or.inl h1
  · right
    have hp₁ : Path.IsReduced Γ p₁ := hp.of_comp_left Γ
    have hp₂ : Path.IsReduced Γ p₂ := hp.of_comp_right Γ
    have hnot := (Path.isReduced_comp_iff Γ p₁ q).not.mp h1
    push Not at hnot
    obtain ⟨e, he, f, hf, hfe⟩ := hnot hp₁ hq
    refine (Path.isReduced_comp_iff Γ p₂.reverse q).mpr
      ⟨(Path.isReduced_reverse Γ p₂).mpr hp₂, hq, fun e' he' f' hf' he'f' ↦ ?_⟩
    rw [hf] at hf'
    have hff' : f' = f := Option.some.inj hf'.symm
    subst hff'
    rw [Path.darts_reverse, List.getLast?_map, List.getLast?_reverse] at he'
    cases hh : (Path.darts Γ p₂).head? with
    | none => simp [hh] at he'
    | some d =>
      simp only [hh, Option.map_some, Option.mem_some_iff] at he'
      subst he'
      rw [Γ.rev_rev] at he'f'
      exact ((Path.isReduced_comp_iff Γ p₁ p₂).mp hp).2.2 e he d hh (he'f'.symm.trans hfe)

private theorem dist_from_split {Γ : SerreGraph.{u, v}} (hT : Γ.IsTree) {u m w : Γ.V}
    {p₁ : Γ.Path u m} {p₂ : Γ.Path m w} (hp : Path.IsReduced Γ (p₁.comp p₂)) (z : Γ.V) :
    Γ.dist u z = p₁.length + Γ.dist m z ∨ Γ.dist w z = p₂.length + Γ.dist m z := by
  obtain ⟨q, hq, -⟩ := hT.existsUnique_isReduced m z
  have hmz : Γ.dist m z = q.length := hT.isAcyclic.dist_eq_length hq
  rcases isReduced_comp_or_reverse_comp hp hq with h1 | h2
  · exact Or.inl (by rw [hT.isAcyclic.dist_eq_length h1, Quiver.Path.length_comp, hmz])
  · exact Or.inr (by rw [hT.isAcyclic.dist_eq_length h2, Quiver.Path.length_comp,
      Quiver.Path.length_reverse, hmz])

private theorem path_split_at {Γ : SerreGraph.{u, v}} {a b : Γ.V} (p : Γ.Path a b) {k : ℕ}
    (hk : k ≤ p.length) :
    ∃ (m : Γ.V) (p₁ : Γ.Path a m) (p₂ : Γ.Path m b),
      p = p₁.comp p₂ ∧ p₁.length = k ∧ p₂.length = p.length - k := by
  induction p generalizing k with
  | nil =>
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact ⟨a, .nil, .nil, rfl, rfl, rfl⟩
  | @cons c b p e ih =>
    rw [Quiver.Path.length_cons] at hk
    rcases Nat.of_le_succ hk with hk' | rfl
    · obtain ⟨m, p₁, p₂, rfl, hl₁, hl₂⟩ := ih hk'
      refine ⟨m, p₁, p₂.cons e, rfl, hl₁, ?_⟩
      simp only [Quiver.Path.length_comp, Quiver.Path.length_cons] at hl₂ ⊢; omega
    · exact ⟨b, p.cons e, .nil, rfl, by simp, by simp⟩

private theorem exists_fixed_of_diam_le_one {G : Type w} [Group G] (T : GTree.{u, v} G)
    {C : Set T.V} {x₀ : T.V} (hx₀ : x₀ ∈ C) (hCinv : ∀ g : G, ∀ m ∈ C, g • m ∈ C)
    (hC_le_one : ∀ a ∈ C, ∀ b ∈ C, T.dist a b ≤ 1) : ∃ x : T.V, ∀ g : G, g • x = x := by
  have hT := T.isTree
  have hex_hom : ∀ {a b : T.V}, T.dist a b = 1 → Nonempty (a ⟶ b) := fun hd ↦ by
    obtain ⟨q, hq, -⟩ := hT.existsUnique_isReduced _ _
    have := (hT.isAcyclic.dist_eq_length hq).symm.trans hd
    obtain ⟨_, e, q', rfl, _⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp q).mp (by omega)
    exact ⟨Quiver.Path.eq_of_length_zero q' (by omega) ▸ e⟩
  have hC_eq_one : ∀ {a b : T.V}, a ∈ C → b ∈ C → a ≠ b → T.dist a b = 1 :=
    fun {a b} ha hb hne ↦ by
      have hle := hC_le_one a ha b hb
      have hne0 : T.dist a b ≠ 0 := by
        rwa [ne_eq, SerreGraph.dist_eq_zero_iff (T.nonempty_path a b)]
      omega
  by_cases hfix : ∀ g : G, g • x₀ = x₀
  · exact ⟨x₀, hfix⟩
  · push Not at hfix; obtain ⟨g₀, hg₀⟩ := hfix
    let x₁ := g₀ • x₀
    have hx₁ : x₁ ∈ C := hCinv g₀ x₀ hx₀
    obtain ⟨e⟩ := hex_hom (hC_eq_one hx₀ hx₁ hg₀.symm)
    have htri : ∀ z ∈ C, z = x₀ ∨ z = x₁ := fun z hz ↦ by
      by_contra hne; push Not at hne; rcases hne with ⟨hne0, hne1⟩
      obtain ⟨e₁⟩ := hex_hom (hC_eq_one hx₁ hz hne1.symm)
      obtain ⟨e₂⟩ := hex_hom (hC_eq_one hz hx₀ hne0)
      have he1_ne : e₁.1 ≠ T.rev e.1 := fun hrev ↦
        hne0 (by rw [← e₁.2.2, hrev, T.tgt_rev, e.2.1])
      have he2_ne : e₂.1 ≠ T.rev e₁.1 := fun hrev ↦
        hg₀ ((e₁.2.1.symm.trans (T.tgt_rev e₁.1).symm).trans
          ((congrArg T.tgt hrev).symm.trans e₂.2.2))
      have hloop : Path.IsReduced T.toSerreGraph (((Quiver.Path.nil.cons e).cons e₁).cons e₂) := by
        rw [Path.isReduced_cons_cons, Path.isReduced_cons_cons]
        exact ⟨⟨Path.isReduced_toPath _ e, he1_ne⟩, he2_ne⟩
      cases hT.eq_nil_of_isReduced _ _ hloop
    rcases htri (g₀ • x₁) (hCinv g₀ x₁ hx₁) with hswap | hfix1
    · exact False.elim (T.smul_tgt_ne_src_of_smul_src_eq_tgt
        (by rw [e.2.1, e.2.2]) (by rw [e.2.2, e.2.1, hswap]))
    · exact False.elim (hg₀ (MulAction.injective g₀ hfix1))

/-- Tree center fixed-point theorem for bounded `G`-invariant vertex sets: if `O : Set T.V` is
nonempty, `G`-invariant, and has pairwise distances bounded by `M`, then `G` fixes a vertex of `T`.
-/
theorem TauCeti.GTree.exists_fixed_vertex_of_bdd_invariant {G : Type w} [Group G]
    (T : GTree.{u, v} G) {O : Set T.V} (hOne : O.Nonempty)
    (hOinv : ∀ g : G, ∀ x ∈ O, g • x ∈ O) {M : ℕ}
    (hObound : ∀ u ∈ O, ∀ w ∈ O, T.dist u w ≤ M) :
    ∃ x : T.V, ∀ g : G, g • x = x := by
  classical
  let distSet : Set ℕ := {d : ℕ | ∃ u ∈ O, ∃ w ∈ O, T.dist u w = d}
  have hd_ne : distSet.Nonempty :=
    ⟨T.dist hOne.some hOne.some, hOne.some, hOne.some_mem, hOne.some, hOne.some_mem, rfl⟩
  have hd_bdd : BddAbove distSet := ⟨M, fun _ ⟨u, hu, w, hw, hduw⟩ ↦ hduw ▸ hObound u hu w hw⟩
  obtain ⟨u₀, hu₀, w₀, hw₀, huw₀⟩ := Nat.sSup_mem hd_ne hd_bdd
  have hD_le : ∀ u ∈ O, ∀ w ∈ O, T.dist u w ≤ sSup distSet :=
    fun u hu w hw ↦ le_csSup hd_bdd ⟨u, hu, w, hw, rfl⟩
  set D := sSup distSet
  have hT := T.isTree
  rcases eq_or_ne D 0 with hD0 | hDpos
  · exact ⟨u₀, fun g ↦ (SerreGraph.dist_eq_zero_iff (T.nonempty_path _ _)).mp
      (Nat.le_zero.mp (hD0 ▸ hD_le _ (hOinv g u₀ hu₀) _ hu₀))⟩
  · rcases Nat.even_or_odd' D with ⟨k, hDk | hDk⟩
    · let C : Set T.V := {m : T.V | ∀ z ∈ O, T.dist m z ≤ k}
      obtain ⟨p, hp, -⟩ := hT.existsUnique_isReduced u₀ w₀
      have hplen : p.length = 2 * k := (hT.isAcyclic.dist_eq_length hp).symm.trans (huw₀.trans hDk)
      obtain ⟨m₀, p₁, p₂, rfl, hl₁, hl₂⟩ := path_split_at p (k := k) (by omega)
      have hm₀ : m₀ ∈ C := fun z hz ↦ by
        rcases dist_from_split hT hp z with h1 | h2
        · have := hD_le u₀ hu₀ z hz; omega
        · have := hD_le w₀ hw₀ z hz; omega
      have hCinv : ∀ g : G, ∀ m ∈ C, g • m ∈ C := fun g m hm z hz ↦ by
        rw [show T.dist (g • m) z = T.dist m (g⁻¹ • z) by
          simpa using (T.dist_smul g⁻¹ (g • m) z).symm]
        exact hm (g⁻¹ • z) (hOinv g⁻¹ z hz)
      have hm_eq_m0 : ∀ m ∈ C, m = m₀ := fun m hm ↦ by
        refine ((SerreGraph.dist_eq_zero_iff (T.nonempty_path _ _)).mp ?_).symm
        rcases dist_from_split hT hp m with h1 | h2
        · have := hm u₀ hu₀; rw [SerreGraph.dist_comm] at this; omega
        · have := hm w₀ hw₀; rw [SerreGraph.dist_comm] at this; omega
      exact ⟨m₀, fun g ↦ hm_eq_m0 (g • m₀) (hCinv g m₀ hm₀)⟩
    · let C : Set T.V := {m : T.V | ∀ z ∈ O, T.dist m z ≤ k + 1}
      obtain ⟨p, hp, -⟩ := hT.existsUnique_isReduced u₀ w₀
      have hplen : p.length = 2 * k + 1 :=
        (hT.isAcyclic.dist_eq_length hp).symm.trans (huw₀.trans hDk)
      obtain ⟨x₀, p₁, p₂, rfl, hl₁, hl₂⟩ := path_split_at p (k := k) (by omega)
      have hx₀ : x₀ ∈ C := fun z hz ↦ by
        rcases dist_from_split hT hp z with h1 | h2
        · have := hD_le u₀ hu₀ z hz; omega
        · have := hD_le w₀ hw₀ z hz; omega
      have hCinv : ∀ g : G, ∀ m ∈ C, g • m ∈ C := fun g m hm z hz ↦ by
        rw [show T.dist (g • m) z = T.dist m (g⁻¹ • z) by
          simpa using (T.dist_smul g⁻¹ (g • m) z).symm]
        exact hm (g⁻¹ • z) (hOinv g⁻¹ z hz)
      refine exists_fixed_of_diam_le_one T hx₀ hCinv fun a ha b hb ↦ ?_
      by_contra hgt
      obtain ⟨q, hq, -⟩ := hT.existsUnique_isReduced a b
      have hqlen : 2 ≤ q.length := by have := hT.isAcyclic.dist_eq_length hq; omega
      obtain ⟨y, e, q', rfl, hq'len⟩ :=
        (Quiver.Path.length_ne_zero_iff_eq_comp q).mp (by omega)
      have hy_le : ∀ z ∈ O, T.dist y z ≤ k := fun z hz ↦ by
        rcases dist_from_split hT hq z with h1 | h2
        · have := ha z hz; rw [Quiver.Path.length_toPath] at h1; omega
        · have := hb z hz; omega
      have htri := SerreGraph.dist_triangle (T.nonempty_path u₀ y) (T.nonempty_path y w₀)
      have hu := hy_le u₀ hu₀; rw [SerreGraph.dist_comm] at hu
      have hw := hy_le w₀ hw₀; omega

/-- Relative form of Property (FW) ⇒ Property (FA): if `H ≤ G` has relative Property (FW), then
`H` is elliptic in every `G`-tree `T : TauCeti.GTree.{u, v} G`. -/
theorem Subgroup.HasRelPropertyFW.isEllipticSubgroup {G : Type w} [Group G] {H : Subgroup G}
    (hH : H.HasRelPropertyFW) (T : TauCeti.GTree.{u, v} G) : T.IsEllipticSubgroup H := by
  let v₀ : T.V := Classical.arbitrary T.V
  obtain ⟨M, hM⟩ :=
    (hH.isTransfixed (T.isCommensurated_dartHalfSpace v₀)).exists_commensuratingLength_le
  let T_H : TauCeti.GTree.{u, v} H :=
    { toSerreGraph := T.toSerreGraph
      isTree := T.isTree
      action := T.action.comp H.subtype
      action_smul_ne_rev := fun h e ↦ T.action_smul_ne_rev h.1 e }
  let O : Set T_H.V := MulAction.orbit H v₀
  have hOne : O.Nonempty := ⟨v₀, MulAction.mem_orbit_self v₀⟩
  have hOinv : ∀ h : H, ∀ x ∈ O, h • x ∈ O := fun h x ⟨k, hk⟩ ↦ by
    refine ⟨h * k, ?_⟩
    change (h * k).1 • v₀ = h.1 • x
    rw [← hk, Subgroup.coe_mul, mul_smul]
    rfl
  have hObound : ∀ u ∈ O, ∀ w ∈ O, T_H.dist u w ≤ M := by
    rintro _ ⟨h₁, rfl⟩ _ ⟨h₂, rfl⟩
    have hd : T.dist (h₁.1 • v₀) (h₂.1 • v₀) = T.dist v₀ ((h₁⁻¹ * h₂).1 • v₀) := by
      simpa [mul_smul] using (T.dist_smul h₁.1⁻¹ (h₁.1 • v₀) (h₂.1 • v₀)).symm
    have hlen := hM (h₁⁻¹ * h₂)
    rw [MulAction.commensuratingLength_subgroup, T.commensuratingLength_dartHalfSpace] at hlen
    change T.dist (h₁.1 • v₀) (h₂.1 • v₀) ≤ M; omega
  obtain ⟨x, hx⟩ := T_H.exists_fixed_vertex_of_bdd_invariant hOne hOinv hObound
  exact TauCeti.GTree.isEllipticSubgroup_iff_forall.mpr ⟨x, fun g hg ↦ hx ⟨g, hg⟩⟩

/-- **Cornulier's Theorem (Property (FW) implies Serre's Property (FA))**: every group `G` with
Property (FW) satisfies Serre's Property (FA) on every `G`-tree `T : TauCeti.GTree.{u, v} G`
across arbitrary universes `u, v, w`. -/
theorem Group.HasPropertyFW.hasPropertyFA {G : Type w} [Group G] (hG : Group.HasPropertyFW G) :
    Group.HasPropertyFA.{u, v} G :=
  Group.hasPropertyFA_iff_isEllipticSubgroup_top.mpr fun T ↦
    Subgroup.HasRelPropertyFW.isEllipticSubgroup hG T

/-- Every finite group satisfies Serre's Property (FA) across all universes `u, v`. -/
theorem Group.hasPropertyFA_of_finite (G : Type w) [Group G] [Finite G] :
    Group.HasPropertyFA.{u, v} G :=
  (Group.hasPropertyFW_of_finite G).hasPropertyFA

end PropertyFWImpliesFA

/-! ### Non-vacuity and separation witnesses on nontrivial carriers -/

section Witnesses

/-- Nontrivial separation witness for Property (FW): `Multiplicative (ZMod 2)` satisfies
Property (FW), whereas `Multiplicative ℤ` fails Property (FW). -/
theorem Group.exists_hasPropertyFW_and_not_hasPropertyFW :
    Group.HasPropertyFW (Multiplicative (ZMod 2)) ∧
      ¬ Group.HasPropertyFW (Multiplicative ℤ) :=
  ⟨Group.hasPropertyFW_of_finite _, Group.not_hasPropertyFW_multiplicative_int⟩

/-- Nontrivial separation witness for Property (PW): `Multiplicative ℤ` satisfies Property (PW),
whereas `ℕ → Multiplicative (ZMod 2)` fails Property (PW). -/
theorem Group.exists_hasPropertyPW_and_not_hasPropertyPW :
    Group.HasPropertyPW (Multiplicative ℤ) ∧
      ¬ Group.HasPropertyPW (ℕ → Multiplicative (ZMod 2)) :=
  ⟨Group.hasPropertyPW_multiplicative_int, Group.not_hasPropertyPW_pi_multiplicative_zmod_two⟩

/-- Nontrivial separation witness for Serre's Property (FA): `Multiplicative (ZMod 2)` satisfies
Property (FA), whereas `Multiplicative ℤ` fails Property (FA). -/
theorem Group.exists_hasPropertyFA_and_not_hasPropertyFA :
    Group.HasPropertyFA.{u, v} (Multiplicative (ZMod 2)) ∧
      ¬ Group.HasPropertyFA.{u, v} (Multiplicative ℤ) :=
  ⟨Group.hasPropertyFA_of_finite _, Group.not_hasPropertyFA_multiplicative_int⟩

end Witnesses

end
