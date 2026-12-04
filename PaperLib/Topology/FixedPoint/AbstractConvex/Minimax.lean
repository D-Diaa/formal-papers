module

public import PaperLib.Topology.FixedPoint.AbstractConvex.KKM
public import PaperLib.Topology.FixedPoint.AbstractConvex.Regularity

/-!
# Park's Minimax Inequalities on Abstract Convex Spaces

This module develops Sehie Park's general minimax inequalities on abstract convex spaces
$(X; \Gamma)$ satisfying the partial KKM principle without any Hausdorff (`T2Space`) separation
assumption, together with compact corollaries for unionly open-valued correspondences and
correspondence-level generally lower semicontinuous ($\mathrm{g.l.s.c.}$) $\Gamma$-quasiconcave
bifunctions, a concrete Ky Fan minimax existence theorem on $[0, 1]$, and sharpness witnesses on
$\mathbb{R}$ and $[0, 1]$. All results are proved under standard Lean axioms.

## Main results

- `PaperLib.Topology.AbstractConvexSpace.park_minimax_intersectionally_of_compact_subset`,
  `PaperLib.Topology.AbstractConvexSpace.park_minimax_intersectionally_of_coercive`,
  `PaperLib.Topology.AbstractConvexSpace.park_minimax_intersectionally_of_coercive_of_isClosed`,
  `PaperLib.Topology.AbstractConvexSpace.park_minimax_intersectionally`,
  `PaperLib.Topology.AbstractConvexSpace.park_minimax_transfer`,
  `PaperLib.Topology.AbstractConvexSpace.park_minimax_iInf_iSup_le`,
  `PaperLib.Topology.AbstractConvexSpace.nonempty_inter_biInter_closure_of_isCompact_isClosed`:
  Park's minimax inequalities for intersectionally closed-valued and transfer closed-valued
  sublevel correspondences under compact-dominating or coercive hypotheses.
- `PaperLib.Topology.AbstractConvexSpace.park_minimax_compact_unionlyOpen_ereal`,
`PaperLib.Topology.AbstractConvexSpace.park_minimax_compact_unionlyOpen_iInf_iSup_le_ereal_of_ereal`
  (extended-real $\inf$-$\sup$ form),
  `PaperLib.Topology.AbstractConvexSpace.park_minimax_compact_unionlyOpen`,
  `PaperLib.Topology.AbstractConvexSpace.park_minimax_compact_unionlyOpen_iInf_iSup_le_ereal`,
  `PaperLib.Topology.AbstractConvexSpace.park_minimax_compact_unionlyOpen_iInf_iSup_le`:
  compact unionly-open minimax existence and extended/guarded real $\inf$-$\sup$ inequalities.
- `PaperLib.Topology.AbstractConvexSpace.park_minimax_compact_glsc_quasiconcave_exists_ereal`,
  `PaperLib.Topology.AbstractConvexSpace.park_minimax_compact_glsc_quasiconcave_of_ereal`,
  `PaperLib.Topology.AbstractConvexSpace.park_minimax_compact_glsc_quasiconcave_exists`,
  `PaperLib.Topology.AbstractConvexSpace.park_minimax_compact_glsc_quasiconcave_ereal`,
  `PaperLib.Topology.AbstractConvexSpace.park_minimax_compact_glsc_quasiconcave`:
  compact $\mathrm{g.l.s.c.}$--quasiconcave minimax existence and extended/guarded real
  $\inf$-$\sup$ inequalities.
- `PaperLib.Topology.AbstractConvexSpace.exists_forall_le_Icc_zero_one_continuous`,
  `PaperLib.Topology.AbstractConvexSpace.not_park_minimax_real_noncompact`,
  `PaperLib.Topology.AbstractConvexSpace.not_park_minimax_Icc_zero_one_not_glsc`:
  concrete Ky Fan existence on $[0, 1]$ and sharpness witnesses for non-compactness on $\mathbb{R}$
  and non-$\mathrm{g.l.s.c.}$ bifunctions on $[0, 1]$.

## References

- Sehie Park, *Elements of the KKM theory on abstract convex spaces*, J. Korean Math. Soc.
  45 (2008), no. 1, 1–27, doi:10.4134/jkms.2008.45.1.001.
- Sehie Park, *The KKM principle in abstract convex spaces: Equivalent formulations and
  applications*, Nonlinear Analysis (2010), doi:10.1016/j.na.2010.04.029.
- Dinh The Luc, Ebrahim Sarabi, and Antoine Soubeyran, *Existence of solutions in variational
  relation problems without convexity*, J. Math. Anal. Appl. 364 (2010), no. 2, 544–555,
  doi:10.1016/j.jmaa.2009.10.040.
- Andrzej Granas and James Dugundji, *Fixed Point Theory*, Springer Monographs in Mathematics,
  Springer-Verlag, New York, 2003, doi:10.1007/978-0-387-21593-8.
- Ivan Singer, *Abstract Convex Analysis*, Wiley, 1997.

## Tags

abstract convex space, minimax inequality, Ky Fan inequality, KKM principle, fixed point theory
-/

public section

namespace PaperLib.Topology

open Set

namespace AbstractConvexSpace

/-! ### Helper Lemmas -/

private lemma isKKMMap_sublevel_of_hull {X : Type*} (S : AbstractConvexSpace X X)
    {f g : X → X → EReal} {γ : EReal}
    (hdiag : ∀ x, g x x ≤ γ)
    (hhull : ∀ x, S.gammaHull {y | γ < f x y} ⊆ {y | γ < g x y}) :
    S.IsKKMMap fun y ↦ {x | f x y ≤ γ} := by
  rw [isKKMMap_iff]
  intro A _ x hx
  by_contra hxnot
  have hA_gt : (A : Set X) ⊆ {y | γ < f x y} := by
    intro y hyA
    have hy : ¬ f x y ≤ γ := fun hxy ↦ hxnot (Set.mem_biUnion hyA hxy)
    exact lt_of_not_ge hy
  have hxg : x ∈ {y | γ < g x y} := hhull x (S.gamma_subset_gammaHull hA_gt hx)
  exact not_lt_of_ge (hdiag x) hxg

private lemma nonempty_inter_iInter_closure_of_fip {X : Type*} [TopologicalSpace X]
    {F : X → Set X} {K : Set X} (hKne : K.Nonempty) (hKcomp : _root_.IsCompact K)
    (hfipK : ∀ N : Finset X, N.Nonempty → (K ∩ ⋂ y ∈ N, closure (F y)).Nonempty) :
    (K ∩ ⋂ y, closure (F y)).Nonempty := by
  refine hKcomp.inter_iInter_nonempty (fun y ↦ closure (F y)) (fun _ ↦ isClosed_closure) fun N ↦ ?_
  rcases N.eq_empty_or_nonempty with rfl | hNne
  · simpa using hKne
  · exact hfipK N hNne

private lemma nonempty_inter_iInter_closure_of_compact_subset {X : Type*} [TopologicalSpace X]
    (S : AbstractConvexSpace X X) [hS : S.HasPartialKKM]
    {f g : X → X → EReal} {γ : EReal}
    (hdiag : ∀ x, g x x ≤ γ)
    (hhull : ∀ x, S.gammaHull {y | γ < f x y} ⊆ {y | γ < g x y})
    {K : Set X} (hKne : K.Nonempty) (hKcomp : _root_.IsCompact K)
    {M : Finset X} (hMne : M.Nonempty)
    (hMK : (⋂ y ∈ M, closure {x | f x y ≤ γ}) ⊆ K) :
    (K ∩ ⋂ y, closure {x | f x y ≤ γ}).Nonempty := by
  classical
  have hKKM : S.IsKKMMap fun y ↦ {x | f x y ≤ γ} :=
    isKKMMap_sublevel_of_hull S hdiag hhull
  refine nonempty_inter_iInter_closure_of_fip hKne hKcomp fun N _ ↦ ?_
  have hMNne : (M ∪ N).Nonempty := hMne.mono Finset.subset_union_left
  obtain ⟨x, hx⟩ := hS.fip_closure hKKM hMNne
  refine ⟨x, hMK (Set.mem_iInter₂.mpr fun y hyM ↦ ?_), Set.mem_iInter₂.mpr fun y hyN ↦ ?_⟩
  · exact Set.mem_iInter₂.mp hx y (Finset.mem_union_left N hyM)
  · exact Set.mem_iInter₂.mp hx y (Finset.mem_union_right M hyN)

private lemma nonempty_inter_iInter_closure_of_coercive {X : Type*} [TopologicalSpace X]
    {f : X → X → EReal} {γ : EReal}
    {K : Set X} (hKne : K.Nonempty) (hKcomp : _root_.IsCompact K)
    (hcoer : ∀ N : Finset X, N.Nonempty →
      ∃ X' L_N : Set X, (N : Set X) ⊆ X' ∧ _root_.IsCompact L_N ∧
        (L_N ∩ ⋂ y ∈ X', closure {x | f x y ≤ γ}).Nonempty ∧
        (L_N ∩ ⋂ y ∈ X', closure {x | f x y ≤ γ}) ⊆ K) :
    (K ∩ ⋂ y, closure {x | f x y ≤ γ}).Nonempty := by
  refine nonempty_inter_iInter_closure_of_fip hKne hKcomp fun N hNne ↦ ?_
  obtain ⟨X', L_N, hNX', _, ⟨x, hxL, hxX'⟩, hsubK⟩ := hcoer N hNne
  refine ⟨x, hsubK ⟨hxL, hxX'⟩, Set.mem_iInter₂.mpr fun y hyN ↦ ?_⟩
  exact Set.mem_iInter₂.mp hxX' y (hNX' hyN)

private lemma nonempty_inter_iInter_closure_of_cases {X : Type*} [TopologicalSpace X]
    (S : AbstractConvexSpace X X) [S.HasPartialKKM]
    {f g : X → X → EReal} {γ : EReal}
    (hdiag : ∀ x, g x x ≤ γ)
    (hhull : ∀ x, S.gammaHull {y | γ < f x y} ⊆ {y | γ < g x y})
    {K : Set X} (hKne : K.Nonempty) (hKcomp : _root_.IsCompact K)
    (hK : (∃ M : Finset X, M.Nonempty ∧ (⋂ y ∈ M, closure {x | f x y ≤ γ}) ⊆ K) ∨
      (∀ N : Finset X, N.Nonempty →
        ∃ X' L_N : Set X, (N : Set X) ⊆ X' ∧ _root_.IsCompact L_N ∧
          S.IsGammaConvexRel L_N X' ∧
          (L_N ∩ ⋂ y ∈ X', closure {x | f x y ≤ γ}).Nonempty ∧
          (L_N ∩ ⋂ y ∈ X', closure {x | f x y ≤ γ}) ⊆ K)) :
    (K ∩ ⋂ y, closure {x | f x y ≤ γ}).Nonempty := by
  rcases hK with ⟨M, hMne, hMK⟩ | hcoer
  · exact nonempty_inter_iInter_closure_of_compact_subset S hdiag hhull hKne hKcomp hMne hMK
  · refine nonempty_inter_iInter_closure_of_coercive hKne hKcomp fun N hNne ↦ ?_
    obtain ⟨X', L_N, hNX', hLcomp, _, hne, hsub⟩ := hcoer N hNne
    exact ⟨X', L_N, hNX', hLcomp, hne, hsub⟩

private lemma exists_forall_le_of_intersectionallyClosedValued {X : Type*} [TopologicalSpace X]
    {f : X → X → EReal} {γ : EReal}
    (hinter : IntersectionallyClosedValued fun y ↦ {x | f x y ≤ γ})
    (hne : (⋂ y, closure {x | f x y ≤ γ}).Nonempty) :
    ∃ x₀ : X, ∀ y, f x₀ y ≤ γ := by
  have hcl_ne : (closure (⋂ y, {x | f x y ≤ γ})).Nonempty := by
    rw [← intersectionallyClosedValued_iff.mp hinter]
    exact hne
  have hinter_ne : (⋂ y, {x | f x y ≤ γ}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, closure_empty] at hcl_ne
    exact Set.not_nonempty_empty hcl_ne
  rcases hinter_ne with ⟨x₀, hx₀⟩
  exact ⟨x₀, fun y ↦ Set.mem_iInter.mp hx₀ y⟩

private lemma coe_sSup_range_eq_iSup {X : Type*} [Nonempty X] (h : X → ℝ)
    (hbdd : BddAbove (Set.range h)) :
    ((sSup (Set.range h) : ℝ) : EReal) = ⨆ x, (h x : EReal) := by
  refine le_antisymm ?_ (iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr
    (le_csSup hbdd (Set.mem_range_self x)))
  generalize hu : (⨆ x, (h x : EReal)) = u
  induction u using EReal.rec with
  | bot =>
    exfalso
    let x₀ : X := Classical.arbitrary X
    have hle : (h x₀ : EReal) ≤ ⊥ := hu ▸ le_iSup (fun x ↦ (h x : EReal)) x₀
    exact (EReal.bot_lt_coe (h x₀)).not_ge hle
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    refine csSup_le (Set.range_nonempty h) ?_
    rintro _ ⟨x, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hu ▸ le_iSup (fun z ↦ (h z : EReal)) x)
  | top => exact le_top

private lemma iSup_coe_eq_top_of_not_bddAbove {X : Type*} [Nonempty X] (h : X → ℝ)
    (hnb : ¬ BddAbove (Set.range h)) :
    (⨆ x, (h x : EReal)) = ⊤ := by
  by_contra hne
  have hlt : (⨆ x, (h x : EReal)) < ⊤ := lt_top_iff_ne_top.mpr hne
  generalize hu : (⨆ x, (h x : EReal)) = u at hlt
  induction u using EReal.rec with
  | bot =>
    let x₀ : X := Classical.arbitrary X
    have hle : (h x₀ : EReal) ≤ ⊥ := hu ▸ le_iSup (fun x ↦ (h x : EReal)) x₀
    exact (EReal.bot_lt_coe (h x₀)).not_ge hle
  | coe r =>
    apply hnb
    refine ⟨r, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hu ▸ le_iSup (fun z ↦ (h z : EReal)) x)
  | top => exact lt_irrefl (⊤ : EReal) hlt

/-! ### Park's Minimax Inequality on General Abstract Convex Spaces -/

section ParkMinimax

/-- **Park's minimax inequality** (compact-dominating case, intersectionally closed-valued):
on an arbitrary topological abstract convex space $(X; \Gamma)$ satisfying the partial KKM principle
(with no Hausdorff assumption), if $g(x, x) \le \gamma$, $y \mapsto \{x \mid f(x, y) \le \gamma\}$
is intersectionally closed-valued,
$\mathrm{co}_\Gamma \{y \mid \gamma < f(x, y)\} \subseteq \{y \mid \gamma < g(x, y)\}$, and
$\bigcap_{y \in M} \overline{\{x \mid f(x, y) \le \gamma\}} \subseteq K$ for some nonempty finite
$M$ and nonempty compact $K$, then there exists $x_0 \in K$ satisfying $f(x_0, y) \le \gamma$ for
all $y \in X$. -/
theorem park_minimax_intersectionally_of_compact_subset {X : Type*} [TopologicalSpace X]
    (S : AbstractConvexSpace X X) [S.HasPartialKKM]
    {f g : X → X → EReal} {γ : EReal}
    (hdiag : ∀ x, g x x ≤ γ)
    (hinter : IntersectionallyClosedValued fun y ↦ {x | f x y ≤ γ})
    (hhull : ∀ x, S.gammaHull {y | γ < f x y} ⊆ {y | γ < g x y})
    {K : Set X} (hKne : K.Nonempty) (hKcomp : _root_.IsCompact K)
    {M : Finset X} (hMne : M.Nonempty)
    (hMK : (⋂ y ∈ M, closure {x | f x y ≤ γ}) ⊆ K) :
    ∃ x₀ ∈ K, ∀ y, f x₀ y ≤ γ := by
  obtain ⟨_, _, hxcl⟩ :=
    nonempty_inter_iInter_closure_of_compact_subset S hdiag hhull hKne hKcomp hMne hMK
  obtain ⟨x₀, hx₀⟩ :=
    exists_forall_le_of_intersectionallyClosedValued hinter ⟨_, hxcl⟩
  have hx₀K : x₀ ∈ K := hMK (Set.mem_iInter₂.mpr fun y _ ↦ subset_closure (hx₀ y))
  exact ⟨x₀, hx₀K, hx₀⟩

/-- **Park's minimax inequality** (coercive case with explicit nonemptiness, intersectionally
closed-valued): if $y \mapsto \{x \mid f(x, y) \le \gamma\}$ is intersectionally closed-valued and
for every nonempty finite $N \subseteq X$ there exist $X' \supseteq N$ and a compact subset $L_N$
that is $\Gamma$-convex relative to $X'$ with
$\emptyset \neq L_N \cap \bigcap_{y \in X'} \overline{\{x \mid f(x, y) \le \gamma\}} \subseteq K$
for a fixed nonempty compact $K$, then there exists $x_0 \in X$ such that $f(x_0, y) \le \gamma$
for all $y \in X$. -/
theorem park_minimax_intersectionally_of_coercive {X : Type*} [TopologicalSpace X]
    (S : AbstractConvexSpace X X) {f : X → X → EReal} {γ : EReal}
    (hinter : IntersectionallyClosedValued fun y ↦ {x | f x y ≤ γ})
    {K : Set X} (hKne : K.Nonempty) (hKcomp : _root_.IsCompact K)
    (hcoer : ∀ N : Finset X, N.Nonempty →
      ∃ X' L_N : Set X, (N : Set X) ⊆ X' ∧ _root_.IsCompact L_N ∧
        S.IsGammaConvexRel L_N X' ∧
        (L_N ∩ ⋂ y ∈ X', closure {x | f x y ≤ γ}).Nonempty ∧
        (L_N ∩ ⋂ y ∈ X', closure {x | f x y ≤ γ}) ⊆ K) :
    ∃ x₀ : X, ∀ y, f x₀ y ≤ γ := by
  obtain ⟨_, _, hxcl⟩ := nonempty_inter_iInter_closure_of_coercive hKne hKcomp fun N hNne ↦ by
    obtain ⟨X', L_N, hNX', hLcomp, _, hne, hsub⟩ := hcoer N hNne
    exact ⟨X', L_N, hNX', hLcomp, hne, hsub⟩
  exact exists_forall_le_of_intersectionallyClosedValued hinter ⟨_, hxcl⟩

/-- Auxiliary coercivity bridge for closed $\Gamma$-convex subspaces: when $L \subseteq X$ is
compact, closed in $X$, and $\Gamma$-convex relative to $X' \subseteq X$, the partial KKM principle
on the subspace $(L, X'; \Gamma')$ automatically guarantees nonemptiness of
$L \cap \bigcap_{y \in X'} \overline{\{x \mid f(x, y) \le \gamma\}}$. -/
theorem nonempty_inter_biInter_closure_of_isCompact_isClosed {X : Type*} [TopologicalSpace X]
    (S : AbstractConvexSpace X X) [hS : S.HasPartialKKM]
    {f g : X → X → EReal} {γ : EReal}
    (hdiag : ∀ x, g x x ≤ γ)
    (hhull : ∀ x, S.gammaHull {y | γ < f x y} ⊆ {y | γ < g x y})
    {L X' : Set X} (hLcomp : _root_.IsCompact L) (hLclosed : IsClosed L)
    (hLX' : S.IsGammaConvexRel L X') :
    (L ∩ ⋂ y ∈ X', closure {x | f x y ≤ γ}).Nonempty := by
  classical
  have hKKM : S.IsKKMMap fun y ↦ {x | f x y ≤ γ} :=
    isKKMMap_sublevel_of_hull S hdiag hhull
  have hSsub : (S.subspace hLX').HasPartialKKM :=
    hasPartialKKM_subspace_of_isClosed hLX' hLclosed hS
  let F' : X' → Set L := fun y ↦ ((↑) : L → X) ⁻¹' closure {x | f x y.1 ≤ γ}
  have hF'closed : ∀ y, IsClosed (F' y) := fun _ ↦
    isClosed_closure.preimage continuous_subtype_val
  have hF'KKM : (S.subspace hLX').IsKKMMap F' := by
    rw [isKKMMap_iff]
    intro A hA x hx
    rw [gamma_subspace] at hx
    have hcov := (isKKMMap_iff.mp hKKM.closure) (A.map (Function.Embedding.subtype _)) hA.map hx
    rcases Set.mem_iUnion₂.mp hcov with ⟨y, hyA, hxy⟩
    rcases Finset.mem_map.mp hyA with ⟨y', hy'A, rfl⟩
    exact Set.mem_biUnion hy'A hxy
  have : CompactSpace L := isCompact_iff_compactSpace.mp hLcomp
  have hLne : L.Nonempty := (isGammaConvexRel_iff.mp hLX').2.1
  have : Nonempty X' := (isGammaConvexRel_iff.mp hLX').1.to_subtype
  have hfip : ∀ t : Finset X', (⋂ y ∈ t, F' y).Nonempty := by
    intro t
    rcases t.eq_empty_or_nonempty with rfl | htne
    · rcases hLne with ⟨x₀, hx₀L⟩
      exact ⟨⟨x₀, hx₀L⟩, by simp⟩
    · exact hSsub.fip_of_isClosed_isKKMMap F' hF'closed hF'KKM t htne
  obtain ⟨⟨x₀, hx₀L⟩, hx₀inter⟩ := CompactSpace.iInter_nonempty hF'closed hfip
  refine ⟨x₀, hx₀L, Set.mem_iInter₂.mpr fun y hyX' ↦ ?_⟩
  exact Set.mem_iInter.mp hx₀inter ⟨y, hyX'⟩

/-- **Park's minimax inequality** (coercive case with closed $\Gamma$-convex sets, intersectionally
closed-valued): on an abstract convex space $(X; \Gamma)$ satisfying the partial KKM principle, if
$g(x, x) \le \gamma$, $y \mapsto \{x \mid f(x, y) \le \gamma\}$ is intersectionally closed-valued,
$\mathrm{co}_\Gamma \{y \mid \gamma < f(x, y)\} \subseteq \{y \mid \gamma < g(x, y)\}$, and for
every nonempty finite $N \subseteq X$ there exist $X' \supseteq N$ and a compact closed subset
$L_N$ that is $\Gamma$-convex relative to $X'$ with
$L_N \cap \bigcap_{y \in X'} \overline{\{x \mid f(x, y) \le \gamma\}} \subseteq K$ for a fixed
nonempty compact $K$, then there exists $x_0 \in X$ such that $f(x_0, y) \le \gamma$ for all
$y \in X$. -/
theorem park_minimax_intersectionally_of_coercive_of_isClosed {X : Type*} [TopologicalSpace X]
    (S : AbstractConvexSpace X X) [S.HasPartialKKM]
    {f g : X → X → EReal} {γ : EReal}
    (hdiag : ∀ x, g x x ≤ γ)
    (hinter : IntersectionallyClosedValued fun y ↦ {x | f x y ≤ γ})
    (hhull : ∀ x, S.gammaHull {y | γ < f x y} ⊆ {y | γ < g x y})
    {K : Set X} (hKne : K.Nonempty) (hKcomp : _root_.IsCompact K)
    (hcoer : ∀ N : Finset X, N.Nonempty →
      ∃ X' L_N : Set X, (N : Set X) ⊆ X' ∧ _root_.IsCompact L_N ∧ IsClosed L_N ∧
        S.IsGammaConvexRel L_N X' ∧
        (L_N ∩ ⋂ y ∈ X', closure {x | f x y ≤ γ}) ⊆ K) :
    ∃ x₀ : X, ∀ y, f x₀ y ≤ γ := by
  refine S.park_minimax_intersectionally_of_coercive hinter hKne hKcomp fun N hNne ↦ ?_
  obtain ⟨X', L_N, hNX', hLcomp, hLclosed, hLX', hsub⟩ := hcoer N hNne
  refine ⟨X', L_N, hNX', hLcomp, hLX', ?_, hsub⟩
  exact nonempty_inter_biInter_closure_of_isCompact_isClosed S hdiag hhull hLcomp hLclosed hLX'

/-- **Park's minimax inequality** (combined compact-dominating or coercive form, intersectionally
closed-valued): assuming `hdiag`, `hinter`, `hhull`, and either the compact-dominating hypothesis or
the coercive hypothesis relative to a nonempty compact set $K$, there exists $x_0 \in X$ such that
$f(x_0, y) \le \gamma$ for all $y \in X$. -/
theorem park_minimax_intersectionally {X : Type*} [TopologicalSpace X]
    (S : AbstractConvexSpace X X) [S.HasPartialKKM]
    {f g : X → X → EReal} {γ : EReal}
    (hdiag : ∀ x, g x x ≤ γ)
    (hinter : IntersectionallyClosedValued fun y ↦ {x | f x y ≤ γ})
    (hhull : ∀ x, S.gammaHull {y | γ < f x y} ⊆ {y | γ < g x y})
    {K : Set X} (hKne : K.Nonempty) (hKcomp : _root_.IsCompact K)
    (hK : (∃ M : Finset X, M.Nonempty ∧ (⋂ y ∈ M, closure {x | f x y ≤ γ}) ⊆ K) ∨
      (∀ N : Finset X, N.Nonempty →
        ∃ X' L_N : Set X, (N : Set X) ⊆ X' ∧ _root_.IsCompact L_N ∧
          S.IsGammaConvexRel L_N X' ∧
          (L_N ∩ ⋂ y ∈ X', closure {x | f x y ≤ γ}).Nonempty ∧
          (L_N ∩ ⋂ y ∈ X', closure {x | f x y ≤ γ}) ⊆ K)) :
    ∃ x₀ : X, ∀ y, f x₀ y ≤ γ := by
  obtain ⟨_, _, hxcl⟩ :=
    nonempty_inter_iInter_closure_of_cases S hdiag hhull hKne hKcomp hK
  exact exists_forall_le_of_intersectionallyClosedValued hinter ⟨_, hxcl⟩

/-- **Park's minimax inequality** (transfer closed-valued form): when the sublevel correspondence
$y \mapsto \{x \mid f(x, y) \le \gamma\}$ is transfer closed-valued, either the compact-dominating
hypothesis or the coercive hypothesis relative to $K$ yields a witness $x_0 \in K$ satisfying
$f(x_0, y) \le \gamma$ for all $y \in X$. -/
theorem park_minimax_transfer {X : Type*} [TopologicalSpace X]
    (S : AbstractConvexSpace X X) [S.HasPartialKKM]
    {f g : X → X → EReal} {γ : EReal}
    (hdiag : ∀ x, g x x ≤ γ)
    (htrans : TransferClosedValued fun y ↦ {x | f x y ≤ γ})
    (hhull : ∀ x, S.gammaHull {y | γ < f x y} ⊆ {y | γ < g x y})
    {K : Set X} (hKne : K.Nonempty) (hKcomp : _root_.IsCompact K)
    (hK : (∃ M : Finset X, M.Nonempty ∧ (⋂ y ∈ M, closure {x | f x y ≤ γ}) ⊆ K) ∨
      (∀ N : Finset X, N.Nonempty →
        ∃ X' L_N : Set X, (N : Set X) ⊆ X' ∧ _root_.IsCompact L_N ∧
          S.IsGammaConvexRel L_N X' ∧
          (L_N ∩ ⋂ y ∈ X', closure {x | f x y ≤ γ}).Nonempty ∧
          (L_N ∩ ⋂ y ∈ X', closure {x | f x y ≤ γ}) ⊆ K)) :
    ∃ x₀ ∈ K, ∀ y, f x₀ y ≤ γ := by
  obtain ⟨x₀, hx₀K, hx₀cl⟩ :=
    nonempty_inter_iInter_closure_of_cases S hdiag hhull hKne hKcomp hK
  rw [transferClosedValued_iff.mp htrans] at hx₀cl
  exact ⟨x₀, hx₀K, fun y ↦ Set.mem_iInter.mp hx₀cl y⟩

/-- **Park's minimax inequality** ($\inf$-$\sup$ form in `EReal`): specializing
$\gamma = \sup_{x \in X} g(x, x)$ under intersectional closedness, hull inclusion, and the combined
compact-dominating or coercive hypothesis at $\gamma$, we obtain
$\inf_{x \in X} \sup_{y \in X} f(x, y) \le \sup_{x \in X} g(x, x)$. -/
theorem park_minimax_iInf_iSup_le {X : Type*} [TopologicalSpace X]
    (S : AbstractConvexSpace X X) [S.HasPartialKKM]
    {f g : X → X → EReal}
    (hinter : IntersectionallyClosedValued fun y ↦ {x | f x y ≤ ⨆ z, g z z})
    (hhull : ∀ x, S.gammaHull {y | (⨆ z, g z z) < f x y} ⊆ {y | (⨆ z, g z z) < g x y})
    {K : Set X} (hKne : K.Nonempty) (hKcomp : _root_.IsCompact K)
    (hK : (∃ M : Finset X, M.Nonempty ∧
          (⋂ y ∈ M, closure {x | f x y ≤ ⨆ z, g z z}) ⊆ K) ∨
      (∀ N : Finset X, N.Nonempty →
        ∃ X' L_N : Set X, (N : Set X) ⊆ X' ∧ _root_.IsCompact L_N ∧
          S.IsGammaConvexRel L_N X' ∧
          (L_N ∩ ⋂ y ∈ X', closure {x | f x y ≤ ⨆ z, g z z}).Nonempty ∧
          (L_N ∩ ⋂ y ∈ X', closure {x | f x y ≤ ⨆ z, g z z}) ⊆ K)) :
    (⨅ x, ⨆ y, f x y) ≤ ⨆ x, g x x := by
  obtain ⟨x₀, hx₀⟩ := S.park_minimax_intersectionally
    (fun x ↦ le_iSup (fun z ↦ g z z) x) hinter hhull hKne hKcomp hK
  exact (iInf_le (fun x ↦ ⨆ y, f x y) x₀).trans (iSup_le fun y ↦ hx₀ y)

end ParkMinimax

/-! ### Compact Corollaries -/

section CompactCorollaries

/-- **Compact unionly-open minimax existence in `EReal`**: on a compact abstract convex space
$(X; \Gamma)$ satisfying the partial KKM principle, if $f, g : X \times X \to \overline{\mathbb{R}}$
satisfy $f(x, y) \le g(x, y)$, $g(x, x) \le \gamma$, $y \mapsto \{x \mid \gamma < f(x, y)\}$ is
unionly open-valued, and $\{y \mid \gamma < g(x, y)\}$ is $\Gamma$-convex for every $x \in X$,
then there exists $x_0 \in X$ such that $f(x_0, y) \le \gamma$ for all $y \in X$. -/
theorem park_minimax_compact_unionlyOpen_ereal {X : Type*} [TopologicalSpace X] [Nonempty X]
    (S : AbstractConvexSpace X X) [S.HasPartialKKM] (hcomp : S.IsCompact)
    {f g : X → X → EReal} {γ : EReal}
    (hle : ∀ x y, f x y ≤ g x y)
    (hdiag : ∀ x, g x x ≤ γ)
    (hopen : UnionlyOpenValued fun y ↦ {x | γ < f x y})
    (hconv : ∀ x, S.IsGammaConvex {y | γ < g x y}) :
    ∃ x₀ : X, ∀ y, f x₀ y ≤ γ := by
  have hinter : IntersectionallyClosedValued fun y ↦ {x | f x y ≤ γ} := by
    have heq : (fun y ↦ {x | f x y ≤ γ}) = fun y ↦ ({x | γ < f x y})ᶜ := by
      ext y x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    rw [heq]
    exact intersectionallyClosedValued_compl_iff.mpr hopen
  have hhull : ∀ x, S.gammaHull {y | γ < f x y} ⊆ {y | γ < g x y} := fun x ↦ by
    have hsub : {y | γ < f x y} ⊆ {y | γ < g x y} := fun y hy ↦ lt_of_lt_of_le hy (hle x y)
    exact (S.gammaHull_mono hsub).trans (isGammaConvex_iff.mp (hconv x))
  have : CompactSpace X := isCompact_iff.mp hcomp
  let y₀ : X := Classical.arbitrary X
  obtain ⟨x₀, -, hx₀⟩ := S.park_minimax_intersectionally_of_compact_subset hdiag hinter hhull
    Set.univ_nonempty isCompact_univ (Finset.singleton_nonempty y₀) (Set.subset_univ _)
  exact ⟨x₀, hx₀⟩

/-- **Compact unionly-open minimax inequality for `EReal` bifunctions**: assuming $f \le g$ and
the unionly-open / $\Gamma$-convexity hypotheses at $\gamma^* := \sup_{x \in X} g(x, x)$ in
`EReal`, we obtain $\inf_{x \in X} \sup_{y \in X} f(x, y) \le \sup_{x \in X} g(x, x)$
unconditionally (including when $\gamma^* = \top$). -/
theorem park_minimax_compact_unionlyOpen_iInf_iSup_le_ereal_of_ereal {X : Type*}
    [TopologicalSpace X] [Nonempty X] (S : AbstractConvexSpace X X) [S.HasPartialKKM]
    (hcomp : S.IsCompact) {f g : X → X → EReal}
    (hle : ∀ x y, f x y ≤ g x y)
    (hopen : UnionlyOpenValued fun y ↦ {x | (⨆ z, g z z) < f x y})
    (hconv : ∀ x, S.IsGammaConvex {y | (⨆ z, g z z) < g x y}) :
    (⨅ x, ⨆ y, f x y) ≤ ⨆ x, g x x := by
  obtain ⟨x₀, hx₀⟩ := S.park_minimax_compact_unionlyOpen_ereal hcomp hle
    (fun x ↦ le_iSup (fun z ↦ g z z) x) hopen hconv
  exact (iInf_le (fun x ↦ ⨆ y, f x y) x₀).trans (iSup_le hx₀)

/-- **Compact unionly-open minimax existence**: on a compact abstract convex space $(X; \Gamma)$
satisfying the partial KKM principle, if $f(x, y) \le g(x, y)$, $g(x, x) \le \gamma$,
$y \mapsto \{x \mid \gamma < f(x, y)\}$ is unionly open-valued, and $\{y \mid \gamma < g(x, y)\}$
is $\Gamma$-convex for every $x \in X$, then there exists $x_0 \in X$ such that
$f(x_0, y) \le \gamma$ for all $y \in X$. -/
theorem park_minimax_compact_unionlyOpen {X : Type*} [TopologicalSpace X] [Nonempty X]
    (S : AbstractConvexSpace X X) [S.HasPartialKKM] (hcomp : S.IsCompact)
    {f g : X → X → ℝ} {γ : ℝ}
    (hle : ∀ x y, f x y ≤ g x y)
    (hdiag : ∀ x, g x x ≤ γ)
    (hopen : UnionlyOpenValued fun y ↦ {x | γ < f x y})
    (hconv : ∀ x, S.IsGammaConvex {y | γ < g x y}) :
    ∃ x₀ : X, ∀ y, f x₀ y ≤ γ := by
  have hleE : ∀ x y, (f x y : EReal) ≤ (g x y : EReal) := fun x y ↦
    EReal.coe_le_coe_iff.mpr (hle x y)
  have hdiagE : ∀ x, (g x x : EReal) ≤ (γ : EReal) := fun x ↦
    EReal.coe_le_coe_iff.mpr (hdiag x)
  have hopenE : UnionlyOpenValued fun y ↦ {x | (γ : EReal) < (f x y : EReal)} := by
    have heq : (fun y ↦ {x | (γ : EReal) < (f x y : EReal)}) = fun y ↦ {x | γ < f x y} := by
      ext y x
      simp [EReal.coe_lt_coe_iff]
    rwa [heq]
  have hconvE : ∀ x, S.IsGammaConvex {y | (γ : EReal) < (g x y : EReal)} := fun x ↦ by
    have heq : {y | (γ : EReal) < (g x y : EReal)} = {y | γ < g x y} := by
      ext y
      simp [EReal.coe_lt_coe_iff]
    rw [heq]
    exact hconv x
  obtain ⟨x₀, hx₀⟩ := S.park_minimax_compact_unionlyOpen_ereal hcomp hleE hdiagE hopenE hconvE
  exact ⟨x₀, fun y ↦ EReal.coe_le_coe_iff.mp (hx₀ y)⟩

/-- **Compact unionly-open minimax inequality in `EReal`**: assuming `f ≤ g`,
`BddAbove (Set.range fun x ↦ g x x)`, and the unionly-open / $\Gamma$-convexity hypotheses at
$\gamma := \sup_{x \in X} g(x, x)$, we obtain
$\inf_{x \in X} \sup_{y \in X} f(x, y) \le \sup_{x \in X} g(x, x)$ in `EReal`. -/
theorem park_minimax_compact_unionlyOpen_iInf_iSup_le_ereal {X : Type*} [TopologicalSpace X]
    [Nonempty X] (S : AbstractConvexSpace X X) [S.HasPartialKKM] (hcomp : S.IsCompact)
    {f g : X → X → ℝ}
    (hle : ∀ x y, f x y ≤ g x y)
    (hbdd : BddAbove (Set.range fun x ↦ g x x))
    (hopen : UnionlyOpenValued fun y ↦ {x | sSup (Set.range fun z ↦ g z z) < f x y})
    (hconv : ∀ x, S.IsGammaConvex {y | sSup (Set.range fun z ↦ g z z) < g x y}) :
    (⨅ x, ⨆ y, (f x y : EReal)) ≤ ⨆ x, (g x x : EReal) := by
  have hdiag : ∀ x, g x x ≤ sSup (Set.range fun z ↦ g z z) := fun x ↦
    le_csSup hbdd (Set.mem_range_self x)
  obtain ⟨x₀, hx₀⟩ := S.park_minimax_compact_unionlyOpen hcomp hle hdiag hopen hconv
  have hle_sup : (⨅ x, ⨆ y, (f x y : EReal)) ≤ ((sSup (Set.range fun z ↦ g z z) : ℝ) : EReal) :=
    (iInf_le (fun x ↦ ⨆ y, (f x y : EReal)) x₀).trans
      (iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr (hx₀ y))
  rwa [coe_sSup_range_eq_iSup (fun z ↦ g z z) hbdd] at hle_sup

/-- **Compact unionly-open minimax inequality in `ℝ`**: guarded real-valued form of
`park_minimax_compact_unionlyOpen_iInf_iSup_le_ereal` assuming
`BddAbove (Set.range fun x ↦ g x x)`, pointwise fiber boundedness
`∀ x, BddAbove (Set.range fun y ↦ f x y)`, and `BddBelow (Set.range fun x ↦ ⨆ y, f x y)` so that
every supremum and infimum in `ℝ` agrees with its extended-real value without totalization
defaults. -/
theorem park_minimax_compact_unionlyOpen_iInf_iSup_le {X : Type*} [TopologicalSpace X]
    [Nonempty X] (S : AbstractConvexSpace X X) [S.HasPartialKKM] (hcomp : S.IsCompact)
    {f g : X → X → ℝ}
    (hle : ∀ x y, f x y ≤ g x y)
    (hbdd_sup : BddAbove (Set.range fun x ↦ g x x))
    (hopen : UnionlyOpenValued fun y ↦ {x | sSup (Set.range fun z ↦ g z z) < f x y})
    (hconv : ∀ x, S.IsGammaConvex {y | sSup (Set.range fun z ↦ g z z) < g x y})
    (hbdd_f : ∀ x, BddAbove (Set.range fun y ↦ f x y))
    (hbdd_inf : BddBelow (Set.range fun x ↦ ⨆ y, f x y)) :
    (⨅ x, ⨆ y, f x y) ≤ ⨆ x, g x x := by
  have hereal :=
    S.park_minimax_compact_unionlyOpen_iInf_iSup_le_ereal hcomp hle hbdd_sup hopen hconv
  have hinner : ∀ x, ((⨆ y, f x y : ℝ) : EReal) = ⨆ y, (f x y : EReal) := fun x ↦
    coe_sSup_range_eq_iSup (f x) (hbdd_f x)
  have hinf_le : ((⨅ x, ⨆ y, f x y : ℝ) : EReal) ≤ ⨅ x, ⨆ y, (f x y : EReal) :=
    le_iInf fun x ↦ by rw [← hinner x]; exact EReal.coe_le_coe_iff.mpr (ciInf_le hbdd_inf x)
  have hle_coe : ((⨅ x, ⨆ y, f x y : ℝ) : EReal) ≤ ((⨆ x, g x x : ℝ) : EReal) := by
    calc ((⨅ x, ⨆ y, f x y : ℝ) : EReal)
      _ ≤ ⨅ x, ⨆ y, (f x y : EReal) := hinf_le
      _ ≤ ⨆ x, (g x x : EReal) := hereal
      _ = ((⨆ x, g x x : ℝ) : EReal) := (coe_sSup_range_eq_iSup (fun z ↦ g z z) hbdd_sup).symm
  exact EReal.coe_le_coe_iff.mp hle_coe

/-- **Compact $\mathrm{g.l.s.c.}$--quasiconcave minimax existence in `EReal`**: on a compact
abstract convex space $(X; \Gamma)$ satisfying the partial KKM principle, if
$f, g : X \times X \to \overline{\mathbb{R}}$ satisfy $f(x, y) \le g(x, y)$, $g(x, x) \le \gamma$,
$(y, x) \mapsto f(x, y)$ is generally lower semicontinuous in $x$, and $y \mapsto f(x, y)$ is
$\Gamma$-quasiconcave for each $x \in X$, then there exists $x_0 \in X$ satisfying
$f(x_0, y) \le \gamma$ for all $y \in X$. -/
theorem park_minimax_compact_glsc_quasiconcave_exists_ereal {X : Type*} [TopologicalSpace X]
    [Nonempty X] (S : AbstractConvexSpace X X) [S.HasPartialKKM] (hcomp : S.IsCompact)
    {f g : X → X → EReal} {γ : EReal}
    (hle : ∀ x y, f x y ≤ g x y)
    (hdiag : ∀ x, g x x ≤ γ)
    (hlsc : IsGenLowerSemicontinuous fun y x ↦ f x y)
    (hqc : ∀ x, S.IsGammaQuasiconcave fun y ↦ f x y) :
    ∃ x₀ : X, ∀ y, f x₀ y ≤ γ := by
  have hinter : IntersectionallyClosedValued fun y ↦ {x | f x y ≤ γ} :=
    (isGenLowerSemicontinuous_iff.mp hlsc) γ
  have hhull : ∀ x, S.gammaHull {y | γ < f x y} ⊆ {y | γ < g x y} := fun x ↦ by
    have hconv_f : S.IsGammaConvex {y | γ < f x y} := (isGammaQuasiconcave_iff.mp (hqc x)) γ
    have hsub : {y | γ < f x y} ⊆ {y | γ < g x y} := fun y hy ↦ lt_of_lt_of_le hy (hle x y)
    exact (isGammaConvex_iff.mp hconv_f).trans hsub
  have : CompactSpace X := isCompact_iff.mp hcomp
  let y₀ : X := Classical.arbitrary X
  obtain ⟨x₀, -, hx₀⟩ := S.park_minimax_intersectionally_of_compact_subset hdiag hinter hhull
    Set.univ_nonempty isCompact_univ (Finset.singleton_nonempty y₀) (Set.subset_univ _)
  exact ⟨x₀, hx₀⟩

/-- **Compact $\mathrm{g.l.s.c.}$--quasiconcave minimax inequality for `EReal` bifunctions**: on a
compact abstract convex space $(X; \Gamma)$ satisfying the partial KKM principle, if
$f, g : X \times X \to \overline{\mathbb{R}}$ satisfy $f \le g$, $(y, x) \mapsto f(x, y)$ is
generally lower semicontinuous in $x$, and $y \mapsto f(x, y)$ is $\Gamma$-quasiconcave for each
$x \in X$, then $\inf_{x \in X} \sup_{y \in X} f(x, y) \le \sup_{x \in X} g(x, x)$ holds
unconditionally in `EReal`. -/
theorem park_minimax_compact_glsc_quasiconcave_of_ereal {X : Type*} [TopologicalSpace X]
    [Nonempty X] (S : AbstractConvexSpace X X) [S.HasPartialKKM] (hcomp : S.IsCompact)
    {f g : X → X → EReal}
    (hle : ∀ x y, f x y ≤ g x y)
    (hlsc : IsGenLowerSemicontinuous fun y x ↦ f x y)
    (hqc : ∀ x, S.IsGammaQuasiconcave fun y ↦ f x y) :
    (⨅ x, ⨆ y, f x y) ≤ ⨆ x, g x x := by
  obtain ⟨x₀, hx₀⟩ := S.park_minimax_compact_glsc_quasiconcave_exists_ereal hcomp hle
    (fun x ↦ le_iSup (fun z ↦ g z z) x) hlsc hqc
  exact (iInf_le (fun x ↦ ⨆ y, f x y) x₀).trans (iSup_le hx₀)

/-- **Compact $\mathrm{g.l.s.c.}$--quasiconcave minimax existence**: on a compact abstract convex
space $(X; \Gamma)$ satisfying the partial KKM principle, if $f(x, y) \le g(x, y)$,
$g(x, x) \le \gamma$, $(y, x) \mapsto f(x, y)$ is generally lower semicontinuous in $x$, and
$y \mapsto f(x, y)$ is $\Gamma$-quasiconcave for each $x \in X$, then there exists $x_0 \in X$
satisfying $f(x_0, y) \le \gamma$ for all $y \in X$. -/
theorem park_minimax_compact_glsc_quasiconcave_exists {X : Type*} [TopologicalSpace X] [Nonempty X]
    (S : AbstractConvexSpace X X) [S.HasPartialKKM] (hcomp : S.IsCompact)
    {f g : X → X → ℝ} {γ : ℝ}
    (hle : ∀ x y, f x y ≤ g x y)
    (hdiag : ∀ x, g x x ≤ γ)
    (hlsc : IsGenLowerSemicontinuous fun y x ↦ (f x y : EReal))
    (hqc : ∀ x, S.IsGammaQuasiconcave fun y ↦ (f x y : EReal)) :
    ∃ x₀ : X, ∀ y, f x₀ y ≤ γ := by
  obtain ⟨x₀, hx₀⟩ := S.park_minimax_compact_glsc_quasiconcave_exists_ereal hcomp
    (fun x y ↦ EReal.coe_le_coe_iff.mpr (hle x y)) (fun x ↦ EReal.coe_le_coe_iff.mpr (hdiag x))
    hlsc hqc
  exact ⟨x₀, fun y ↦ EReal.coe_le_coe_iff.mp (hx₀ y)⟩

/-- **Compact $\mathrm{g.l.s.c.}$--quasiconcave minimax inequality in `EReal`**: on a compact
abstract convex space $(X; \Gamma)$ satisfying the partial KKM principle, if $f \le g$,
$(y, x) \mapsto f(x, y)$ is generally lower semicontinuous in $x$, and $y \mapsto f(x, y)$ is
$\Gamma$-quasiconcave for each $x \in X$, then
$\inf_{x \in X} \sup_{y \in X} f(x, y) \le \sup_{x \in X} g(x, x)$ holds unconditionally in
`EReal` (without any `BddAbove` assumption). -/
theorem park_minimax_compact_glsc_quasiconcave_ereal {X : Type*} [TopologicalSpace X] [Nonempty X]
    (S : AbstractConvexSpace X X) [S.HasPartialKKM] (hcomp : S.IsCompact)
    {f g : X → X → ℝ}
    (hle : ∀ x y, f x y ≤ g x y)
    (hlsc : IsGenLowerSemicontinuous fun y x ↦ (f x y : EReal))
    (hqc : ∀ x, S.IsGammaQuasiconcave fun y ↦ (f x y : EReal)) :
    (⨅ x, ⨆ y, (f x y : EReal)) ≤ ⨆ x, (g x x : EReal) :=
  S.park_minimax_compact_glsc_quasiconcave_of_ereal hcomp
    (fun x y ↦ EReal.coe_le_coe_iff.mpr (hle x y)) hlsc hqc

/-- **Compact $\mathrm{g.l.s.c.}$--quasiconcave minimax inequality in `ℝ`**: guarded real-valued
form of `park_minimax_compact_glsc_quasiconcave_ereal` assuming
`BddAbove (Set.range fun x ↦ g x x)`, pointwise fiber boundedness
`∀ x, BddAbove (Set.range fun y ↦ f x y)`, and `BddBelow (Set.range fun x ↦ ⨆ y, f x y)` so that
every supremum and infimum in `ℝ` agrees with its extended-real value without totalization
defaults. -/
theorem park_minimax_compact_glsc_quasiconcave {X : Type*} [TopologicalSpace X] [Nonempty X]
    (S : AbstractConvexSpace X X) [S.HasPartialKKM] (hcomp : S.IsCompact)
    {f g : X → X → ℝ}
    (hle : ∀ x y, f x y ≤ g x y)
    (hlsc : IsGenLowerSemicontinuous fun y x ↦ (f x y : EReal))
    (hqc : ∀ x, S.IsGammaQuasiconcave fun y ↦ (f x y : EReal))
    (hbdd_sup : BddAbove (Set.range fun x ↦ g x x))
    (hbdd_f : ∀ x, BddAbove (Set.range fun y ↦ f x y))
    (hbdd_inf : BddBelow (Set.range fun x ↦ ⨆ y, f x y)) :
    (⨅ x, ⨆ y, f x y) ≤ ⨆ x, g x x := by
  have hereal := S.park_minimax_compact_glsc_quasiconcave_ereal hcomp hle hlsc hqc
  have hinner : ∀ x, ((⨆ y, f x y : ℝ) : EReal) = ⨆ y, (f x y : EReal) := fun x ↦
    coe_sSup_range_eq_iSup (f x) (hbdd_f x)
  have hinf_le : ((⨅ x, ⨆ y, f x y : ℝ) : EReal) ≤ ⨅ x, ⨆ y, (f x y : EReal) :=
    le_iInf fun x ↦ by rw [← hinner x]; exact EReal.coe_le_coe_iff.mpr (ciInf_le hbdd_inf x)
  have hle_coe : ((⨅ x, ⨆ y, f x y : ℝ) : EReal) ≤ ((⨆ x, g x x : ℝ) : EReal) := by
    calc ((⨅ x, ⨆ y, f x y : ℝ) : EReal)
      _ ≤ ⨅ x, ⨆ y, (f x y : EReal) := hinf_le
      _ ≤ ⨆ x, (g x x : EReal) := hereal
      _ = ((⨆ x, g x x : ℝ) : EReal) := (coe_sSup_range_eq_iSup (fun z ↦ g z z) hbdd_sup).symm
  exact EReal.coe_le_coe_iff.mp hle_coe

end CompactCorollaries

/-! ### Concrete Base Case and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Concrete Ky Fan minimax existence on $[0, 1]$: if $f, g : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$ satisfy $f(x, y) \le g(x, y)$ and $g(x, x) \le \gamma$ on $[0, 1]$, $x \mapsto
f(x, y)$ is continuous on $[0, 1]$ for each $y \in [0, 1]$, and $y \mapsto f(x, y)$ is
quasiconcave on $[0, 1]$ for each $x \in [0, 1]$, then there exists $x_0 \in [0, 1]$ such that
$f(x_0, y) \le \gamma$ for all $y \in [0, 1]$. -/
theorem exists_forall_le_Icc_zero_one_continuous {f g : ℝ → ℝ → ℝ} {γ : ℝ}
    (hle : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, f x y ≤ g x y)
    (hdiag : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x x ≤ γ)
    (hcont : ∀ y ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (fun x ↦ f x y) (Set.Icc 0 1))
    (hqc : ∀ x ∈ Set.Icc (0 : ℝ) 1, QuasiconcaveOn ℝ (Set.Icc 0 1) (f x)) :
    ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, f x₀ y ≤ γ := by
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let S : AbstractConvexSpace I I := ofConvexSubset (convex_Icc (0 : ℝ) 1)
  have hS : S.HasPartialKKM := hasPartialKKM_Icc_zero_one
  have hcomp : S.IsCompact := isCompact_ofConvexSubset_Icc_zero_one
  have : Nonempty I := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  let fI : I → I → ℝ := fun x y ↦ f x.1 y.1
  let gI : I → I → ℝ := fun x y ↦ g x.1 y.1
  have hleI : ∀ x y : I, fI x y ≤ gI x y := fun x y ↦ hle x.1 x.2 y.1 y.2
  have hdiagI : ∀ x : I, gI x x ≤ γ := fun x ↦ hdiag x.1 x.2
  have hlscI : IsGenLowerSemicontinuous fun y x : I ↦ (fI x y : EReal) := by
    rw [isGenLowerSemicontinuous_coe_iff]
    intro r
    refine intersectionallyClosedValued_of_isClosed fun y ↦ ?_
    have hcont_y : Continuous fun x : I ↦ fI x y :=
      continuousOn_iff_continuous_domRestrict.mp (hcont y.1 y.2)
    exact isClosed_Iic.preimage hcont_y
  have hqcI : ∀ x : I, S.IsGammaQuasiconcave fun y : I ↦ (fI x y : EReal) := by
    intro x
    rw [isGammaQuasiconcave_coe_iff]
    intro r
    rw [isGammaConvex_ofConvexSubset_iff]
    have himg : Subtype.val '' {y : I | r < fI x y} = {y ∈ I | r < f x.1 y} := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right, fI]
      exact ⟨fun ⟨hyI, hlt⟩ ↦ ⟨hyI, hlt⟩, fun ⟨hyI, hlt⟩ ↦ ⟨hyI, hlt⟩⟩
    rw [himg]
    exact (hqc x.1 x.2).convex_gt r
  obtain ⟨x₀, hx₀⟩ := S.park_minimax_compact_glsc_quasiconcave_exists hcomp hleI hdiagI hlscI hqcI
  exact ⟨x₀.1, x₀.2, fun y hyI ↦ hx₀ ⟨y, hyI⟩⟩

/-- Sharpness witness for non-compactness on `ofConvex ℝ`: the bifunction
$f(x, y) = g(x, y) = y - x$ satisfies the partial KKM principle, $f(x, x) \le 0$,
general lower semicontinuity in $x$, and $\Gamma$-quasiconcavity in $y$, yet $\mathbb{R}$ fails
compactness and both the minimax existence claim and $\inf$-$\sup$ inequality fail. -/
theorem not_park_minimax_real_noncompact :
    let f : ℝ → ℝ → ℝ := fun x y ↦ y - x
    (ofConvex ℝ).HasPartialKKM ∧
      ¬ (ofConvex ℝ).IsCompact ∧
      (∀ x : ℝ, f x x ≤ 0) ∧
      IsGenLowerSemicontinuous (fun y x : ℝ ↦ (f x y : EReal)) ∧
      (∀ x : ℝ, (ofConvex ℝ).IsGammaQuasiconcave fun y ↦ (f x y : EReal)) ∧
      (¬ ∃ x₀ : ℝ, ∀ y : ℝ, f x₀ y ≤ 0) ∧
      ¬ ((⨅ x : ℝ, ⨆ y : ℝ, (f x y : EReal)) ≤ ⨆ x : ℝ, (f x x : EReal)) := by
  intro f
  refine ⟨hasPartialKKM_ofConvex, not_isCompact_ofConvex_real, fun x ↦ by simp [f], ?_, ?_, ?_, ?_⟩
  · rw [isGenLowerSemicontinuous_coe_iff]
    intro r
    exact intersectionallyClosedValued_of_isClosed fun y ↦
      isClosed_Iic.preimage (continuous_const.sub continuous_id)
  · intro x
    rw [isGammaQuasiconcave_coe_iff]
    intro r
    rw [isGammaConvex_ofConvex_iff]
    have hq : QuasiconcaveOn ℝ Set.univ fun y : ℝ ↦ y - x :=
      Monotone.quasiconcaveOn fun _ _ h ↦ sub_le_sub_right h x
    simpa [f] using hq.convex_gt r
  · rintro ⟨x₀, hx₀⟩
    have hbad := hx₀ (x₀ + 1)
    simp only [f] at hbad
    linarith
  · have hsup_eq_top : ∀ x : ℝ, (⨆ y : ℝ, (f x y : EReal)) = ⊤ := fun x ↦ by
      refine iSup_coe_eq_top_of_not_bddAbove (fun y ↦ f x y) ?_
      rintro ⟨M, hM⟩
      have hle : x + (M + 1) - x ≤ M := hM ⟨x + (M + 1), rfl⟩
      linarith
    have hinf_eq_top : (⨅ x : ℝ, ⨆ y : ℝ, (f x y : EReal)) = ⊤ := by
      simp [hsup_eq_top]
    have hdiag_sup : (⨆ x : ℝ, (f x x : EReal)) = 0 := by
      simp [f]
    rw [hinf_eq_top, hdiag_sup]
    exact not_le_of_gt (EReal.coe_lt_top 0)

/-- Sharpness witness on compact $[0, 1]$ showing general lower semicontinuity cannot be omitted:
the indicator bifunction from `not_isGenLowerSemicontinuous_Icc_zero_one` satisfies `f x x = 0` and
$\Gamma$-quasiconcavity in $y$, yet fails general lower semicontinuity and gives
$\inf_{x \in [0, 1]} \sup_{y \in [0, 1]} f(x, y) = 1 > 0 = \sup_{x \in [0, 1]} f(x, x)$. -/
theorem not_park_minimax_Icc_zero_one_not_glsc :
    let I := Set.Icc (0 : ℝ) 1
    let S := ofConvexSubset (convex_Icc (0 : ℝ) 1)
    let f : I → I → ℝ := fun x y ↦ if (x.1 = 0 ∧ 0 < y.1) ∨ y.1 < x.1 then 1 else 0
    S.IsCompact ∧ S.HasPartialKKM ∧ (∀ x : I, f x x = 0) ∧
      ¬ IsGenLowerSemicontinuous (fun y x : I ↦ (f x y : EReal)) ∧
      (∀ x : I, S.IsGammaQuasiconcave fun y ↦ (f x y : EReal)) ∧
      ¬ ((⨅ x : I, ⨆ y : I, (f x y : EReal)) ≤ ⨆ x : I, (f x x : EReal)) := by
  intro I S f
  have hdiag : ∀ x : I, f x x = 0 := fun x ↦ by
    dsimp only [f]
    split_ifs with h
    · exfalso
      rcases h with ⟨hx0, hlt⟩ | hlt
      · exact lt_irrefl 0 (hx0 ▸ hlt)
      · exact lt_irrefl x.1 hlt
    · rfl
  refine ⟨isCompact_ofConvexSubset_Icc_zero_one, hasPartialKKM_Icc_zero_one, hdiag, ?_, ?_, ?_⟩
  · have hEq : (fun y x : I ↦ (f x y : EReal)) =
        fun y x : I ↦ if (x.1 = 0 ∧ 0 < y.1) ∨ y.1 < x.1 then (1 : EReal) else 0 := by
      ext y x
      dsimp only [f]
      split_ifs <;> simp
    rw [hEq]
    exact not_isGenLowerSemicontinuous_Icc_zero_one
  · intro x
    rw [isGammaQuasiconcave_coe_iff]
    intro r
    rw [isGammaConvex_ofConvexSubset_iff]
    by_cases hr0 : r < 0
    · have himg : Subtype.val '' {y : I | r < f x y} = I := by
        ext y
        simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
          exists_eq_right]
        refine ⟨fun ⟨hy, _⟩ ↦ hy, fun hy ↦ ⟨hy, ?_⟩⟩
        dsimp only [f]
        split_ifs
        · exact hr0.trans zero_lt_one
        · exact hr0
      rw [himg]
      exact convex_Icc 0 1
    · by_cases hr1 : r < 1
      · have hr_ge : 0 ≤ r := not_lt.mp hr0
        by_cases hx0 : x.1 = 0
        · have himg : Subtype.val '' {y : I | r < f x y} = Set.Ioc 0 1 := by
            ext y
            simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
              exists_eq_right, Set.mem_Ioc]
            constructor
            · rintro ⟨hyI, hlt⟩
              by_cases hy_pos : 0 < y
              · exact ⟨hy_pos, hyI.2⟩
              · have hy0 : y = 0 := le_antisymm (not_lt.mp hy_pos) hyI.1
                dsimp only [f] at hlt
                split_ifs at hlt with hcond
                · exfalso
                  rcases hcond with ⟨_, hlt0⟩ | hlt0
                  · exact (lt_irrefl 0) (hy0 ▸ hlt0)
                  · exact (lt_irrefl 0) (hx0 ▸ hy0 ▸ hlt0)
                · exact False.elim (hr_ge.not_gt hlt)
            · rintro ⟨hy_pos, hy_le⟩
              refine ⟨⟨hy_pos.le, hy_le⟩, ?_⟩
              dsimp only [f]
              split_ifs with hcond
              · exact hr1
              · exact False.elim (hcond (Or.inl ⟨hx0, hy_pos⟩))
          rw [himg]
          exact convex_Ioc 0 1
        · have himg : Subtype.val '' {y : I | r < f x y} = Set.Ico 0 x.1 := by
            ext y
            simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
              exists_eq_right, Set.mem_Ico]
            constructor
            · rintro ⟨hyI, hlt⟩
              by_cases hyx : y < x.1
              · exact ⟨hyI.1, hyx⟩
              · dsimp only [f] at hlt
                split_ifs at hlt with hcond
                · exfalso
                  rcases hcond with ⟨hx0', _⟩ | hlt0
                  · exact hx0 hx0'
                  · exact hyx hlt0
                · exact False.elim (hr_ge.not_gt hlt)
            · rintro ⟨hy0, hyx⟩
              refine ⟨⟨hy0, hyx.le.trans x.2.2⟩, ?_⟩
              dsimp only [f]
              split_ifs with hcond
              · exact hr1
              · exact False.elim (hcond (Or.inr hyx))
          rw [himg]
          exact convex_Ico 0 x.1
      · have himg : Subtype.val '' {y : I | r < f x y} = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.mpr ?_
          rintro y ⟨y', hy', rfl⟩
          have hr_ge : 1 ≤ r := not_lt.mp hr1
          rw [Set.mem_ofPred_eq] at hy'
          dsimp only [f] at hy'
          split_ifs at hy'
          · exact hr_ge.not_gt hy'
          · exact (zero_le_one.trans hr_ge).not_gt hy'
        rw [himg]
        exact convex_empty
  · let zeroPt : I := ⟨0, le_rfl, zero_le_one⟩
    let onePt : I := ⟨1, zero_le_one, le_rfl⟩
    have hsup_one : ∀ x : I, (1 : EReal) ≤ ⨆ y : I, (f x y : EReal) := fun x ↦ by
      by_cases hx0 : x.1 = 0
      · have hval : f x onePt = 1 := by
          dsimp only [f]
          split_ifs with hcond
          · rfl
          · exact False.elim (hcond (Or.inl ⟨hx0, zero_lt_one⟩))
        simpa [hval] using le_iSup (fun y : I ↦ (f x y : EReal)) onePt
      · have hx_pos : 0 < x.1 := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
        have hval : f x zeroPt = 1 := by
          dsimp only [f]
          split_ifs with hcond
          · rfl
          · exact False.elim (hcond (Or.inr hx_pos))
        simpa [hval] using le_iSup (fun y : I ↦ (f x y : EReal)) zeroPt
    have hinf_ge_one : (1 : EReal) ≤ ⨅ x : I, ⨆ y : I, (f x y : EReal) := le_iInf hsup_one
    have hdiag_sup : (⨆ x : I, (f x x : EReal)) = 0 := by
      simp [hdiag]
    rw [hdiag_sup]
    intro hle
    have h10 : (1 : EReal) ≤ 0 := hinf_ge_one.trans hle
    exact (EReal.coe_lt_coe_iff.mpr zero_lt_one).not_ge h10

end ConcreteWitnesses

end AbstractConvexSpace

end PaperLib.Topology
