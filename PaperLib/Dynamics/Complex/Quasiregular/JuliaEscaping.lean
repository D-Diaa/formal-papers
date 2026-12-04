module

public import PaperLib.Analysis.Quasiconformal.CondenserCapacity

/-!
# Conformal Julia Sets, Quasi-Fatou Sets, and Normed-Space Escaping Sets

This module develops the topological and dynamical foundations for higher-dimensional quasiregular
iteration in $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) and escaping orbits in seminormed spaces:

1. **Conformal Julia and quasi-Fatou sets**: Following Bergweiler--Nicks, the conformal Julia set
   `PaperLib.Dynamics.conformalJuliaSet` of a self-map $f : \mathbb{R}^d \to \mathbb{R}^d$
   consists of all points $x \in \mathbb{R}^d$ every open neighborhood $U$ of which satisfies the
   zero-capacity omitted-value condition `MeasureTheory.HasZeroConformalCapacity` on
   $\mathbb{R}^d \setminus \bigcup_{k \ge 1} f^{[k]}(U)$, and its complement
   `PaperLib.Dynamics.conformalQuasiFatouSet` is the quasi-Fatou set. We establish closedness of
   the conformal Julia set, openness of the quasi-Fatou set, monotonicity criteria for finite and
   singleton omitted sets in dimension $d \ge 2$, the global blowing-up criterion for
   $J(f) = \mathbb{R}^d$, backward invariance under open maps, iterate inclusion
   $J(f^{[k]}) \subseteq J(f)$ for $k \ge 1$, and exact computations for the identity, constant
   maps, and $x \mapsto 2x$.
2. **Normed-space escaping sets**: For any self-map $f : E \to E$ on a seminormed additive
   commutative group $E$, `PaperLib.Dynamics.normedEscapingSet` collects all points with
   $\lVert f^{[n]}(x) \rVert \to \infty$. We establish complete invariance $f^{-1}(I(f)) = I(f)$,
   iterate invariance $I(f^{[k]}) = I(f)$ ($k \ge 1$) for maps preserving boundedness (and in
   particular continuous maps on proper spaces, complemented by a sharp discontinuous counterexample
   on $\mathbb{R}$), disjointness from periodic points, connectedness from dense connected
   subsets, exact computations for the identity, constant maps, and radial expansions
   $x \mapsto c x$ ($c > 1$), and identification of the quasi-Fatou set and escaping set of
   $x \mapsto 2x$ in dimension $d \ge 2$.

## Main declarations

- `PaperLib.Dynamics.conformalJuliaSet`, `PaperLib.Dynamics.conformalQuasiFatouSet`: conformal
  Julia set $J(f)$ and quasi-Fatou set $QF(f) = J(f)^c$ on $\mathbb{R}^d$.
- `PaperLib.Dynamics.isOpen_conformalQuasiFatouSet`,
  `PaperLib.Dynamics.isClosed_conformalJuliaSet`: topological openness and closedness of the
  partition.
- `PaperLib.Dynamics.mem_conformalJuliaSet_of_compl_subset_singleton`,
  `PaperLib.Dynamics.mem_conformalJuliaSet_of_compl_finite`,
  `PaperLib.Dynamics.conformalJuliaSet_eq_univ_of_forall_open_blowup`,
  `PaperLib.Dynamics.preimage_conformalJuliaSet_subset_of_isOpenMap`,
  `PaperLib.Dynamics.conformalJuliaSet_iterate_subset`: capacity-monotonicity, blowing-up,
  open-map backward invariance, and iterate inclusion theorems.
- `PaperLib.Dynamics.conformalJuliaSet_id`, `PaperLib.Dynamics.conformalJuliaSet_const`,
  `PaperLib.Dynamics.conformalJuliaSet_two_smul`: conformal Julia set evaluations and witnesses
  under standard Lean axioms.
- `PaperLib.Dynamics.normedEscapingSet`, `PaperLib.Dynamics.preimage_normedEscapingSet`,
  `PaperLib.Dynamics.mapsTo_normedEscapingSet`,
  `PaperLib.Dynamics.normedEscapingSet_iterate_of_isBounded_image`,
  `PaperLib.Dynamics.normedEscapingSet_iterate`,
  `PaperLib.Dynamics.exists_not_normedEscapingSet_iterate_eq`,
  `PaperLib.Dynamics.normedEscapingSet_disjoint_periodicPts`,
  `PaperLib.Dynamics.isConnected_normedEscapingSet_of_dense_subset`: escaping set invariance,
  iterate invariance with sharpness counterexample, periodic-point disjointness, and dense-subset
  connectedness.
- `PaperLib.Dynamics.normedEscapingSet_id`, `PaperLib.Dynamics.normedEscapingSet_const`,
  `PaperLib.Dynamics.normedEscapingSet_smul_of_one_lt`,
  `PaperLib.Dynamics.normedEscapingSet_two_smul`,
  `PaperLib.Dynamics.conformalQuasiFatouSet_two_smul_eq_normedEscapingSet`: exact escaping-set
  evaluations and witnesses.
-/

public section

namespace PaperLib.Dynamics

open Filter Metric MeasureTheory Set Topology

/-! ### Conformal Julia and Quasi-Fatou Sets -/

section ConformalJulia

/-- Let $d \in \mathbb{N}$ and let $f : \mathbb{R}^d \to \mathbb{R}^d$. The conformal Julia set
`PaperLib.Dynamics.conformalJuliaSet` of $f$ is the set of points $x \in \mathbb{R}^d$ such that
for every open neighborhood $U$ of $x$, the omitted complement
$\mathbb{R}^d \setminus \bigcup_{k \ge 1} f^{[k]}(U)$ has zero conformal $d$-capacity
(`MeasureTheory.HasZeroConformalCapacity`). -/
@[expose] def conformalJuliaSet (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → x ∈ U →
    HasZeroConformalCapacity d (univ \ ⋃ k ∈ Ici (1 : ℕ), f^[k] '' U)}

/-- Definitional unfolding of `PaperLib.Dynamics.conformalJuliaSet`. -/
theorem conformalJuliaSet_def (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    conformalJuliaSet d f =
      {x | ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → x ∈ U →
        HasZeroConformalCapacity d (univ \ ⋃ k ∈ Ici (1 : ℕ), f^[k] '' U)} :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.conformalJuliaSet`. -/
@[grind =]
theorem mem_conformalJuliaSet_iff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ conformalJuliaSet d f ↔
      ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → x ∈ U →
        HasZeroConformalCapacity d (univ \ ⋃ k ∈ Ici (1 : ℕ), f^[k] '' U) :=
  Iff.rfl

/-- The quasi-Fatou set `PaperLib.Dynamics.conformalQuasiFatouSet` of
$f : \mathbb{R}^d \to \mathbb{R}^d$, defined as the complement of
`PaperLib.Dynamics.conformalJuliaSet`. -/
@[expose] def conformalQuasiFatouSet (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (conformalJuliaSet d f)ᶜ

/-- Definitional unfolding of `PaperLib.Dynamics.conformalQuasiFatouSet`. -/
theorem conformalQuasiFatouSet_def (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    conformalQuasiFatouSet d f = (conformalJuliaSet d f)ᶜ :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.conformalQuasiFatouSet`. -/
@[simp, grind =]
theorem mem_conformalQuasiFatouSet_iff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ conformalQuasiFatouSet d f ↔ x ∉ conformalJuliaSet d f :=
  Iff.rfl

/-- Existential neighborhood characterization for `PaperLib.Dynamics.conformalQuasiFatouSet`. -/
theorem mem_conformalQuasiFatouSet_iff_exists {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ conformalQuasiFatouSet d f ↔
      ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ x ∈ U ∧
        ¬ HasZeroConformalCapacity d (univ \ ⋃ k ∈ Ici (1 : ℕ), f^[k] '' U) := by
  simp only [mem_conformalQuasiFatouSet_iff, mem_conformalJuliaSet_iff]
  push Not
  rfl

/-- The complement of `PaperLib.Dynamics.conformalJuliaSet` is
`PaperLib.Dynamics.conformalQuasiFatouSet`. -/
@[simp]
theorem compl_conformalJuliaSet (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (conformalJuliaSet d f)ᶜ = conformalQuasiFatouSet d f :=
  rfl

/-- The complement of `PaperLib.Dynamics.conformalQuasiFatouSet` is
`PaperLib.Dynamics.conformalJuliaSet`. -/
@[simp]
theorem compl_conformalQuasiFatouSet (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (conformalQuasiFatouSet d f)ᶜ = conformalJuliaSet d f :=
  compl_compl (conformalJuliaSet d f)

/-- `PaperLib.Dynamics.conformalJuliaSet` and `PaperLib.Dynamics.conformalQuasiFatouSet` are
disjoint. -/
theorem disjoint_conformalJuliaSet_conformalQuasiFatouSet (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Disjoint (conformalJuliaSet d f) (conformalQuasiFatouSet d f) :=
  disjoint_compl_right

/-- `PaperLib.Dynamics.conformalJuliaSet` and `PaperLib.Dynamics.conformalQuasiFatouSet` partition
$\mathbb{R}^d$. -/
@[simp]
theorem conformalJuliaSet_union_conformalQuasiFatouSet (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    conformalJuliaSet d f ∪ conformalQuasiFatouSet d f = univ :=
  union_compl_self (conformalJuliaSet d f)

/-- The quasi-Fatou set `PaperLib.Dynamics.conformalQuasiFatouSet` is open in $\mathbb{R}^d$. -/
theorem isOpen_conformalQuasiFatouSet (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsOpen (conformalQuasiFatouSet d f) := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨U, hUo, hxU, hnot⟩ := mem_conformalQuasiFatouSet_iff_exists.mp hx
  exact ⟨U, fun _ hyU ↦ mem_conformalQuasiFatouSet_iff_exists.mpr ⟨U, hUo, hyU, hnot⟩, hUo, hxU⟩

/-- The conformal Julia set `PaperLib.Dynamics.conformalJuliaSet` is closed in $\mathbb{R}^d$. -/
theorem isClosed_conformalJuliaSet (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsClosed (conformalJuliaSet d f) :=
  compl_conformalQuasiFatouSet d f ▸ (isOpen_conformalQuasiFatouSet d f).isClosed_compl

/-- Any open set $U \subseteq \mathbb{R}^d$ meeting `PaperLib.Dynamics.conformalJuliaSet` satisfies
the zero-capacity omitted-value property on
$\mathbb{R}^d \setminus \bigcup_{k \ge 1} f^{[k]}(U)$. -/
theorem hasZeroConformalCapacity_compl_iUnion_of_inter_conformalJuliaSet_nonempty {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hinter : (U ∩ conformalJuliaSet d f).Nonempty) :
    HasZeroConformalCapacity d (univ \ ⋃ k ∈ Ici (1 : ℕ), f^[k] '' U) := by
  obtain ⟨x, hxU, hxJ⟩ := hinter
  exact hxJ U hU hxU

/-- Monotonicity criterion: if every open neighborhood $U$ of $x$ has omitted set contained in a
set of zero conformal capacity, then $x \in \mathrm{J}_{\mathrm{conf}}(f)$. -/
theorem mem_conformalJuliaSet_of_compl_subset {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hsub : ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → x ∈ U →
      ∃ C : Set (EuclideanSpace ℝ (Fin d)),
        HasZeroConformalCapacity d C ∧ univ \ ⋃ k ∈ Ici (1 : ℕ), f^[k] '' U ⊆ C) :
    x ∈ conformalJuliaSet d f := by
  intro U hU hxU
  obtain ⟨C, hC, hUC⟩ := hsub U hU hxU
  exact hC.mono hUC

/-- Finite omitted-set criterion in dimension $d \ge 2$: if every open neighborhood $U$ of $x$ has
finite omitted set $\mathbb{R}^d \setminus \bigcup_{k \ge 1} f^{[k]}(U)$, then
$x \in \mathrm{J}_{\mathrm{conf}}(f)$. -/
theorem mem_conformalJuliaSet_of_compl_finite {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hfin : ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → x ∈ U →
      (univ \ ⋃ k ∈ Ici (1 : ℕ), f^[k] '' U).Finite) :
    x ∈ conformalJuliaSet d f :=
  fun U hU hxU ↦ hasZeroConformalCapacity_finite hd (hfin U hU hxU)

/-- Singleton-omission monotonicity criterion in dimension $d \ge 2$: if every open neighborhood
$U$ of $x$ omits at most $\{y\}$, then $x \in \mathrm{J}_{\mathrm{conf}}(f)$. -/
theorem mem_conformalJuliaSet_of_compl_subset_singleton {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x y : EuclideanSpace ℝ (Fin d)}
    (hsub : ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → x ∈ U →
      univ \ ⋃ k ∈ Ici (1 : ℕ), f^[k] '' U ⊆ {y}) :
    x ∈ conformalJuliaSet d f :=
  fun U hU hxU ↦ (hasZeroConformalCapacity_singleton hd y).mono (hsub U hU hxU)

/-- Dual singleton-omission criterion in dimension $d \ge 2$: if every open neighborhood $U$ of
$x$ satisfies $\mathbb{R}^d \setminus \{y\} \subseteq \bigcup_{k \ge 1} f^{[k]}(U)$, then
$x \in \mathrm{J}_{\mathrm{conf}}(f)$. -/
theorem mem_conformalJuliaSet_of_compl_singleton_subset {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x y : EuclideanSpace ℝ (Fin d)}
    (hsub : ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → x ∈ U →
      univ \ {y} ⊆ ⋃ k ∈ Ici (1 : ℕ), f^[k] '' U) :
    x ∈ conformalJuliaSet d f := by
  refine mem_conformalJuliaSet_of_compl_subset_singleton hd (y := y) fun U hU hxU z hz ↦ ?_
  by_contra hzy
  exact hz.2 (hsub U hU hxU ⟨mem_univ z, hzy⟩)

/-- Characterization of $J(f) = \mathbb{R}^d$ via the open-set blowing-up property. -/
theorem conformalJuliaSet_eq_univ_iff_forall_open_blowup (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    conformalJuliaSet d f = univ ↔
      ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → U.Nonempty →
        HasZeroConformalCapacity d (univ \ ⋃ k ∈ Ici (1 : ℕ), f^[k] '' U) := by
  refine ⟨fun hJ U hU ⟨x, hxU⟩ ↦ ?_, fun hblow ↦ eq_univ_of_forall fun x U hU hxU ↦ ?_⟩
  · have hxJ : x ∈ conformalJuliaSet d f := hJ ▸ mem_univ x
    exact hxJ U hU hxU
  · exact hblow U hU ⟨x, hxU⟩

/-- Open-set blowing-up criterion: if every nonempty open set $U \subseteq \mathbb{R}^d$ omits a
set of zero conformal capacity under $\bigcup_{k \ge 1} f^{[k]}(U)$, then $J(f) = \mathbb{R}^d$. -/
theorem conformalJuliaSet_eq_univ_of_forall_open_blowup {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hblow : ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → U.Nonempty →
      HasZeroConformalCapacity d (univ \ ⋃ k ∈ Ici (1 : ℕ), f^[k] '' U)) :
    conformalJuliaSet d f = univ :=
  (conformalJuliaSet_eq_univ_iff_forall_open_blowup d f).mpr hblow

/-- Finite-omission blowing-up criterion in dimension $d \ge 2$: if every nonempty open set
$U \subseteq \mathbb{R}^d$ omits only finitely many points under $\bigcup_{k \ge 1} f^{[k]}(U)$,
then $J(f) = \mathbb{R}^d$. -/
theorem conformalJuliaSet_eq_univ_of_forall_open_compl_finite {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfin : ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → U.Nonempty →
      (univ \ ⋃ k ∈ Ici (1 : ℕ), f^[k] '' U).Finite) :
    conformalJuliaSet d f = univ :=
  conformalJuliaSet_eq_univ_of_forall_open_blowup fun U hU hne ↦
    hasZeroConformalCapacity_finite hd (hfin U hU hne)

/-- Full-coverage blowing-up criterion in dimension $d \ge 1$: if every nonempty open set
$U \subseteq \mathbb{R}^d$ satisfies $\bigcup_{k \ge 1} f^{[k]}(U) = \mathbb{R}^d$, then
$J(f) = \mathbb{R}^d$. -/
theorem conformalJuliaSet_eq_univ_of_forall_open_iUnion_eq_univ {d : ℕ} (hd : 0 < d)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (huniv : ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → U.Nonempty →
      (⋃ k ∈ Ici (1 : ℕ), f^[k] '' U) = univ) :
    conformalJuliaSet d f = univ :=
  conformalJuliaSet_eq_univ_of_forall_open_blowup fun U hU hne ↦ by
    rw [huniv U hU hne, sdiff_self]
    exact hasZeroConformalCapacity_empty hd

/-- Backward invariance of `PaperLib.Dynamics.conformalJuliaSet` under open maps: if $f$ is an
open map, then $f^{-1}(J(f)) \subseteq J(f)$. -/
theorem preimage_conformalJuliaSet_subset_of_isOpenMap {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : IsOpenMap f) :
    f ⁻¹' conformalJuliaSet d f ⊆ conformalJuliaSet d f := by
  intro x hfx U hU hxU
  have hsub : ⋃ m ∈ Ici (1 : ℕ), f^[m] '' (f '' U) ⊆ ⋃ k ∈ Ici (1 : ℕ), f^[k] '' U := by
    refine iUnion₂_subset fun m _ ↦ ?_
    have hm1 : m + 1 ∈ Ici (1 : ℕ) := by change 1 ≤ m + 1; omega
    refine subset_iUnion₂_of_subset (m + 1) hm1 ?_
    rw [← image_comp]
    rintro _ ⟨y, hyU, rfl⟩
    exact ⟨y, hyU, (Function.iterate_succ_apply f m y).symm⟩
  exact (hfx (f '' U) (hf U hU) (mem_image_of_mem f hxU)).mono (sdiff_subset_sdiff_right hsub)

/-- Forward invariance of `PaperLib.Dynamics.conformalQuasiFatouSet` under open maps: if $f$ is an
open map, then $f(QF(f)) \subseteq QF(f)$. -/
theorem mapsTo_conformalQuasiFatouSet_of_isOpenMap {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : IsOpenMap f) :
    MapsTo f (conformalQuasiFatouSet d f) (conformalQuasiFatouSet d f) :=
  fun _ hx hfx ↦ hx (preimage_conformalJuliaSet_subset_of_isOpenMap hf hfx)

/-- Unconditional iterate inclusion for `PaperLib.Dynamics.conformalJuliaSet`: for every $k \ge 1$,
$J(f^{[k]}) \subseteq J(f)$. -/
theorem conformalJuliaSet_iterate_subset (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    conformalJuliaSet d (f^[k]) ⊆ conformalJuliaSet d f := by
  intro x hxk U hU hxU
  have hsub : ⋃ m ∈ Ici (1 : ℕ), (f^[k])^[m] '' U ⊆ ⋃ n ∈ Ici (1 : ℕ), f^[n] '' U := by
    refine iUnion₂_subset fun m hm ↦ ?_
    have hm1 : 1 ≤ m := hm
    have hkm1 : k * m ∈ Ici (1 : ℕ) := Nat.succ_le_of_lt (Nat.mul_pos hk hm1)
    refine subset_iUnion₂_of_subset (k * m) hkm1 ?_
    rw [← Function.iterate_mul, mul_comm]
  exact (hxk U hU hxU).mono (sdiff_subset_sdiff_right hsub)

/-- Unconditional iterate inclusion for `PaperLib.Dynamics.conformalQuasiFatouSet`: for every
$k \ge 1$, $QF(f) \subseteq QF(f^{[k]})$. -/
theorem conformalQuasiFatouSet_subset_iterate (d : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    conformalQuasiFatouSet d f ⊆ conformalQuasiFatouSet d (f^[k]) :=
  compl_subset_compl.mpr (conformalJuliaSet_iterate_subset d f hk)

private lemma exists_unitVec_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 := by
  refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩
  simp

private lemma closedBall_add_two_smul_subset_compl_ball {d : ℕ}
    (x e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) :
    closedBall (x + (2 : ℝ) • e) 1 ⊆ (ball x 1)ᶜ := by
  intro z hz hzx
  rw [mem_closedBall, dist_eq_norm] at hz
  rw [mem_ball, dist_eq_norm] at hzx
  have h2 : ‖(2 : ℝ) • e‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he, mul_one]
  have htri : ‖(2 : ℝ) • e‖ ≤ ‖z - (x + (2 : ℝ) • e)‖ + ‖z - x‖ := by
    have heq : (2 : ℝ) • e = (z - x) - (z - (x + (2 : ℝ) • e)) := by abel
    calc ‖(2 : ℝ) • e‖ = ‖(z - x) - (z - (x + (2 : ℝ) • e))‖ := congrArg norm heq
      _ ≤ ‖z - x‖ + ‖z - (x + (2 : ℝ) • e)‖ := norm_sub_le _ _
      _ = ‖z - (x + (2 : ℝ) • e)‖ + ‖z - x‖ := add_comm _ _
  linarith

/-- For $d \ge 2$, the conformal Julia set of the identity map on $\mathbb{R}^d$ is empty. -/
theorem conformalJuliaSet_id {d : ℕ} (hd : 2 ≤ d) :
    conformalJuliaSet d id = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨e, he⟩ := exists_unitVec_of_two_le hd
  have hcap := hx (ball x 1) isOpen_ball (mem_ball_self zero_lt_one)
  have hiUnion : (⋃ k ∈ Ici (1 : ℕ), (id : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))^[k] '' ball x 1) = ball x 1 := by
    refine Subset.antisymm (iUnion₂_subset fun k _ ↦ by simp) ?_
    exact subset_iUnion₂_of_subset 1 (by simp) (by simp)
  rw [hiUnion] at hcap
  have hsub : closedBall (x + (2 : ℝ) • e) 1 ⊆ univ \ ball x 1 := by
    intro z hz
    exact ⟨mem_univ z, closedBall_add_two_smul_subset_compl_ball x e he hz⟩
  exact not_hasZeroConformalCapacity_closedBall hd zero_lt_one (hcap.mono hsub)

/-- For $d \ge 2$, the quasi-Fatou set of the identity map on $\mathbb{R}^d$ is $\mathbb{R}^d$. -/
theorem conformalQuasiFatouSet_id {d : ℕ} (hd : 2 ≤ d) :
    conformalQuasiFatouSet d id = univ := by
  rw [conformalQuasiFatouSet_def, conformalJuliaSet_id hd, compl_empty]

/-- For $d \ge 2$, the conformal Julia set of any constant map on $\mathbb{R}^d$ is empty. -/
theorem conformalJuliaSet_const {d : ℕ} (hd : 2 ≤ d) (c : EuclideanSpace ℝ (Fin d)) :
    conformalJuliaSet d (fun _ ↦ c) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨e, he⟩ := exists_unitVec_of_two_le hd
  have hcap := hx univ isOpen_univ (mem_univ x)
  have hiUnion : (⋃ k ∈ Ici (1 : ℕ), (fun _ : EuclideanSpace ℝ (Fin d) ↦ c)^[k] '' univ) ⊆
      {c} := by
    refine iUnion₂_subset fun k hk ↦ ?_
    have hk1 : 1 ≤ k := hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
    rintro _ ⟨y, -, rfl⟩
    rw [Function.iterate_succ_apply']
    exact mem_singleton c
  have hsub : closedBall (c + (2 : ℝ) • e) 1 ⊆
      univ \ ⋃ k ∈ Ici (1 : ℕ), (fun _ : EuclideanSpace ℝ (Fin d) ↦ c)^[k] '' univ := by
    intro z hz
    refine ⟨mem_univ z, fun hzU ↦ ?_⟩
    have hzc : z = c := mem_singleton_iff.mp (hiUnion hzU)
    rw [hzc] at hz
    exact closedBall_add_two_smul_subset_compl_ball c e he hz (mem_ball_self zero_lt_one)
  exact not_hasZeroConformalCapacity_closedBall hd zero_lt_one (hcap.mono hsub)

/-- For $d \ge 2$, the quasi-Fatou set of any constant map on $\mathbb{R}^d$ is $\mathbb{R}^d$. -/
theorem conformalQuasiFatouSet_const {d : ℕ} (hd : 2 ≤ d) (c : EuclideanSpace ℝ (Fin d)) :
    conformalQuasiFatouSet d (fun _ ↦ c) = univ := by
  rw [conformalQuasiFatouSet_def, conformalJuliaSet_const hd c, compl_empty]

private lemma smul_iterate {E : Type*} [MulAction ℝ E] (c : ℝ) (n : ℕ) (x : E) :
    (fun y : E ↦ c • y)^[n] x = (c ^ n) • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, smul_smul, pow_succ']

/-- For $d \ge 2$, the conformal Julia set of the dilation $x \mapsto 2x$ on $\mathbb{R}^d$ is
$\{0\}$. -/
theorem conformalJuliaSet_two_smul {d : ℕ} (hd : 2 ≤ d) :
    conformalJuliaSet d (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • x) = {0} := by
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (2 : ℝ) • x
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · by_contra hx0
    rw [mem_singleton_iff] at hx0
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let U : Set (EuclideanSpace ℝ (Fin d)) := ball x (‖x‖ / 2)
    have hcap := hx U isOpen_ball (mem_ball_self (half_pos hnorm))
    have hsub : closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖x‖ ⊆
        univ \ ⋃ k ∈ Ici (1 : ℕ), f^[k] '' U := by
      intro w hw
      refine ⟨mem_univ w, fun hwU ↦ ?_⟩
      obtain ⟨k, hk, z, hzU, hfz⟩ := mem_iUnion₂.mp hwU
      have hk1 : 1 ≤ k := hk
      have hzk : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk1
      have hzx : dist z x < ‖x‖ / 2 := hzU
      rw [dist_eq_norm] at hzx
      have hz_norm : ‖x‖ / 2 < ‖z‖ := by
        have htri : ‖x‖ ≤ ‖z - x‖ + ‖z‖ := by
          have heq : x = z - (z - x) := by abel
          calc ‖x‖ = ‖z - (z - x)‖ := congrArg norm heq
            _ ≤ ‖z‖ + ‖z - x‖ := norm_sub_le _ _
            _ = ‖z - x‖ + ‖z‖ := add_comm _ _
        linarith
      have hfw : ‖x‖ < ‖w‖ := by
        rw [← hfz]
        rw [smul_iterate, norm_smul, Real.norm_of_nonneg (by positivity)]
        calc ‖x‖ = 2 * (‖x‖ / 2) := by ring
          _ < 2 * ‖z‖ := mul_lt_mul_of_pos_left hz_norm zero_lt_two
          _ ≤ (2 : ℝ) ^ k * ‖z‖ := mul_le_mul_of_nonneg_right hzk (norm_nonneg z)
      rw [mem_closedBall, dist_zero_right] at hw
      linarith
    exact not_hasZeroConformalCapacity_closedBall hd hnorm (hcap.mono hsub)
  · rw [mem_singleton_iff] at hx
    subst hx
    intro U hU h0U
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
    have hiUnion : (⋃ k ∈ Ici (1 : ℕ), f^[k] '' U) = univ := by
      refine eq_univ_of_forall fun y ↦ ?_
      have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
      obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend (‖y‖ / r + 1)).exists
      let k : ℕ := max N 1
      have hk1 : k ∈ Ici (1 : ℕ) := le_max_right N 1
      have hpow : ‖y‖ / r + 1 ≤ (2 : ℝ) ^ k := by
        have hN_le : N ≤ k := le_max_left N 1
        exact hN.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN_le)
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hmul : ‖y‖ < (2 : ℝ) ^ k * r := by
        have h1 : ‖y‖ / r < (2 : ℝ) ^ k := by linarith
        exact (div_lt_iff₀ hr).mp h1
      let z : EuclideanSpace ℝ (Fin d) := ((2 : ℝ) ^ k)⁻¹ • y
      have hz_ball : z ∈ ball 0 r := by
        rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [inv_mul_lt_iff₀ hpow_pos]
        simpa [mul_comm] using hmul
      refine mem_iUnion₂.mpr ⟨k, hk1, z, hball hz_ball, ?_⟩
      dsimp [f, z]
      rw [smul_iterate, smul_smul, mul_inv_cancel₀ hpow_pos.ne', one_smul]
    rw [hiUnion, sdiff_self]
    exact hasZeroConformalCapacity_empty (by omega)

/-- For $d \ge 2$, the quasi-Fatou set of the dilation $x \mapsto 2x$ on $\mathbb{R}^d$ is
$\mathbb{R}^d \setminus \{0\}$. -/
theorem conformalQuasiFatouSet_two_smul {d : ℕ} (hd : 2 ≤ d) :
    conformalQuasiFatouSet d (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • x) = {0}ᶜ := by
  rw [conformalQuasiFatouSet_def, conformalJuliaSet_two_smul hd]

end ConformalJulia

/-! ### Escaping Sets in Seminormed Spaces -/

section EscapingSet

/-- Let $E$ be a seminormed additive commutative group and let $f : E \to E$. The escaping set
`PaperLib.Dynamics.normedEscapingSet` of $f$ is the set of points $x \in E$ whose forward orbit
satisfies $\lVert f^{[n]}(x) \rVert \to +\infty$ as $n \to \infty$. -/
@[expose] def normedEscapingSet (E : Type*) [SeminormedAddCommGroup E] (f : E → E) : Set E :=
  {x | Tendsto (fun n : ℕ ↦ ‖f^[n] x‖) atTop atTop}

/-- Definitional unfolding of `PaperLib.Dynamics.normedEscapingSet`. -/
theorem normedEscapingSet_def (E : Type*) [SeminormedAddCommGroup E] (f : E → E) :
    normedEscapingSet E f = {x | Tendsto (fun n : ℕ ↦ ‖f^[n] x‖) atTop atTop} :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.normedEscapingSet`. -/
@[simp, grind =]
theorem mem_normedEscapingSet_iff {E : Type*} [SeminormedAddCommGroup E] {f : E → E} {x : E} :
    x ∈ normedEscapingSet E f ↔ Tendsto (fun n : ℕ ↦ ‖f^[n] x‖) atTop atTop :=
  Iff.rfl

/-- Single-step invariance of membership in `PaperLib.Dynamics.normedEscapingSet`:
$f(x) \in I(f) \iff x \in I(f)$. -/
theorem mem_normedEscapingSet_apply_iff {E : Type*} [SeminormedAddCommGroup E] {f : E → E}
    {x : E} :
    f x ∈ normedEscapingSet E f ↔ x ∈ normedEscapingSet E f := by
  rw [mem_normedEscapingSet_iff, mem_normedEscapingSet_iff]
  have hseq : (fun n : ℕ ↦ ‖f^[n] (f x)‖) = fun n : ℕ ↦ ‖f^[n + 1] x‖ := by
    funext n
    rw [Function.iterate_succ_apply]
  rw [hseq]
  exact Filter.tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ ‖f^[n] x‖) 1

/-- Complete preimage invariance of `PaperLib.Dynamics.normedEscapingSet`:
$f^{-1}(I(f)) = I(f)$. -/
theorem preimage_normedEscapingSet (E : Type*) [SeminormedAddCommGroup E] (f : E → E) :
    f ⁻¹' normedEscapingSet E f = normedEscapingSet E f :=
  Set.ext fun _ ↦ mem_normedEscapingSet_apply_iff

/-- Forward invariance of `PaperLib.Dynamics.normedEscapingSet`: $f$ maps $I(f)$ into itself. -/
theorem mapsTo_normedEscapingSet (E : Type*) [SeminormedAddCommGroup E] (f : E → E) :
    MapsTo f (normedEscapingSet E f) (normedEscapingSet E f) :=
  fun _ hx ↦ mem_normedEscapingSet_apply_iff.mpr hx

/-- Forward image inclusion for `PaperLib.Dynamics.normedEscapingSet`:
$f(I(f)) \subseteq I(f)$. -/
theorem image_normedEscapingSet_subset (E : Type*) [SeminormedAddCommGroup E] (f : E → E) :
    f '' normedEscapingSet E f ⊆ normedEscapingSet E f :=
  (mapsTo_normedEscapingSet E f).image_subset

/-- Unconditional iterate inclusion for `PaperLib.Dynamics.normedEscapingSet`: for every $k \ge 1$,
$I(f) \subseteq I(f^{[k]})$. -/
theorem normedEscapingSet_subset_iterate (E : Type*) [SeminormedAddCommGroup E] (f : E → E)
    {k : ℕ} (hk : 1 ≤ k) :
    normedEscapingSet E f ⊆ normedEscapingSet E (f^[k]) := by
  intro x hx
  rw [mem_normedEscapingSet_iff] at hx ⊢
  have hmul : Tendsto (fun q : ℕ ↦ k * q) atTop atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr
      ⟨N, fun q hq ↦ hq.trans (Nat.le_mul_of_pos_left q hk)⟩
  have hcomp : (fun q : ℕ ↦ ‖(f^[k])^[q] x‖) = (fun n : ℕ ↦ ‖f^[n] x‖) ∘ fun q ↦ k * q := by
    funext q
    rw [Function.comp_apply, Function.iterate_mul]
  rw [hcomp]
  exact hx.comp hmul

/-- Iterate invariance of `PaperLib.Dynamics.normedEscapingSet` when $f$ maps bounded sets to
bounded sets: for every $k \ge 1$, $I(f^{[k]}) = I(f)$. -/
theorem normedEscapingSet_iterate_of_isBounded_image (E : Type*) [SeminormedAddCommGroup E]
    (f : E → E) {k : ℕ} (hk : 1 ≤ k)
    (hbdd : ∀ s : Set E, Bornology.IsBounded s → Bornology.IsBounded (f '' s)) :
    normedEscapingSet E (f^[k]) = normedEscapingSet E f := by
  refine Subset.antisymm (fun x hx ↦ ?_) (normedEscapingSet_subset_iterate E f hk)
  have hbdd_iter : ∀ j : ℕ, ∀ s : Set E, Bornology.IsBounded s →
      Bornology.IsBounded (f^[j] '' s) := by
    intro j s hs
    induction j with
    | zero => simpa using hs
    | succ j ih =>
      rw [Function.iterate_succ', Set.image_comp]
      exact hbdd _ ih
  rw [mem_normedEscapingSet_iff] at hx ⊢
  rw [Filter.tendsto_atTop]
  intro M
  let B : Set E := ⋃ j ∈ Finset.range k, f^[j] '' closedBall (0 : E) M
  have hB_bdd : Bornology.IsBounded B :=
    (Bornology.isBounded_biUnion_finset (Finset.range k)).mpr fun j _ ↦
      hbdd_iter j _ isBounded_closedBall
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB_bdd
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp ((Filter.tendsto_atTop.mp hx) (C + 1))
  refine eventually_atTop.mpr ⟨k * Q, fun n hn ↦ ?_⟩
  by_contra hlt
  have hleM : ‖f^[n] x‖ ≤ M := le_of_not_ge hlt
  have hmem_ball : f^[n] x ∈ closedBall (0 : E) M := by
    simpa [mem_closedBall, dist_zero_right] using hleM
  have hq : Q ≤ n / k := Nat.le_div_iff_mul_le hk |>.mpr (by rwa [mul_comm])
  by_cases hmod : n % k = 0
  · have hmemB : f^[n] x ∈ B :=
      mem_biUnion (Finset.mem_range.mpr hk) ⟨f^[n] x, hmem_ball, rfl⟩
    have hleC : ‖f^[n] x‖ ≤ C := hC _ hmemB
    have hnq : k * (n / k) = n := by
      have hdiv := Nat.div_add_mod n k
      omega
    have hgeC : C + 1 ≤ ‖f^[n] x‖ := by
      have hq' := hQ (n / k) hq
      rw [← Function.iterate_mul, hnq] at hq'
      exact hq'
    linarith
  · let j : ℕ := k - n % k
    have hj_lt : j < k := by
      have hpos : 0 < n % k := Nat.pos_of_ne_zero hmod
      omega
    have hmemB : f^[j] (f^[n] x) ∈ B :=
      mem_biUnion (Finset.mem_range.mpr hj_lt) (mem_image_of_mem _ hmem_ball)
    have hleC : ‖f^[j] (f^[n] x)‖ ≤ C := hC _ hmemB
    have hjn : j + n = k * (n / k + 1) := by
      have hj_eq : j + n % k = k := Nat.sub_add_cancel (Nat.mod_lt n hk).le
      have hdiv := Nat.div_add_mod n k
      rw [Nat.mul_succ]
      omega
    have hgeC : C + 1 ≤ ‖f^[j] (f^[n] x)‖ := by
      have hq' := hQ (n / k + 1) (by omega)
      rw [← Function.iterate_mul, ← hjn, Function.iterate_add_apply] at hq'
      exact hq'
    linarith

/-- Iterate invariance of `PaperLib.Dynamics.normedEscapingSet` for continuous maps on proper
seminormed spaces: for every $k \ge 1$, $I(f^{[k]}) = I(f)$. -/
theorem normedEscapingSet_iterate (E : Type*) [SeminormedAddCommGroup E] [ProperSpace E]
    {f : E → E} (hf : Continuous f) {k : ℕ} (hk : 1 ≤ k) :
    normedEscapingSet E (f^[k]) = normedEscapingSet E f := by
  refine normedEscapingSet_iterate_of_isBounded_image E f hk fun s hs ↦ ?_
  have hcomp : IsCompact (f '' closure s) := hs.isCompact_closure.image hf
  exact hcomp.isBounded.subset (image_mono subset_closure)

/-- Sharpness witness for `PaperLib.Dynamics.normedEscapingSet_iterate`: without continuity (or
preservation of bounded sets), $I(f^{[2]}) = I(f)$ can fail even on $\mathbb{R}$. -/
theorem exists_not_normedEscapingSet_iterate_eq :
    ∃ f : ℝ → ℝ, normedEscapingSet ℝ (f^[2]) ≠ normedEscapingSet ℝ f := by
  let f : ℝ → ℝ := fun x ↦ if 1 ≤ x then -(x⁻¹) else if x < 0 then (-x)⁻¹ + 1 else 0
  have horb : ∀ q : ℕ, f^[2 * q] 1 = (q + 1 : ℝ) ∧ f^[2 * q + 1] 1 = -((q + 1 : ℝ)⁻¹) := by
    intro q
    induction q with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp [f]
    | succ q ih =>
      have h2q1 : f^[2 * q + 1] 1 = -((q + 1 : ℝ)⁻¹) := ih.2
      have hpos : (0 : ℝ) < (q + 1 : ℝ) := by positivity
      have hneg : -((q + 1 : ℝ)⁻¹) < 0 := neg_lt_zero.mpr (inv_pos.mpr hpos)
      have hnot1 : ¬ (1 : ℝ) ≤ -((q + 1 : ℝ)⁻¹) := by linarith
      have h2q2 : f^[2 * (q + 1)] 1 = ((q + 1 : ℕ) + 1 : ℝ) := by
        calc f^[2 * (q + 1)] 1 = f (f^[2 * q + 1] 1) := by
              rw [show 2 * (q + 1) = (2 * q + 1) + 1 by ring, Function.iterate_succ_apply']
          _ = f (-((q + 1 : ℝ)⁻¹)) := by rw [h2q1]
          _ = (-(-((q + 1 : ℝ)⁻¹)))⁻¹ + 1 := by simp [f, hnot1, hneg]
          _ = ((q + 1 : ℕ) + 1 : ℝ) := by push_cast; simp
      have hge1 : (1 : ℝ) ≤ (q : ℝ) + 1 + 1 := by linarith
      have h2q3 : f^[2 * (q + 1) + 1] 1 = -(((q + 1 : ℕ) + 1 : ℝ)⁻¹) := by
        calc f^[2 * (q + 1) + 1] 1 = f (f^[2 * (q + 1)] 1) := Function.iterate_succ_apply' f _ 1
          _ = f (((q + 1 : ℕ) + 1 : ℝ)) := by rw [h2q2]
          _ = -(((q + 1 : ℕ) + 1 : ℝ)⁻¹) := by push_cast; simp [f, hge1]
      exact ⟨h2q2, h2q3⟩
  refine ⟨f, fun heq ↦ ?_⟩
  have h1_sq : (1 : ℝ) ∈ normedEscapingSet ℝ (f^[2]) := by
    rw [mem_normedEscapingSet_iff]
    have hnorm : (fun q : ℕ ↦ ‖(f^[2])^[q] (1 : ℝ)‖) = fun q : ℕ ↦ (q + 1 : ℝ) := by
      funext q
      rw [← Function.iterate_mul, (horb q).1, Real.norm_of_nonneg (by positivity)]
    rw [hnorm]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h1_f : (1 : ℝ) ∈ normedEscapingSet ℝ f := heq ▸ h1_sq
  rw [mem_normedEscapingSet_iff, Filter.tendsto_atTop] at h1_f
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1_f 2)
  have hodd : ‖f^[2 * N + 1] 1‖ ≤ 1 := by
    rw [(horb N).2, norm_neg, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
  have hge := hN (2 * N + 1) (by omega)
  linarith

/-- Any point whose forward orbit under $f : E \to E$ is bounded does not belong to
`PaperLib.Dynamics.normedEscapingSet`. -/
theorem notMem_normedEscapingSet_of_isBounded_range {E : Type*} [SeminormedAddCommGroup E]
    {f : E → E} {x : E} (hbdd : Bornology.IsBounded (Set.range fun n : ℕ ↦ f^[n] x)) :
    x ∉ normedEscapingSet E f := by
  intro hx
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp ((Filter.tendsto_atTop.mp (mem_normedEscapingSet_iff.mp hx)) (C + 1))
  have hle : ‖f^[N] x‖ ≤ C := hC _ ⟨N, rfl⟩
  have hge : C + 1 ≤ ‖f^[N] x‖ := hN N le_rfl
  linarith

/-- Every periodic point of $f : E \to E$ has bounded forward orbit, so
`PaperLib.Dynamics.normedEscapingSet` is disjoint from `Function.periodicPts`. -/
theorem normedEscapingSet_disjoint_periodicPts (E : Type*) [SeminormedAddCommGroup E]
    (f : E → E) :
    Disjoint (normedEscapingSet E f) (Function.periodicPts f) := by
  refine Set.disjoint_left.mpr fun x hx hper ↦ ?_
  obtain ⟨p, hp, hfix⟩ := hper
  have hrange : Set.range (fun n : ℕ ↦ f^[n] x) ⊆ (fun r : Fin p ↦ f^[r.1] x) '' Set.univ := by
    rintro _ ⟨n, rfl⟩
    refine ⟨⟨n % p, Nat.mod_lt n hp⟩, mem_univ _, ?_⟩
    have hdiv : n % p + p * (n / p) = n := by
      have h := Nat.div_add_mod n p
      omega
    have hfix' : (f^[p])^[n / p] x = x := Function.IsFixedPt.iterate hfix (n / p)
    calc f^[n % p] x = f^[n % p] ((f^[p])^[n / p] x) := by rw [hfix']
      _ = f^[n % p + p * (n / p)] x := by rw [← Function.iterate_mul, Function.iterate_add_apply]
      _ = f^[n] x := by rw [hdiv]
  have hfin : (Set.range fun n : ℕ ↦ f^[n] x).Finite :=
    ((Set.finite_univ : (Set.univ : Set (Fin p)).Finite).image _).subset hrange
  exact notMem_normedEscapingSet_of_isBounded_range hfin.isBounded hx

/-- Preconnectedness of `PaperLib.Dynamics.normedEscapingSet` from a dense preconnected subset
$C \subseteq I(f)$ with $I(f) \subseteq \overline{C}$. -/
theorem isPreconnected_normedEscapingSet_of_dense_subset {E : Type*} [SeminormedAddCommGroup E]
    {f : E → E} {C : Set E} (hC : IsPreconnected C) (hC_sub : C ⊆ normedEscapingSet E f)
    (hdense : normedEscapingSet E f ⊆ closure C) :
    IsPreconnected (normedEscapingSet E f) :=
  hC.subset_closure hC_sub hdense

/-- Connectedness of `PaperLib.Dynamics.normedEscapingSet` from a dense connected subset
$C \subseteq I(f)$ with $I(f) \subseteq \overline{C}$. -/
theorem isConnected_normedEscapingSet_of_dense_subset {E : Type*} [SeminormedAddCommGroup E]
    {f : E → E} {C : Set E} (hC : IsConnected C) (hC_sub : C ⊆ normedEscapingSet E f)
    (hdense : normedEscapingSet E f ⊆ closure C) :
    IsConnected (normedEscapingSet E f) :=
  hC.subset_closure hC_sub hdense

/-- Connectedness of `PaperLib.Dynamics.normedEscapingSet` from a globally dense connected subset
$C \subseteq I(f)$. -/
theorem isConnected_normedEscapingSet_of_dense {E : Type*} [SeminormedAddCommGroup E]
    {f : E → E} {C : Set E} (hC : IsConnected C) (hC_sub : C ⊆ normedEscapingSet E f)
    (hdense : Dense C) :
    IsConnected (normedEscapingSet E f) :=
  isConnected_normedEscapingSet_of_dense_subset hC hC_sub fun x _ ↦ hdense x

/-- The escaping set of the identity map on any seminormed additive commutative group is empty. -/
theorem normedEscapingSet_id (E : Type*) [SeminormedAddCommGroup E] :
    normedEscapingSet E id = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  exact notMem_normedEscapingSet_of_isBounded_range
    ((Bornology.isBounded_singleton (x := x)).subset (by rintro _ ⟨n, rfl⟩; simp)) hx

/-- The escaping set of any constant map on a seminormed additive commutative group is empty. -/
theorem normedEscapingSet_const (E : Type*) [SeminormedAddCommGroup E] (c : E) :
    normedEscapingSet E (fun _ ↦ c) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  have hsub : (Set.range fun n : ℕ ↦ (fun _ : E ↦ c)^[n] x) ⊆ {x, c} := by
    rintro _ ⟨_ | n, rfl⟩
    · exact mem_insert x {c}
    · dsimp only
      rw [Function.iterate_succ_apply']
      exact mem_insert_of_mem x (mem_singleton c)
  exact notMem_normedEscapingSet_of_isBounded_range
    ((({x, c} : Set E).toFinite.isBounded).subset hsub) hx

/-- For any real normed space $E$ and scalar $c > 1$, the escaping set of $x \mapsto c \cdot x$
is $E \setminus \{0\}$. -/
theorem normedEscapingSet_smul_of_one_lt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 1 < c) :
    normedEscapingSet E (fun x ↦ c • x) = {0}ᶜ := by
  ext x
  rw [mem_normedEscapingSet_iff, mem_compl_iff, mem_singleton_iff]
  have hc0 : 0 ≤ c := by linarith
  have hnorm : (fun n : ℕ ↦ ‖(fun y : E ↦ c • y)^[n] x‖) = fun n : ℕ ↦ c ^ n * ‖x‖ := by
    funext n
    rw [smul_iterate, norm_smul, Real.norm_of_nonneg (pow_nonneg hc0 n)]
  rw [hnorm]
  constructor
  · intro htend h0
    subst h0
    simp only [norm_zero, mul_zero] at htend
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Filter.tendsto_atTop.mp htend) 1)
    linarith [hN N le_rfl]
  · intro hx0
    exact (tendsto_pow_atTop_atTop_of_one_lt hc).atTop_mul_const (norm_pos_iff.mpr hx0)

/-- The escaping set of $x \mapsto 2x$ on $\mathbb{R}^d$ is $\mathbb{R}^d \setminus \{0\}$. -/
theorem normedEscapingSet_two_smul (d : ℕ) :
    normedEscapingSet (EuclideanSpace ℝ (Fin d)) (fun x ↦ (2 : ℝ) • x) = {0}ᶜ :=
  normedEscapingSet_smul_of_one_lt (EuclideanSpace ℝ (Fin d)) (by norm_num : (1 : ℝ) < 2)

/-- For $d \ge 1$, the escaping set of $x \mapsto 2x$ on $\mathbb{R}^d$ is nonempty. -/
theorem nonempty_normedEscapingSet_two_smul {d : ℕ} (hd : 0 < d) :
    (normedEscapingSet (EuclideanSpace ℝ (Fin d)) (fun x ↦ (2 : ℝ) • x)).Nonempty := by
  rw [normedEscapingSet_two_smul]
  refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, fun h0 ↦ ?_⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h0
  simp at h1

/-- For $d \ge 2$, the quasi-Fatou set of $x \mapsto 2x$ on $\mathbb{R}^d$ coincides with its
escaping set $\mathbb{R}^d \setminus \{0\}$. -/
theorem conformalQuasiFatouSet_two_smul_eq_normedEscapingSet {d : ℕ} (hd : 2 ≤ d) :
    conformalQuasiFatouSet d (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • x) =
      normedEscapingSet (EuclideanSpace ℝ (Fin d)) (fun x ↦ (2 : ℝ) • x) := by
  rw [conformalQuasiFatouSet_two_smul hd, normedEscapingSet_two_smul]

end EscapingSet

end PaperLib.Dynamics
