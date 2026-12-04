module

public import PaperLib.Dynamics.Topological.DeaconuRenault.Groupoid
public import PaperLib.Topology.EtaleGroupoid.Effective

import Mathlib.Tactic.FinCases

/-!
# Effectiveness, Isotropy, and Joint Effectiveness of Deaconu–Renault Groupoids

Building on `PaperLib.Dynamics.Topological.DeaconuRenault.Groupoid` and
`PaperLib.Topology.EtaleGroupoid.Effective`, this module develops the étale and effectiveness
theory for Deaconu–Renault groupoids `PaperLib.Dynamics.DeaconuRenaultObj d X`:

* **Étale structure and invariant sets**:
  `PaperLib.Dynamics.instIsEtaleGroupoidDeaconuRenaultObj` equips `DeaconuRenaultObj d X` with
  `TopologicalGroupoid.IsEtaleGroupoid`; `PaperLib.Dynamics.isInvariant_deaconuRenault_iff`
  characterizes groupoid-invariant subsets as bidirectional `T_i`-invariant subsets of `X`.
* **Locally periodic and eventual-orbit loci ($d = 1$)**:
  `PaperLib.Dynamics.locallyPeriodicPts` ($\mathcal{P}_p(T)$),
  `PaperLib.Dynamics.locallyPeriodicSet` ($\mathcal{P}(T)$), and
  `PaperLib.Dynamics.orbitLocallyPeriodic` ($\mathcal{O}_{\mathrm{per}}(T)$), with openness, forward
  invariance and homeomorphic restriction on $\mathcal{P}(T)$, and full invariance of
  $\mathcal{O}_{\mathrm{per}}(T)$.
* **Non-effective locus and global effectiveness ($d = 1$)**:
  `PaperLib.Dynamics.compl_effectiveUnits_deaconuRenaultObj_one` proves
  `(TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 X))ᶜ = val ⁻¹' orbitLocallyPeriodic T`
  without Hausdorffness on `X`, yielding `isEffectiveGroupoid_deaconuRenaultObj_one_iff` and
  `isEffectiveGroupoid_deaconuRenaultObj_one_iff_locallyPeriodicSet_eq_empty`.
* **Rank-1 isotropy and joint effectiveness**:
  `PaperLib.Dynamics.exists_rankOne_isotropy_subsingleton_or_mulEquiv_int` shows every vertex
  isotropy group is trivial or `Multiplicative ℤ`, whence every rank-1 Deaconu–Renault groupoid is
  jointly effective where effective
  (`PaperLib.Dynamics.isJointlyEffectiveWhereEffective_deaconuRenaultObj_one`).
* **Concrete `[Nontrivial]` witnesses**: effectiveness of `oneSidedBernoulliShift`,
  non-effectiveness of `id` on `Bool`, strictness
  $\mathcal{P} \subsetneq \mathcal{O}_{\mathrm{per}}$ for a constant local homeomorphism on
  `Bool`, and a mixed LCH witness on `Bool ⊕ (ℕ → Bool)`.

## Main declarations

* `PaperLib.Dynamics.instIsEtaleGroupoidDeaconuRenaultObj`,
  `PaperLib.Dynamics.isInvariant_deaconuRenault_iff`,
  `PaperLib.Dynamics.isInvariant_deaconuRenault_iterate_iff`
* `PaperLib.Dynamics.locallyPeriodicPts`, `PaperLib.Dynamics.locallyPeriodicSet`,
  `PaperLib.Dynamics.orbitLocallyPeriodic`, `PaperLib.Dynamics.isOpen_locallyPeriodicPts`,
  `PaperLib.Dynamics.isOpen_locallyPeriodicSet`, `PaperLib.Dynamics.mem_locallyPeriodicSet_apply`,
  `PaperLib.Dynamics.bijOn_locallyPeriodicSet`, `PaperLib.Dynamics.locallyPeriodicHomeomorph`,
  `PaperLib.Dynamics.isOpen_orbitLocallyPeriodic`,
  `PaperLib.Dynamics.mem_orbitLocallyPeriodic_apply_iff`,
  `PaperLib.Dynamics.isInvariant_orbitLocallyPeriodic`
* `PaperLib.Dynamics.compl_effectiveUnits_deaconuRenaultObj_one`,
  `PaperLib.Dynamics.image_val_compl_effectiveUnits_deaconuRenaultObj_one`,
  `PaperLib.Dynamics.effectiveUnits_deaconuRenaultObj_one`,
  `PaperLib.Dynamics.isEffectiveGroupoid_deaconuRenaultObj_one_iff`,
  `PaperLib.Dynamics.isEffectiveGroupoid_deaconuRenaultObj_one_iff_locallyPeriodicSet_eq_empty`
* `PaperLib.Dynamics.exists_rankOne_isotropy_subsingleton_or_mulEquiv_int`,
  `PaperLib.Dynamics.isJointlyEffectiveWhereEffective_deaconuRenaultObj_one`,
  `PaperLib.Dynamics.isJointlyEffectiveWhereEffective_of_isLocalHomeomorph`
* `PaperLib.Dynamics.locallyPeriodicPts_oneSidedBernoulliShift_eq_empty`,
  `PaperLib.Dynamics.locallyPeriodicSet_oneSidedBernoulliShift_eq_empty`,
  `PaperLib.Dynamics.orbitLocallyPeriodic_oneSidedBernoulliShift_eq_empty`,
  `PaperLib.Dynamics.isEffectiveGroupoid_oneSidedBernoulliShift`

## References

- J. H. Brown, L. O. Clark, C. Farthing, and A. Sims, *Simplicity of algebras associated to étale
  groupoids*, Semigroup Forum (2014), DOI: `10.1007/s00233-013-9546-z`.
- V. Deaconu, *Groupoids Associated with Endomorphisms*, Transactions of the American Mathematical
  Society (1995), DOI: `10.1090/s0002-9947-1995-1233967-5`.
- J. Renault, *A Groupoid Approach to C*-Algebras*, Lecture Notes in Mathematics, Springer (1980),
  DOI: `10.1007/bfb0091072`.
-/

public section

open CategoryTheory Filter Set Topology

namespace PaperLib.Dynamics

/-! ### Étale groupoid structure and invariant object sets -/

section EtaleAndInvariant

/-- The Deaconu–Renault groupoid of commuting local homeomorphisms is an étale topological
groupoid. -/
instance instIsEtaleGroupoidDeaconuRenaultObj (d : ℕ) (X : Type*) [TopologicalSpace X]
    [AddAction (Fin d → ℕ) X] [IsLocalHomeomorphAddAction d X] :
    TopologicalGroupoid.IsEtaleGroupoid (DeaconuRenaultObj d X) where
  isLocalHomeomorph_source := isLocalHomeomorph_source_deaconuRenaultObj

private lemma vadd_mem_iff_of_forall_piSingle {d : ℕ} {X : Type*} [AddAction (Fin d → ℕ) X]
    {U : Set X} (hU : ∀ (i : Fin d) (x : X), (Pi.single i 1 : Fin d → ℕ) +ᵥ x ∈ U ↔ x ∈ U)
    (m : Fin d → ℕ) (x : X) : m +ᵥ x ∈ U ↔ x ∈ U := by
  have hsingle : ∀ (i : Fin d) (k : ℕ) (y : X),
      (Pi.single i k : Fin d → ℕ) +ᵥ y ∈ U ↔ y ∈ U := by
    intro i k y
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      rw [Pi.single_add, add_vadd]
      exact (ih _).trans (hU i y)
  have hsum : ∀ (s : Finset (Fin d)) (y : X),
      (∑ i ∈ s, (Pi.single i (m i) : Fin d → ℕ)) +ᵥ y ∈ U ↔ y ∈ U := by
    intro s y
    classical
    induction s using Finset.induction generalizing y with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, add_vadd]
      exact (hsingle i (m i) _).trans (ih y)
  simpa only [Finset.univ_sum_single] using hsum Finset.univ x

/-- A subset of `DeaconuRenaultObj d X` lifted from `U : Set X` is groupoid-invariant if and
only if `U` is invariant (both forward and backward) under every coordinate generator. -/
theorem isInvariant_deaconuRenault_iff {d : ℕ} {X : Type*} [AddAction (Fin d → ℕ) X]
    (U : Set X) :
    TopologicalGroupoid.IsInvariant ((fun x : DeaconuRenaultObj d X ↦ x.val) ⁻¹' U) ↔
      ∀ (i : Fin d) (x : X), ((Pi.single i 1 : Fin d → ℕ) +ᵥ x ∈ U ↔ x ∈ U) := by
  rw [TopologicalGroupoid.isInvariant_iff]
  refine ⟨fun h i x ↦ ?_, fun h a ha ↦ ?_⟩
  · let e : Fin d → ℕ := Pi.single i 1
    let f : (⟨x⟩ : DeaconuRenaultObj d X) ⟶ ⟨e +ᵥ x⟩ :=
      ⟨natToIntTuple 0 - natToIntTuple e, 0, e, rfl, zero_vadd (Fin d → ℕ) (e +ᵥ x)⟩
    let a : Quiver.Total (DeaconuRenaultObj d X) := ⟨⟨x⟩, ⟨e +ᵥ x⟩, f⟩
    exact ((TopologicalGroupoid.isInvariant_iff.mpr h).left_mem_iff a).symm
  · rcases a.hom.2 with ⟨m, n, -, hv⟩
    have h1 : n +ᵥ a.left.val ∈ U := (vadd_mem_iff_of_forall_piSingle h n a.left.val).mpr ha
    rw [← hv] at h1
    exact (vadd_mem_iff_of_forall_piSingle h m a.right.val).mp h1

/-- For the rank-1 action generated by `T : X → X`, groupoid invariance of a subset lifted from
`U : Set X` is equivalent to full `T`-invariance `T x ∈ U ↔ x ∈ U`. -/
theorem isInvariant_deaconuRenault_iterate_iff {X : Type*} (T : X → X) (U : Set X) :
    let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
    TopologicalGroupoid.IsInvariant ((fun x : DeaconuRenaultObj 1 X ↦ x.val) ⁻¹' U) ↔
      ∀ x : X, (T x ∈ U ↔ x ∈ U) := by
  let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
  dsimp only
  rw [isInvariant_deaconuRenault_iff]
  refine ⟨fun h x ↦ ?_, fun h i x ↦ ?_⟩
  · have hx := h 0 x
    change T^[((Pi.single (0 : Fin 1) 1 : Fin 1 → ℕ) 0)] x ∈ U ↔ x ∈ U at hx
    simpa using hx
  · fin_cases i
    change T^[((Pi.single (0 : Fin 1) 1 : Fin 1 → ℕ) 0)] x ∈ U ↔ x ∈ U
    simpa using h x

end EtaleAndInvariant

/-! ### Locally periodic locus and eventual orbit periodicity -/

section LocallyPeriodic

/-- The open locus $\mathcal{P}_p(T)$ of points admitting a neighborhood on which `T^[p]` agrees
with the identity (for `p > 0`). -/
@[expose]
def locallyPeriodicPts {X : Type*} [TopologicalSpace X] (T : X → X) (p : ℕ) : Set X :=
  {x : X | 0 < p ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, T^[p] y = y}

/-- Definitional unfolding of `PaperLib.Dynamics.locallyPeriodicPts`. -/
theorem locallyPeriodicPts_def {X : Type*} [TopologicalSpace X] (T : X → X) (p : ℕ) :
    locallyPeriodicPts T p =
      {x : X | 0 < p ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, T^[p] y = y} := rfl

/-- Membership characterization for `PaperLib.Dynamics.locallyPeriodicPts`. -/
@[grind =]
theorem mem_locallyPeriodicPts_iff {X : Type*} [TopologicalSpace X] {T : X → X} {p : ℕ}
    {x : X} :
    x ∈ locallyPeriodicPts T p ↔
      0 < p ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, T^[p] y = y := Iff.rfl

/-- Filter-germ characterization of `PaperLib.Dynamics.locallyPeriodicPts`: `x ∈ P_p(T)` iff
`0 < p` and `T^[p]` agrees with `id` in a neighborhood of `x`. -/
theorem mem_locallyPeriodicPts_iff_eventuallyEq {X : Type*} [TopologicalSpace X] {T : X → X}
    {p : ℕ} {x : X} :
    x ∈ locallyPeriodicPts T p ↔ 0 < p ∧ T^[p] =ᶠ[𝓝 x] id := by
  rw [mem_locallyPeriodicPts_iff, Filter.EventuallyEq, Filter.eventually_iff, mem_nhds_iff]
  exact ⟨fun ⟨hp, U, hU, hxU, hfix⟩ ↦ ⟨hp, U, fun y hyU ↦ hfix y hyU, hU, hxU⟩,
    fun ⟨hp, U, hsub, hU, hxU⟩ ↦ ⟨hp, U, hU, hxU, fun y hyU ↦ hsub hyU⟩⟩

/-- At period `0`, `locallyPeriodicPts T 0` is empty. -/
@[simp]
theorem locallyPeriodicPts_zero {X : Type*} [TopologicalSpace X] (T : X → X) :
    locallyPeriodicPts T 0 = ∅ := by ext x; simp [mem_locallyPeriodicPts_iff]

/-- For `0 < p`, `locallyPeriodicPts T p` is the interior of the fixed-point set of `T^[p]`. -/
theorem locallyPeriodicPts_eq_interior {X : Type*} [TopologicalSpace X] (T : X → X) {p : ℕ}
    (hp : 0 < p) :
    locallyPeriodicPts T p = interior {x : X | T^[p] x = x} := by
  ext x; rw [mem_locallyPeriodicPts_iff, mem_interior]
  exact ⟨fun ⟨_, U, hU, hxU, hfix⟩ ↦ ⟨U, fun y hyU ↦ hfix y hyU, hU, hxU⟩,
    fun ⟨U, hsub, hU, hxU⟩ ↦ ⟨hp, U, hU, hxU, fun y hyU ↦ hsub hyU⟩⟩

/-- Every `locallyPeriodicPts T p` is open in `X`. -/
theorem isOpen_locallyPeriodicPts {X : Type*} [TopologicalSpace X] (T : X → X) (p : ℕ) :
    IsOpen (locallyPeriodicPts T p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [locallyPeriodicPts_eq_interior T hp]; exact isOpen_interior

/-- The union $\mathcal{P}(T) = \bigcup_{p \ge 1} \mathcal{P}_p(T)$ of all locally periodic
loci. -/
@[expose]
def locallyPeriodicSet {X : Type*} [TopologicalSpace X] (T : X → X) : Set X :=
  ⋃ p : ℕ, locallyPeriodicPts T p

/-- Definitional unfolding of `PaperLib.Dynamics.locallyPeriodicSet`. -/
theorem locallyPeriodicSet_def {X : Type*} [TopologicalSpace X] (T : X → X) :
    locallyPeriodicSet T = ⋃ p : ℕ, locallyPeriodicPts T p := rfl

/-- Membership characterization for `PaperLib.Dynamics.locallyPeriodicSet`. -/
@[grind =]
theorem mem_locallyPeriodicSet_iff {X : Type*} [TopologicalSpace X] {T : X → X} {x : X} :
    x ∈ locallyPeriodicSet T ↔ ∃ p : ℕ, x ∈ locallyPeriodicPts T p := Set.mem_iUnion

/-- The locally periodic set `locallyPeriodicSet T` is open in `X`. -/
theorem isOpen_locallyPeriodicSet {X : Type*} [TopologicalSpace X] (T : X → X) :
    IsOpen (locallyPeriodicSet T) := by
  rw [locallyPeriodicSet_def]; exact isOpen_iUnion (isOpen_locallyPeriodicPts T)

/-- Filter-germ characterization of `PaperLib.Dynamics.locallyPeriodicSet`. -/
theorem locallyPeriodicSet_eventually_eq {X : Type*} [TopologicalSpace X] {T : X → X} {x : X} :
    x ∈ locallyPeriodicSet T ↔ ∃ p : ℕ, 0 < p ∧ T^[p] =ᶠ[𝓝 x] id := by
  simp_rw [mem_locallyPeriodicSet_iff, mem_locallyPeriodicPts_iff_eventuallyEq]

/-- A local homeomorphism maps `locallyPeriodicPts T p` into itself. -/
theorem mem_locallyPeriodicPts_apply {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsLocalHomeomorph T) {p : ℕ} {x : X} (hx : x ∈ locallyPeriodicPts T p) :
    T x ∈ locallyPeriodicPts T p := by
  rcases mem_locallyPeriodicPts_iff.mp hx with ⟨hp, U, hU, hxU, hfix⟩
  refine mem_locallyPeriodicPts_iff.mpr ⟨hp, T '' U, hT.isOpenMap U hU, ⟨x, hxU, rfl⟩, ?_⟩
  rintro z ⟨y, hyU, rfl⟩
  rw [← Function.iterate_succ_apply T p y, Function.iterate_succ_apply' T p y, hfix y hyU]

/-- A local homeomorphism maps `locallyPeriodicSet T` into itself. -/
theorem mem_locallyPeriodicSet_apply {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsLocalHomeomorph T) {x : X} (hx : x ∈ locallyPeriodicSet T) :
    T x ∈ locallyPeriodicSet T := by
  rcases mem_locallyPeriodicSet_iff.mp hx with ⟨p, hp⟩
  exact mem_locallyPeriodicSet_iff.mpr ⟨p, mem_locallyPeriodicPts_apply hT hp⟩

/-- Iterates of a local homeomorphism preserve `locallyPeriodicSet T` forward. -/
theorem mem_locallyPeriodicSet_iterate {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsLocalHomeomorph T) {x : X} (hx : x ∈ locallyPeriodicSet T) :
    ∀ l : ℕ, T^[l] x ∈ locallyPeriodicSet T
  | 0 => hx
  | l + 1 => by
    rw [Function.iterate_succ_apply']
    exact mem_locallyPeriodicSet_apply hT (mem_locallyPeriodicSet_iterate hT hx l)

/-- `T` maps `locallyPeriodicSet T` into itself whenever `T` is a local homeomorphism. -/
theorem mapsTo_locallyPeriodicSet {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsLocalHomeomorph T) :
    Set.MapsTo T (locallyPeriodicSet T) (locallyPeriodicSet T) :=
  fun _ hx ↦ mem_locallyPeriodicSet_apply hT hx

/-- `T` is injective on `locallyPeriodicSet T` for any self-map `T : X → X`. -/
theorem injOn_locallyPeriodicSet {X : Type*} [TopologicalSpace X] (T : X → X) :
    Set.InjOn T (locallyPeriodicSet T) := by
  intro x hx y hy hxy
  rcases mem_locallyPeriodicSet_iff.mp hx with ⟨p, hp, U, _, hxU, hfixU⟩
  rcases mem_locallyPeriodicSet_iff.mp hy with ⟨q, hq, V, _, hyV, hfixV⟩
  have hxpq : T^[p * q] x = x := by
    rw [Function.iterate_mul]; exact Function.IsFixedPt.iterate (hfixU x hxU) q
  have hypq : T^[p * q] y = y := by
    rw [mul_comm, Function.iterate_mul]; exact Function.IsFixedPt.iterate (hfixV y hyV) p
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hp hq).ne'
  calc
    x = T^[p * q] x := hxpq.symm
    _ = T^[k] (T x) := by rw [hk, Function.iterate_succ_apply]
    _ = T^[k] (T y) := by rw [hxy]
    _ = T^[p * q] y := by rw [← Function.iterate_succ_apply, ← hk]
    _ = y := hypq

/-- A local homeomorphism `T` maps `locallyPeriodicSet T` surjectively onto itself. -/
theorem surjOn_locallyPeriodicSet {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsLocalHomeomorph T) :
    Set.SurjOn T (locallyPeriodicSet T) (locallyPeriodicSet T) := by
  intro x hx
  rcases mem_locallyPeriodicSet_iff.mp hx with ⟨p, hp, U, _, hxU, hfix⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  refine ⟨T^[k] x, mem_locallyPeriodicSet_iterate hT hx k, ?_⟩
  rw [← Function.iterate_succ_apply' T k x]; exact hfix x hxU

/-- A local homeomorphism restricts to a bijection from `locallyPeriodicSet T` to itself. -/
theorem bijOn_locallyPeriodicSet {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsLocalHomeomorph T) :
    Set.BijOn T (locallyPeriodicSet T) (locallyPeriodicSet T) :=
  ⟨mapsTo_locallyPeriodicSet hT, injOn_locallyPeriodicSet T, surjOn_locallyPeriodicSet hT⟩

/-- A local homeomorphism restricts to a self-homeomorphism on the open set
`locallyPeriodicSet T`. -/
@[expose]
noncomputable def locallyPeriodicHomeomorph {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsLocalHomeomorph T) : locallyPeriodicSet T ≃ₜ locallyPeriodicSet T :=
  let f : locallyPeriodicSet T → locallyPeriodicSet T :=
    (mapsTo_locallyPeriodicSet hT).restrict T _ _
  have hopen : IsOpenMap f := fun W hW ↦ by
    have hP : IsOpen (locallyPeriodicSet T) := isOpen_locallyPeriodicSet T
    have himg : f '' W = Subtype.val ⁻¹' (T '' (Subtype.val '' W)) := by
      ext ⟨z, hz⟩
      exact ⟨fun ⟨⟨a, ha⟩, haW, haz⟩ ↦ ⟨a, ⟨⟨a, ha⟩, haW, rfl⟩, congrArg Subtype.val haz⟩,
        fun ⟨_, ⟨⟨b, hb⟩, hbW, rfl⟩, hab⟩ ↦ ⟨⟨b, hb⟩, hbW, Subtype.ext hab⟩⟩
    rw [himg]
    exact (hT.isOpenMap _ (hP.isOpenEmbedding_subtypeVal.isOpenMap _ hW)).preimage
      continuous_subtype_val
  (Equiv.ofBijective f (bijOn_locallyPeriodicSet hT).bijective).toHomeomorphOfContinuousOpen
    (hT.continuous.restrict (mapsTo_locallyPeriodicSet hT)) hopen

/-- Evaluation of `PaperLib.Dynamics.locallyPeriodicHomeomorph`. -/
@[simp]
theorem locallyPeriodicHomeomorph_apply {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsLocalHomeomorph T) (x : locallyPeriodicSet T) :
    (locallyPeriodicHomeomorph hT x : X) = T x :=
  rfl

/-- When `T` is an injective local homeomorphism, `locallyPeriodicSet T` is both forward and
backward `T`-invariant. -/
theorem mem_locallyPeriodicSet_apply_iff_of_injective {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsLocalHomeomorph T) (hTinj : Function.Injective T) {x : X} :
    T x ∈ locallyPeriodicSet T ↔ x ∈ locallyPeriodicSet T := by
  refine ⟨fun hTx ↦ ?_, mem_locallyPeriodicSet_apply hT⟩
  rcases mem_locallyPeriodicSet_iff.mp hTx with ⟨p, hp, W, hW, hxW, hfix⟩
  refine mem_locallyPeriodicSet_iff.mpr ⟨p, hp, T ⁻¹' W, hW.preimage hT.continuous, hxW, ?_⟩
  intro y hy
  apply hTinj
  rw [← Function.iterate_succ_apply' T p y, Function.iterate_succ_apply T p y]
  exact hfix (T y) hy

/-- The eventual locally periodic orbit locus
$\mathcal{O}_{\mathrm{per}}(T) = \{x \in X \mid \exists l \in \mathbb{N},\, T^{[l]} x \in
\mathcal{P}(T)\}$. -/
@[expose]
def orbitLocallyPeriodic {X : Type*} [TopologicalSpace X] (T : X → X) : Set X :=
  {x : X | ∃ l : ℕ, T^[l] x ∈ locallyPeriodicSet T}

/-- Definitional unfolding of `PaperLib.Dynamics.orbitLocallyPeriodic`. -/
theorem orbitLocallyPeriodic_def {X : Type*} [TopologicalSpace X] (T : X → X) :
    orbitLocallyPeriodic T = {x : X | ∃ l : ℕ, T^[l] x ∈ locallyPeriodicSet T} := rfl

/-- Membership characterization for `PaperLib.Dynamics.orbitLocallyPeriodic`. -/
@[grind =]
theorem mem_orbitLocallyPeriodic_iff {X : Type*} [TopologicalSpace X] {T : X → X} {x : X} :
    x ∈ orbitLocallyPeriodic T ↔ ∃ l : ℕ, T^[l] x ∈ locallyPeriodicSet T := Iff.rfl

/-- Every locally periodic point lies in `orbitLocallyPeriodic T` (with `l = 0`). -/
theorem locallyPeriodicSet_subset_orbitLocallyPeriodic {X : Type*} [TopologicalSpace X]
    (T : X → X) : locallyPeriodicSet T ⊆ orbitLocallyPeriodic T :=
  fun _ hx ↦ mem_orbitLocallyPeriodic_iff.mpr ⟨0, hx⟩

/-- Union formula `orbitLocallyPeriodic T = ⋃ l : ℕ, (T^[l]) ⁻¹' locallyPeriodicSet T`. -/
theorem orbitLocallyPeriodic_eq_iUnion {X : Type*} [TopologicalSpace X] (T : X → X) :
    orbitLocallyPeriodic T = ⋃ l : ℕ, (T^[l]) ⁻¹' locallyPeriodicSet T := by
  ext x; simp [mem_orbitLocallyPeriodic_iff]

/-- `orbitLocallyPeriodic T` is open whenever `T` is continuous. -/
theorem isOpen_orbitLocallyPeriodic {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : Continuous T) : IsOpen (orbitLocallyPeriodic T) := by
  rw [orbitLocallyPeriodic_eq_iUnion]
  exact isOpen_iUnion fun l ↦ (isOpen_locallyPeriodicSet T).preimage (hT.iterate l)

/-- For a local homeomorphism `T`, `orbitLocallyPeriodic T` is invariant in both directions:
`T x ∈ orbitLocallyPeriodic T ↔ x ∈ orbitLocallyPeriodic T`. -/
theorem mem_orbitLocallyPeriodic_apply_iff {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsLocalHomeomorph T) {x : X} :
    T x ∈ orbitLocallyPeriodic T ↔ x ∈ orbitLocallyPeriodic T := by
  simp only [mem_orbitLocallyPeriodic_iff]
  refine ⟨fun ⟨l, hl⟩ ↦ ⟨l + 1, by simpa only [Function.iterate_succ_apply] using hl⟩, ?_⟩
  rintro ⟨l, hl⟩
  cases l with
  | zero => exact ⟨0, mem_locallyPeriodicSet_apply hT hl⟩
  | succ l => exact ⟨l, by simpa only [Function.iterate_succ_apply] using hl⟩

/-- Equivalence between eventual local periodicity and meeting `locallyPeriodicSet T` along the
Deaconu–Renault equivalence relation `T^[m] x = T^[n] y`. -/
theorem mem_orbitLocallyPeriodic_iff_exists_iterate_eq {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsLocalHomeomorph T) {x : X} :
    x ∈ orbitLocallyPeriodic T ↔
      ∃ (m n : ℕ) (y : X), T^[m] x = T^[n] y ∧ y ∈ locallyPeriodicSet T :=
  ⟨fun hx ↦ let ⟨l, hl⟩ := mem_orbitLocallyPeriodic_iff.mp hx; ⟨l, 0, T^[l] x, rfl, hl⟩,
    fun ⟨m, n, _, hmn, hy⟩ ↦ mem_orbitLocallyPeriodic_iff.mpr
      ⟨m, hmn ▸ mem_locallyPeriodicSet_iterate hT hy n⟩⟩

/-- When `T` is an injective local homeomorphism, `orbitLocallyPeriodic T` coincides with
`locallyPeriodicSet T`. -/
theorem orbitLocallyPeriodic_eq_locallyPeriodicSet_of_injective {X : Type*} [TopologicalSpace X]
    {T : X → X} (hT : IsLocalHomeomorph T) (hTinj : Function.Injective T) :
    orbitLocallyPeriodic T = locallyPeriodicSet T := by
  refine Subset.antisymm (fun x hx ↦ ?_) (locallyPeriodicSet_subset_orbitLocallyPeriodic T)
  rcases mem_orbitLocallyPeriodic_iff.mp hx with ⟨l, hl⟩
  induction l with
  | zero => exact hl
  | succ l ih =>
    rw [Function.iterate_succ_apply'] at hl
    exact ih ((mem_locallyPeriodicSet_apply_iff_of_injective hT hTinj).mp hl)

/-- The preimage of `orbitLocallyPeriodic T` in `DeaconuRenaultObj 1 X` is groupoid-invariant. -/
theorem isInvariant_orbitLocallyPeriodic {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsLocalHomeomorph T) :
    let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
    TopologicalGroupoid.IsInvariant
      ((fun x : DeaconuRenaultObj 1 X ↦ x.val) ⁻¹' orbitLocallyPeriodic T) :=
  (isInvariant_deaconuRenault_iterate_iff T _).mpr fun _ ↦ mem_orbitLocallyPeriodic_apply_iff hT

end LocallyPeriodic

/-! ### Non-effective locus and effectiveness characterization ($d = 1$) -/

section NonEffectiveLocus

private lemma isLocalHomeomorph_iterate {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : IsLocalHomeomorph f) : ∀ k : ℕ, IsLocalHomeomorph (f^[k])
  | 0 => (Homeomorph.refl X).isLocalHomeomorph
  | k + 1 => by
    simpa only [Function.iterate_succ'] using hf.comp (isLocalHomeomorph_iterate hf k)

private lemma vadd_fin1_eq_iterate {X : Type*} [AddAction (Fin 1 → ℕ) X] (m : Fin 1 → ℕ) (x : X) :
    m +ᵥ x = (fun y : X ↦ (Pi.single 0 1 : Fin 1 → ℕ) +ᵥ y)^[m 0] x := by
  have hm : m = Pi.single 0 (m 0) := by
    ext i
    fin_cases i
    simp
  have hsing : ∀ (k : ℕ) (y : X),
      (Pi.single 0 k : Fin 1 → ℕ) +ᵥ y =
        (fun z : X ↦ (Pi.single 0 1 : Fin 1 → ℕ) +ᵥ z)^[k] y := by
    intro k y
    induction k generalizing y with
    | zero => simp
    | succ k ih => rw [Pi.single_add, add_vadd, ih, ← Function.iterate_succ_apply]
  simpa only [← hm] using hsing (m 0) x

private theorem mem_compl_effectiveUnits_iff_mem_orbitLocallyPeriodic {X : Type*}
    [TopologicalSpace X] [AddAction (Fin 1 → ℕ) X] [IsLocalHomeomorphAddAction 1 X]
    (x : DeaconuRenaultObj 1 X) :
    x ∈ (TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 X))ᶜ ↔
      x.val ∈ orbitLocallyPeriodic (fun y : X ↦ (Pi.single 0 1 : Fin 1 → ℕ) +ᵥ y) := by
  let T : X → X := fun y ↦ (Pi.single 0 1 : Fin 1 → ℕ) +ᵥ y
  have hT : IsLocalHomeomorph T := IsLocalHomeomorphAddAction.isLocalHomeomorph_single 0
  have hvadd : ∀ (m : Fin 1 → ℕ) (y : X), m +ᵥ y = T^[m 0] y := fun m y ↦
    vadd_fin1_eq_iterate m y
  simp only [Set.mem_compl_iff, TopologicalGroupoid.mem_effectiveUnits_iff,
    TopologicalGroupoid.isEffectiveAt_iff,
    not_forall]
  constructor
  · rintro ⟨f, hf, hne⟩
    have hf0 : f.1 0 ≠ 0 := fun h0 ↦ hne (by ext i; fin_cases i; exact h0)
    have hpos_ex : ∃ g : x ⟶ x,
        (⟨x, x, g⟩ : Quiver.Total (DeaconuRenaultObj 1 X)) ∈
          TauCeti.ineffectiveArrows (DeaconuRenaultObj 1 X) ∧ 0 < g.1 0 := by
      rcases lt_or_gt_of_ne hf0 with hlt | hgt
      · refine ⟨inv f, TauCeti.inv_mem_ineffectiveArrows_iff.mpr hf, ?_⟩
        rw [DeaconuRenaultObj.inv_val, Pi.neg_apply]
        omega
      · exact ⟨f, hf, hgt⟩
    rcases hpos_ex with ⟨g, hg_ineff, hg_pos⟩
    rw [TauCeti.mem_ineffectiveArrows_iff] at hg_ineff
    obtain ⟨B, ⟨U, V, m, n, hU, hV, rfl⟩, hgB, hBsub⟩ :=
      isTopologicalBasis_deaconuRenaultCylinder.mem_nhds_iff.mp hg_ineff
    rcases mem_deaconuRenaultCylinder_iff.mp hgB with ⟨hxU, hxV, hkmn, hvmn⟩
    have hmn0 : (m 0 : ℤ) - (n 0 : ℤ) = g.1 0 := by
      simpa [natToIntTuple_apply] using congr_fun hkmn 0
    let p : ℕ := m 0 - n 0
    have hp_pos : 0 < p := by omega
    have hm_eq : m 0 = n 0 + p := by omega
    have hTx : T^[n 0] x.val = T^[m 0] x.val := by
      rw [← hvadd n x.val, ← hvadd m x.val, hvmn]
    obtain ⟨e, hx_src, he⟩ := (isLocalHomeomorph_iterate hT (n 0)) x.val
    have he_apply : ∀ y : X, T^[n 0] y = e y := fun y ↦ congr_fun he y
    let W₁ : Set X := e.target ∩ e.symm ⁻¹' U
    let W₂ : Set X := e.target ∩ e.symm ⁻¹' V
    let W : Set X := W₁ ∩ (T^[p]) ⁻¹' W₂
    have hW : IsOpen W :=
      (e.continuousOn_symm.isOpen_inter_preimage e.open_target hU).inter
        ((e.continuousOn_symm.isOpen_inter_preimage e.open_target hV).preimage
          (hT.continuous.iterate p))
    have hzx_tgt : T^[n 0] x.val ∈ e.target := he_apply x.val ▸ e.map_source hx_src
    have hzx_symm : e.symm (T^[n 0] x.val) = x.val := he_apply x.val ▸ e.left_inv hx_src
    have hz_W₁ : T^[n 0] x.val ∈ W₁ := ⟨hzx_tgt, by simpa [hzx_symm] using hxU⟩
    have hz_p : T^[p] (T^[n 0] x.val) = T^[n 0] x.val := by
      rw [← Function.iterate_add_apply, add_comm p (n 0), ← hm_eq, ← hTx]
    have hz_W₂ : T^[p] (T^[n 0] x.val) ∈ W₂ := by
      rw [hz_p]; exact ⟨hzx_tgt, by simpa [hzx_symm] using hxV⟩
    refine mem_orbitLocallyPeriodic_iff.mpr ⟨n 0, mem_locallyPeriodicSet_iff.mpr
      ⟨p, hp_pos, W, hW, ⟨hz_W₁, hz_W₂⟩, fun z hz ↦ ?_⟩⟩
    have hmy'_eq_nx' : m +ᵥ e.symm z = n +ᵥ e.symm (T^[p] z) := by
      rw [hvadd m _, hvadd n _, hm_eq, add_comm (n 0) p, Function.iterate_add_apply,
        he_apply _, he_apply _, e.right_inv hz.1.1, e.right_inv hz.2.1]
    have hbC : (⟨⟨e.symm (T^[p] z)⟩, ⟨e.symm z⟩,
        ⟨natToIntTuple m - natToIntTuple n, m, n, rfl, hmy'_eq_nx'⟩⟩ :
          Quiver.Total (DeaconuRenaultObj 1 X)) ∈ deaconuRenaultCylinder U m n V :=
      mem_deaconuRenaultCylinder_iff.mpr ⟨hz.1.2, hz.2.2, rfl, hmy'_eq_nx'⟩
    have hlr := congrArg DeaconuRenaultObj.val (hBsub hbC)
    simpa only [e.right_inv hz.2.1, e.right_inv hz.1.1] using congrArg e hlr
  · intro hx
    rcases mem_orbitLocallyPeriodic_iff.mp hx with ⟨l, hl⟩
    rcases mem_locallyPeriodicSet_iff.mp hl with ⟨p, hp_pos, U, hU, hTxU, hfix⟩
    obtain ⟨V, hV, hxV, hVinj⟩ := (isLocalHomeomorph_iterate hT l).isLocallyInjective x.val
    let W : Set X := V ∩ (T^[l]) ⁻¹' U
    have hW : IsOpen W := hV.inter (hU.preimage (hT.continuous.iterate l))
    let m : Fin 1 → ℕ := fun _ ↦ l + p
    let n : Fin 1 → ℕ := fun _ ↦ l
    have hm_eq_n : m +ᵥ x.val = n +ᵥ x.val := by
      rw [hvadd m x.val, hvadd n x.val]
      change T^[l + p] x.val = T^[l] x.val
      rw [add_comm l p, Function.iterate_add_apply]
      exact hfix (T^[l] x.val) hTxU
    refine ⟨⟨natToIntTuple m - natToIntTuple n, m, n, rfl, hm_eq_n⟩, ?_, fun hf_id ↦ ?_⟩
    · rw [TauCeti.mem_ineffectiveArrows_iff]
      refine Filter.eventually_of_mem ((isOpen_deaconuRenaultCylinder hW hW m n).mem_nhds
        (mem_deaconuRenaultCylinder_iff.mpr ⟨⟨hxV, hTxU⟩, ⟨hxV, hTxU⟩, rfl, hm_eq_n⟩))
        fun b hb ↦ ?_
      rcases mem_deaconuRenaultCylinder_iff.mp hb with ⟨hbW_r, hbW_l, -, hbv⟩
      have h1 : T^[l + p] b.right.val = T^[l] b.left.val := by simpa [hvadd, m, n] using hbv
      have h2 : T^[l + p] b.right.val = T^[l] b.right.val := by
        rw [add_comm l p, Function.iterate_add_apply]
        exact hfix (T^[l] b.right.val) hbW_r.2
      exact DeaconuRenaultObj.ext (hVinj hbW_l.1 hbW_r.1 (h1.symm.trans h2))
    · have h0 := congr_fun (congrArg Subtype.val hf_id) 0
      change ((l + p : ℕ) : ℤ) - (l : ℤ) = 0 at h0
      omega

/-- **Non-effective locus theorem for general rank-1 `AddAction`s**: the complement of
`TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 X)` is the preimage of
`orbitLocallyPeriodic T₀`
for `T₀ x = (Pi.single 0 1) +ᵥ x`. -/
theorem compl_effectiveUnits_deaconuRenaultObj_one_addAction {X : Type*} [TopologicalSpace X]
    [AddAction (Fin 1 → ℕ) X] [IsLocalHomeomorphAddAction 1 X] :
    (TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 X))ᶜ =
      (fun x : DeaconuRenaultObj 1 X ↦ x.val) ⁻¹'
        orbitLocallyPeriodic (fun y : X ↦ (Pi.single 0 1 : Fin 1 → ℕ) +ᵥ y) := by
  ext x
  exact mem_compl_effectiveUnits_iff_mem_orbitLocallyPeriodic x

/-- **Non-effective locus theorem for rank-1 Deaconu–Renault groupoids**: for a local
homeomorphism `T : X → X`, `(effectiveUnits (DeaconuRenaultObj 1 X))ᶜ` is the preimage of
`orbitLocallyPeriodic T`. -/
theorem compl_effectiveUnits_deaconuRenaultObj_one {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsLocalHomeomorph T) :
    let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
    (TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 X))ᶜ =
      (fun x : DeaconuRenaultObj 1 X ↦ x.val) ⁻¹' orbitLocallyPeriodic T := by
  let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
  have _instAct : IsLocalHomeomorphAddAction 1 X :=
    isLocalHomeomorphAddAction_of_isLocalHomeomorph hT
  have hTeq : (fun y : X ↦ (Pi.single 0 1 : Fin 1 → ℕ) +ᵥ y) = T := by
    ext y
    change T^[((Pi.single (0 : Fin 1) 1 : Fin 1 → ℕ) 0)] y = T y
    simp
  dsimp only
  rw [compl_effectiveUnits_deaconuRenaultObj_one_addAction, hTeq]

/-- Image formulation of the non-effective locus theorem on `X`. -/
theorem image_val_compl_effectiveUnits_deaconuRenaultObj_one {X : Type*} [TopologicalSpace X]
    {T : X → X} (hT : IsLocalHomeomorph T) :
    let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
    (fun x : DeaconuRenaultObj 1 X ↦ x.val) ''
        (TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 X))ᶜ =
      orbitLocallyPeriodic T := by
  let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
  have hcompl := compl_effectiveUnits_deaconuRenaultObj_one hT
  dsimp only at hcompl ⊢
  rw [hcompl]
  ext y
  exact ⟨fun ⟨_, hx, rfl⟩ ↦ hx, fun hy ↦ ⟨⟨y⟩, hy, rfl⟩⟩

/-- Explicit characterization of the effective unit locus `effectiveUnits (DeaconuRenaultObj 1 X)`
as the preimage of `(orbitLocallyPeriodic T)ᶜ`. -/
theorem effectiveUnits_deaconuRenaultObj_one {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : IsLocalHomeomorph T) :
    let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
    TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 X) =
      (fun x : DeaconuRenaultObj 1 X ↦ x.val) ⁻¹' (orbitLocallyPeriodic T)ᶜ := by
  let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
  have hcompl := compl_effectiveUnits_deaconuRenaultObj_one hT
  dsimp only at hcompl ⊢
  rw [← compl_compl (TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 X)), hcompl,
    Set.preimage_compl]

/-- In a rank-1 Deaconu–Renault groupoid, `(effectiveUnits)ᶜ` is open without assuming `X` is
Hausdorff. -/
theorem isOpen_compl_effectiveUnits_deaconuRenaultObj_one {X : Type*} [TopologicalSpace X]
    {T : X → X} (hT : IsLocalHomeomorph T) :
    let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
    IsOpen (TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 X))ᶜ := by
  let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
  have hcompl := compl_effectiveUnits_deaconuRenaultObj_one hT
  dsimp only at hcompl ⊢
  rw [hcompl]
  exact (isOpen_orbitLocallyPeriodic hT.continuous).preimage
    (DeaconuRenaultObj.objHomeomorph 1 X).continuous

/-- In a rank-1 Deaconu–Renault groupoid, `effectiveUnits` is closed without assuming `X` is
Hausdorff. -/
theorem isClosed_effectiveUnits_deaconuRenaultObj_one {X : Type*} [TopologicalSpace X]
    {T : X → X} (hT : IsLocalHomeomorph T) :
    let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
    IsClosed (TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 X)) := by
  let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
  exact isOpen_compl_iff.mp (isOpen_compl_effectiveUnits_deaconuRenaultObj_one hT)

/-- **Effectiveness criterion (orbit form):** the rank-1 Deaconu–Renault groupoid of a local
homeomorphism `T` is effective if and only if `orbitLocallyPeriodic T = ∅`. -/
theorem isEffectiveGroupoid_deaconuRenaultObj_one_iff {X : Type*} [TopologicalSpace X]
    {T : X → X} (hT : IsLocalHomeomorph T) :
    let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
    TopologicalGroupoid.IsEffectiveGroupoid (DeaconuRenaultObj 1 X) ↔
      orbitLocallyPeriodic T = ∅ := by
  let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
  have _instAct : IsLocalHomeomorphAddAction 1 X :=
    isLocalHomeomorphAddAction_of_isLocalHomeomorph hT
  have hcompl := compl_effectiveUnits_deaconuRenaultObj_one hT
  have himg := image_val_compl_effectiveUnits_deaconuRenaultObj_one hT
  dsimp only at hcompl himg ⊢
  rw [TopologicalGroupoid.isEffectiveGroupoid_iff_effectiveUnits_eq_univ, ← Set.compl_empty_iff,
    hcompl]
  exact ⟨fun h ↦ by rw [← himg, hcompl, h, Set.image_empty], fun h ↦ by simp [h]⟩

/-- **Effectiveness criterion (Renault–Deaconu):** the rank-1 Deaconu–Renault groupoid of a local
homeomorphism `T` is effective if and only if `locallyPeriodicSet T = ∅`. -/
theorem isEffectiveGroupoid_deaconuRenaultObj_one_iff_locallyPeriodicSet_eq_empty {X : Type*}
    [TopologicalSpace X] {T : X → X} (hT : IsLocalHomeomorph T) :
    let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
    TopologicalGroupoid.IsEffectiveGroupoid (DeaconuRenaultObj 1 X) ↔ locallyPeriodicSet T = ∅ := by
  let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
  have hiff := isEffectiveGroupoid_deaconuRenaultObj_one_iff hT
  dsimp only at hiff ⊢
  rw [hiff]
  exact ⟨fun h ↦ Set.subset_empty_iff.mp
    ((locallyPeriodicSet_subset_orbitLocallyPeriodic T).trans h.subset),
    fun h ↦ by ext x; simp [mem_orbitLocallyPeriodic_iff, h]⟩

end NonEffectiveLocus

/-! ### Rank-1 isotropy trichotomy and joint effectiveness -/

section RankOneIsotropyAndJointEffectiveness

private lemma hom_zpow_val {X : Type*} [AddAction (Fin 1 → ℕ) X]
    {x : DeaconuRenaultObj 1 X} (g : x ⟶ x) (z : ℤ) :
    (g ^ z).1 0 = z * g.1 0 := by
  have hnat : ∀ n : ℕ, (g ^ n).1 0 = (n : ℤ) * g.1 0 := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, CategoryTheory.Groupoid.vertexGroup_one, DeaconuRenaultObj.id_val,
        Pi.zero_apply, Nat.cast_zero, zero_mul]
    | succ n ih => rw [pow_succ, CategoryTheory.Groupoid.vertexGroup_mul,
        DeaconuRenaultObj.comp_val, Pi.add_apply, ih, Nat.cast_succ]; ring
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · simpa [zpow_natCast] using hnat n
  · rw [zpow_neg, zpow_natCast, CategoryTheory.Groupoid.vertexGroup_inv,
      Groupoid.inv_eq_inv, DeaconuRenaultObj.inv_val, Pi.neg_apply, hnat n]; ring

/-- Every isotropy group `x ⟶ x` in a rank-1 Deaconu–Renault groupoid is either trivial
(`Subsingleton`) or isomorphic to `Multiplicative ℤ`. -/
theorem exists_rankOne_isotropy_subsingleton_or_mulEquiv_int {X : Type*} [AddAction (Fin 1 → ℕ) X]
    (x : DeaconuRenaultObj 1 X) :
    Subsingleton (x ⟶ x) ∨ Nonempty ((x ⟶ x) ≃* Multiplicative ℤ) := by
  classical
  by_cases hsub : Subsingleton (x ⟶ x)
  · exact Or.inl hsub
  · right
    have : Nontrivial (x ⟶ x) := not_subsingleton_iff_nontrivial.mp hsub
    have hex_pos : ∃ m : ℕ, 0 < m ∧ ∃ g : x ⟶ x, g.1 0 = (m : ℤ) := by
      obtain ⟨f, hf1⟩ := exists_ne (𝟙 x)
      have hf0 : f.1 0 ≠ 0 := fun h0 ↦ hf1 (by ext i; fin_cases i; exact h0)
      rcases lt_or_gt_of_ne hf0 with hlt | hgt
      · refine ⟨(-f.1 0).toNat, by omega, inv f, ?_⟩
        rw [DeaconuRenaultObj.inv_val, Pi.neg_apply]; omega
      · exact ⟨(f.1 0).toNat, by omega, f, by omega⟩
    let m : ℕ := Nat.find hex_pos
    have hm_spec : 0 < m ∧ ∃ g : x ⟶ x, g.1 0 = (m : ℤ) := Nat.find_spec hex_pos
    have hm_pos : 0 < m := hm_spec.1
    obtain ⟨g₀, hg₀⟩ := hm_spec.2
    have hpow_val : ∀ z : ℤ, (g₀ ^ z).1 0 = z * (m : ℤ) := fun z ↦ by rw [hom_zpow_val g₀ z, hg₀]
    let e : Multiplicative ℤ ≃* (x ⟶ x) := {
      toFun := fun z ↦ g₀ ^ Multiplicative.toAdd z
      invFun := fun f ↦ Multiplicative.ofAdd (f.1 0 / (m : ℤ))
      left_inv := fun z ↦ by
        simp only [hpow_val]
        rw [Int.mul_ediv_cancel _ (Nat.cast_ne_zero.mpr hm_pos.ne'), ofAdd_toAdd]
      right_inv := fun f ↦ by
        let q : ℤ := f.1 0 / (m : ℤ)
        let rem : ℤ := f.1 0 % (m : ℤ)
        let r : x ⟶ x := f * g₀ ^ (-q)
        have hdiv := Int.mul_ediv_add_emod (f.1 0) (m : ℤ)
        change (m : ℤ) * q + rem = f.1 0 at hdiv
        have hr0 : r.1 0 = rem := by
          change (f ≫ g₀ ^ (-q)).1 0 = rem
          rw [DeaconuRenaultObj.comp_val, Pi.add_apply, hpow_val]; linarith
        have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hm_pos.ne')
        have hrem_lt : rem < (m : ℤ) := Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hm_pos)
        have hrem_zero : rem = 0 := by
          by_contra hne
          exact Nat.find_min hex_pos (by omega : rem.toNat < m) ⟨by omega, r, by rw [hr0]; omega⟩
        apply DeaconuRenaultObj.hom_ext; ext i; fin_cases i
        change (g₀ ^ q).1 0 = f.1 0; rw [hpow_val]; linarith
      map_mul' := fun z₁ z₂ ↦ by simp only [toAdd_mul]; exact zpow_add g₀ _ _ }
    exact ⟨e.symm⟩

/-- Every rank-1 Deaconu–Renault groupoid of local homeomorphisms is jointly effective where
effective. -/
theorem isJointlyEffectiveWhereEffective_deaconuRenaultObj_one {X : Type*} [TopologicalSpace X]
    [AddAction (Fin 1 → ℕ) X] [IsLocalHomeomorphAddAction 1 X] :
    TopologicalGroupoid.IsJointlyEffectiveWhereEffective (DeaconuRenaultObj 1 X) :=
  TopologicalGroupoid.isJointlyEffectiveWhereEffective_of_infiniteCyclic_isotropy
    exists_rankOne_isotropy_subsingleton_or_mulEquiv_int

/-- Specialization of joint effectiveness where effective to the rank-1 Deaconu–Renault groupoid
generated by a single local homeomorphism `T : X → X`. -/
theorem isJointlyEffectiveWhereEffective_of_isLocalHomeomorph {X : Type*} [TopologicalSpace X]
    {T : X → X} (hT : IsLocalHomeomorph T) :
    let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
    TopologicalGroupoid.IsJointlyEffectiveWhereEffective (DeaconuRenaultObj 1 X) := by
  let _ : AddAction (Fin 1 → ℕ) X := addActionOfIterate T
  have _instAct : IsLocalHomeomorphAddAction 1 X :=
    isLocalHomeomorphAddAction_of_isLocalHomeomorph hT
  exact isJointlyEffectiveWhereEffective_deaconuRenaultObj_one

end RankOneIsotropyAndJointEffectiveness

/-! ### Concrete `[Nontrivial]` effective, non-effective, and mixed witnesses -/

section Witnesses

private lemma oneSidedBernoulliShift_iterate_apply (p : ℕ) (y : ℕ → Bool) (k : ℕ) :
    (oneSidedBernoulliShift^[p] y) k = y (k + p) := by
  induction p generalizing k with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply', oneSidedBernoulliShift_apply, ih, add_assoc, add_comm 1 p]

/-- For every period `p : ℕ`, `locallyPeriodicPts oneSidedBernoulliShift p` is empty. -/
theorem locallyPeriodicPts_oneSidedBernoulliShift_eq_empty (p : ℕ) :
    locallyPeriodicPts oneSidedBernoulliShift p = ∅ := by
  ext x
  simp only [mem_locallyPeriodicPts_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hp ⟨U, hU, hxU, hfix⟩
  obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.mp hU x hxU
  let N : ℕ := I.sup id + 1
  let y : ℕ → Bool := fun k ↦ if k = N + p then !(x N) else x k
  have hyU : y ∈ U := hIU fun i hi ↦ by
    have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hyi : y i = x i := ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    change y i ∈ u i; rw [hyi]; exact (hu i hi).2
  have hEq := congr_fun (hfix y hyU) N
  rw [oneSidedBernoulliShift_iterate_apply] at hEq
  have hNp : y (N + p) = !(x N) := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hN : y N = x N := ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  rw [hNp, hN] at hEq
  exact Bool.not_ne_self (x N) hEq

/-- The locally periodic set of `oneSidedBernoulliShift` is empty. -/
theorem locallyPeriodicSet_oneSidedBernoulliShift_eq_empty :
    locallyPeriodicSet oneSidedBernoulliShift = ∅ := by
  ext x; simp [mem_locallyPeriodicSet_iff, locallyPeriodicPts_oneSidedBernoulliShift_eq_empty]

/-- The eventual locally periodic orbit locus of `oneSidedBernoulliShift` is empty. -/
theorem orbitLocallyPeriodic_oneSidedBernoulliShift_eq_empty :
    orbitLocallyPeriodic oneSidedBernoulliShift = ∅ := by
  ext x; simp [mem_orbitLocallyPeriodic_iff, locallyPeriodicSet_oneSidedBernoulliShift_eq_empty]

/-- The rank-1 Deaconu–Renault groupoid of the one-sided Bernoulli shift on `ℕ → Bool` is
effective. -/
theorem isEffectiveGroupoid_oneSidedBernoulliShift :
    let _ : AddAction (Fin 1 → ℕ) (ℕ → Bool) := addActionOfIterate oneSidedBernoulliShift
    TopologicalGroupoid.IsEffectiveGroupoid (DeaconuRenaultObj 1 (ℕ → Bool)) := by
  let _ : AddAction (Fin 1 → ℕ) (ℕ → Bool) := addActionOfIterate oneSidedBernoulliShift
  have hiff :=
    isEffectiveGroupoid_deaconuRenaultObj_one_iff isLocalHomeomorph_oneSidedBernoulliShift
  dsimp only at hiff ⊢
  rw [hiff]
  exact orbitLocallyPeriodic_oneSidedBernoulliShift_eq_empty

/-- Positive `[Nontrivial]` witness: the Deaconu–Renault groupoid of `oneSidedBernoulliShift` on
`ℕ → Bool` is a locally compact Hausdorff effective étale groupoid that is jointly effective
everywhere, even though its constant sequence `fun _ ↦ false` has infinite cyclic isotropy. -/
private theorem oneSidedBernoulliShift_effective_deaconuRenault_witness :
    let _ : AddAction (Fin 1 → ℕ) (ℕ → Bool) := addActionOfIterate oneSidedBernoulliShift
    Nontrivial (DeaconuRenaultObj 1 (ℕ → Bool)) ∧
      Nontrivial (Quiver.Total (DeaconuRenaultObj 1 (ℕ → Bool))) ∧
      TopologicalGroupoid.IsEtaleGroupoid (DeaconuRenaultObj 1 (ℕ → Bool)) ∧
      T2Space (Quiver.Total (DeaconuRenaultObj 1 (ℕ → Bool))) ∧
      LocallyCompactSpace (Quiver.Total (DeaconuRenaultObj 1 (ℕ → Bool))) ∧
      TopologicalGroupoid.IsEffectiveGroupoid (DeaconuRenaultObj 1 (ℕ → Bool)) ∧
      TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 (ℕ → Bool)) = Set.univ ∧
      TopologicalGroupoid.IsJointlyEffectiveWhereEffective (DeaconuRenaultObj 1 (ℕ → Bool)) ∧
      ∃ x : DeaconuRenaultObj 1 (ℕ → Bool), Nonempty ((x ⟶ x) ≃* Multiplicative ℤ) := by
  let _ : AddAction (Fin 1 → ℕ) (ℕ → Bool) := addActionOfIterate oneSidedBernoulliShift
  have _instAct : IsLocalHomeomorphAddAction 1 (ℕ → Bool) :=
    isLocalHomeomorphAddAction_of_isLocalHomeomorph isLocalHomeomorph_oneSidedBernoulliShift
  let x₀ : DeaconuRenaultObj 1 (ℕ → Bool) := ⟨fun _ ↦ false⟩
  let y₀ : DeaconuRenaultObj 1 (ℕ → Bool) := ⟨fun _ ↦ true⟩
  have hobj : Nontrivial (DeaconuRenaultObj 1 (ℕ → Bool)) :=
    ⟨⟨x₀, y₀, fun h ↦ Bool.false_ne_true (congr_fun (congrArg DeaconuRenaultObj.val h) 0)⟩⟩
  have harr : Nontrivial (Quiver.Total (DeaconuRenaultObj 1 (ℕ → Bool))) :=
    ⟨⟨⟨x₀, x₀, 𝟙 x₀⟩, ⟨y₀, y₀, 𝟙 y₀⟩, fun h ↦
      Bool.false_ne_true (congr_fun (congrArg (fun a : Quiver.Total _ ↦ a.left.val) h) 0)⟩⟩
  have heff : TopologicalGroupoid.IsEffectiveGroupoid (DeaconuRenaultObj 1 (ℕ → Bool)) :=
    isEffectiveGroupoid_oneSidedBernoulliShift
  let m₁ : Fin 1 → ℕ := fun _ ↦ 1
  let f₁ : x₀ ⟶ x₀ := ⟨natToIntTuple m₁ - natToIntTuple 0, m₁, 0, rfl, by
    ext k
    change (oneSidedBernoulliShift^[m₁ 0] x₀.val) k = (oneSidedBernoulliShift^[0] x₀.val) k
    rfl⟩
  have hnt_iso : ¬ Subsingleton (x₀ ⟶ x₀) := fun hsub ↦ by
    have h0 := congr_fun (congrArg Subtype.val (hsub.elim f₁ (𝟙 x₀))) 0
    change ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 0 at h0
    omega
  exact ⟨hobj, harr, inferInstance, inferInstance, inferInstance, heff,
    TopologicalGroupoid.isEffectiveGroupoid_iff_effectiveUnits_eq_univ.mp heff,
    isJointlyEffectiveWhereEffective_of_isLocalHomeomorph isLocalHomeomorph_oneSidedBernoulliShift,
    ⟨x₀, (exists_rankOne_isotropy_subsingleton_or_mulEquiv_int x₀).resolve_left hnt_iso⟩⟩

/-- Negative `[Nontrivial]` witness: the identity map on `Bool` induces a nontrivial étale
Deaconu–Renault groupoid that is nowhere effective (`effectiveUnits = ∅`). -/
private theorem id_bool_nonEffective_deaconuRenault_witness :
    let _ : AddAction (Fin 1 → ℕ) Bool := addActionOfIterate id
    Nontrivial (DeaconuRenaultObj 1 Bool) ∧
      Nontrivial (Quiver.Total (DeaconuRenaultObj 1 Bool)) ∧
      TopologicalGroupoid.IsEtaleGroupoid (DeaconuRenaultObj 1 Bool) ∧
      ¬ TopologicalGroupoid.IsEffectiveGroupoid (DeaconuRenaultObj 1 Bool) ∧
      TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 Bool) = ∅ ∧
      locallyPeriodicSet (id : Bool → Bool) = Set.univ ∧
      orbitLocallyPeriodic (id : Bool → Bool) = Set.univ := by
  let _ : AddAction (Fin 1 → ℕ) Bool := addActionOfIterate id
  have hId : IsLocalHomeomorph (id : Bool → Bool) := (Homeomorph.refl Bool).isLocalHomeomorph
  have _instAct : IsLocalHomeomorphAddAction 1 Bool :=
    isLocalHomeomorphAddAction_of_isLocalHomeomorph hId
  have hP : locallyPeriodicSet (id : Bool → Bool) = Set.univ := by
    ext b; exact ⟨fun _ ↦ trivial, fun _ ↦ mem_locallyPeriodicSet_iff.mpr
      ⟨1, Nat.zero_lt_one, Set.univ, isOpen_univ, trivial, fun _ _ ↦ rfl⟩⟩
  have hO : orbitLocallyPeriodic (id : Bool → Bool) = Set.univ := by
    ext b; exact ⟨fun _ ↦ trivial, fun _ ↦ mem_orbitLocallyPeriodic_iff.mpr ⟨0, hP ▸ trivial⟩⟩
  have heff_val := effectiveUnits_deaconuRenaultObj_one hId
  have hiff := isEffectiveGroupoid_deaconuRenaultObj_one_iff hId
  dsimp only at heff_val hiff
  exact ⟨⟨⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg DeaconuRenaultObj.val h)⟩⟩,
    ⟨⟨⟨⟨false⟩, ⟨false⟩, 𝟙 _⟩, ⟨⟨true⟩, ⟨true⟩, 𝟙 _⟩,
      fun h ↦ Bool.false_ne_true (congrArg (fun a : Quiver.Total _ ↦ a.left.val) h)⟩⟩,
    inferInstance, by rw [hiff, hO]; exact Set.univ_nonempty.ne_empty,
    by rw [heff_val, hO, Set.compl_univ, Set.preimage_empty], hP, hO⟩

/-- Sharpness witness for `locallyPeriodicSet` vs `orbitLocallyPeriodic`: the constant map
`fun _ : Bool ↦ true` is a local homeomorphism on discrete `Bool` with
`locallyPeriodicSet T = {true} ≠ Set.univ = orbitLocallyPeriodic T`, and empty effective unit
locus. -/
private theorem const_bool_locallyPeriodic_witness :
    let T : Bool → Bool := fun _ ↦ true
    let _ : AddAction (Fin 1 → ℕ) Bool := addActionOfIterate T
    IsLocalHomeomorph T ∧
      locallyPeriodicSet T = {true} ∧
      orbitLocallyPeriodic T = Set.univ ∧
      locallyPeriodicSet T ≠ orbitLocallyPeriodic T ∧
      TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 Bool) = ∅ := by
  let T : Bool → Bool := fun _ ↦ true
  let _ : AddAction (Fin 1 → ℕ) Bool := addActionOfIterate T
  have hT : IsLocalHomeomorph T := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro b
    exact ⟨{b}, (isOpen_discrete {b}).mem_nhds rfl, .of_continuous_injective_isOpenMap
      continuous_of_discreteTopology (fun x y _ ↦ Subtype.ext (x.2.trans y.2.symm))
      fun _ _ ↦ isOpen_discrete _⟩
  have hP : locallyPeriodicSet T = {true} := by
    ext b
    refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · rcases mem_locallyPeriodicSet_iff.mp hb with ⟨p, hp, U, _, hbU, hfix⟩
      have hb_fix := hfix b hbU
      rw [← Nat.sub_add_cancel hp, Function.iterate_succ_apply'] at hb_fix
      exact hb_fix.symm
    · rw [Set.mem_singleton_iff] at hb; subst hb
      exact mem_locallyPeriodicSet_iff.mpr
        ⟨1, Nat.zero_lt_one, {true}, isOpen_discrete _, rfl, fun _ hy ↦ hy.symm⟩
  have hO : orbitLocallyPeriodic T = Set.univ := by
    ext b; exact ⟨fun _ ↦ trivial, fun _ ↦ mem_orbitLocallyPeriodic_iff.mpr ⟨1, hP ▸ rfl⟩⟩
  have hne : locallyPeriodicSet T ≠ orbitLocallyPeriodic T := fun h ↦ by
    have hmem : false ∈ locallyPeriodicSet T := by rw [h, hO]; trivial
    rw [hP, Set.mem_singleton_iff] at hmem; exact Bool.false_ne_true hmem
  have heff_val := effectiveUnits_deaconuRenaultObj_one hT
  dsimp only at heff_val
  exact ⟨hT, hP, hO, hne, by rw [heff_val, hO, Set.compl_univ, Set.preimage_empty]⟩

private lemma isLocalHomeomorph_sumMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → X} {g : Y → Y} (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Sum.map f g) := by
  have hopen : IsOpenMap (Sum.map f g) := fun W hW ↦ by
    rw [isOpen_sum_iff] at hW ⊢
    have hL : Sum.inl ⁻¹' (Sum.map f g '' W) = f '' (Sum.inl ⁻¹' W) := by
      ext x; simp only [Set.mem_preimage, Set.mem_image, Sum.exists, Sum.map_inl, Sum.map_inr,
        Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false]
    have hR : Sum.inr ⁻¹' (Sum.map f g '' W) = g '' (Sum.inr ⁻¹' W) := by
      ext y; simp only [Set.mem_preimage, Set.mem_image, Sum.exists, Sum.map_inl, Sum.map_inr,
        reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq]
    rw [hL, hR]; exact ⟨hf.isOpenMap _ hW.1, hg.isOpenMap _ hW.2⟩
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro z
  have hinj : ∃ U : Set (X ⊕ Y), IsOpen U ∧ z ∈ U ∧ Set.InjOn (Sum.map f g) U := by
    cases z with
    | inl x =>
      obtain ⟨U, hU, hxU, hUinj⟩ := hf.isLocallyInjective x
      refine ⟨Sum.inl '' U, IsOpenEmbedding.inl.isOpenMap _ hU, ⟨x, hxU, rfl⟩, ?_⟩
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ h
      exact congrArg Sum.inl (hUinj hx₁ hx₂ (Sum.inl.inj h))
    | inr y =>
      obtain ⟨U, hU, hyU, hUinj⟩ := hg.isLocallyInjective y
      refine ⟨Sum.inr '' U, IsOpenEmbedding.inr.isOpenMap _ hU, ⟨y, hyU, rfl⟩, ?_⟩
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ h
      exact congrArg Sum.inr (hUinj hy₁ hy₂ (Sum.inr.inj h))
  obtain ⟨U, hU, hzU, hUinj⟩ := hinj
  exact ⟨U, hU.mem_nhds hzU, .of_continuous_injective_isOpenMap
    ((hf.continuous.sumMap hg.continuous).comp continuous_subtype_val)
    (fun a b hab ↦ Subtype.ext (hUinj a.2 b.2 hab))
    (hopen.comp hU.isOpenEmbedding_subtypeVal.isOpenMap)⟩

/-- Mixed `[Nontrivial]` witness: `Sum.map id oneSidedBernoulliShift` on `Bool ⊕ (ℕ → Bool)`
yields a locally compact Hausdorff étale Deaconu–Renault groupoid that is jointly effective where
effective, with both `effectiveUnits` and `(effectiveUnits)ᶜ` nonempty. -/
private theorem sum_id_oneSidedBernoulliShift_mixed_deaconuRenault_witness :
    let T : Bool ⊕ (ℕ → Bool) → Bool ⊕ (ℕ → Bool) := Sum.map id oneSidedBernoulliShift
    let _ : AddAction (Fin 1 → ℕ) (Bool ⊕ (ℕ → Bool)) := addActionOfIterate T
    Nontrivial (DeaconuRenaultObj 1 (Bool ⊕ (ℕ → Bool))) ∧
      Nontrivial (Quiver.Total (DeaconuRenaultObj 1 (Bool ⊕ (ℕ → Bool)))) ∧
      TopologicalGroupoid.IsEtaleGroupoid (DeaconuRenaultObj 1 (Bool ⊕ (ℕ → Bool))) ∧
      T2Space (Quiver.Total (DeaconuRenaultObj 1 (Bool ⊕ (ℕ → Bool)))) ∧
      LocallyCompactSpace (Quiver.Total (DeaconuRenaultObj 1 (Bool ⊕ (ℕ → Bool)))) ∧
      ¬ TopologicalGroupoid.IsEffectiveGroupoid (DeaconuRenaultObj 1 (Bool ⊕ (ℕ → Bool))) ∧
      (TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 (Bool ⊕ (ℕ → Bool)))).Nonempty ∧
      (TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 (Bool ⊕ (ℕ → Bool))))ᶜ.Nonempty ∧
      TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 (Bool ⊕ (ℕ → Bool))) =
        (fun x : DeaconuRenaultObj 1 (Bool ⊕ (ℕ → Bool)) ↦ x.val) ⁻¹'
          Set.range Sum.inr ∧
      TopologicalGroupoid.IsJointlyEffectiveWhereEffective
        (DeaconuRenaultObj 1 (Bool ⊕ (ℕ → Bool))) := by
  let T : Bool ⊕ (ℕ → Bool) → Bool ⊕ (ℕ → Bool) := Sum.map id oneSidedBernoulliShift
  let _ : AddAction (Fin 1 → ℕ) (Bool ⊕ (ℕ → Bool)) := addActionOfIterate T
  have hT : IsLocalHomeomorph T := isLocalHomeomorph_sumMap
    (Homeomorph.refl Bool).isLocalHomeomorph isLocalHomeomorph_oneSidedBernoulliShift
  have _instAct : IsLocalHomeomorphAddAction 1 (Bool ⊕ (ℕ → Bool)) :=
    isLocalHomeomorphAddAction_of_isLocalHomeomorph hT
  have hT_iter_inr : ∀ (l : ℕ) (y : ℕ → Bool),
      T^[l] (Sum.inr y) = Sum.inr (oneSidedBernoulliShift^[l] y) := fun l y ↦ by
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  have hP : locallyPeriodicSet T = Set.range Sum.inl := by
    ext z; cases z with
    | inl b =>
      exact ⟨fun _ ↦ ⟨b, rfl⟩, fun _ ↦ mem_locallyPeriodicSet_iff.mpr
        ⟨1, Nat.zero_lt_one, Set.range Sum.inl, isOpen_range_inl, ⟨b, rfl⟩,
          by rintro _ ⟨b', rfl⟩; rfl⟩⟩
    | inr y =>
      refine ⟨fun hy ↦ ?_, fun ⟨b, h⟩ ↦ absurd h Sum.inl_ne_inr⟩
      rcases mem_locallyPeriodicSet_iff.mp hy with ⟨p, hp, U, hU, hyU, hfix⟩
      exfalso; have hy_not : y ∉ locallyPeriodicPts oneSidedBernoulliShift p := by
        rw [locallyPeriodicPts_oneSidedBernoulliShift_eq_empty]; exact Set.notMem_empty y
      exact hy_not (mem_locallyPeriodicPts_iff.mpr
        ⟨hp, Sum.inr ⁻¹' U, hU.preimage continuous_inr, hyU, fun y' hy' ↦ by
          simpa [hT_iter_inr] using hfix (Sum.inr y') hy'⟩)
  have hO : orbitLocallyPeriodic T = Set.range Sum.inl := by
    ext z; cases z with
    | inl b => exact ⟨fun _ ↦ ⟨b, rfl⟩, fun _ ↦ mem_orbitLocallyPeriodic_iff.mpr ⟨0, hP ▸ ⟨b, rfl⟩⟩⟩
    | inr y =>
      refine ⟨fun hy ↦ ?_, fun ⟨b, h⟩ ↦ absurd h Sum.inl_ne_inr⟩
      rcases mem_orbitLocallyPeriodic_iff.mp hy with ⟨l, hl⟩
      rw [hT_iter_inr, hP] at hl; exact absurd hl.choose_spec Sum.inl_ne_inr
  have heff_val := effectiveUnits_deaconuRenaultObj_one hT
  have hcompl_val := compl_effectiveUnits_deaconuRenaultObj_one hT
  have hiff := isEffectiveGroupoid_deaconuRenaultObj_one_iff hT
  dsimp only at heff_val hcompl_val hiff
  have heff_eq : TopologicalGroupoid.effectiveUnits (DeaconuRenaultObj 1 (Bool ⊕ (ℕ → Bool))) =
      (fun x : DeaconuRenaultObj 1 (Bool ⊕ (ℕ → Bool)) ↦ x.val) ⁻¹' Set.range Sum.inr := by
    rw [heff_val, hO]; ext ⟨z⟩; cases z <;> simp
  exact ⟨⟨⟨⟨Sum.inl false⟩, ⟨Sum.inl true⟩,
      fun h ↦ Bool.false_ne_true (Sum.inl.inj (congrArg DeaconuRenaultObj.val h))⟩⟩,
    ⟨⟨⟨⟨Sum.inl false⟩, ⟨Sum.inl false⟩, 𝟙 _⟩, ⟨⟨Sum.inl true⟩, ⟨Sum.inl true⟩, 𝟙 _⟩,
      fun h ↦ Bool.false_ne_true (Sum.inl.inj (congrArg (fun a : Quiver.Total _ ↦ a.left.val) h))⟩⟩,
    inferInstance, inferInstance, inferInstance,
    by rw [hiff, hO]; exact fun h ↦
      (h ▸ ⟨false, rfl⟩ : Sum.inl false ∈ (∅ : Set (Bool ⊕ (ℕ → Bool)))),
    ⟨⟨Sum.inr (fun _ ↦ false)⟩, by rw [heff_eq]; exact ⟨_, rfl⟩⟩,
    ⟨⟨Sum.inl false⟩, by rw [hcompl_val, hO]; exact ⟨false, rfl⟩⟩,
    heff_eq, isJointlyEffectiveWhereEffective_of_isLocalHomeomorph hT⟩

end Witnesses

end PaperLib.Dynamics
