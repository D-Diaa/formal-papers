module

public import PaperLib.Combinatorics.SlidingPuzzle.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Walk-Induced Sliding Permutations and Trajectory Transport

This module associates a vertex permutation `w.slidePerm : Equiv.Perm V` and a configuration
transport `w.slideEquiv : (V ≃ T) → (V ≃ T)` to every walk `w : G.Walk u v` in a simple graph
`G : SimpleGraph V`. It establishes exact equivalence between multi-step sliding reachability and
walk transport, step-count matching with minimum walk length, acyclic walk reduction to simple
paths, blank-transposition factorizations, 4-cycle sliding formulas, and non-uniqueness of solving
walks via empty-tile backtracking.

## Main declarations

- `SimpleGraph.Walk.slidePerm`, `SimpleGraph.Walk.slidePerm_nil`,
  `SimpleGraph.Walk.slidePerm_cons`, `SimpleGraph.Walk.slidePerm_append`,
  `SimpleGraph.Walk.slidePerm_copy`, `SimpleGraph.Walk.slidePerm_reverse`,
  `SimpleGraph.Walk.slidePerm_map_iso`, `SimpleGraph.Walk.slidePerm_terminal`,
  `SimpleGraph.Walk.slidePerm_symm_initial`, `SimpleGraph.Walk.slidePerm_apply_of_notMem_support`,
  `SimpleGraph.Walk.slidePerm_mem_of_support_subset`, `SimpleGraph.Walk.sign_slidePerm`,
  `SimpleGraph.Walk.slidePerm_fourCycle`: functorial algebra, support localization, sign formula,
  and 4-cycle evaluation of walk-induced sliding permutations.
- `SimpleGraph.IsAcyclic.walk_slidePerm_eq_toPath`: in an acyclic graph, every walk induces the
  same sliding permutation as its reduced simple path `w.toPath`.
- `SimpleGraph.Walk.slideEquiv`, `SimpleGraph.Walk.slidingReachable_slideEquiv`,
  `SimpleGraph.slidingReachable_iff_exists_walk`,
  `SimpleGraph.slidingReachable_iff_exists_walk_to`,
  `SimpleGraph.posOfLabelReachable_iff_exists_walk`: walk characterization of sliding reachability
  in both label-at-position and position-of-label conventions.
- `SimpleGraph.exists_isSlidingStepChain_length_iff_exists_walk_length`,
  `SimpleGraph.isLeast_stepChainLengths_sInf_walkLengths`: exact step-count and minimum step-count
  correspondence between legal step chains and blank walks.
- `SimpleGraph.SlidingReachable.exists_walk_and_list_swap_blank_trans`,
  `SimpleGraph.SlidingReachable.exists_walk_and_list_swap_blank_mul`: blank-tile transposition
  factorizations for heterogeneous (`V ≃ T`) and homogeneous (`Equiv.Perm V`) trajectories.
- `SimpleGraph.Walk.exists_ne_walk_slidePerm_eq`, `SimpleGraph.Walk.exists_ne_walk_slideEquiv_eq`,
  `SimpleGraph.exists_two_walks_slideEquiv_eq_of_slidingReachable`: non-uniqueness of sliding walks
  whenever the terminal vertex has a neighbor (empty-tile backtracking).
-/

@[expose] public section

namespace SimpleGraph

section WalkSlidePerm

variable {V : Type*} [DecidableEq V]

/-- Vertex permutation induced by sliding the blank along a walk `w : G.Walk u v`, defined as the
ordered product of edge transpositions along `w` in traversal order. -/
def Walk.slidePerm {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → Equiv.Perm V
  | _, _, .nil => 1
  | u, _, .cons (v := x) _ p => Equiv.swap u x * p.slidePerm

@[simp, grind =]
lemma Walk.slidePerm_nil {G : SimpleGraph V} {u : V} :
    (Walk.nil : G.Walk u u).slidePerm = 1 :=
  rfl

@[simp, grind =]
lemma Walk.slidePerm_cons {G : SimpleGraph V} {u x v : V} (hadj : G.Adj u x) (p : G.Walk x v) :
    (Walk.cons hadj p).slidePerm = Equiv.swap u x * p.slidePerm :=
  rfl

/-- Concatenating walks multiplies their induced sliding permutations in traversal order. -/
@[simp, grind =]
theorem Walk.slidePerm_append {G : SimpleGraph V} {u v z : V} (p : G.Walk u v) (q : G.Walk v z) :
    (p.append q).slidePerm = p.slidePerm * q.slidePerm := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, mul_assoc]

/-- Endpoint-transport `Walk.copy` preserves `Walk.slidePerm`. -/
@[simp, grind =]
lemma Walk.slidePerm_copy {G : SimpleGraph V} {u v u' v' : V} (w : G.Walk u v) (hu : u = u')
    (hv : v = v') :
    (w.copy hu hv).slidePerm = w.slidePerm := by
  subst hu hv
  rfl

/-- Reversing a walk inverts its induced sliding permutation. -/
@[simp, grind =]
theorem Walk.slidePerm_reverse {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.reverse.slidePerm = w.slidePerm⁻¹ := by
  induction w with
  | nil => simp
  | cons _ _ ih => simp [Walk.reverse_cons, ih, Equiv.swap_comm]

/-- Pushing a walk forward along a graph isomorphism `φ : G ≃g H` conjugates its sliding
permutation by `φ.toEquiv`. -/
@[simp, grind =]
theorem Walk.slidePerm_map_iso {W : Type*} [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {u v : V} (w : G.Walk u v) :
    (w.map φ.toHom).slidePerm = φ.toEquiv.permCongr w.slidePerm := by
  induction w with
  | nil =>
    ext z
    simp [Equiv.permCongr_apply]
  | @cons u y v h p ih =>
    simp only [Walk.map_cons, Walk.slidePerm_cons, ih]
    ext z
    simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply]
    have hswap := congrArg (fun f ↦ f (φ.toEquiv (p.slidePerm (φ.toEquiv.symm z))))
      (Equiv.symm_trans_swap_trans u y φ.toEquiv)
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at hswap
    exact hswap.symm

/-- For every walk `w : G.Walk u v`, `w.slidePerm` sends the terminal vertex `v` to the start
vertex `u`. -/
@[simp, grind =]
theorem Walk.slidePerm_terminal {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.slidePerm v = u := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- For every walk `w : G.Walk u v`, `w.slidePerm.symm` sends the start vertex `u` to the terminal
vertex `v`. -/
@[simp, grind =]
theorem Walk.slidePerm_symm_initial {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.slidePerm.symm u = v :=
  w.slidePerm.symm_apply_eq.mpr w.slidePerm_terminal.symm

/-- Every vertex outside `w.support` is fixed by `w.slidePerm`. -/
theorem Walk.slidePerm_apply_of_notMem_support {G : SimpleGraph V} {u v z : V} (w : G.Walk u v)
    (hz : z ∉ w.support) :
    w.slidePerm z = z := by
  induction w with
  | nil => rfl
  | @cons u x v _ p ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at hz
    have hzx : z ≠ x := fun hEq ↦ hz.2 (hEq ▸ p.start_mem_support)
    simp [ih hz.2, Equiv.swap_apply_of_ne_of_ne hz.1 hzx]

/-- If every vertex in `w.support` lies in `S`, then `w.slidePerm` maps `S` into `S`. -/
theorem Walk.slidePerm_mem_of_support_subset {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    {S : Set V} (hS : ∀ x ∈ w.support, x ∈ S) {z : V} (hz : z ∈ S) :
    w.slidePerm z ∈ S := by
  induction w with
  | nil => exact hz
  | @cons x y _ _ p ih =>
    have hxS : x ∈ S := hS x (by simp)
    have hyS : y ∈ S := hS y (by simp [p.start_mem_support])
    have hpS : ∀ t ∈ p.support, t ∈ S := fun t ht ↦ hS t (by simp [ht])
    have hRec : p.slidePerm z ∈ S := ih hpS
    rw [Walk.slidePerm_cons, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> assumption

/-- On a finite vertex type, the sign of `w.slidePerm` equals `(-1 : ℤˣ) ^ w.length`. -/
theorem Walk.sign_slidePerm [Fintype V] {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    Equiv.Perm.sign w.slidePerm = (-1 : ℤˣ) ^ w.length := by
  induction w with
  | nil => simp
  | cons hadj _ ih =>
    rw [Walk.slidePerm_cons, map_mul, Equiv.Perm.sign_swap hadj.ne, ih, Walk.length_cons, pow_succ']

/-- Traversing a `4`-cycle `(a, b, c, d, a)` with `a ≠ c` induces `Equiv.swap b c * Equiv.swap c d`
(fixing `a`, and giving a `3`-cycle `b → c → d → b` whenever `b ≠ d`). -/
theorem Walk.slidePerm_fourCycle {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))).slidePerm =
      Equiv.swap b c * Equiv.swap c d := by
  have hab_ne : a ≠ b := hab.ne
  have hbc_ne : b ≠ c := hbc.ne
  have hcd_ne : c ≠ d := hcd.ne
  have hda_ne : d ≠ a := hda.ne
  ext x
  simp only [Walk.slidePerm_cons, Walk.slidePerm_nil, mul_one, Equiv.Perm.mul_apply,
    Equiv.swap_apply_def]
  grind

/-- In an acyclic graph, the walk-induced sliding permutation of any walk agrees with that of its
reduced simple path `w.toPath`. -/
theorem IsAcyclic.walk_slidePerm_eq_toPath {G : SimpleGraph V} (hacyc : G.IsAcyclic) {u v : V}
    (w : G.Walk u v) : w.slidePerm = w.toPath.1.slidePerm := by
  induction w with
  | @nil u =>
    have hnil : (Walk.nil : G.Walk u u).toPath = ⟨Walk.nil, Walk.IsPath.nil⟩ :=
      (hacyc.subsingleton_path u u).elim _ _
    rw [hnil]
  | @cons u x v hadj p ih =>
    rw [Walk.slidePerm_cons, ih]
    by_cases hu : u ∈ p.toPath.1.support
    · have htake : p.toPath.1.takeUntil u hu = Walk.cons hadj.symm Walk.nil :=
        congrArg Subtype.val ((hacyc.subsingleton_path x u).elim
          ⟨p.toPath.1.takeUntil u hu, p.toPath.2.takeUntil hu⟩ (Path.singleton hadj.symm))
      have hdrop : (Walk.cons hadj p).toPath.1 = p.toPath.1.dropUntil u hu :=
        congrArg Subtype.val ((hacyc.subsingleton_path u v).elim
          (Walk.cons hadj p).toPath ⟨p.toPath.1.dropUntil u hu, p.toPath.2.dropUntil hu⟩)
      rw [← p.toPath.1.take_spec hu, Walk.slidePerm_append, htake, ← hdrop,
        Walk.slidePerm_cons, Walk.slidePerm_nil, mul_one, ← mul_assoc,
        Equiv.swap_comm x u, Equiv.swap_mul_self, one_mul]
    · have hcons : (Walk.cons hadj p).toPath.1 = Walk.cons hadj p.toPath.1 :=
        congrArg Subtype.val ((hacyc.subsingleton_path u v).elim
          (Walk.cons hadj p).toPath ⟨Walk.cons hadj p.toPath.1, p.toPath.2.cons hu⟩)
      rw [hcons, Walk.slidePerm_cons]

end WalkSlidePerm

section WalkSlideEquiv

variable {V T : Type*} [DecidableEq V]

/-- Configuration trajectory transport `w.slideEquiv C := w.slidePerm.trans C` ($C \circ \sigma_w$)
along a walk `w : G.Walk u v`. -/
def Walk.slideEquiv {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (C : V ≃ T) : V ≃ T :=
  w.slidePerm.trans C

lemma Walk.slideEquiv_def {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (C : V ≃ T) :
    w.slideEquiv C = w.slidePerm.trans C :=
  rfl

@[simp, grind =]
lemma Walk.slideEquiv_apply {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (C : V ≃ T) (x : V) :
    w.slideEquiv C x = C (w.slidePerm x) :=
  rfl

@[simp, grind =]
lemma Walk.slideEquiv_nil {G : SimpleGraph V} {u : V} (C : V ≃ T) :
    (Walk.nil : G.Walk u u).slideEquiv C = C :=
  Equiv.ext fun _ ↦ rfl

@[simp, grind =]
lemma Walk.slideEquiv_cons {G : SimpleGraph V} {u x v : V} (hadj : G.Adj u x) (p : G.Walk x v)
    (C : V ≃ T) :
    (Walk.cons hadj p).slideEquiv C = p.slideEquiv ((Equiv.swap u x).trans C) :=
  Equiv.ext fun _ ↦ rfl

/-- Contravariant composition law for walk trajectory transport: transporting along `p.append q`
first transports along `p` and then along `q`. -/
@[simp, grind =]
theorem Walk.slideEquiv_append {G : SimpleGraph V} {u v z : V} (p : G.Walk u v) (q : G.Walk v z)
    (C : V ≃ T) :
    (p.append q).slideEquiv C = q.slideEquiv (p.slideEquiv C) :=
  Equiv.ext fun x ↦ by simp

@[simp, grind =]
lemma Walk.slideEquiv_copy {G : SimpleGraph V} {u v u' v' : V} (w : G.Walk u v) (hu : u = u')
    (hv : v = v') (C : V ≃ T) :
    (w.copy hu hv).slideEquiv C = w.slideEquiv C := by
  subst hu hv
  rfl

@[simp, grind =]
lemma Walk.slideEquiv_reverse_slideEquiv {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (C : V ≃ T) :
    w.reverse.slideEquiv (w.slideEquiv C) = C :=
  Equiv.ext fun x ↦ by simp

@[simp, grind =]
lemma Walk.slideEquiv_slideEquiv_reverse {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (C : V ≃ T) :
    w.slideEquiv (w.reverse.slideEquiv C) = C :=
  Equiv.ext fun x ↦ by simp

/-- On homogeneous configurations `Equiv.Perm V`, `w.slideEquiv C` is right multiplication
`C * w.slidePerm`. -/
theorem Walk.slideEquiv_perm_eq_mul {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (C : Equiv.Perm V) :
    w.slideEquiv C = C * w.slidePerm :=
  Equiv.ext fun _ ↦ rfl

/-- After sliding along `w : G.Walk u v`, the terminal vertex `v` carries the tile originally at
`u`. -/
theorem Walk.slideEquiv_terminal {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (C : V ≃ T) :
    w.slideEquiv C v = C u := by
  rw [Walk.slideEquiv_apply, w.slidePerm_terminal]

/-- Sliding along `w : G.Walk u v` leaves every vertex outside `w.support` with its original
tile. -/
theorem Walk.slideEquiv_apply_of_notMem_support {G : SimpleGraph V} {u v z : V} (w : G.Walk u v)
    (C : V ≃ T) (hz : z ∉ w.support) :
    w.slideEquiv C z = C z := by
  rw [Walk.slideEquiv_apply, w.slidePerm_apply_of_notMem_support hz]

/-- If `C u = blank`, then transporting `C` along `w : G.Walk u v` places `blank` at `v`. -/
theorem Walk.slideEquiv_blank_terminal {G : SimpleGraph V} {u v : V} {blank : T} {C : V ≃ T}
    (w : G.Walk u v) (hC : C u = blank) :
    w.slideEquiv C v = blank :=
  (w.slideEquiv_terminal C).trans hC

/-- Homogeneous normalization `SimpleGraph.homogeneousNormEquiv C₀` commutes with walk trajectory
transport `w.slideEquiv`. -/
theorem homogeneousNormEquiv_slideEquiv {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (C₀ C : V ≃ T) :
    homogeneousNormEquiv C₀ (w.slideEquiv C) = w.slideEquiv (homogeneousNormEquiv C₀ C) :=
  Equiv.ext fun _ ↦ rfl

private lemma isSlidingStepChain_of_walk {G : SimpleGraph V} {blank : T} {u v : V}
    (w : G.Walk u v) {C : V ≃ T} (hC : C u = blank) :
    ∃ Ds : List (V ≃ T), G.IsSlidingStepChain blank C (w.slideEquiv C) Ds ∧
      Ds.length = w.length := by
  induction w generalizing C with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons u x v hadj p ih =>
    let C' : V ≃ T := (Equiv.swap u x).trans C
    have hstep : G.IsSlidingStep blank C C' :=
      isSlidingStep_iff_swap_trans.mpr ⟨u, x, hadj, hC, rfl⟩
    have hC' : C' x = blank := by simpa [C'] using hC
    obtain ⟨Ds, hDs, hlen⟩ := ih hC'
    exact ⟨C' :: Ds, ⟨hstep, by simpa [C'] using hDs⟩, by simp [hlen]⟩

/-- Transporting `C : V ≃ T` along any walk starting at its blank vertex `u` produces a
sliding-reachable configuration. -/
theorem Walk.slidingReachable_slideEquiv {G : SimpleGraph V} {blank : T} {u v : V}
    (w : G.Walk u v) {C : V ≃ T} (hC : C u = blank) :
    G.SlidingReachable blank C (w.slideEquiv C) := by
  obtain ⟨Ds, hDs, _⟩ := isSlidingStepChain_of_walk w hC
  exact slidingReachable_iff_exists_isSlidingStepChain.mpr ⟨Ds, hDs⟩

private lemma exists_walk_of_isSlidingStepChain {G : SimpleGraph V} {blank : T}
    {C₁ C₂ : V ≃ T} {Ds : List (V ≃ T)} (hDs : G.IsSlidingStepChain blank C₁ C₂ Ds) :
    ∃ w : G.Walk (C₁.symm blank) (C₂.symm blank),
      w.length = Ds.length ∧ C₂ = w.slideEquiv C₁ := by
  induction Ds generalizing C₁ with
  | nil =>
    subst hDs
    exact ⟨Walk.nil, rfl, rfl⟩
  | cons D Ds ih =>
    obtain ⟨hadj, hD⟩ := isSlidingStep_iff_adj_symm_blank.mp hDs.1
    obtain ⟨w, hlen, hC₂⟩ := ih hDs.2
    refine ⟨Walk.cons hadj w, by simp [hlen], ?_⟩
    rw [Walk.slideEquiv_cons, ← hD]
    exact hC₂

/-- Exact length correspondence between `m`-step legal sliding trajectories and length-`m` walks
transporting `C₁` to `C₂`. -/
theorem exists_isSlidingStepChain_length_iff_exists_walk_length {G : SimpleGraph V} {blank : T}
    {C₁ C₂ : V ≃ T} (m : ℕ) :
    (∃ Ds : List (V ≃ T), G.IsSlidingStepChain blank C₁ C₂ Ds ∧ Ds.length = m) ↔
      ∃ w : G.Walk (C₁.symm blank) (C₂.symm blank), w.length = m ∧ C₂ = w.slideEquiv C₁ := by
  constructor
  · rintro ⟨Ds, hDs, rfl⟩
    exact exists_walk_of_isSlidingStepChain hDs
  · rintro ⟨w, rfl, hw⟩
    obtain ⟨Ds, hDs, hlen⟩ := isSlidingStepChain_of_walk w (C₁.apply_symm_apply blank)
    exact ⟨Ds, hw.symm ▸ hDs, hlen⟩

/-- **Walk–Trajectory Equivalence**: `G.SlidingReachable blank C₁ C₂` holds if and only if there
exists a walk `w` in `G` from `C₁.symm blank` to `C₂.symm blank` with `C₂ = w.slideEquiv C₁`. -/
theorem slidingReachable_iff_exists_walk {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T} :
    G.SlidingReachable blank C₁ C₂ ↔
      ∃ w : G.Walk (C₁.symm blank) (C₂.symm blank), C₂ = w.slideEquiv C₁ := by
  rw [slidingReachable_iff_exists_isSlidingStepChain]
  constructor
  · rintro ⟨Ds, hDs⟩
    obtain ⟨w, _, hw⟩ := exists_walk_of_isSlidingStepChain hDs
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    obtain ⟨Ds, hDs, _⟩ := isSlidingStepChain_of_walk w (C₁.apply_symm_apply blank)
    exact ⟨Ds, hw.symm ▸ hDs⟩

/-- Variant of `SimpleGraph.slidingReachable_iff_exists_walk` with an existential terminal vertex:
any walk `w : G.Walk (C₁.symm blank) v` satisfying `C₂ = w.slideEquiv C₁` forces
`v = C₂.symm blank`. -/
theorem slidingReachable_iff_exists_walk_to {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T} :
    G.SlidingReachable blank C₁ C₂ ↔
      ∃ (v : V) (w : G.Walk (C₁.symm blank) v), C₂ = w.slideEquiv C₁ := by
  rw [slidingReachable_iff_exists_walk]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨C₂.symm blank, w, hw⟩
  · rintro ⟨v, w, hw⟩
    have hv : v = C₂.symm blank :=
      (C₂.symm_apply_eq.mpr
        (by rw [hw, w.slideEquiv_blank_terminal (C₁.apply_symm_apply blank)])).symm
    exact ⟨w.copy rfl hv, by simpa only [Walk.slideEquiv_copy] using hw⟩

/-- Walk characterization of position-of-label reachability on `Equiv.Perm V`: a walk `w` from
`τ₁ blank` to `τ₂ blank` acts on the left by `w.slidePerm⁻¹` (equivalently
`w.reverse.slidePerm`). -/
theorem posOfLabelReachable_iff_exists_walk {G : SimpleGraph V} {blank : V}
    {τ₁ τ₂ : Equiv.Perm V} :
    G.PosOfLabelReachable blank τ₁ τ₂ ↔
      ∃ w : G.Walk (τ₁ blank) (τ₂ blank), τ₂ = w.slidePerm⁻¹ * τ₁ := by
  rw [posOfLabelReachable_iff_slidingReachable_inv, slidingReachable_iff_exists_walk]
  change (∃ w : G.Walk (τ₁ blank) (τ₂ blank), τ₂⁻¹ = τ₁⁻¹ * w.slidePerm) ↔ _
  refine exists_congr fun w ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [mul_inv_rev] using congrArg Inv.inv h
  · calc
      τ₂⁻¹ = (w.slidePerm⁻¹ * τ₁)⁻¹ := congrArg Inv.inv h
      _ = τ₁⁻¹ * w.slidePerm := by rw [mul_inv_rev, inv_inv]

/-- Whenever `G.SlidingReachable blank C₁ C₂`, the set of walk lengths realizing `C₂ = w.slideEquiv
C₁` is nonempty and its least element equals the minimum number of elementary legal sliding steps
from `C₁` to `C₂`. -/
theorem isLeast_stepChainLengths_sInf_walkLengths {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T}
    (h : G.SlidingReachable blank C₁ C₂) :
    IsLeast
      {m : ℕ | ∃ Ds : List (V ≃ T), G.IsSlidingStepChain blank C₁ C₂ Ds ∧ Ds.length = m}
      (sInf {m : ℕ | ∃ w : G.Walk (C₁.symm blank) (C₂.symm blank),
        w.length = m ∧ C₂ = w.slideEquiv C₁}) := by
  have hset :
      {m : ℕ | ∃ Ds : List (V ≃ T), G.IsSlidingStepChain blank C₁ C₂ Ds ∧ Ds.length = m} =
        {m : ℕ | ∃ w : G.Walk (C₁.symm blank) (C₂.symm blank),
          w.length = m ∧ C₂ = w.slideEquiv C₁} := by
    ext m
    exact exists_isSlidingStepChain_length_iff_exists_walk_length m
  rw [hset]
  have hne : {m : ℕ | ∃ w : G.Walk (C₁.symm blank) (C₂.symm blank),
      w.length = m ∧ C₂ = w.slideEquiv C₁}.Nonempty := hset ▸ h.stepChainLengths_nonempty
  exact ⟨Nat.sInf_mem hne, fun _ hm ↦ Nat.sInf_le hm⟩

/-- **Blank-Transposition Factorization (Heterogeneous Form)**: for any walk `w : G.Walk u v`
starting at `u = C₁.symm blank`, there exists a list `Ms : List (Equiv.Perm T)` of length
`w.length` consisting of nontrivial blank-tile transpositions `Equiv.swap blank t` (`t ≠ blank`)
whose product satisfies `w.slideEquiv C₁ = C₁.trans Ms.prod`. -/
theorem Walk.exists_list_swap_blank_trans [DecidableEq T] {G : SimpleGraph V} {blank : T}
    {u v : V} (w : G.Walk u v) {C₁ : V ≃ T} (hC₁ : C₁ u = blank) :
    ∃ Ms : List (Equiv.Perm T),
      Ms.length = w.length ∧
      (∀ M ∈ Ms, ∃ t : T, t ≠ blank ∧ M = Equiv.swap blank t) ∧
      w.slideEquiv C₁ = C₁.trans Ms.prod := by
  induction w generalizing C₁ with
  | nil => exact ⟨[], rfl, by simp, Equiv.ext fun _ ↦ rfl⟩
  | @cons u x v hadj p ih =>
    let C' : V ≃ T := (Equiv.swap u x).trans C₁
    have hC' : C' x = blank := by simpa [C'] using hC₁
    have hne : C₁ x ≠ blank := fun hEq ↦ hadj.ne (C₁.injective (hC₁.trans hEq.symm))
    have hstep : C' = C₁.trans (Equiv.swap blank (C₁ x)) := by
      have hu_eq : C₁.symm blank = u := C₁.symm_apply_eq.mpr hC₁.symm
      simpa [C', hu_eq] using swap_symm_blank_trans_eq_trans_swap_blank C₁ blank x
    obtain ⟨Ms, hlen, hMs, hprod⟩ := ih hC'
    refine ⟨Ms ++ [Equiv.swap blank (C₁ x)], by simp [hlen], ?_, ?_⟩
    · intro M hM
      rw [List.mem_append, List.mem_singleton] at hM
      rcases hM with hM | rfl
      · exact hMs M hM
      · exact ⟨C₁ x, hne, rfl⟩
    · rw [Walk.slideEquiv_cons, show (Equiv.swap u x).trans C₁ = C' from rfl, hprod, hstep,
        List.prod_append, List.prod_singleton]
      ext z
      rfl

end WalkSlideEquiv

section BlankSwapFactorization

/-- Reachability form of `SimpleGraph.Walk.exists_list_swap_blank_trans`: every legal trajectory
`G.SlidingReachable blank C₁ C₂` is witnessed by a walk `w` from `C₁.symm blank` to `C₂.symm blank`
and a list of `w.length` nontrivial blank-tile transpositions in `Equiv.Perm T` satisfying
`C₂ = C₁.trans Ms.prod`. -/
theorem SlidingReachable.exists_walk_and_list_swap_blank_trans {V T : Type*} [DecidableEq T]
    {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T} (h : G.SlidingReachable blank C₁ C₂) :
    ∃ (w : G.Walk (C₁.symm blank) (C₂.symm blank)) (Ms : List (Equiv.Perm T)),
      Ms.length = w.length ∧
      (∀ M ∈ Ms, ∃ t : T, t ≠ blank ∧ M = Equiv.swap blank t) ∧
      C₂ = C₁.trans Ms.prod := by
  classical
  obtain ⟨w, hw⟩ := slidingReachable_iff_exists_walk.mp h
  obtain ⟨Ms, hlen, hMs, hprod⟩ := w.exists_list_swap_blank_trans (C₁.apply_symm_apply blank)
  exact ⟨w, Ms, hlen, hMs, hw.trans hprod⟩

/-- Homogeneous permutation specialization of
`SimpleGraph.SlidingReachable.exists_walk_and_list_swap_blank_trans`: every legal trajectory
`G.SlidingReachable blank C₁ C₂` on `Equiv.Perm V` yields a walk `w` and `w.length` nontrivial
blank-tile transpositions whose left product satisfies `C₂ = Ms.prod * C₁`. -/
theorem SlidingReachable.exists_walk_and_list_swap_blank_mul {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {blank : V} {C₁ C₂ : Equiv.Perm V} (h : G.SlidingReachable blank C₁ C₂) :
    ∃ (w : G.Walk (C₁.symm blank) (C₂.symm blank)) (Ms : List (Equiv.Perm V)),
      Ms.length = w.length ∧
      (∀ M ∈ Ms, ∃ t : V, t ≠ blank ∧ M = Equiv.swap blank t) ∧
      C₂ = Ms.prod * C₁ := by
  obtain ⟨w, Ms, hlen, hMs, hprod⟩ := h.exists_walk_and_list_swap_blank_trans
  exact ⟨w, Ms, hlen, hMs, hprod⟩

end BlankSwapFactorization

section BacktrackingNonUniqueness

variable {V T : Type*} [DecidableEq V]

/-- **Non-uniqueness of sliding walks (permutation form)**: whenever the terminal vertex `v` of a
walk `w : G.Walk u v` has a neighbor `z` (`G.Adj v z`), appending the backtracking loop
`v → z → v` produces a strictly longer walk `w' ≠ w` with identical sliding permutation
`w'.slidePerm = w.slidePerm`. -/
theorem Walk.exists_ne_walk_slidePerm_eq {G : SimpleGraph V} {u v z : V} (w : G.Walk u v)
    (hvz : G.Adj v z) :
    ∃ w' : G.Walk u v, w' ≠ w ∧ w'.length = w.length + 2 ∧ w'.slidePerm = w.slidePerm := by
  let backtrack : G.Walk v v := Walk.cons hvz (Walk.cons hvz.symm Walk.nil)
  refine ⟨w.append backtrack, ?_, ?_, ?_⟩
  · intro hEq
    have hlen : (w.append backtrack).length = w.length := congrArg Walk.length hEq
    simp [backtrack] at hlen
  · simp [backtrack]
  · simp [backtrack, Equiv.swap_comm z v]

/-- **Non-uniqueness of sliding walks (configuration form)**: whenever `v` has a neighbor `z`,
every walk `w : G.Walk u v` admits a distinct walk `w' ≠ w` of length `w.length + 2` inducing the
same configuration transport `w'.slideEquiv C = w.slideEquiv C`. -/
theorem Walk.exists_ne_walk_slideEquiv_eq {G : SimpleGraph V} {u v z : V} (w : G.Walk u v)
    (hvz : G.Adj v z) (C : V ≃ T) :
    ∃ w' : G.Walk u v, w' ≠ w ∧ w'.length = w.length + 2 ∧ w'.slideEquiv C = w.slideEquiv C := by
  obtain ⟨w', hne, hlen, hperm⟩ := w.exists_ne_walk_slidePerm_eq hvz
  refine ⟨w', hne, hlen, ?_⟩
  rw [Walk.slideEquiv_def, Walk.slideEquiv_def, hperm]

/-- Whenever `C₂` is sliding-reachable from `C₁` and the terminal blank position `C₂.symm blank`
has at least one neighbor in `G`, there exist at least two distinct walks from `C₁.symm blank` to
`C₂.symm blank` transporting `C₁` to `C₂`. -/
theorem exists_two_walks_slideEquiv_eq_of_slidingReachable {G : SimpleGraph V} {blank : T}
    {C₁ C₂ : V ≃ T} (hreach : G.SlidingReachable blank C₁ C₂)
    (hdeg : ∃ z : V, G.Adj (C₂.symm blank) z) :
    ∃ w₁ w₂ : G.Walk (C₁.symm blank) (C₂.symm blank),
      w₁ ≠ w₂ ∧ C₂ = w₁.slideEquiv C₁ ∧ C₂ = w₂.slideEquiv C₁ := by
  obtain ⟨w₁, hw₁⟩ := slidingReachable_iff_exists_walk.mp hreach
  obtain ⟨z, hz⟩ := hdeg
  obtain ⟨w₂, hne, _, hslide⟩ := w₁.exists_ne_walk_slideEquiv_eq hz C₁
  exact ⟨w₁, w₂, hne.symm, hw₁, hw₁.trans hslide.symm⟩

end BacktrackingNonUniqueness

end SimpleGraph
