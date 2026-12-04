module

public import PaperLib.Order.CompleteLattice.InflationaryFixedPoint
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.ENat.Lattice

/-!
# Predecessor Operators, Accessibility, and Stratified Grounded Rank

This module develops monotone predecessor operators of binary relations and directed graphs on
power-set complete lattices, Knaster–Tarski least fixed-point and inflationary fixed-point
characterizations of `Acc`, coinductive and cyclic ungroundedness criteria, relative predecessor
closure and stratified `ENat`-valued grounded rank for pairs of binary relations, unconditional
complete-lattice rank unfolding equations with finite-list and small-arity specializations, and
concrete `Digraph` realizations separating locally finite from infinitely branching predecessor
relations.

## Main declarations

- `Order.accStepOrderHom`: monotone predecessor operator
  $\Phi_r : \mathcal{P}(\alpha) \to \mathcal{P}(\alpha)$ of a binary relation $r$, whose
  Knaster–Tarski least fixed point `OrderHom.lfp` equals $\{x \mid \mathrm{Acc}\;r\;x\}$ (`Acc`).
- `Order.RelGrounded`, `Order.relGroundedStepOrderHom`, `Order.groundedStratum`,
  `Order.groundedRank`: relative weight-$0$ accessible closure $Z_{r_0, r_1}(B)$, finite-rank
  strata $S_k(r_0, r_1)$, and complete-lattice `ENat`-valued stratified grounded rank
  $\rho_{r_0, r_1}$ satisfying unconditional supremum unfolding equations.
- `Order.chainCycleZeroDigraph`, `Order.chainCycleSuccDigraph`, `Order.omegaFanDigraph`: concrete
  `Digraph` constructions realizing all finite grounded ranks, cyclic rank $\top$, and an
  infinitely branching accessible vertex of rank $\top$.
-/

@[expose] public section

namespace Order

section PredecessorOperators

variable {α : Type*}

/-- The monotone one-step predecessor operator
$\Phi_r : \mathcal{P}(\alpha) \to \mathcal{P}(\alpha)$ associated with a binary relation $r$ on
$\alpha$, sending $S \subseteq \alpha$ to the set of elements all of whose $r$-predecessors belong
to $S$. -/
def accStepOrderHom (r : α → α → Prop) : Set α →o Set α where
  toFun S := {x : α | ∀ y, r y x → y ∈ S}
  monotone' _ _ hST _ hx y hyx := hST (hx y hyx)

/-- Definitional formula for `Order.accStepOrderHom`. -/
theorem accStepOrderHom_def (r : α → α → Prop) :
    accStepOrderHom r =
      ⟨fun S ↦ {x : α | ∀ y, r y x → y ∈ S}, fun _ _ hST _ hx y hyx ↦ hST (hx y hyx)⟩ :=
  rfl

/-- Set evaluation formula for `Order.accStepOrderHom`. -/
lemma accStepOrderHom_apply (r : α → α → Prop) (S : Set α) :
    accStepOrderHom r S = {x : α | ∀ y, r y x → y ∈ S} := rfl

/-- Membership of $x$ in `Order.accStepOrderHom` at $r$ and $S$ holds if and only if every
$r$-predecessor of $x$ belongs to $S$. -/
@[simp, grind =]
theorem mem_accStepOrderHom_iff {r : α → α → Prop} {S : Set α} {x : α} :
    x ∈ accStepOrderHom r S ↔ ∀ y, r y x → y ∈ S := Iff.rfl

/-- Evaluated on the empty relation $\bot$, `Order.accStepOrderHom` maps every subset $S$ to
`Set.univ`. -/
@[simp, grind =]
theorem accStepOrderHom_bot (S : Set α) :
    accStepOrderHom (⊥ : α → α → Prop) S = Set.univ :=
  Set.eq_univ_of_forall fun _ _ hy ↦ False.elim hy

/-- The operator `Order.accStepOrderHom` is antitone with respect to inclusion of binary
relations. -/
theorem accStepOrderHom_anti {r₁ r₂ : α → α → Prop} (h : r₁ ≤ r₂) {S : Set α} :
    accStepOrderHom r₂ S ⊆ accStepOrderHom r₁ S :=
  fun _ hx y hyx ↦ hx y (h y _ hyx)

/-- On the union $r_0 \sqcup r_1$ of two binary relations, `Order.accStepOrderHom` equals the
intersection of `Order.accStepOrderHom` for $r_0$ and `Order.accStepOrderHom` for $r_1$. -/
theorem accStepOrderHom_sup (r₀ r₁ : α → α → Prop) (S : Set α) :
    accStepOrderHom (r₀ ⊔ r₁) S = accStepOrderHom r₀ S ∩ accStepOrderHom r₁ S := by
  ext x
  exact ⟨fun hx ↦ ⟨fun y hy ↦ hx y (.inl hy), fun y hy ↦ hx y (.inr hy)⟩,
    fun ⟨hx₀, hx₁⟩ y hy ↦ hy.elim (hx₀ y) (hx₁ y)⟩

/-- For two directed graphs $G_0, G_1$ on $\alpha$, `Order.accStepOrderHom` of the adjacency
relation of their join $G_0 \sqcup G_1$ is the intersection of the individual predecessor
operators. -/
theorem _root_.Digraph.accStepOrderHom_sup_adj (G₀ G₁ : Digraph α) (S : Set α) :
    accStepOrderHom (G₀ ⊔ G₁).Adj S = accStepOrderHom G₀.Adj S ∩ accStepOrderHom G₁.Adj S :=
  accStepOrderHom_sup G₀.Adj G₁.Adj S

/-- Induction principle via prefixed points: every prefixed point $S$ of `Order.accStepOrderHom` at
$r$ contains $\{x \mid \mathrm{Acc}\;r\;x\}$ (`Acc`). -/
theorem setOf_acc_subset_of_accStepOrderHom_le {r : α → α → Prop} {S : Set α}
    (hS : accStepOrderHom r S ≤ S) : {x : α | Acc r x} ⊆ S := by
  intro x hx
  induction hx with
  | intro _ _ ih => exact hS ih

/-- Knaster–Tarski characterization of accessibility: for any binary relation $r$ on $\alpha$, the
set $\{x \mid \mathrm{Acc}\;r\;x\}$ (`Acc`) of $r$-accessible elements equals the least fixed point
`OrderHom.lfp` of `Order.accStepOrderHom`. -/
theorem setOf_acc_eq_lfp (r : α → α → Prop) :
    {x : α | Acc r x} = (accStepOrderHom r).lfp :=
  le_antisymm
    (setOf_acc_subset_of_accStepOrderHom_le (accStepOrderHom r).map_lfp.le)
    ((accStepOrderHom r).lfp_le fun _ hx ↦ Acc.intro _ hx)

/-- Membership in `OrderHom.lfp` of `Order.accStepOrderHom` at $r$ is equivalent to `Acc` for
$r$. -/
@[simp, grind =]
theorem mem_lfp_accStepOrderHom_iff {r : α → α → Prop} {x : α} :
    x ∈ (accStepOrderHom r).lfp ↔ Acc r x := by
  rw [← setOf_acc_eq_lfp r]
  rfl

/-- For any binary relation $r$ on $\alpha$, the cumulative generation map
$S \mapsto S \cup \Phi_r(S)$ is an inflationary operator on $\mathcal{P}(\alpha)$ (`Set`). -/
theorem isInflationaryOperator_union_accStepOrderHom (r : α → α → Prop) :
    IsInflationaryOperator (fun S : Set α ↦ S ∪ accStepOrderHom r S) :=
  (isInflationaryOperator_iff _).mpr
    ⟨fun _ _ hST ↦ Set.union_subset_union hST ((accStepOrderHom r).monotone hST),
      fun _ ↦ Set.subset_union_left⟩

/-- Evaluated at $\emptyset$, the inflationary fixed-point operator `Order.closureFixedPoint` of
$S \mapsto S \cup \Phi_r(S)$ yields $\{x \mid \mathrm{Acc}\;r\;x\}$ (`Acc`). -/
theorem closureFixedPoint_union_accStepOrderHom_empty (r : α → α → Prop) :
    closureFixedPoint (fun S : Set α ↦ S ∪ accStepOrderHom r S) ∅ = {x : α | Acc r x} :=
  le_antisymm
    (closureFixedPoint_le (Set.empty_subset _)
      (Set.union_subset Set.Subset.rfl fun _ hx ↦ Acc.intro _ hx))
    (le_closureFixedPoint_iff.mpr fun _ _ hS ↦
      setOf_acc_subset_of_accStepOrderHom_le (Set.subset_union_right.trans hS))

/-- On the subtype $\{x : \alpha \mid \mathrm{Acc}\;r\;x\}$ (`Acc`) of $r$-accessible elements, the
restricted relation $r$ is well-founded. -/
theorem wellFounded_subrel_acc (r : α → α → Prop) :
    WellFounded (fun a b : {x : α // Acc r x} ↦ r a.1 b.1) :=
  ⟨fun a ↦ InvImage.accessible Subtype.val a.2⟩

/-- Coinductive ungroundedness principle: if every element of $U \subseteq \alpha$ has at least one
$r$-predecessor in $U$, then no element of $U$ satisfies `Acc` for $r$. -/
theorem not_acc_of_forall_exists {r : α → α → Prop} {U : Set α}
    (hU : ∀ x ∈ U, ∃ y ∈ U, r y x) {x : α} (hx : x ∈ U) : ¬ Acc r x := by
  intro hacc
  induction hacc with
  | intro z _ ih =>
    obtain ⟨y, hyU, hyz⟩ := hU z hx
    exact ih y hyz hyU

/-- Set-disjointness form of coinductive ungroundedness: any subset $U \subseteq \alpha$ in which
every element has an $r$-predecessor in $U$ is disjoint from $\{x \mid \mathrm{Acc}\;r\;x\}$
(`Acc`). -/
theorem disjoint_setOf_acc_of_forall_exists {r : α → α → Prop} {U : Set α}
    (hU : ∀ x ∈ U, ∃ y ∈ U, r y x) : Disjoint U {x : α | Acc r x} :=
  Set.disjoint_left.mpr fun _ hx ↦ not_acc_of_forall_exists hU hx

/-- Transitive cycle ungroundedness: if $x$ relates to itself under `Relation.TransGen` of $r$,
then $x$ is not $r$-accessible. -/
theorem not_acc_of_transGen_self {r : α → α → Prop} {x : α}
    (h : Relation.TransGen r x x) : ¬ Acc r x := by
  refine not_acc_of_forall_exists
    (U := {z : α | Relation.TransGen r x z ∧ Relation.ReflTransGen r z x}) ?_ ⟨h, .refl⟩
  rintro z ⟨hxz, hzx⟩
  cases hxz with
  | single hxz' => exact ⟨x, ⟨h, .refl⟩, hxz'⟩
  | tail hxy hyz => exact ⟨_, ⟨hxy, .head hyz hzx⟩, hyz⟩

/-- Self-loop ungroundedness: if $r\,x\,x$ holds, then $x$ is not $r$-accessible. -/
theorem not_acc_of_self {r : α → α → Prop} {x : α} (h : r x x) : ¬ Acc r x :=
  not_acc_of_transGen_self (.single h)

/-- Two-cycle ungroundedness: if $r\,y\,x$ and $r\,x\,y$ hold, then $x$ is not $r$-accessible. -/
theorem not_acc_of_cycle {r : α → α → Prop} {x y : α} (hyx : r y x) (hxy : r x y) :
    ¬ Acc r x :=
  not_acc_of_transGen_self ((Relation.TransGen.single hxy).tail hyx)

end PredecessorOperators

section StratifiedGroundedRank

private lemma eq_of_forall_le_natCast_iff {a b : ℕ∞}
    (h : ∀ k : ℕ, a ≤ (k : ℕ∞) ↔ b ≤ (k : ℕ∞)) : a = b := by
  induction a using ENat.recTopCoe with
  | top =>
    induction b using ENat.recTopCoe with
    | top => rfl
    | coe m => exact absurd ((h m).mpr le_rfl) (not_le_of_gt (ENat.natCast_lt_top m))
  | coe n =>
    induction b using ENat.recTopCoe with
    | top => exact absurd ((h n).mp le_rfl) (not_le_of_gt (ENat.natCast_lt_top n))
    | coe m =>
      exact congrArg Nat.cast <| le_antisymm
        (ENat.natCast_le_natCast.mp ((h m).mpr le_rfl))
        (ENat.natCast_le_natCast.mp ((h n).mp le_rfl))

private lemma foldr_max_zero_eq_sSup {α : Type*} (f : α → ℕ∞) (l : List α) :
    l.foldr (fun y acc ↦ max (f y) acc) 0 = sSup (f '' {y : α | y ∈ l}) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have hset : {y : α | y ∈ a :: tl} = insert a {y : α | y ∈ tl} := by
      ext y
      simp
    rw [List.foldr_cons, ih, hset, Set.image_insert_eq, sSup_insert]

private lemma exists_forall_mem_of_monotone_of_finite {α : Type*} {P : ℕ → Set α}
    (hP : Monotone P) {s : Set α} (hs : s.Finite) (hl : ∀ y ∈ s, ∃ k : ℕ, y ∈ P k) :
    ∃ k : ℕ, ∀ y ∈ s, y ∈ P k := by
  refine Set.Finite.induction_on_subset s hs ⟨0, by simp⟩ ?_
  rintro a t has _ _ ⟨k₂, hk₂⟩
  obtain ⟨k₁, hk₁⟩ := hl a has
  refine ⟨max k₁ k₂, ?_⟩
  simp only [Set.mem_insert_iff, forall_eq_or_imp]
  exact ⟨hP (le_max_left k₁ k₂) hk₁, fun y hy ↦ hP (le_max_right k₁ k₂) (hk₂ y hy)⟩

variable {α : Type*}

/-- Relative weight-$0$ accessible closure $Z_{r_0, r_1}(B)$ over a target set $B \subseteq \alpha$
for binary relations $r_0, r_1$ on $\alpha$: $x$ belongs to `Order.RelGrounded` at $(r_0, r_1, B)$
when every $r_0$-predecessor of $x$ inductively belongs to `Order.RelGrounded` and every
$r_1$-predecessor of $x$ belongs to $B$. -/
inductive RelGrounded (r₀ r₁ : α → α → Prop) (B : Set α) : α → Prop
  | intro {x : α} (h₀ : ∀ y, r₀ y x → RelGrounded r₀ r₁ B y)
      (h₁ : ∀ y, r₁ y x → y ∈ B) : RelGrounded r₀ r₁ B x

/-- Inversion characterization of `Order.RelGrounded`: $x \in Z_{r_0, r_1}(B)$ holds if and only if
every $r_0$-predecessor of $x$ lies in $Z_{r_0, r_1}(B)$ and every $r_1$-predecessor of $x$ lies in
$B$. -/
theorem relGrounded_iff {r₀ r₁ : α → α → Prop} {B : Set α} {x : α} :
    RelGrounded r₀ r₁ B x ↔
      (∀ y, r₀ y x → RelGrounded r₀ r₁ B y) ∧ ∀ y, r₁ y x → y ∈ B :=
  ⟨fun ⟨h₀, h₁⟩ ↦ ⟨h₀, h₁⟩, fun ⟨h₀, h₁⟩ ↦ .intro h₀ h₁⟩

/-- The monotone one-step operator $\Psi_{r_0, r_1, B}(S) = \Phi_{r_0}(S) \cap \Phi_{r_1}(B)$
generating `Order.RelGrounded` over $B$. -/
def relGroundedStepOrderHom (r₀ r₁ : α → α → Prop) (B : Set α) : Set α →o Set α where
  toFun S := accStepOrderHom r₀ S ∩ accStepOrderHom r₁ B
  monotone' _ _ hST := Set.inter_subset_inter_left _ ((accStepOrderHom r₀).monotone hST)

/-- Definitional formula for `Order.relGroundedStepOrderHom`. -/
theorem relGroundedStepOrderHom_def (r₀ r₁ : α → α → Prop) (B : Set α) :
    relGroundedStepOrderHom r₀ r₁ B =
      ⟨fun S ↦ accStepOrderHom r₀ S ∩ accStepOrderHom r₁ B,
        fun _ _ hST ↦ Set.inter_subset_inter_left _ ((accStepOrderHom r₀).monotone hST)⟩ :=
  rfl

/-- Set evaluation formula for `Order.relGroundedStepOrderHom`. -/
lemma relGroundedStepOrderHom_apply (r₀ r₁ : α → α → Prop) (B S : Set α) :
    relGroundedStepOrderHom r₀ r₁ B S = accStepOrderHom r₀ S ∩ accStepOrderHom r₁ B := rfl

/-- Membership in `Order.relGroundedStepOrderHom` holds if and only if every $r_0$-predecessor of
$x$ belongs to $S$ and every $r_1$-predecessor of $x$ belongs to $B$. -/
@[simp, grind =]
lemma mem_relGroundedStepOrderHom_iff {r₀ r₁ : α → α → Prop} {B S : Set α} {x : α} :
    x ∈ relGroundedStepOrderHom r₀ r₁ B S ↔
      (∀ y, r₀ y x → y ∈ S) ∧ ∀ y, r₁ y x → y ∈ B := Iff.rfl

/-- Knaster–Tarski characterization of `Order.RelGrounded`: the set of elements satisfying
`Order.RelGrounded` for $(r_0, r_1, B)$ equals `OrderHom.lfp` of
`Order.relGroundedStepOrderHom`. -/
theorem setOf_relGrounded_eq_lfp (r₀ r₁ : α → α → Prop) (B : Set α) :
    {x : α | RelGrounded r₀ r₁ B x} = (relGroundedStepOrderHom r₀ r₁ B).lfp := by
  apply le_antisymm
  · intro x hx
    induction hx with
    | intro _ h₁ ih₀ =>
      exact (relGroundedStepOrderHom r₀ r₁ B).map_lfp.le ⟨ih₀, h₁⟩
  · exact (relGroundedStepOrderHom r₀ r₁ B).lfp_le fun _ hx ↦ .intro hx.1 hx.2

/-- Membership in `OrderHom.lfp` of `Order.relGroundedStepOrderHom` is equivalent to
`Order.RelGrounded`. -/
@[simp, grind =]
theorem mem_lfp_relGroundedStepOrderHom_iff {r₀ r₁ : α → α → Prop} {B : Set α} {x : α} :
    x ∈ (relGroundedStepOrderHom r₀ r₁ B).lfp ↔ RelGrounded r₀ r₁ B x := by
  rw [← setOf_relGrounded_eq_lfp r₀ r₁ B]
  rfl

/-- When both predecessor relations are $\bot$, every element satisfies `Order.RelGrounded` over any
target set $B$. -/
@[simp, grind =]
theorem relGrounded_bot_bot {B : Set α} {x : α} :
    RelGrounded (⊥ : α → α → Prop) ⊥ B x ↔ True :=
  iff_true_intro <| .intro (fun _ hy ↦ False.elim hy) (fun _ hy ↦ False.elim hy)

/-- `Order.RelGrounded` is monotone in the target set $B$. -/
lemma RelGrounded.mono {r₀ r₁ : α → α → Prop} {B₁ B₂ : Set α} (hB : B₁ ⊆ B₂) {x : α}
    (hx : RelGrounded r₀ r₁ B₁ x) : RelGrounded r₀ r₁ B₂ x := by
  induction hx with
  | intro _ h₁ ih₀ => exact .intro ih₀ fun y hy ↦ hB (h₁ y hy)

/-- Antitone variance of `Order.RelGrounded` in the predecessor relations: if $r_0 \le r_0'$ and
$r_1 \le r_1'$, then `Order.RelGrounded` for $(r_0', r_1')$ implies `Order.RelGrounded` for
$(r_0, r_1)$. -/
theorem RelGrounded.anti_rel {r₀ r₀' r₁ r₁' : α → α → Prop} (h₀ : r₀ ≤ r₀') (h₁ : r₁ ≤ r₁')
    {B : Set α} {x : α} (hx : RelGrounded r₀' r₁' B x) : RelGrounded r₀ r₁ B x := by
  induction hx with
  | intro _ hb ih₀ =>
    exact .intro (fun y hy ↦ ih₀ y (h₀ y _ hy)) (fun y hy ↦ hb y (h₁ y _ hy))

/-- If every element of $B$ is accessible under $r_0 \sqcup r_1$, then every element in
`Order.RelGrounded` over $B$ is accessible under $r_0 \sqcup r_1$. -/
lemma RelGrounded.acc_sup {r₀ r₁ : α → α → Prop} {B : Set α}
    (hB : ∀ y ∈ B, Acc (r₀ ⊔ r₁) y) {x : α} (hx : RelGrounded r₀ r₁ B x) :
    Acc (r₀ ⊔ r₁) x := by
  induction hx with
  | intro _ h₁ ih₀ =>
    exact Acc.intro _ fun y hy ↦ hy.elim (ih₀ y) fun hy₁ ↦ hB y (h₁ y hy₁)

/-- The finite-rank strata $S_k(r_0, r_1)$ of a pair of binary relations $(r_0, r_1)$ on $\alpha$:
stratum $0$ is `Order.RelGrounded` over $\emptyset$, and stratum $k + 1$ is `Order.RelGrounded` over
stratum $k$. -/
def groundedStratum (r₀ r₁ : α → α → Prop) : ℕ → Set α
  | 0 => {x : α | RelGrounded r₀ r₁ ∅ x}
  | k + 1 => {x : α | RelGrounded r₀ r₁ (groundedStratum r₀ r₁ k) x}

/-- Definitional formula for `Order.groundedStratum` at $0$. -/
lemma groundedStratum_zero (r₀ r₁ : α → α → Prop) :
    groundedStratum r₀ r₁ 0 = {x : α | RelGrounded r₀ r₁ ∅ x} := rfl

/-- Definitional formula for `Order.groundedStratum` at $k + 1$. -/
lemma groundedStratum_succ (r₀ r₁ : α → α → Prop) (k : ℕ) :
    groundedStratum r₀ r₁ (k + 1) = {x : α | RelGrounded r₀ r₁ (groundedStratum r₀ r₁ k) x} := rfl

/-- When both predecessor relations are $\bot$, every finite-rank stratum equals `Set.univ`. -/
@[simp, grind =]
theorem groundedStratum_bot_bot (k : ℕ) :
    groundedStratum (⊥ : α → α → Prop) ⊥ k = Set.univ := by
  cases k <;> ext x <;> simp [groundedStratum_zero, groundedStratum_succ]

/-- Unfolding characterization of `Order.groundedStratum` at $0$: $x \in S_0(r_0, r_1)$ holds if and
only if every $r_0$-predecessor of $x$ lies in $S_0(r_0, r_1)$ and $x$ has no $r_1$-predecessors. -/
theorem mem_groundedStratum_zero_iff {r₀ r₁ : α → α → Prop} {x : α} :
    x ∈ groundedStratum r₀ r₁ 0 ↔
      (∀ y, r₀ y x → y ∈ groundedStratum r₀ r₁ 0) ∧ ∀ y, ¬ r₁ y x := by
  rw [groundedStratum_zero]
  exact relGrounded_iff

/-- Unfolding characterization of `Order.groundedStratum` at $k + 1$: $x \in S_{k+1}(r_0, r_1)$
holds if and only if every $r_0$-predecessor of $x$ lies in $S_{k+1}(r_0, r_1)$ and every
$r_1$-predecessor of $x$ lies in $S_k(r_0, r_1)$. -/
theorem mem_groundedStratum_succ_iff {r₀ r₁ : α → α → Prop} {k : ℕ} {x : α} :
    x ∈ groundedStratum r₀ r₁ (k + 1) ↔
      (∀ y, r₀ y x → y ∈ groundedStratum r₀ r₁ (k + 1)) ∧
        ∀ y, r₁ y x → y ∈ groundedStratum r₀ r₁ k := by
  rw [groundedStratum_succ]
  exact relGrounded_iff

private lemma groundedStratum_subset_succ (r₀ r₁ : α → α → Prop) :
    ∀ k : ℕ, groundedStratum r₀ r₁ k ⊆ groundedStratum r₀ r₁ (k + 1)
  | 0 => fun _ hx ↦ hx.mono (Set.empty_subset _)
  | k + 1 => fun _ hx ↦ hx.mono (groundedStratum_subset_succ r₀ r₁ k)

/-- The sequence of finite-rank strata `Order.groundedStratum` is monotone in $k \in \mathbb{N}$. -/
theorem groundedStratum_mono (r₀ r₁ : α → α → Prop) : Monotone (groundedStratum r₀ r₁) :=
  monotone_nat_of_le_succ (groundedStratum_subset_succ r₀ r₁)

/-- Antitone variance of `Order.groundedStratum` in the predecessor relations: if $r_0 \le r_0'$ and
$r_1 \le r_1'$, then $S_k(r_0', r_1') \subseteq S_k(r_0, r_1)$ for every $k \in \mathbb{N}$. -/
theorem groundedStratum_anti_rel {r₀ r₀' r₁ r₁' : α → α → Prop} (h₀ : r₀ ≤ r₀') (h₁ : r₁ ≤ r₁') :
    ∀ k : ℕ, groundedStratum r₀' r₁' k ⊆ groundedStratum r₀ r₁ k
  | 0 => fun _ hx ↦ hx.anti_rel h₀ h₁
  | k + 1 => fun _ hx ↦ (hx.anti_rel h₀ h₁).mono (groundedStratum_anti_rel h₀ h₁ k)

/-- Every element in any finite stratum $S_k(r_0, r_1)$ is accessible under $r_0 \sqcup r_1$. -/
theorem acc_sup_of_mem_groundedStratum {r₀ r₁ : α → α → Prop} :
    ∀ {k : ℕ} {x : α}, x ∈ groundedStratum r₀ r₁ k → Acc (r₀ ⊔ r₁) x
  | 0, _, hx => hx.acc_sup fun _ hy ↦ False.elim hy
  | _ + 1, _, hx => hx.acc_sup fun _ hy ↦ acc_sup_of_mem_groundedStratum hy

/-- Unconditionally, the countable union $\bigcup_{k \in \mathbb{N}} S_k(r_0, r_1)$ is contained in
$\{x \mid \mathrm{Acc}\;(r_0 \sqcup r_1)\;x\}$ (`Acc`). -/
theorem iUnion_groundedStratum_subset_acc_sup (r₀ r₁ : α → α → Prop) :
    (⋃ k : ℕ, groundedStratum r₀ r₁ k) ⊆ {x : α | Acc (r₀ ⊔ r₁) x} :=
  Set.iUnion_subset fun _ _ hx ↦ acc_sup_of_mem_groundedStratum hx

/-- The stratified grounded rank $\rho_{r_0, r_1}(x) \in \mathbb{N}_\infty$ of $x \in \alpha$ with
respect to predecessor relations $(r_0, r_1)$, defined as the complete-lattice infimum in
$\mathbb{N}_\infty$ (`ENat`) of all $k \in \mathbb{N}$ such that $x \in S_k(r_0, r_1)$ (yielding
$\top$ when no such finite $k$ exists). -/
noncomputable def groundedRank (r₀ r₁ : α → α → Prop) (x : α) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | x ∈ groundedStratum r₀ r₁ k})

/-- Definitional formula for `Order.groundedRank`. -/
lemma groundedRank_def (r₀ r₁ : α → α → Prop) (x : α) :
    groundedRank r₀ r₁ x =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | x ∈ groundedStratum r₀ r₁ k}) := rfl

/-- Threshold characterization of `Order.groundedRank`: for any $k \in \mathbb{N}$,
$\rho_{r_0, r_1}(x) \le k$ holds in $\mathbb{N}_\infty$ (`ENat`) if and only if
$x \in S_k(r_0, r_1)$. -/
@[simp, grind =]
theorem groundedRank_le_natCast_iff {r₀ r₁ : α → α → Prop} {x : α} {k : ℕ} :
    groundedRank r₀ r₁ x ≤ (k : ℕ∞) ↔ x ∈ groundedStratum r₀ r₁ k := by
  refine ⟨fun hle ↦ ?_, fun hk ↦ sInf_le ⟨k, hk, rfl⟩⟩
  have hlt : groundedRank r₀ r₁ x < ((k + 1 : ℕ) : ℕ∞) :=
    hle.trans_lt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k))
  obtain ⟨_, ⟨m, hm, rfl⟩, hmk⟩ := sInf_lt_iff.mp hlt
  exact groundedStratum_mono r₀ r₁ (Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hmk)) hm

/-- When both predecessor relations are $\bot$, every element has `Order.groundedRank` equal to
$0$. -/
@[simp, grind =]
theorem groundedRank_bot_bot (x : α) :
    groundedRank (⊥ : α → α → Prop) ⊥ x = 0 :=
  le_antisymm
    ((groundedRank_le_natCast_iff (k := 0)).mpr (by simp))
    zero_le

/-- An element has `Order.groundedRank` equal to $0$ if and only if it belongs to stratum $0$. -/
theorem groundedRank_eq_zero_iff {r₀ r₁ : α → α → Prop} {x : α} :
    groundedRank r₀ r₁ x = 0 ↔ x ∈ groundedStratum r₀ r₁ 0 := by
  rw [← groundedRank_le_natCast_iff (k := 0), ENat.natCast_zero]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h zero_le⟩

/-- An element has `Order.groundedRank` equal to $\top$ if and only if it lies in no finite stratum
$S_k(r_0, r_1)$. -/
theorem groundedRank_eq_top_iff_forall_notMem {r₀ r₁ : α → α → Prop} {x : α} :
    groundedRank r₀ r₁ x = ⊤ ↔ ∀ k : ℕ, x ∉ groundedStratum r₀ r₁ k := by
  refine ⟨fun htop k hk ↦ ?_, fun hall ↦ ?_⟩
  · have hle : groundedRank r₀ r₁ x ≤ (k : ℕ∞) := groundedRank_le_natCast_iff.mpr hk
    rw [htop] at hle
    exact not_le_of_gt (ENat.natCast_lt_top k) hle
  · have hemp : {k : ℕ | x ∈ groundedStratum r₀ r₁ k} = ∅ :=
      Set.eq_empty_of_forall_notMem hall
    rw [groundedRank_def, hemp, Set.image_empty, sInf_empty]

/-- An element has finite `Order.groundedRank` ($\neq \top$) if and only if it belongs to some
finite stratum $S_k(r_0, r_1)$. -/
theorem groundedRank_ne_top_iff_exists_mem {r₀ r₁ : α → α → Prop} {x : α} :
    groundedRank r₀ r₁ x ≠ ⊤ ↔ ∃ k : ℕ, x ∈ groundedStratum r₀ r₁ k := by
  rw [ne_eq, groundedRank_eq_top_iff_forall_notMem]
  push Not
  rfl

/-- Monotone variance of `Order.groundedRank` in the predecessor relations: if $r_0 \le r_0'$ and
$r_1 \le r_1'$, then $\rho_{r_0, r_1}(x) \le \rho_{r_0', r_1'}(x)$. -/
theorem groundedRank_mono_rel {r₀ r₀' r₁ r₁' : α → α → Prop} (h₀ : r₀ ≤ r₀') (h₁ : r₁ ≤ r₁')
    (x : α) : groundedRank r₀ r₁ x ≤ groundedRank r₀' r₁' x :=
  sInf_le_sInf (Set.image_mono fun k hk ↦ groundedStratum_anti_rel h₀ h₁ k hk)

/-- Subdigraph monotonicity of `Order.groundedRank`: if $G_0 \le G_0'$ and $G_1 \le G_1'$ are
spanning subdigraph inclusions on $\alpha$, then $\rho_{G_0, G_1}(x) \le \rho_{G_0', G_1'}(x)$. -/
theorem _root_.Digraph.groundedRank_mono {G₀ G₀' G₁ G₁' : Digraph α} (h₀ : G₀ ≤ G₀') (h₁ : G₁ ≤ G₁')
    (x : α) : groundedRank G₀.Adj G₁.Adj x ≤ groundedRank G₀'.Adj G₁'.Adj x :=
  groundedRank_mono_rel (fun _ _ h ↦ h₀ h) (fun _ _ h ↦ h₁ h) x

/-- Under locally finite predecessor fibers, an element $x \in \alpha$ is accessible under
$r_0 \sqcup r_1$ if and only if $x \in S_k(r_0, r_1)$ for some $k \in \mathbb{N}$. -/
theorem acc_sup_iff_exists_mem_groundedStratum_of_finite {r₀ r₁ : α → α → Prop}
    (h₀ : ∀ z : α, {y : α | r₀ y z}.Finite) (h₁ : ∀ z : α, {y : α | r₁ y z}.Finite) {x : α} :
    Acc (r₀ ⊔ r₁) x ↔ ∃ k : ℕ, x ∈ groundedStratum r₀ r₁ k := by
  refine ⟨fun hx ↦ ?_, fun ⟨_, hk⟩ ↦ acc_sup_of_mem_groundedStratum hk⟩
  induction hx with
  | intro z _ ih =>
    obtain ⟨k₀, hk₀⟩ := exists_forall_mem_of_monotone_of_finite (groundedStratum_mono r₀ r₁)
      (h₀ z) fun y hy ↦ ih y (.inl hy)
    obtain ⟨k₁, hk₁⟩ := exists_forall_mem_of_monotone_of_finite (groundedStratum_mono r₀ r₁)
      (h₁ z) fun y hy ↦ ih y (.inr hy)
    refine ⟨max k₀ k₁ + 1, .intro ?_ ?_⟩
    · exact fun y hy ↦
        groundedStratum_mono r₀ r₁ ((le_max_left k₀ k₁).trans (Nat.le_succ _)) (hk₀ y hy)
    · exact fun y hy ↦ groundedStratum_mono r₀ r₁ (le_max_right k₀ k₁) (hk₁ y hy)

/-- Under locally finite predecessor fibers, $\{x \mid \mathrm{Acc}\;(r_0 \sqcup r_1)\;x\}$ (`Acc`)
equals the countable union $\bigcup_{k \in \mathbb{N}} S_k(r_0, r_1)$ of all finite-rank strata. -/
theorem setOf_acc_sup_eq_iUnion_groundedStratum_of_finite {r₀ r₁ : α → α → Prop}
    (h₀ : ∀ z : α, {y : α | r₀ y z}.Finite) (h₁ : ∀ z : α, {y : α | r₁ y z}.Finite) :
    {x : α | Acc (r₀ ⊔ r₁) x} = ⋃ k : ℕ, groundedStratum r₀ r₁ k := by
  ext x
  simp [acc_sup_iff_exists_mem_groundedStratum_of_finite h₀ h₁]

/-- Under locally finite predecessor fibers, `Order.groundedRank` equals $\top$ at $x$ if and only
if $x$ is not accessible under $r_0 \sqcup r_1$. -/
theorem groundedRank_eq_top_iff_not_acc_of_finite {r₀ r₁ : α → α → Prop}
    (h₀ : ∀ z : α, {y : α | r₀ y z}.Finite) (h₁ : ∀ z : α, {y : α | r₁ y z}.Finite) {x : α} :
    groundedRank r₀ r₁ x = ⊤ ↔ ¬ Acc (r₀ ⊔ r₁) x := by
  rw [acc_sup_iff_exists_mem_groundedStratum_of_finite h₀ h₁,
    groundedRank_eq_top_iff_forall_notMem]
  push Not
  rfl

/-- Under locally finite predecessor fibers, `Order.groundedRank` is finite ($\neq \top$) at $x$ if
and only if $x$ is accessible under $r_0 \sqcup r_1$. -/
theorem groundedRank_ne_top_iff_acc_of_finite {r₀ r₁ : α → α → Prop}
    (h₀ : ∀ z : α, {y : α | r₀ y z}.Finite) (h₁ : ∀ z : α, {y : α | r₁ y z}.Finite) {x : α} :
    groundedRank r₀ r₁ x ≠ ⊤ ↔ Acc (r₀ ⊔ r₁) x := by
  rw [ne_eq, groundedRank_eq_top_iff_not_acc_of_finite h₀ h₁, not_not]

/-- Unconditional complete-lattice unfolding equation for `Order.groundedRank` in
$\mathbb{N}_\infty$ (`ENat`): for arbitrary binary relations $r_0, r_1$ on $\alpha$ and any
$x \in \alpha$, $\rho_{r_0, r_1}(x)$ equals the maximum of
$\sup \{\rho_{r_0, r_1}(y) \mid r_0(y, x)\}$ and
$\sup \{\rho_{r_0, r_1}(y) + 1 \mid r_1(y, x)\}$. -/
theorem groundedRank_eq (r₀ r₁ : α → α → Prop) (x : α) :
    groundedRank r₀ r₁ x =
      max (sSup (groundedRank r₀ r₁ '' {y : α | r₀ y x}))
        (sSup ((fun y : α ↦ groundedRank r₀ r₁ y + 1) '' {y : α | r₁ y x})) := by
  apply eq_of_forall_le_natCast_iff
  intro k
  rw [max_le_iff, sSup_image, sSup_image, iSup_le_iff, iSup_le_iff, groundedRank_le_natCast_iff]
  simp only [Set.mem_ofPred_eq, iSup_le_iff]
  cases k with
  | zero =>
    rw [mem_groundedStratum_zero_iff]
    refine and_congr (forall₂_congr fun y _ ↦ groundedRank_le_natCast_iff.symm) ?_
    refine forall_congr' fun y ↦ ⟨fun hn hy ↦ False.elim (hn hy), fun h hy ↦ ?_⟩
    exact absurd (h hy) (not_le_of_gt (lt_of_lt_of_le zero_lt_one le_add_self))
  | succ m =>
    rw [mem_groundedStratum_succ_iff]
    refine and_congr (forall₂_congr fun y _ ↦ groundedRank_le_natCast_iff.symm) ?_
    refine forall₂_congr fun y _ ↦ ?_
    rw [← groundedRank_le_natCast_iff, Nat.cast_add, Nat.cast_one,
      ENat.add_le_add_iff_right ENat.one_ne_top]

/-- Weight-$0$ predecessor inequality: if $r_0\,y\,x$, then
$\rho_{r_0, r_1}(y) \le \rho_{r_0, r_1}(x)$. -/
theorem groundedRank_le_of_rel_zero {r₀ r₁ : α → α → Prop} {x y : α} (hy : r₀ y x) :
    groundedRank r₀ r₁ y ≤ groundedRank r₀ r₁ x := by
  rw [groundedRank_eq r₀ r₁ x]
  exact le_trans (le_sSup (Set.mem_image_of_mem _ hy)) (le_max_left _ _)

/-- Weight-$1$ predecessor inequality: if $r_1\,y\,x$, then
$\rho_{r_0, r_1}(y) + 1 \le \rho_{r_0, r_1}(x)$. -/
theorem groundedRank_add_one_le_of_rel_succ {r₀ r₁ : α → α → Prop} {x y : α} (hy : r₁ y x) :
    groundedRank r₀ r₁ y + 1 ≤ groundedRank r₀ r₁ x := by
  rw [groundedRank_eq r₀ r₁ x]
  exact le_trans
    (le_sSup (Set.mem_image_of_mem (fun z : α ↦ groundedRank r₀ r₁ z + 1) hy))
    (le_max_right _ _)

/-- Finite-list presentation formula for `Order.groundedRank`: when the $r_0$- and
$r_1$-predecessors of $x$ are enumerated by finite lists $l_0, l_1$, $\rho_{r_0, r_1}(x)$ equals the
maximum of the corresponding list-fold maxima in $\mathbb{N}_\infty$ (`ENat`). -/
theorem groundedRank_eq_of_list {r₀ r₁ : α → α → Prop} {x : α} {l₀ l₁ : List α}
    (hl₀ : ∀ y : α, r₀ y x ↔ y ∈ l₀) (hl₁ : ∀ y : α, r₁ y x ↔ y ∈ l₁) :
    groundedRank r₀ r₁ x =
      max (l₀.foldr (fun y acc ↦ max (groundedRank r₀ r₁ y) acc) 0)
        (l₁.foldr (fun y acc ↦ max (groundedRank r₀ r₁ y + 1) acc) 0) := by
  have hs₀ : {y : α | r₀ y x} = {y : α | y ∈ l₀} := Set.ext hl₀
  have hs₁ : {y : α | r₁ y x} = {y : α | y ∈ l₁} := Set.ext hl₁
  rw [foldr_max_zero_eq_sSup, foldr_max_zero_eq_sSup, ← hs₀, ← hs₁, ← groundedRank_eq]

/-- Leaf rank law: if $x$ has neither $r_0$-predecessors nor $r_1$-predecessors, then
$\rho_{r_0, r_1}(x) = 0$. -/
theorem groundedRank_eq_zero_of_isEmpty {r₀ r₁ : α → α → Prop} {x : α}
    (h₀ : ∀ y : α, ¬ r₀ y x) (h₁ : ∀ y : α, ¬ r₁ y x) :
    groundedRank r₀ r₁ x = 0 := by
  rw [groundedRank_eq_of_list (l₀ := []) (l₁ := []) (by simp [h₀]) (by simp [h₁])]
  simp

/-- Unary weight-$0$ law: if $a$ is the unique $r_0$-predecessor of $x$ and $x$ has no
$r_1$-predecessors, then $\rho_{r_0, r_1}(x) = \rho_{r_0, r_1}(a)$. -/
theorem groundedRank_eq_of_unique_zero {r₀ r₁ : α → α → Prop} {x a : α}
    (h₀ : ∀ y : α, r₀ y x ↔ y = a) (h₁ : ∀ y : α, ¬ r₁ y x) :
    groundedRank r₀ r₁ x = groundedRank r₀ r₁ a := by
  rw [groundedRank_eq_of_list (l₀ := [a]) (l₁ := []) (by simp [h₀]) (by simp [h₁])]
  simp

/-- Binary weight-$0$ law: if the $r_0$-predecessors of $x$ are $a$ and $b$ and $x$ has no
$r_1$-predecessors, then $\rho_{r_0, r_1}(x) = \max(\rho_{r_0, r_1}(a), \rho_{r_0, r_1}(b))$. -/
theorem groundedRank_eq_max_of_pair_zero {r₀ r₁ : α → α → Prop} {x a b : α}
    (h₀ : ∀ y : α, r₀ y x ↔ y = a ∨ y = b) (h₁ : ∀ y : α, ¬ r₁ y x) :
    groundedRank r₀ r₁ x = max (groundedRank r₀ r₁ a) (groundedRank r₀ r₁ b) := by
  rw [groundedRank_eq_of_list (l₀ := [a, b]) (l₁ := []) (by simp [h₀]) (by simp [h₁])]
  simp

/-- Unary weight-$1$ law: if $x$ has no $r_0$-predecessors and unique $r_1$-predecessor $b$, then
$\rho_{r_0, r_1}(x) = \rho_{r_0, r_1}(b) + 1$. -/
theorem groundedRank_eq_add_one_of_unique_succ {r₀ r₁ : α → α → Prop} {x b : α}
    (h₀ : ∀ y : α, ¬ r₀ y x) (h₁ : ∀ y : α, r₁ y x ↔ y = b) :
    groundedRank r₀ r₁ x = groundedRank r₀ r₁ b + 1 := by
  rw [groundedRank_eq_of_list (l₀ := []) (l₁ := [b]) (by simp [h₀]) (by simp [h₁])]
  simp

end StratifiedGroundedRank

section ConcreteRealizations

/-- Weight-$0$ dependency `Digraph` on $\mathbb{N} \oplus \mathrm{Bool}$ with sole directed edge
from `Sum.inr` of `Bool.true` to `Sum.inr` of `Bool.false`. -/
def chainCycleZeroDigraph : Digraph (ℕ ⊕ Bool) where
  Adj y x := y = .inr true ∧ x = .inr false

/-- Definitional formula for `Order.chainCycleZeroDigraph`. -/
lemma chainCycleZeroDigraph_def :
    chainCycleZeroDigraph = ⟨fun y x ↦ y = .inr true ∧ x = .inr false⟩ := rfl

/-- Adjacency characterization of `Order.chainCycleZeroDigraph`. -/
@[simp, grind =]
lemma chainCycleZeroDigraph_adj {y x : ℕ ⊕ Bool} :
    chainCycleZeroDigraph.Adj y x ↔ y = .inr true ∧ x = .inr false := Iff.rfl

/-- Weight-$1$ dependency `Digraph` on $\mathbb{N} \oplus \mathrm{Bool}$ with edges from `Sum.inl`
of $k$ to `Sum.inl` of $k + 1$ for every $k \in \mathbb{N}$ and from `Sum.inr` of `Bool.false` to
`Sum.inr` of `Bool.true`. -/
def chainCycleSuccDigraph : Digraph (ℕ ⊕ Bool) where
  Adj y x := (∃ k : ℕ, y = .inl k ∧ x = .inl (k + 1)) ∨ y = .inr false ∧ x = .inr true

/-- Definitional formula for `Order.chainCycleSuccDigraph`. -/
lemma chainCycleSuccDigraph_def :
    chainCycleSuccDigraph =
      ⟨fun y x ↦ (∃ k : ℕ, y = .inl k ∧ x = .inl (k + 1)) ∨ y = .inr false ∧ x = .inr true⟩ :=
  rfl

/-- Adjacency characterization of `Order.chainCycleSuccDigraph`. -/
@[simp, grind =]
lemma chainCycleSuccDigraph_adj {y x : ℕ ⊕ Bool} :
    chainCycleSuccDigraph.Adj y x ↔
      (∃ k : ℕ, y = .inl k ∧ x = .inl (k + 1)) ∨ y = .inr false ∧ x = .inr true := Iff.rfl

/-- Every vertex of $\mathbb{N} \oplus \mathrm{Bool}$ has a finite
`Order.chainCycleZeroDigraph` predecessor fiber. -/
theorem finite_predecessors_chainCycleZeroDigraph (x : ℕ ⊕ Bool) :
    {y : ℕ ⊕ Bool | chainCycleZeroDigraph.Adj y x}.Finite :=
  (Set.finite_singleton (.inr true)).subset fun _ hy ↦ hy.1

/-- Every vertex of $\mathbb{N} \oplus \mathrm{Bool}$ has a finite
`Order.chainCycleSuccDigraph` predecessor fiber. -/
theorem finite_predecessors_chainCycleSuccDigraph :
    ∀ x : ℕ ⊕ Bool, {y : ℕ ⊕ Bool | chainCycleSuccDigraph.Adj y x}.Finite
  | .inl 0 => Set.finite_empty.subset (by simp)
  | .inl (k + 1) =>
    (Set.finite_singleton (.inl k)).subset fun y hy ↦ by
      rcases hy with ⟨m, rfl, hm⟩ | ⟨_, h⟩
      · simp only [Sum.inl.injEq, Nat.add_right_cancel_iff] at hm
        simp [hm]
      · cases h
  | .inr false => Set.finite_empty.subset (by simp)
  | .inr true =>
    (Set.finite_singleton (.inr false)).subset fun y hy ↦ by
      rcases hy with ⟨_, _, h⟩ | ⟨rfl, _⟩
      · cases h
      · simp

/-- Every `Sum.inl` of $k \in \mathbb{N}$ is accessible under the combined adjacency relation of
`Order.chainCycleZeroDigraph` and `Order.chainCycleSuccDigraph`. -/
theorem acc_inl_chainCycle :
    ∀ k : ℕ, Acc (chainCycleZeroDigraph.Adj ⊔ chainCycleSuccDigraph.Adj) (.inl k)
  | 0 => Acc.intro _ fun _ hy ↦ by simp at hy
  | k + 1 =>
    Acc.intro _ fun y hy ↦ by
      rcases hy with ⟨_, h⟩ | (⟨m, rfl, hm⟩ | ⟨_, h⟩)
      · cases h
      · simp only [Sum.inl.injEq, Nat.add_right_cancel_iff] at hm
        exact hm ▸ acc_inl_chainCycle k
      · cases h

/-- Every finite grounded rank $k \in \mathbb{N}$ is realized by `Sum.inl` of $k$ under
`Order.chainCycleZeroDigraph` and `Order.chainCycleSuccDigraph`. -/
theorem groundedRank_inl_chainCycle :
    ∀ k : ℕ, groundedRank chainCycleZeroDigraph.Adj chainCycleSuccDigraph.Adj (.inl k) = k
  | 0 => groundedRank_eq_zero_of_isEmpty (by simp) (by simp)
  | k + 1 => by
    have h₁ : ∀ y : ℕ ⊕ Bool, chainCycleSuccDigraph.Adj y (.inl (k + 1)) ↔ y = .inl k := by
      intro y
      simp only [chainCycleSuccDigraph_adj, Sum.inl.injEq, Nat.add_right_cancel_iff, reduceCtorEq,
        and_false, or_false]
      exact ⟨fun ⟨_, hy, hm⟩ ↦ hm ▸ hy, fun hy ↦ ⟨k, hy, rfl⟩⟩
    rw [groundedRank_eq_add_one_of_unique_succ (by simp) h₁, groundedRank_inl_chainCycle k,
      Nat.cast_add, Nat.cast_one]

/-- Negative relation witness: `Sum.inl` of $0$ has no self-loop in the union of
`Order.chainCycleZeroDigraph` and `Order.chainCycleSuccDigraph`. -/
theorem not_adj_sup_inl_zero_chainCycle :
    ¬ (chainCycleZeroDigraph.Adj ⊔ chainCycleSuccDigraph.Adj) (.inl 0) (.inl 0) := by
  simp

/-- Positive witness for `Order.RelGrounded` on the nontrivial carrier
$\mathbb{N} \oplus \mathrm{Bool}$. -/
theorem relGrounded_empty_inl_zero_chainCycle :
    RelGrounded chainCycleZeroDigraph.Adj chainCycleSuccDigraph.Adj ∅ (.inl 0) :=
  .intro (by simp) (by simp)

/-- Positive non-self-loop edge witness: each `Sum.inr` of $b$ has immediate predecessor `Sum.inr`
of $\neg b$ in the union of `Order.chainCycleZeroDigraph` and `Order.chainCycleSuccDigraph`. -/
theorem adj_sup_inr_chainCycle (b : Bool) :
    (chainCycleZeroDigraph.Adj ⊔ chainCycleSuccDigraph.Adj) (.inr (!b)) (.inr b) := by
  cases b <;> simp

/-- Both cyclic vertices `Sum.inr` of $b$ are inaccessible under the union of
`Order.chainCycleZeroDigraph` and `Order.chainCycleSuccDigraph`. -/
theorem not_acc_inr_chainCycle (b : Bool) :
    ¬ Acc (chainCycleZeroDigraph.Adj ⊔ chainCycleSuccDigraph.Adj) (.inr b) := by
  refine not_acc_of_cycle (y := .inr (!b)) (adj_sup_inr_chainCycle b) ?_
  cases b <;> simp

/-- Both cyclic vertices `Sum.inr` of $b$ have `Order.groundedRank` equal to $\top$. -/
theorem groundedRank_inr_chainCycle (b : Bool) :
    groundedRank chainCycleZeroDigraph.Adj chainCycleSuccDigraph.Adj (.inr b) = ⊤ :=
  (groundedRank_eq_top_iff_not_acc_of_finite
    finite_predecessors_chainCycleZeroDigraph
    finite_predecessors_chainCycleSuccDigraph).mpr (not_acc_inr_chainCycle b)

/-- Negative non-tautology witness for `Order.RelGrounded`: `Sum.inr` of `Bool.false` does not lie
in `Order.RelGrounded` over $\emptyset$ even though it has no `Order.chainCycleSuccDigraph`
predecessors. -/
theorem not_relGrounded_empty_inr_false_chainCycle :
    ¬ RelGrounded chainCycleZeroDigraph.Adj chainCycleSuccDigraph.Adj ∅ (.inr false) := by
  rintro ⟨h₀, _⟩
  rcases h₀ (.inr true) (by simp) with ⟨_, h₁⟩
  exact h₁ (.inr false) (by simp)

/-- Infinitely branching $\omega$-fan `Digraph` on
$\mathrm{Option}\;(\Sigma_{n : \mathbb{N}}\;\mathrm{Fin}(n + 1))$, with finite chains
$\mathrm{some}\langle n, j\rangle \to \mathrm{some}\langle n, j + 1\rangle$ and fan edges into
`Option.none` for every $n \in \mathbb{N}$. -/
def omegaFanDigraph : Digraph (Option (Σ n : ℕ, Fin (n + 1))) where
  Adj y x :=
    (∃ (n : ℕ) (j : Fin n), y = some ⟨n, j.castSucc⟩ ∧ x = some ⟨n, j.succ⟩) ∨
      ∃ n : ℕ, y = some ⟨n, Fin.last n⟩ ∧ x = none

/-- Definitional formula for `Order.omegaFanDigraph`. -/
lemma omegaFanDigraph_def :
    omegaFanDigraph =
      ⟨fun y x ↦
        (∃ (n : ℕ) (j : Fin n), y = some ⟨n, j.castSucc⟩ ∧ x = some ⟨n, j.succ⟩) ∨
          ∃ n : ℕ, y = some ⟨n, Fin.last n⟩ ∧ x = none⟩ := rfl

/-- Adjacency characterization of `Order.omegaFanDigraph`. -/
@[simp, grind =]
lemma omegaFanDigraph_adj {y x : Option (Σ n : ℕ, Fin (n + 1))} :
    omegaFanDigraph.Adj y x ↔
      (∃ (n : ℕ) (j : Fin n), y = some ⟨n, j.castSucc⟩ ∧ x = some ⟨n, j.succ⟩) ∨
        ∃ n : ℕ, y = some ⟨n, Fin.last n⟩ ∧ x = none := Iff.rfl

private lemma omegaFan_adj_some_zero (n : ℕ) (y : Option (Σ m : ℕ, Fin (m + 1))) :
    ¬ omegaFanDigraph.Adj y (some ⟨n, 0⟩) := by
  rintro (⟨m, j, _, hx⟩ | ⟨_, _, hx⟩)
  · simp only [Option.some.injEq] at hx
    have hm : n = m := congrArg Sigma.fst hx
    subst hm
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at hx
    exact Fin.succ_ne_zero j hx.symm
  · cases hx

private lemma omegaFan_adj_some_succ_iff (n : ℕ) (j : Fin n)
    (y : Option (Σ m : ℕ, Fin (m + 1))) :
    omegaFanDigraph.Adj y (some ⟨n, j.succ⟩) ↔ y = some ⟨n, j.castSucc⟩ := by
  refine ⟨?_, fun hy ↦ .inl ⟨n, j, hy, rfl⟩⟩
  rintro (⟨m, i, rfl, hx⟩ | ⟨_, _, hx⟩)
  · simp only [Option.some.injEq] at hx
    have hm : n = m := congrArg Sigma.fst hx
    subst hm
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.succ_inj] at hx
    rw [hx]
  · cases hx

private lemma acc_and_rank_some_omegaFan_aux :
    ∀ (m : ℕ) (n : ℕ) (i : Fin (n + 1)), i.val = m →
      Acc ((⊥ : Digraph (Option (Σ k : ℕ, Fin (k + 1)))).Adj ⊔ omegaFanDigraph.Adj)
        (some ⟨n, i⟩) ∧
      groundedRank (⊥ : Digraph (Option (Σ k : ℕ, Fin (k + 1)))).Adj omegaFanDigraph.Adj
        (some ⟨n, i⟩) = (m : ℕ∞)
  | 0, n, i, hi => by
    have hi0 : i = 0 := Fin.ext hi
    rw [hi0]
    refine ⟨Acc.intro _ fun y hy ↦ False.elim (hy.elim id (omegaFan_adj_some_zero n y)), ?_⟩
    exact groundedRank_eq_zero_of_isEmpty (by simp) (omegaFan_adj_some_zero n)
  | m + 1, n, i, hi => by
    have hm_lt : m < n := by
      have hilt := i.isLt
      omega
    let j : Fin n := ⟨m, hm_lt⟩
    have hij : i = j.succ := Fin.ext (by simp [j, hi])
    rw [hij]
    obtain ⟨hacc, hrank⟩ := acc_and_rank_some_omegaFan_aux m n j.castSucc (by simp [j])
    refine ⟨Acc.intro _ fun y hy ↦ ?_, ?_⟩
    · rcases hy with hy₀ | hy₁
      · exact False.elim hy₀
      · exact (omegaFan_adj_some_succ_iff n j y).mp hy₁ ▸ hacc
    · rw [groundedRank_eq_add_one_of_unique_succ (by simp) (omegaFan_adj_some_succ_iff n j),
        hrank, Nat.cast_add, Nat.cast_one]

/-- Every finite-chain vertex `Option.some` of $\langle n, i\rangle$ in `Order.omegaFanDigraph` is
accessible. -/
theorem acc_some_omegaFan (n : ℕ) (i : Fin (n + 1)) :
    Acc ((⊥ : Digraph (Option (Σ k : ℕ, Fin (k + 1)))).Adj ⊔ omegaFanDigraph.Adj)
      (some ⟨n, i⟩) :=
  (acc_and_rank_some_omegaFan_aux i.val n i rfl).1

/-- Every finite-chain vertex `Option.some` of $\langle n, i\rangle$ in `Order.omegaFanDigraph` has
`Order.groundedRank` equal to `Fin.val` at $i$. -/
theorem groundedRank_some_omegaFan (n : ℕ) (i : Fin (n + 1)) :
    groundedRank (⊥ : Digraph (Option (Σ k : ℕ, Fin (k + 1)))).Adj omegaFanDigraph.Adj
      (some ⟨n, i⟩) = (i.val : ℕ∞) :=
  (acc_and_rank_some_omegaFan_aux i.val n i rfl).2

/-- The limit vertex `Option.none` of `Order.omegaFanDigraph` is accessible even though it has
infinitely many predecessors of unbounded finite ranks. -/
theorem acc_none_omegaFan :
    Acc ((⊥ : Digraph (Option (Σ k : ℕ, Fin (k + 1)))).Adj ⊔ omegaFanDigraph.Adj) none := by
  refine Acc.intro _ fun y hy ↦ ?_
  rcases hy with hy₀ | (⟨_, _, _, hx⟩ | ⟨n, rfl, _⟩)
  · exact False.elim hy₀
  · cases hx
  · exact acc_some_omegaFan n (Fin.last n)

/-- The `Order.omegaFanDigraph` predecessor fiber of `Option.none` is infinite. -/
theorem not_finite_predecessors_none_omegaFan :
    ¬ {y : Option (Σ k : ℕ, Fin (k + 1)) | omegaFanDigraph.Adj y none}.Finite := by
  intro hfin
  have hinj : Function.Injective
      (fun n : ℕ ↦ (some ⟨n, Fin.last n⟩ : Option (Σ k : ℕ, Fin (k + 1)))) := by
    intro a b hab
    simpa using congrArg (fun x ↦ x.map Sigma.fst) hab
  exact Set.infinite_range_of_injective hinj
    (hfin.subset (by rintro _ ⟨n, rfl⟩; exact .inr ⟨n, rfl, rfl⟩))

/-- Despite satisfying `Acc`, the infinitely branching vertex `Option.none` of
`Order.omegaFanDigraph` has `Order.groundedRank` equal to $\top$, witnessing necessity of local
predecessor finiteness. -/
theorem groundedRank_none_omegaFan :
    groundedRank (⊥ : Digraph (Option (Σ k : ℕ, Fin (k + 1)))).Adj omegaFanDigraph.Adj
      none = ⊤ := by
  rw [groundedRank_eq_top_iff_forall_notMem]
  intro k hk
  have hle : groundedRank (⊥ : Digraph (Option (Σ m : ℕ, Fin (m + 1)))).Adj omegaFanDigraph.Adj
      none ≤ (k : ℕ∞) := groundedRank_le_natCast_iff.mpr hk
  have hge : ((k + 1 : ℕ) : ℕ∞) ≤
      groundedRank (⊥ : Digraph (Option (Σ m : ℕ, Fin (m + 1)))).Adj omegaFanDigraph.Adj none := by
    have hadj : omegaFanDigraph.Adj (some ⟨k, Fin.last k⟩) none := .inr ⟨k, rfl, rfl⟩
    have hstep := groundedRank_add_one_le_of_rel_succ
      (r₀ := (⊥ : Digraph (Option (Σ m : ℕ, Fin (m + 1)))).Adj) hadj
    rwa [groundedRank_some_omegaFan k (Fin.last k), Fin.val_last, ← Nat.cast_one,
      ← Nat.cast_add] at hstep
  exact not_le_of_gt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k)) (hge.trans hle)

end ConcreteRealizations

end Order
