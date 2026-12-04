module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovTower.Defs

/-!
# Conditional Group Truncations, Postnikov Truncations, and Whitehead Covers

This module constructs conditional group truncations (`CondTriv`), Postnikov $n$-truncations
(`PostnikovTrunc`, `postnikovProj`, `postnikovSection`), Whitehead $n$-connective covers
(`WhiteheadCover`, `whiteheadIncl`, `whiteheadRetr`), Postnikov and Whitehead tower transition maps
(`postnikovTransition`, `postnikovStep`, `whiteheadTransition`, `whiteheadStep`), and the
single-layer Postnikov step kernel (`PostnikovStepFiber`) built on `AddMonoidHom.ker`, together with
their fundamental connectivity and graded bijectivity properties.

## Main declarations

- `PaperLib.AlgebraicTopology.CondTriv`, `PaperLib.AlgebraicTopology.CondTriv.proj`,
  `PaperLib.AlgebraicTopology.CondTriv.incl`, `PaperLib.AlgebraicTopology.CondTriv.step`:
  conditional group truncation equal to $G$ when a decidable proposition $P$ holds and `PUnit`
  otherwise, with its canonical homomorphisms and short-exactness API.
- `PaperLib.AlgebraicTopology.PostnikovTrunc`, `PaperLib.AlgebraicTopology.postnikovProj`,
  `PaperLib.AlgebraicTopology.postnikovSection`, `PaperLib.AlgebraicTopology.postnikovTransition`,
  `PaperLib.AlgebraicTopology.postnikovStep`: Postnikov $n$-truncation $P_n(\pi)$ and its canonical
  projection, section, and transition homomorphisms.
- `PaperLib.AlgebraicTopology.WhiteheadCover`, `PaperLib.AlgebraicTopology.whiteheadIncl`,
  `PaperLib.AlgebraicTopology.whiteheadRetr`, `PaperLib.AlgebraicTopology.whiteheadTransition`,
  `PaperLib.AlgebraicTopology.whiteheadStep`: Whitehead $n$-connective cover $W_n(\pi)$ and its
  canonical inclusion, retraction, and transition homomorphisms.
- `PaperLib.AlgebraicTopology.PostnikovStepFiber`: single-layer Postnikov step kernel
  $F^{(n)}_k = \ker(P_{n+1}(\pi)_k \to P_n(\pi)_k)$ defined via `AddMonoidHom.ker`.
- `PaperLib.AlgebraicTopology.isGradedConnected_whiteheadCover`,
  `PaperLib.AlgebraicTopology.isGradedBijectiveUpTo_postnikovProj`: $(n - 1)$-connectedness of
  $W_n(\pi)$ and graded bijectivity up to degree $n$ of $p^{(n)} : \pi \to P_n(\pi)$, paired with
  sharp degree-$(n + 1)$ non-tautology witnesses on $\mathbb{Z}$.
-/

public section

namespace PaperLib.AlgebraicTopology

section ConditionalTruncation

/- `PUnit.{u + 1}` is placed in universe $u + 1$ (i.e. `Type u`) so that both branches of the
conditional type `if P then G else PUnit.{u + 1}` inhabit the same universe `Type u` as $G$. -/
universe u

/-- For a decidable proposition $P$ and a type $G$, `CondTriv` of $(P, G)$ is equal to $G$ when $P$
holds and to the one-element type `PUnit` when $P$ fails. -/
@[expose]
def CondTriv (P : Prop) [Decidable P] (G : Type u) : Type u :=
  if P then G else PUnit.{u + 1}

/-- Definitional unfolding of `CondTriv`. -/
lemma condTriv_def (P : Prop) [Decidable P] (G : Type u) :
    CondTriv P G = if P then G else PUnit.{u + 1} :=
  rfl

/-- When $P$ holds, `CondTriv` of $(P, G)$ is equal to $G$. -/
theorem condTriv_eq_of_pos {P : Prop} [inst : Decidable P] (G : Type u) (h : P) :
    CondTriv P G = G := by
  cases inst with | isTrue _ => rfl | isFalse h' => exact False.elim (h' h)

/-- When $P$ fails, `CondTriv` of $(P, G)$ is equal to `PUnit`. -/
theorem condTriv_eq_of_neg {P : Prop} [inst : Decidable P] (G : Type u) (h : ¬ P) :
    CondTriv P G = PUnit.{u + 1} := by
  cases inst with | isTrue h' => exact False.elim (h h') | isFalse _ => rfl

namespace CondTriv

/-- The canonical additive commutative group structure on `CondTriv` of $(P, G)$, inherited from $G$
when $P$ holds and from `PUnit` when $P$ fails. -/
instance instAddCommGroup (P : Prop) [inst : Decidable P] (G : Type u)
    [AddCommGroup G] : AddCommGroup (CondTriv P G) :=
  match inst with
  | isTrue _ => (inferInstance : AddCommGroup G)
  | isFalse _ => (inferInstance : AddCommGroup PUnit.{u + 1})

end CondTriv

/-- The canonical projection homomorphism $G \to \mathrm{CondTriv}(P, G)$, equal to the identity
on $G$ when $P$ holds and to $0$ when $P$ fails. -/
@[expose]
def CondTriv.proj (P : Prop) [inst : Decidable P] (G : Type u) [AddCommGroup G] :
    G →+ CondTriv P G :=
  match inst with
  | isTrue _ => AddMonoidHom.id G
  | isFalse _ => 0

/-- Definitional unfolding of `CondTriv.proj`. -/
lemma CondTriv.proj_def (P : Prop) [inst : Decidable P] (G : Type u) [AddCommGroup G] :
    CondTriv.proj P G =
      match inst with
      | isTrue _ => AddMonoidHom.id G
      | isFalse _ => 0 :=
  rfl

/-- The canonical inclusion homomorphism $\mathrm{CondTriv}(P, G) \to G$, equal to the identity
on $G$ when $P$ holds and to $0$ when $P$ fails. -/
@[expose]
def CondTriv.incl (P : Prop) [inst : Decidable P] (G : Type u) [AddCommGroup G] :
    CondTriv P G →+ G :=
  match inst with
  | isTrue _ => AddMonoidHom.id G
  | isFalse _ => 0

/-- Definitional unfolding of `CondTriv.incl`. -/
lemma CondTriv.incl_def (P : Prop) [inst : Decidable P] (G : Type u) [AddCommGroup G] :
    CondTriv.incl P G =
      match inst with
      | isTrue _ => AddMonoidHom.id G
      | isFalse _ => 0 :=
  rfl

/-- When $P$ holds, `CondTriv.proj` for $(P, G)$ is a bijection. -/
theorem CondTriv.proj_bijective {P : Prop} [inst : Decidable P] (G : Type u) [AddCommGroup G]
    (h : P) : Function.Bijective (CondTriv.proj P G) := by
  cases inst with | isFalse h' => exact False.elim (h' h) | isTrue _ => exact Function.bijective_id

/-- When $P$ holds, `CondTriv.incl` for $(P, G)$ is a bijection. -/
theorem CondTriv.incl_bijective {P : Prop} [inst : Decidable P] (G : Type u) [AddCommGroup G]
    (h : P) : Function.Bijective (CondTriv.incl P G) := by
  cases inst with | isFalse h' => exact False.elim (h' h) | isTrue _ => exact Function.bijective_id

/-- When $P$ holds, `CondTriv.incl` composed with `CondTriv.proj` is the identity on $G$. -/
@[simp, grind =]
lemma CondTriv.incl_comp_proj_of_pos {P : Prop} [inst : Decidable P] (G : Type u)
    [AddCommGroup G] (h : P) :
    (CondTriv.incl P G).comp (CondTriv.proj P G) = AddMonoidHom.id G := by
  cases inst with | isFalse h' => exact False.elim (h' h) | isTrue _ => rfl

/-- When $P$ holds, `CondTriv.proj` composed with `CondTriv.incl` is the identity on
`CondTriv` of $(P, G)$. -/
@[simp, grind =]
lemma CondTriv.proj_comp_incl_of_pos {P : Prop} [inst : Decidable P] (G : Type u)
    [AddCommGroup G] (h : P) :
    (CondTriv.proj P G).comp (CondTriv.incl P G) = AddMonoidHom.id (CondTriv P G) := by
  cases inst with | isFalse h' => exact False.elim (h' h) | isTrue _ => rfl

/-- Pointwise left-inverse cancellation for `CondTriv.incl` and `CondTriv.proj` when $P$ holds. -/
@[simp, grind =]
lemma CondTriv.incl_proj_of_pos {P : Prop} [inst : Decidable P] (G : Type u)
    [AddCommGroup G] (h : P) (x : G) :
    CondTriv.incl P G (CondTriv.proj P G x) = x := by
  cases inst with | isFalse h' => exact False.elim (h' h) | isTrue _ => rfl

/-- Pointwise right-inverse cancellation for `CondTriv.proj` and `CondTriv.incl` when $P$ holds. -/
@[simp, grind =]
lemma CondTriv.proj_incl_of_pos {P : Prop} [inst : Decidable P] (G : Type u)
    [AddCommGroup G] (h : P) (x : CondTriv P G) :
    CondTriv.proj P G (CondTriv.incl P G x) = x := by
  cases inst with | isFalse h' => exact False.elim (h' h) | isTrue _ => rfl

/-- When $P$ fails, `CondTriv` of $(P, G)$ is a `Subsingleton`. -/
theorem CondTriv.subsingleton_of_neg {P : Prop} [inst : Decidable P] (G : Type u) (h : ¬ P) :
    Subsingleton (CondTriv P G) := by
  cases inst with
  | isTrue h' => exact False.elim (h h')
  | isFalse _ => exact (inferInstance : Subsingleton PUnit.{u + 1})

/-- When $P$ holds and $G$ is nontrivial, `CondTriv` of $(P, G)$ is nontrivial. -/
theorem CondTriv.nontrivial_of_pos {P : Prop} [inst : Decidable P] (G : Type u) [Nontrivial G]
    (h : P) : Nontrivial (CondTriv P G) := by
  cases inst with
  | isTrue _ => exact (inferInstance : Nontrivial G)
  | isFalse h' => exact False.elim (h' h)

/-- When $P$ fails, `CondTriv` of $(P, G)$ is not nontrivial. -/
theorem CondTriv.not_nontrivial_of_neg {P : Prop} [inst : Decidable P] (G : Type u) (h : ¬ P) :
    ¬ Nontrivial (CondTriv P G) :=
  not_nontrivial_iff_subsingleton.mpr (CondTriv.subsingleton_of_neg G h)

/-- For a nontrivial carrier $G$, `CondTriv` of $(P, G)$ is nontrivial if and only if $P$ holds. -/
theorem CondTriv.nontrivial_iff {P : Prop} [Decidable P] (G : Type u) [Nontrivial G] :
    Nontrivial (CondTriv P G) ↔ P :=
  ⟨fun hN ↦ by
    by_contra hP
    exact CondTriv.not_nontrivial_of_neg G hP hN,
   CondTriv.nontrivial_of_pos G⟩

/-- When $P$ fails, every element of `CondTriv` of $(P, G)$ is equal to $0$. -/
theorem CondTriv.eq_zero_of_neg {P : Prop} [inst : Decidable P] {G : Type u} [AddCommGroup G]
    (h : ¬ P) (x : CondTriv P G) : x = 0 :=
  @Subsingleton.elim _ (CondTriv.subsingleton_of_neg G h) x 0

/-- When $P$ fails, `CondTriv.proj` for $(P, G)$ is the zero homomorphism. -/
theorem CondTriv.proj_eq_zero_of_neg {P : Prop} [inst : Decidable P] (G : Type u)
    [AddCommGroup G] (h : ¬ P) : CondTriv.proj P G = 0 := by
  cases inst with | isTrue h' => exact False.elim (h h') | isFalse _ => rfl

/-- When $P$ fails, `CondTriv.incl` for $(P, G)$ is the zero homomorphism. -/
theorem CondTriv.incl_eq_zero_of_neg {P : Prop} [inst : Decidable P] (G : Type u)
    [AddCommGroup G] (h : ¬ P) : CondTriv.incl P G = 0 := by
  cases inst with | isTrue h' => exact False.elim (h h') | isFalse _ => rfl

/-- For every decidable proposition $P$, `CondTriv.proj` for $(P, G)$ is surjective. -/
theorem CondTriv.proj_surjective (P : Prop) [inst : Decidable P] (G : Type u) [AddCommGroup G] :
    Function.Surjective (CondTriv.proj P G) := by
  cases inst with
  | isTrue _ => exact Function.surjective_id
  | isFalse _ => exact fun u ↦ ⟨0, @Subsingleton.elim PUnit.{u + 1} inferInstance _ u⟩

/-- For every decidable proposition $P$, `CondTriv.incl` for $(P, G)$ is injective. -/
theorem CondTriv.incl_injective (P : Prop) [inst : Decidable P] (G : Type u) [AddCommGroup G] :
    Function.Injective (CondTriv.incl P G) := by
  cases inst with
  | isTrue _ => exact Function.injective_id
  | isFalse _ => exact fun x y _ ↦ @Subsingleton.elim PUnit.{u + 1} inferInstance x y

/-- The canonical additive group isomorphism $G \simeq \mathrm{CondTriv}(P, G)$ when $P$ holds. -/
@[expose]
def CondTriv.projEquiv {P : Prop} [inst : Decidable P] (G : Type u) [AddCommGroup G] (h : P) :
    G ≃+ CondTriv P G :=
  match inst with
  | isTrue _ => AddEquiv.refl G
  | isFalse h' => False.elim (h' h)

/-- Definitional unfolding of `CondTriv.projEquiv`. -/
lemma CondTriv.projEquiv_def {P : Prop} [inst : Decidable P] (G : Type u) [AddCommGroup G]
    (h : P) :
    CondTriv.projEquiv G h =
      match inst with
      | isTrue _ => AddEquiv.refl G
      | isFalse h' => False.elim (h' h) :=
  rfl

/-- The canonical additive group isomorphism $\mathrm{CondTriv}(P, G) \simeq G$ when $P$ holds,
defined as the inverse of `CondTriv.projEquiv`. -/
@[expose]
def CondTriv.inclEquiv {P : Prop} [Decidable P] (G : Type u) [AddCommGroup G] (h : P) :
    CondTriv P G ≃+ G :=
  (CondTriv.projEquiv G h).symm

/-- Definitional unfolding of `CondTriv.inclEquiv` as the inverse of `CondTriv.projEquiv`. -/
lemma CondTriv.inclEquiv_def {P : Prop} [Decidable P] (G : Type u) [AddCommGroup G] (h : P) :
    CondTriv.inclEquiv G h = (CondTriv.projEquiv G h).symm :=
  rfl

/-- The inverse of `CondTriv.projEquiv` is `CondTriv.inclEquiv`. -/
@[simp, grind =]
lemma CondTriv.projEquiv_symm {P : Prop} [Decidable P] (G : Type u) [AddCommGroup G] (h : P) :
    (CondTriv.projEquiv G h).symm = CondTriv.inclEquiv G h :=
  rfl

/-- The inverse of `CondTriv.inclEquiv` is `CondTriv.projEquiv`. -/
@[simp, grind =]
lemma CondTriv.inclEquiv_symm {P : Prop} [Decidable P] (G : Type u) [AddCommGroup G] (h : P) :
    (CondTriv.inclEquiv G h).symm = CondTriv.projEquiv G h :=
  rfl

/-- Forward evaluation of `CondTriv.projEquiv` agrees with `CondTriv.proj`. -/
@[simp, grind =]
lemma CondTriv.projEquiv_apply {P : Prop} [inst : Decidable P] (G : Type u) [AddCommGroup G]
    (h : P) (x : G) : CondTriv.projEquiv G h x = CondTriv.proj P G x := by
  cases inst with | isFalse h' => exact False.elim (h' h) | isTrue _ => rfl

/-- Forward evaluation of `CondTriv.inclEquiv` agrees with `CondTriv.incl`. -/
@[simp, grind =]
lemma CondTriv.inclEquiv_apply {P : Prop} [inst : Decidable P] (G : Type u) [AddCommGroup G]
    (h : P) (x : CondTriv P G) : CondTriv.inclEquiv G h x = CondTriv.incl P G x := by
  cases inst with | isFalse h' => exact False.elim (h' h) | isTrue _ => rfl

/-- Inverse evaluation of `CondTriv.projEquiv` agrees with `CondTriv.incl`. -/
@[grind =]
lemma CondTriv.projEquiv_symm_apply {P : Prop} [Decidable P] (G : Type u)
    [AddCommGroup G] (h : P) (x : CondTriv P G) :
    (CondTriv.projEquiv G h).symm x = CondTriv.incl P G x :=
  CondTriv.inclEquiv_apply G h x

/-- Inverse evaluation of `CondTriv.inclEquiv` agrees with `CondTriv.proj`. -/
@[grind =]
lemma CondTriv.inclEquiv_symm_apply {P : Prop} [Decidable P] (G : Type u)
    [AddCommGroup G] (h : P) (x : G) :
    (CondTriv.inclEquiv G h).symm x = CondTriv.proj P G x :=
  CondTriv.projEquiv_apply G h x

/-- For mutually exclusive decidable propositions $P$ and $Q$, the composite of `CondTriv.incl`
for $(Q, G)$ followed by `CondTriv.proj` for $(P, G)$ is the zero homomorphism. -/
theorem CondTriv.proj_comp_incl_eq_zero {P Q : Prop} [instP : Decidable P] [instQ : Decidable Q]
    (G : Type u) [AddCommGroup G] (h_nand : ¬ (P ∧ Q)) :
    (CondTriv.proj P G).comp (CondTriv.incl Q G) = 0 :=
  match instP, instQ with
  | isTrue hP, isTrue hQ => False.elim (h_nand ⟨hP, hQ⟩)
  | isTrue _, isFalse _ => rfl
  | isFalse _, isTrue _ => rfl
  | isFalse _, isFalse _ => rfl

/-- For complementary decidable propositions $P$ and $Q$ ($Q \iff \neg P$), the pair of
`CondTriv.incl` for $(Q, G)$ and `CondTriv.proj` for $(P, G)$ is exact at $G$
(`Function.Exact`). -/
theorem CondTriv.exact_incl_proj {P Q : Prop} [instP : Decidable P] [instQ : Decidable Q]
    (G : Type u) [AddCommGroup G] (h : Q ↔ ¬ P) :
    Function.Exact (CondTriv.incl Q G) (CondTriv.proj P G) := by
  intro x
  cases instP with
  | isTrue hP =>
    cases instQ with
    | isTrue hQ => exact False.elim ((h.mp hQ) hP)
    | isFalse _ =>
      simp only [Set.mem_range, CondTriv.incl, CondTriv.proj, AddMonoidHom.zero_apply,
        exists_const]
      exact eq_comm
  | isFalse hP =>
    cases instQ with
    | isFalse hQ => exact False.elim (hQ (h.mpr hP))
    | isTrue _ =>
      simp only [Set.mem_range, CondTriv.incl, CondTriv.proj, AddMonoidHom.zero_apply, true_iff]
      exact ⟨x, rfl⟩

/-- For complementary decidable propositions $P$ and $Q$ ($Q \iff \neg P$), the additive range
subgroup (`AddMonoidHom.range`) of `CondTriv.incl` for $(Q, G)$ equals the kernel subgroup
(`AddMonoidHom.ker`) of `CondTriv.proj` for $(P, G)$. -/
theorem CondTriv.range_incl_eq_ker_proj {P Q : Prop} [Decidable P] [Decidable Q]
    (G : Type u) [AddCommGroup G] (h : Q ↔ ¬ P) :
    (CondTriv.incl Q G).range = (CondTriv.proj P G).ker :=
  (CondTriv.exact_incl_proj G h).addMonoidHom_ker_eq.symm

/-- For complementary decidable propositions $P$ and $Q$ ($Q \iff \neg P$), the set-theoretic range
(`Set.range`) of `CondTriv.incl` for $(Q, G)$ equals the zero locus
$\{x \in G \mid \mathrm{proj}_{P, G}(x) = 0\}$ of `CondTriv.proj` for $(P, G)$. -/
theorem CondTriv.set_range_incl_eq {P Q : Prop} [Decidable P] [Decidable Q]
    (G : Type u) [AddCommGroup G] (h : Q ↔ ¬ P) :
    Set.range (CondTriv.incl Q G) = {x : G | CondTriv.proj P G x = 0} :=
  Set.ext fun x ↦ (CondTriv.exact_incl_proj G h x).symm

/-- For complementary decidable propositions $P$ and $Q$ ($Q \iff \neg P$), the sequence
$\mathrm{CondTriv}(Q, G) \to G \to \mathrm{CondTriv}(P, G)$ via `CondTriv.incl` and
`CondTriv.proj` is short exact (`IsShortExactAddHom`). -/
theorem CondTriv.isShortExactAddHom_incl_proj {P Q : Prop} [Decidable P] [Decidable Q]
    (G : Type u) [AddCommGroup G] (h : Q ↔ ¬ P) :
    IsShortExactAddHom (CondTriv.incl Q G) (CondTriv.proj P G) :=
  ⟨CondTriv.incl_injective Q G, CondTriv.proj_surjective P G, CondTriv.exact_incl_proj G h⟩

/-- Iterating `CondTriv` with propositions $P$ and $Q$ when $P \to Q$ is canonically isomorphic
to `CondTriv` of $(P, G)$. -/
@[expose]
def CondTriv.iterEquivOfImp {P Q : Prop} [instP : Decidable P] [instQ : Decidable Q]
    (G : Type u) [AddCommGroup G] (hPQ : P → Q) :
    CondTriv P (CondTriv Q G) ≃+ CondTriv P G :=
  match instP, instQ with
  | isTrue _, isTrue _ => AddEquiv.refl G
  | isTrue hP, isFalse hQ => False.elim (hQ (hPQ hP))
  | isFalse _, isTrue _ => AddEquiv.refl PUnit.{u + 1}
  | isFalse _, isFalse _ => AddEquiv.refl PUnit.{u + 1}

/-- Definitional unfolding of `CondTriv.iterEquivOfImp`. -/
lemma CondTriv.iterEquivOfImp_def {P Q : Prop} [instP : Decidable P] [instQ : Decidable Q]
    (G : Type u) [AddCommGroup G] (hPQ : P → Q) :
    CondTriv.iterEquivOfImp G hPQ =
      match instP, instQ with
      | isTrue _, isTrue _ => AddEquiv.refl G
      | isTrue hP, isFalse hQ => False.elim (hQ (hPQ hP))
      | isFalse _, isTrue _ => AddEquiv.refl PUnit.{u + 1}
      | isFalse _, isFalse _ => AddEquiv.refl PUnit.{u + 1} :=
  rfl

/-- Evaluating `CondTriv.iterEquivOfImp` on iterated projections recovers `CondTriv.proj`. -/
@[simp, grind =]
lemma CondTriv.iterEquivOfImp_proj_proj {P Q : Prop} [instP : Decidable P] [instQ : Decidable Q]
    (G : Type u) [AddCommGroup G] (hPQ : P → Q) (x : G) :
    CondTriv.iterEquivOfImp G hPQ (CondTriv.proj P (CondTriv Q G) (CondTriv.proj Q G x)) =
      CondTriv.proj P G x :=
  match instP, instQ with
  | isTrue _, isTrue _ => rfl
  | isTrue hP, isFalse hQ => False.elim (hQ (hPQ hP))
  | isFalse _, isTrue _ => rfl
  | isFalse _, isFalse _ => rfl

/-- Evaluating the inverse of `CondTriv.iterEquivOfImp` on `CondTriv.proj` gives the iterated
projection. -/
@[simp, grind =]
lemma CondTriv.iterEquivOfImp_symm_proj {P Q : Prop} [instP : Decidable P] [instQ : Decidable Q]
    (G : Type u) [AddCommGroup G] (hPQ : P → Q) (x : G) :
    (CondTriv.iterEquivOfImp G hPQ).symm (CondTriv.proj P G x) =
      CondTriv.proj P (CondTriv Q G) (CondTriv.proj Q G x) :=
  match instP, instQ with
  | isTrue _, isTrue _ => rfl
  | isTrue hP, isFalse hQ => False.elim (hQ (hPQ hP))
  | isFalse _, isTrue _ => rfl
  | isFalse _, isFalse _ => rfl

/-- The canonical transition homomorphism $\mathrm{CondTriv}(P, G) \to \mathrm{CondTriv}(Q, G)$
between conditional truncations. -/
@[expose]
def CondTriv.step (P Q : Prop) [instP : Decidable P] [instQ : Decidable Q]
    (G : Type u) [AddCommGroup G] : CondTriv P G →+ CondTriv Q G :=
  match instP, instQ with
  | isTrue _, isTrue _ => AddMonoidHom.id G
  | isTrue _, isFalse _ => 0
  | isFalse _, isTrue _ => 0
  | isFalse _, isFalse _ => 0

/-- Definitional unfolding of `CondTriv.step`. -/
lemma CondTriv.step_def (P Q : Prop) [instP : Decidable P] [instQ : Decidable Q]
    (G : Type u) [AddCommGroup G] :
    CondTriv.step P Q G =
      match instP, instQ with
      | isTrue _, isTrue _ => AddMonoidHom.id G
      | isTrue _, isFalse _ => 0
      | isFalse _, isTrue _ => 0
      | isFalse _, isFalse _ => 0 :=
  rfl

/-- The transition homomorphism `CondTriv.step` for $(P, Q, G)$ factors through $G$ as the
composite of the source inclusion `CondTriv.incl` for $(P, G)$ followed by the target projection
`CondTriv.proj` for $(Q, G)$. -/
theorem CondTriv.step_eq_proj_comp_incl (P Q : Prop) [instP : Decidable P] [instQ : Decidable Q]
    (G : Type u) [AddCommGroup G] :
    CondTriv.step P Q G = (CondTriv.proj Q G).comp (CondTriv.incl P G) := by
  rcases instP with _ | _ <;> rcases instQ with _ | _ <;> rfl

/-- The self-transition homomorphism `CondTriv.step` for $(P, P, G)$ is the identity on
`CondTriv` of $(P, G)$. -/
@[simp, grind =]
theorem CondTriv.step_self (P : Prop) [inst : Decidable P] (G : Type u) [AddCommGroup G] :
    CondTriv.step P P G = AddMonoidHom.id (CondTriv P G) := by
  cases inst with
  | isTrue _ => rfl
  | isFalse _ => ext x; exact @Subsingleton.elim PUnit.{u + 1} inferInstance _ _

/-- When $Q \to P$, the transition map `CondTriv.step` for $(P, Q, G)$ commutes with the
projections `CondTriv.proj` from $G$. -/
@[simp, grind =]
theorem CondTriv.step_comp_proj {P Q : Prop} [instP : Decidable P] [instQ : Decidable Q]
    (G : Type u) [AddCommGroup G] (hQP : Q → P) :
    (CondTriv.step P Q G).comp (CondTriv.proj P G) = CondTriv.proj Q G :=
  match instP, instQ with
  | isTrue _, isTrue _ => rfl
  | isTrue _, isFalse _ => rfl
  | isFalse hP, isTrue hQ => False.elim (hP (hQP hQ))
  | isFalse _, isFalse _ => rfl

/-- Pointwise form of `CondTriv.step_comp_proj`: when $Q \to P$, applying `CondTriv.step` after
`CondTriv.proj` gives `CondTriv.proj` for $Q$. -/
@[simp, grind =]
lemma CondTriv.step_proj_apply {P Q : Prop} [instP : Decidable P] [instQ : Decidable Q]
    (G : Type u) [AddCommGroup G] (hQP : Q → P) (x : G) :
    CondTriv.step P Q G (CondTriv.proj P G x) = CondTriv.proj Q G x := by
  rw [← AddMonoidHom.comp_apply, CondTriv.step_comp_proj G hQP]

/-- Dually, when $P \to Q$, composing the target inclusion `CondTriv.incl` for $(Q, G)$ with the
transition map `CondTriv.step` for $(P, Q, G)$ recovers the source inclusion `CondTriv.incl` for
$(P, G)$. -/
@[simp, grind =]
theorem CondTriv.incl_comp_step {P Q : Prop} [instP : Decidable P] [instQ : Decidable Q]
    (G : Type u) [AddCommGroup G] (hPQ : P → Q) :
    (CondTriv.incl Q G).comp (CondTriv.step P Q G) = CondTriv.incl P G :=
  match instP, instQ with
  | isTrue _, isTrue _ => rfl
  | isTrue hP, isFalse hQ => False.elim (hQ (hPQ hP))
  | isFalse _, isTrue _ => rfl
  | isFalse _, isFalse _ => rfl

/-- Pointwise form of `CondTriv.incl_comp_step`: when $P \to Q$, applying `CondTriv.incl` after
`CondTriv.step` gives `CondTriv.incl` for $P$. -/
@[simp, grind =]
lemma CondTriv.incl_step_apply {P Q : Prop} [Decidable P] [Decidable Q]
    (G : Type u) [AddCommGroup G] (hPQ : P → Q) (x : CondTriv P G) :
    CondTriv.incl Q G (CondTriv.step P Q G x) = CondTriv.incl P G x := by
  rw [← AddMonoidHom.comp_apply, CondTriv.incl_comp_step G hPQ]

/-- When both $P$ and $Q$ hold, `CondTriv.step` for $(P, Q, G)$ is a bijection. -/
theorem CondTriv.step_bijective_of_pos {P Q : Prop} [instP : Decidable P] [instQ : Decidable Q]
    (G : Type u) [AddCommGroup G] (hP : P) (hQ : Q) :
    Function.Bijective (CondTriv.step P Q G) :=
  match instP, instQ with
  | isTrue _, isTrue _ => Function.bijective_id
  | isTrue _, isFalse hQ' => False.elim (hQ' hQ)
  | isFalse hP', _ => False.elim (hP' hP)

/-- When $Q$ fails, `CondTriv.step` for $(P, Q, G)$ is the zero homomorphism. -/
theorem CondTriv.step_eq_zero_of_neg {P Q : Prop} [instP : Decidable P] [instQ : Decidable Q]
    (G : Type u) [AddCommGroup G] (hQ : ¬ Q) :
    CondTriv.step P Q G = 0 :=
  match instP, instQ with
  | _, isTrue hQ' => False.elim (hQ hQ')
  | isTrue _, isFalse _ => rfl
  | isFalse _, isFalse _ => rfl

/-- When $P$ fails, `CondTriv.step` for $(P, Q, G)$ is the zero homomorphism. -/
theorem CondTriv.step_eq_zero_of_neg_left {P Q : Prop} [instP : Decidable P] [instQ : Decidable Q]
    (G : Type u) [AddCommGroup G] (hP : ¬ P) :
    CondTriv.step P Q G = 0 :=
  match instP, instQ with
  | isTrue hP', _ => False.elim (hP hP')
  | isFalse _, isTrue _ => rfl
  | isFalse _, isFalse _ => rfl

end ConditionalTruncation

section PostnikovWhiteheadDefs

/- Explicit universe parameter `u` is used so `PostnikovTrunc`, `WhiteheadCover`, and
`PUnit.{u + 1}` inhabit the same universe `Type u` as `π : ℕ → Type u`. -/
universe u

variable (π : ℕ → Type u)

/-- Let $(\pi_k)_{k \in \mathbb{N}}$ be an $\mathbb{N}$-graded family of types and
$n \in \mathbb{N}$. The Postnikov $n$-truncation $P_n(\pi)_k$ is equal to $\pi_k$ if $k \le n$ and
to `PUnit` if $k > n$. -/
abbrev PostnikovTrunc (n k : ℕ) : Type u :=
  CondTriv (k ≤ n) (π k)

/-- Definitional unfolding of `PostnikovTrunc` in terms of `CondTriv`. -/
lemma postnikovTrunc_def (n k : ℕ) :
    PostnikovTrunc π n k = CondTriv (k ≤ n) (π k) :=
  rfl

/-- In degrees $k \le n$, the Postnikov $n$-truncation $P_n(\pi)_k$ equals $\pi_k$. -/
theorem postnikovTrunc_eq_of_le {n k : ℕ} (h : k ≤ n) :
    PostnikovTrunc π n k = π k :=
  condTriv_eq_of_pos (π k) h

/-- In degrees $k > n$, the Postnikov $n$-truncation $P_n(\pi)_k$ equals `PUnit`. -/
theorem postnikovTrunc_eq_of_gt {n k : ℕ} (h : n < k) :
    PostnikovTrunc π n k = PUnit.{u + 1} :=
  condTriv_eq_of_neg (π k) (Nat.not_le.mpr h)

/-- Let $(\pi_k)_{k \in \mathbb{N}}$ be an $\mathbb{N}$-graded family of types and
$n \in \mathbb{N}$. The Whitehead $n$-connective cover $W_n(\pi)_k$ is equal to $\pi_k$ if $k \ge n$
and to `PUnit` if $k < n$. -/
abbrev WhiteheadCover (n k : ℕ) : Type u :=
  CondTriv (n ≤ k) (π k)

/-- Definitional unfolding of `WhiteheadCover` in terms of `CondTriv`. -/
lemma whiteheadCover_def (n k : ℕ) :
    WhiteheadCover π n k = CondTriv (n ≤ k) (π k) :=
  rfl

/-- In degrees $k \ge n$, the Whitehead $n$-connective cover $W_n(\pi)_k$ equals $\pi_k$. -/
theorem whiteheadCover_eq_of_ge {n k : ℕ} (h : n ≤ k) :
    WhiteheadCover π n k = π k :=
  condTriv_eq_of_pos (π k) h

/-- In degrees $k < n$, the Whitehead $n$-connective cover $W_n(\pi)_k$ equals `PUnit`. -/
theorem whiteheadCover_eq_of_lt {n k : ℕ} (h : k < n) :
    WhiteheadCover π n k = PUnit.{u + 1} :=
  condTriv_eq_of_neg (π k) (Nat.not_le.mpr h)

variable [∀ k, AddCommGroup (π k)]

/-- The canonical Postnikov $n$-truncation projection $p^{(n)}_k : \pi_k \to P_n(\pi)_k$. -/
@[expose]
def postnikovProj (n k : ℕ) : π k →+ PostnikovTrunc π n k :=
  CondTriv.proj (k ≤ n) (π k)

/-- Definitional unfolding of `postnikovProj` in terms of `CondTriv.proj`. -/
lemma postnikovProj_def (n k : ℕ) :
    postnikovProj π n k = CondTriv.proj (k ≤ n) (π k) :=
  rfl

/-- The canonical Postnikov section homomorphism $P_n(\pi)_k \to \pi_k$, which is inverse to
$p^{(n)}_k$ in degrees $k \le n$ and zero in degrees $k > n$. -/
@[expose]
def postnikovSection (n k : ℕ) : PostnikovTrunc π n k →+ π k :=
  CondTriv.incl (k ≤ n) (π k)

/-- Definitional unfolding of `postnikovSection` in terms of `CondTriv.incl`. -/
lemma postnikovSection_def (n k : ℕ) :
    postnikovSection π n k = CondTriv.incl (k ≤ n) (π k) :=
  rfl

/-- In degree $n$, `postnikovSection` is a left inverse to `postnikovProj` pointwise. -/
@[simp, grind =]
lemma postnikovSection_postnikovProj_self (n : ℕ) (x : π n) :
    postnikovSection π n n (postnikovProj π n n x) = x :=
  CondTriv.incl_proj_of_pos (π n) (Nat.le_refl n) x

/-- In degree $n$, `postnikovSection` composed with `postnikovProj` is the identity on $\pi_n$. -/
@[simp, grind =]
lemma postnikovSection_comp_postnikovProj_self (n : ℕ) :
    (postnikovSection π n n).comp (postnikovProj π n n) = AddMonoidHom.id (π n) :=
  CondTriv.incl_comp_proj_of_pos (π n) (Nat.le_refl n)

/-- In degree $n$, `postnikovProj` is a left inverse to `postnikovSection` pointwise. -/
@[simp, grind =]
lemma postnikovProj_postnikovSection_self (n : ℕ) (x : PostnikovTrunc π n n) :
    postnikovProj π n n (postnikovSection π n n x) = x :=
  CondTriv.proj_incl_of_pos (π n) (Nat.le_refl n) x

/-- In degree $n$, `postnikovProj` composed with `postnikovSection` is the identity on
$P_n(\pi)_n$. -/
@[simp, grind =]
lemma postnikovProj_comp_postnikovSection_self (n : ℕ) :
    (postnikovProj π n n).comp (postnikovSection π n n) = AddMonoidHom.id (PostnikovTrunc π n n) :=
  CondTriv.proj_comp_incl_of_pos (π n) (Nat.le_refl n)

/-- The canonical Whitehead $n$-connective cover inclusion $j^{(n)}_k : W_n(\pi)_k \to \pi_k$. -/
@[expose]
def whiteheadIncl (n k : ℕ) : WhiteheadCover π n k →+ π k :=
  CondTriv.incl (n ≤ k) (π k)

/-- Definitional unfolding of `whiteheadIncl` in terms of `CondTriv.incl`. -/
lemma whiteheadIncl_def (n k : ℕ) :
    whiteheadIncl π n k = CondTriv.incl (n ≤ k) (π k) :=
  rfl

/-- The canonical Whitehead retraction homomorphism $\pi_k \to W_n(\pi)_k$, which is inverse to
$j^{(n)}_k$ in degrees $k \ge n$ and zero in degrees $k < n$. -/
@[expose]
def whiteheadRetr (n k : ℕ) : π k →+ WhiteheadCover π n k :=
  CondTriv.proj (n ≤ k) (π k)

/-- Definitional unfolding of `whiteheadRetr` in terms of `CondTriv.proj`. -/
lemma whiteheadRetr_def (n k : ℕ) :
    whiteheadRetr π n k = CondTriv.proj (n ≤ k) (π k) :=
  rfl

/-- In degree $n$, `whiteheadIncl` is a left inverse to `whiteheadRetr` pointwise. -/
@[simp, grind =]
lemma whiteheadIncl_whiteheadRetr_self (n : ℕ) (x : π n) :
    whiteheadIncl π n n (whiteheadRetr π n n x) = x :=
  CondTriv.incl_proj_of_pos (π n) (Nat.le_refl n) x

/-- In degree $n$, `whiteheadIncl` composed with `whiteheadRetr` is the identity on $\pi_n$. -/
@[simp, grind =]
lemma whiteheadIncl_comp_whiteheadRetr_self (n : ℕ) :
    (whiteheadIncl π n n).comp (whiteheadRetr π n n) = AddMonoidHom.id (π n) :=
  CondTriv.incl_comp_proj_of_pos (π n) (Nat.le_refl n)

/-- In degree $n$, `whiteheadRetr` is a left inverse to `whiteheadIncl` pointwise. -/
@[simp, grind =]
lemma whiteheadRetr_whiteheadIncl_self (n : ℕ) (x : WhiteheadCover π n n) :
    whiteheadRetr π n n (whiteheadIncl π n n x) = x :=
  CondTriv.proj_incl_of_pos (π n) (Nat.le_refl n) x

/-- In degree $n$, `whiteheadRetr` composed with `whiteheadIncl` is the identity on
$W_n(\pi)_n$. -/
@[simp, grind =]
lemma whiteheadRetr_comp_whiteheadIncl_self (n : ℕ) :
    (whiteheadRetr π n n).comp (whiteheadIncl π n n) = AddMonoidHom.id (WhiteheadCover π n n) :=
  CondTriv.proj_comp_incl_of_pos (π n) (Nat.le_refl n)

/-- The canonical Postnikov tower transition homomorphism $P_m(\pi)_k \to P_n(\pi)_k$ between
stages $m$ and $n$ in degree $k$. -/
@[expose]
def postnikovTransition (m n k : ℕ) : PostnikovTrunc π m k →+ PostnikovTrunc π n k :=
  CondTriv.step (k ≤ m) (k ≤ n) (π k)

/-- Definitional unfolding of `postnikovTransition` in terms of `CondTriv.step`. -/
lemma postnikovTransition_def (m n k : ℕ) :
    postnikovTransition π m n k = CondTriv.step (k ≤ m) (k ≤ n) (π k) :=
  rfl

/-- Composing the Postnikov transition from stage $m$ to stage $0$ with `postnikovProj` at stage
$m$ recovers `postnikovProj` at stage $0$. -/
@[grind =]
lemma postnikovTransition_zero_comp_postnikovProj (m k : ℕ) :
    (postnikovTransition π m 0 k).comp (postnikovProj π m k) = postnikovProj π 0 k :=
  CondTriv.step_comp_proj (π k) fun hk ↦ Nat.le_trans hk (Nat.zero_le m)

/-- Pointwise form of `postnikovTransition_zero_comp_postnikovProj`. -/
@[grind =]
lemma postnikovTransition_zero_postnikovProj_apply (m k : ℕ) (x : π k) :
    postnikovTransition π m 0 k (postnikovProj π m k x) = postnikovProj π 0 k x :=
  CondTriv.step_proj_apply (π k) (fun hk ↦ Nat.le_trans hk (Nat.zero_le m)) x

/-- The single-step Postnikov tower homomorphism $P_{n+1}(\pi)_k \to P_n(\pi)_k$. -/
abbrev postnikovStep (n k : ℕ) : PostnikovTrunc π (n + 1) k →+ PostnikovTrunc π n k :=
  postnikovTransition π (n + 1) n k

/-- Definitional unfolding of `postnikovStep` as `postnikovTransition` from $n + 1$ to $n$. -/
lemma postnikovStep_def (n k : ℕ) :
    postnikovStep π n k = postnikovTransition π (n + 1) n k :=
  rfl

/-- Pointwise unfolding of `postnikovStep` in terms of `postnikovTransition`. -/
lemma postnikovStep_apply (n k : ℕ) (x : PostnikovTrunc π (n + 1) k) :
    postnikovStep π n k x = postnikovTransition π (n + 1) n k x :=
  rfl

/-- Composing `postnikovStep` with `postnikovProj` at stage $n + 1$ recovers `postnikovProj` at
stage $n$. -/
@[simp, grind =]
lemma postnikovStep_comp_postnikovProj (n k : ℕ) :
    (postnikovStep π n k).comp (postnikovProj π (n + 1) k) = postnikovProj π n k :=
  CondTriv.step_comp_proj (π k) Nat.le_succ_of_le

/-- Pointwise form of `postnikovStep_comp_postnikovProj`. -/
@[simp, grind =]
lemma postnikovStep_postnikovProj_apply (n k : ℕ) (x : π k) :
    postnikovStep π n k (postnikovProj π (n + 1) k x) = postnikovProj π n k x :=
  CondTriv.step_proj_apply (π k) Nat.le_succ_of_le x

/-- The canonical Whitehead connective cover tower transition homomorphism
$W_m(\pi)_k \to W_n(\pi)_k$ between stages $m$ and $n$ in degree $k$. -/
@[expose]
def whiteheadTransition (m n k : ℕ) : WhiteheadCover π m k →+ WhiteheadCover π n k :=
  CondTriv.step (m ≤ k) (n ≤ k) (π k)

/-- Definitional unfolding of `whiteheadTransition` in terms of `CondTriv.step`. -/
lemma whiteheadTransition_def (m n k : ℕ) :
    whiteheadTransition π m n k = CondTriv.step (m ≤ k) (n ≤ k) (π k) :=
  rfl

/-- Composing the Whitehead transition from stage $0$ to stage $n$ with `whiteheadRetr` at stage
$0$ recovers `whiteheadRetr` at stage $n$. -/
@[grind =]
lemma whiteheadTransition_zero_comp_whiteheadRetr (n k : ℕ) :
    (whiteheadTransition π 0 n k).comp (whiteheadRetr π 0 k) = whiteheadRetr π n k :=
  CondTriv.step_comp_proj (π k) fun _ ↦ Nat.zero_le k

/-- Pointwise form of `whiteheadTransition_zero_comp_whiteheadRetr`. -/
@[grind =]
lemma whiteheadTransition_zero_whiteheadRetr_apply (n k : ℕ) (x : π k) :
    whiteheadTransition π 0 n k (whiteheadRetr π 0 k x) = whiteheadRetr π n k x :=
  CondTriv.step_proj_apply (π k) (fun _ ↦ Nat.zero_le k) x

/-- The single-step Whitehead connective cover tower homomorphism
$W_{n+1}(\pi)_k \to W_n(\pi)_k$. -/
abbrev whiteheadStep (n k : ℕ) : WhiteheadCover π (n + 1) k →+ WhiteheadCover π n k :=
  whiteheadTransition π (n + 1) n k

/-- Definitional unfolding of `whiteheadStep` as `whiteheadTransition` from $n + 1$ to $n$. -/
lemma whiteheadStep_def (n k : ℕ) :
    whiteheadStep π n k = whiteheadTransition π (n + 1) n k :=
  rfl

/-- Pointwise unfolding of `whiteheadStep` in terms of `whiteheadTransition`. -/
lemma whiteheadStep_apply (n k : ℕ) (x : WhiteheadCover π (n + 1) k) :
    whiteheadStep π n k x = whiteheadTransition π (n + 1) n k x :=
  rfl

/-- In degree $n + 1$, applying `whiteheadStep` after `whiteheadRetr` at stage $n + 1$ gives
`whiteheadRetr` at stage $n$. -/
@[simp, grind =]
lemma whiteheadStep_whiteheadRetr_succ_apply (n : ℕ) (x : π (n + 1)) :
    whiteheadStep π n (n + 1) (whiteheadRetr π (n + 1) (n + 1) x) = whiteheadRetr π n (n + 1) x :=
  CondTriv.step_proj_apply (π (n + 1)) (fun _ ↦ Nat.le_refl (n + 1)) x

/-- The single-layer Postnikov step kernel $F^{(n)}_k = \ker(P_{n+1}(\pi)_k \to P_n(\pi)_k)$
at stage $n$, defined as the carrier of Mathlib's `AddMonoidHom.ker` and equipped with its
inherited `AddCommGroup` structure. -/
abbrev PostnikovStepFiber (n k : ℕ) : Type u :=
  ↥(postnikovStep π n k).ker

/-- Definitional unfolding of `PostnikovStepFiber` as the carrier of `(postnikovStep π n k).ker`. -/
lemma postnikovStepFiber_def (n k : ℕ) :
    PostnikovStepFiber π n k = ↥(postnikovStep π n k).ker :=
  rfl

/-- Every element of `PostnikovStepFiber` maps to $0$ under `postnikovStep`. -/
@[simp, grind =]
lemma postnikovStep_coe_postnikovStepFiber (n k : ℕ) (x : PostnikovStepFiber π n k) :
    postnikovStep π n k x = 0 :=
  x.2

/-- For every graded family of additive commutative groups $\pi$ and stage $n \in \mathbb{N}$, the
Whitehead $n$-connective cover $W_n(\pi)$ is $(n - 1)$-connected (`IsGradedConnected`). -/
theorem isGradedConnected_whiteheadCover (n : ℕ) :
    IsGradedConnected (WhiteheadCover π n) n :=
  fun _ hk x ↦ CondTriv.eq_zero_of_neg (Nat.not_le.mpr hk) x

/-- For every graded family of additive commutative groups $\pi$ and stage $n \in \mathbb{N}$, the
Postnikov $n$-truncation projection $p^{(n)} : \pi \to P_n(\pi)$ satisfies graded bijectivity up
to degree $n$ (`IsGradedBijectiveUpTo`). -/
theorem isGradedBijectiveUpTo_postnikovProj (n : ℕ) :
    IsGradedBijectiveUpTo (postnikovProj π n) n :=
  fun k hk ↦ CondTriv.proj_bijective (π k) hk

/-- Sharpness witness: on the constant nontrivial integer family $\pi_k = \mathbb{Z}$, the
Whitehead $n$-connective cover $W_n(\mathbb{Z})$ is not $n$-connected (`IsGradedConnected` fails at
$n + 1$). -/
theorem not_isGradedConnected_whiteheadCover_int_succ (n : ℕ) :
    ¬ IsGradedConnected (WhiteheadCover (fun _ : ℕ ↦ ℤ) n) (n + 1) := by
  intro hconn
  have h1 : whiteheadRetr (fun _ : ℕ ↦ ℤ) n n (1 : ℤ) = 0 :=
    hconn n (Nat.lt_succ_self n) (whiteheadRetr (fun _ : ℕ ↦ ℤ) n n 1)
  have h2 := congrArg (whiteheadIncl (fun _ : ℕ ↦ ℤ) n n) h1
  rw [whiteheadIncl_whiteheadRetr_self (fun _ : ℕ ↦ ℤ) n 1, map_zero] at h2
  exact Int.one_ne_zero h2

/-- Sharpness witness: on the constant nontrivial integer family $\pi_k = \mathbb{Z}$, the
Postnikov $n$-truncation projection $p^{(n)} : \mathbb{Z} \to P_n(\mathbb{Z})$ does not satisfy
graded bijectivity up to degree $n + 1$ (`IsGradedBijectiveUpTo` fails at $n + 1$). -/
theorem not_isGradedBijectiveUpTo_postnikovProj_int_succ (n : ℕ) :
    ¬ IsGradedBijectiveUpTo (postnikovProj (fun _ : ℕ ↦ ℤ) n) (n + 1) := by
  intro hbijUpTo
  have hbij := hbijUpTo (n + 1) (Nat.le_refl (n + 1))
  have hzero : postnikovProj (fun _ : ℕ ↦ ℤ) n (n + 1) (1 : ℤ) =
      postnikovProj (fun _ : ℕ ↦ ℤ) n (n + 1) 0 := by
    rw [postnikovProj_def, CondTriv.proj_eq_zero_of_neg ℤ (Nat.not_succ_le_self n),
      AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]
  exact Int.one_ne_zero (hbij.injective hzero)

end PostnikovWhiteheadDefs

end PaperLib.AlgebraicTopology
