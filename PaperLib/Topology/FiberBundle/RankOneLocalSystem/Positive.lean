module

public import PaperLib.Topology.FiberBundle.RankOneLocalSystem.Iso
public import PaperLib.Analysis.Normed.NormPowerCharacter

/-!
# Positive Real Rank-One Local Systems and Complex Norm Reduction

Building on `PaperLib.RankOneLocalSystem.RankOneCocycle`,
`PaperLib.RankOneLocalSystem.RankOneCocycleIso`, and `NormedDivisionRing.complexNormUnitsHom`,
this module formalizes open-cover positive real rank-one transition cocycles (locally constant
$\mathbb{R}^\times$-cocycles relative to an open cover $U : I \to \mathrm{Opens}(X)$ with
strictly positive chart transitions), non-negative and strictly positive local and global section
cones, positive cocycle isomorphisms, the pointwise norm section map
`PaperLib.RankOneLocalSystem.absSection` over seminormed and normed additive commutative groups,
and the canonical real norm reduction `PaperLib.RankOneLocalSystem.RankOneCocycle.absReal`
($|\mathcal{L}|_{\mathbb{R}}$) of complex rank-one transition cocycles, together with separating
witnesses and counterexamples on $\mathbb{Z} \times [0, 1]$, all inside
`namespace PaperLib.RankOneLocalSystem`.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.RankOneLocalSystem.IsPositiveCocycle`,
  `PaperLib.RankOneLocalSystem.IsPositiveCocycleIso`: mixin classes characterizing positive real
  rank-one transition cocycles and positive real cocycle isomorphisms on topological spaces.
- `PaperLib.RankOneLocalSystem.IsNonnegSectionOn`, `PaperLib.RankOneLocalSystem.IsPosSectionOn`,
  `PaperLib.RankOneLocalSystem.IsNonnegSection`, `PaperLib.RankOneLocalSystem.IsPosSection`:
  local and global non-negative and strictly positive section predicates for real rank-one
  transition cocycles.
- `PaperLib.RankOneLocalSystem.absSection`,
  `PaperLib.RankOneLocalSystem.RankOneCocycle.absReal`: pointwise norm chart family $|\varphi|$
  over seminormed additive commutative groups and norm real push-out $|\mathcal{L}|_{\mathbb{R}}$
  of complex rank-one transition cocycles along `NormedDivisionRing.complexNormUnitsHom`.

## Main results

- `PaperLib.RankOneLocalSystem.IsPositiveCocycle.absReal`,
  `PaperLib.RankOneLocalSystem.IsPositiveCocycle.isLocallyConstantSection_absSection`, and
  `isCompactlySupportedLocallyConstantSection_absSection` (in
  `PaperLib.RankOneLocalSystem.IsPositiveCocycle`)
- `PaperLib.RankOneLocalSystem.IsLocallyConstantSection.absReal_absSection`,
  `PaperLib.RankOneLocalSystem.IsCompactlySupportedLocallyConstantSection.absReal_absSection`,
  `PaperLib.RankOneLocalSystem.sectionSupport_absSection`
- `PaperLib.RankOneLocalSystem.exists_isPositiveCocycle_nontrivial`,
  `PaperLib.RankOneLocalSystem.exists_not_isPositiveCocycle`,
  `PaperLib.RankOneLocalSystem.exists_isPositiveCocycleIso_nontrivial`,
  `PaperLib.RankOneLocalSystem.exists_not_isPositiveCocycleIso`

## References

- P. Deligne, *Équations Différentielles à Points Singuliers Réguliers*, Lecture Notes in
  Mathematics 163, Springer, Berlin, 1970, DOI:10.1007/bfb0061194.
- M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften 332, Springer, Berlin, 2006, DOI:10.1007/3-540-27950-4.
- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics,
  Springer, New York, 2012, DOI:10.1007/978-1-4419-9982-5.
-/

public section

namespace PaperLib.RankOneLocalSystem

open NormedDivisionRing

section PositiveCocycles

variable {I X Y : Type*}

/-- Mixin class asserting that a real rank-one transition cocycle $\mathcal{L}$ on a topological
space $X$ relative to an open cover $U$ has locally constant, strictly positive transition factors
$(g_{ij}(x) : \mathbb{R}) > 0$ on $U_i \cap U_j$. -/
class IsPositiveCocycle [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℝ) : Prop extends IsLocallyConstantCocycle L where
  /-- Every chart transition factor satisfies $(g_{ij}(x) : \mathbb{R}) > 0$ on $U_i \cap U_j$. -/
  transition_pos : ∀ (i j : I) (x : ↥(U i ⊓ U j)), 0 < (L.transition i j x : ℝ)

/-- A real rank-one transition cocycle on a topological space $X$ satisfies `IsPositiveCocycle`
if and only if it is locally constant and has strictly positive transition factors. -/
@[grind =] lemma isPositiveCocycle_iff [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℝ) :
    IsPositiveCocycle L ↔
      IsLocallyConstantCocycle L ∧
        ∀ (i j : I) (x : ↥(U i ⊓ U j)), 0 < (L.transition i j x : ℝ) :=
  ⟨fun h ↦ ⟨h.toIsLocallyConstantCocycle, h.transition_pos⟩,
   fun ⟨h₁, h₂⟩ ↦ { toIsLocallyConstantCocycle := h₁, transition_pos := h₂ }⟩

/-- Every positive real rank-one cocycle on $X$ has locally constant transition maps. -/
lemma IsPositiveCocycle.isLocallyConstantCocycle [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U ℝ} (hL : IsPositiveCocycle L) :
    IsLocallyConstantCocycle L :=
  hL.toIsLocallyConstantCocycle

namespace RankOneCocycle

/-- The trivial real rank-one cocycle $\underline{\mathbb{R}}$ on a topological space $X$
relative to an open cover $U$ is positive. -/
instance instIsPositiveCocycleTrivial [TopologicalSpace X]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤) :
    IsPositiveCocycle (trivial U ℝ hU) where
  transition_pos _ _ _ := by
    rw [trivial_transition, Units.val_one]
    exact zero_lt_one

/-- The trivial real rank-one cocycle $\underline{\mathbb{R}}$ on a topological space $X$
relative to an open cover $U$ satisfies `IsPositiveCocycle`. -/
lemma isPositiveCocycle_trivial [TopologicalSpace X]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤) :
    IsPositiveCocycle (trivial U ℝ hU) := inferInstance

/-- The tensor product of two positive real rank-one cocycles on $X$ is positive. -/
instance instIsPositiveCocycleTensor [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L₁ L₂ : RankOneCocycle U ℝ) [h₁ : IsPositiveCocycle L₁] [h₂ : IsPositiveCocycle L₂] :
    IsPositiveCocycle (L₁.tensor L₂) where
  transition_pos i j x := by
    rw [tensor_transition, Units.val_mul]
    exact mul_pos (h₁.transition_pos i j x) (h₂.transition_pos i j x)

/-- The dual $\mathcal{L}^{-1}$ of a positive real rank-one cocycle on $X$ is positive. -/
instance instIsPositiveCocycleInv [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℝ) [hL : IsPositiveCocycle L] : IsPositiveCocycle L.inv where
  transition_pos i j x := by
    simpa only [inv_transition, Units.val_inv_eq_inv_val] using
      inv_pos.mpr (hL.transition_pos i j x)

end RankOneCocycle

/-- The tensor product $\mathcal{L}_1 \otimes_{\mathbb{R}} \mathcal{L}_2$ of two positive real
rank-one cocycles on $X$ satisfies `IsPositiveCocycle`. -/
lemma IsPositiveCocycle.tensor [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U ℝ} (h₁ : IsPositiveCocycle L₁) (h₂ : IsPositiveCocycle L₂) :
    IsPositiveCocycle (L₁.tensor L₂) :=
  { toIsLocallyConstantCocycle := h₁.isLocallyConstantCocycle.tensor h₂.isLocallyConstantCocycle
    transition_pos := fun i j x ↦ by
      rw [RankOneCocycle.tensor_transition, Units.val_mul]
      exact mul_pos (h₁.transition_pos i j x) (h₂.transition_pos i j x) }

/-- The dual (inverse) $\mathcal{L}^{-1}$ of a positive real rank-one cocycle on $X$ satisfies
`IsPositiveCocycle`. -/
lemma IsPositiveCocycle.inv [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} (hL : IsPositiveCocycle L) : IsPositiveCocycle L.inv :=
  { toIsLocallyConstantCocycle := hL.isLocallyConstantCocycle.inv
    transition_pos := fun i j x ↦ by
      simpa only [RankOneCocycle.inv_transition, Units.val_inv_eq_inv_val] using
        inv_pos.mpr (hL.transition_pos i j x) }

/-- Pulling back a positive real rank-one cocycle along a continuous map $f : C(X, Y)$ yields a
positive real rank-one cocycle on $X$. -/
lemma IsPositiveCocycle.pullback [TopologicalSpace X] [TopologicalSpace Y]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) {L : RankOneCocycle V ℝ}
    (hL : IsPositiveCocycle L) : IsPositiveCocycle (L.pullback f) :=
  { toIsLocallyConstantCocycle := hL.isLocallyConstantCocycle.pullback f
    transition_pos := fun i j ⟨x, hi, hj⟩ ↦ by
      rw [RankOneCocycle.pullback_transition]
      exact hL.transition_pos i j ⟨f x, hi, hj⟩ }

end PositiveCocycles

section PositiveSections

variable {I X Y : Type*}

/-- A chart-domain family $\varphi : \forall i, U_i \to \mathbb{R}$ satisfies
`IsNonnegSectionOn` on $W \subseteq X$ if it is a section of $\mathcal{L}$ on $W$ with
$\varphi_i(x) \ge 0$ for all $i \in I$ and $x \in W \cap U_i$. -/
def IsNonnegSectionOn [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℝ) (W : Set X) (φ : ∀ i : I, ↥(U i) → ℝ) : Prop :=
  IsSectionOn L W φ ∧ ∀ (i : I) (x : X), x ∈ W → ∀ (hi : x ∈ U i), 0 ≤ φ i ⟨x, hi⟩

/-- A real chart-domain family satisfies `IsNonnegSectionOn` on $W \subseteq X$ if and only if it
is a local section on $W$ taking non-negative values on $W \cap U_i$. -/
@[grind =] lemma isNonnegSectionOn_iff [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℝ) (W : Set X) (φ : ∀ i : I, ↥(U i) → ℝ) :
    IsNonnegSectionOn L W φ ↔
      IsSectionOn L W φ ∧ ∀ (i : I) (x : X), x ∈ W → ∀ (hi : x ∈ U i), 0 ≤ φ i ⟨x, hi⟩ := by
  rfl

/-- Every non-negative local section of $\mathcal{L}$ on $W$ is a local section on $W$. -/
lemma IsNonnegSectionOn.isSectionOn [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {W : Set X} {φ : ∀ i : I, ↥(U i) → ℝ}
    (hφ : IsNonnegSectionOn L W φ) : IsSectionOn L W φ := hφ.1

/-- Each chart value $\varphi_i(x)$ of a non-negative local section on $W$ is non-negative for
$x \in W \cap U_i$. -/
lemma IsNonnegSectionOn.nonneg [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {W : Set X} {φ : ∀ i : I, ↥(U i) → ℝ}
    (hφ : IsNonnegSectionOn L W φ) (i : I) {x : X} (hx : x ∈ W) (hi : x ∈ U i) :
    0 ≤ φ i ⟨x, hi⟩ :=
  hφ.2 i x hx hi

/-- A chart-domain family $\varphi : \forall i, U_i \to \mathbb{R}$ satisfies `IsPosSectionOn` on
$W \subseteq X$ if it is a section of $\mathcal{L}$ on $W$ with $\varphi_i(x) > 0$ for all
$i \in I$ and $x \in W \cap U_i$. -/
def IsPosSectionOn [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℝ) (W : Set X) (φ : ∀ i : I, ↥(U i) → ℝ) : Prop :=
  IsSectionOn L W φ ∧ ∀ (i : I) (x : X), x ∈ W → ∀ (hi : x ∈ U i), 0 < φ i ⟨x, hi⟩

/-- A real chart-domain family satisfies `IsPosSectionOn` on $W \subseteq X$ if and only if it is
a local section on $W$ taking strictly positive values on $W \cap U_i$. -/
@[grind =] lemma isPosSectionOn_iff [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℝ) (W : Set X) (φ : ∀ i : I, ↥(U i) → ℝ) :
    IsPosSectionOn L W φ ↔
      IsSectionOn L W φ ∧ ∀ (i : I) (x : X), x ∈ W → ∀ (hi : x ∈ U i), 0 < φ i ⟨x, hi⟩ := by
  rfl

/-- Every strictly positive local section of $\mathcal{L}$ on $W$ is a local section on $W$. -/
lemma IsPosSectionOn.isSectionOn [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {W : Set X} {φ : ∀ i : I, ↥(U i) → ℝ}
    (hφ : IsPosSectionOn L W φ) : IsSectionOn L W φ := hφ.1

/-- Each chart value $\varphi_i(x)$ of a strictly positive local section on $W$ is strictly positive
for $x \in W \cap U_i$. -/
lemma IsPosSectionOn.pos [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {W : Set X} {φ : ∀ i : I, ↥(U i) → ℝ}
    (hφ : IsPosSectionOn L W φ) (i : I) {x : X} (hx : x ∈ W) (hi : x ∈ U i) :
    0 < φ i ⟨x, hi⟩ :=
  hφ.2 i x hx hi

/-- Every strictly positive local section on $W \subseteq X$ is a non-negative local section on $W$.
-/
lemma IsPosSectionOn.isNonnegSectionOn [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {W : Set X} {φ : ∀ i : I, ↥(U i) → ℝ}
    (hφ : IsPosSectionOn L W φ) : IsNonnegSectionOn L W φ :=
  ⟨hφ.isSectionOn, fun i _ hx hi ↦ (hφ.pos i hx hi).le⟩

/-- A chart-domain family $\varphi : \forall i, U_i \to \mathbb{R}$ satisfies `IsNonnegSection` if
it is a global section of $\mathcal{L}$ with $\varphi_i(x) \ge 0$ for all $i \in I$ and
$x \in U_i$. -/
def IsNonnegSection [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℝ) (φ : ∀ i : I, ↥(U i) → ℝ) : Prop :=
  IsSection L φ ∧ ∀ (i : I) (x : ↥(U i)), 0 ≤ φ i x

/-- A real chart-domain family satisfies `IsNonnegSection` if and only if it is a global section
taking non-negative values on each chart $U_i$. -/
@[grind =] lemma isNonnegSection_iff [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℝ) (φ : ∀ i : I, ↥(U i) → ℝ) :
    IsNonnegSection L φ ↔ IsSection L φ ∧ ∀ (i : I) (x : ↥(U i)), 0 ≤ φ i x := by rfl

/-- Every non-negative global section of $\mathcal{L}$ is a global section. -/
lemma IsNonnegSection.isSection [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {φ : ∀ i : I, ↥(U i) → ℝ} (hφ : IsNonnegSection L φ) :
    IsSection L φ := hφ.1

/-- Each chart value $\varphi_i(x)$ of a non-negative global section is non-negative on $U_i$. -/
lemma IsNonnegSection.nonneg [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {φ : ∀ i : I, ↥(U i) → ℝ} (hφ : IsNonnegSection L φ) (i : I)
    (x : ↥(U i)) : 0 ≤ φ i x := hφ.2 i x

/-- Every non-negative global section restricts to a non-negative local section on any subset
$W \subseteq X$. -/
lemma IsNonnegSection.isNonnegSectionOn [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {φ : ∀ i : I, ↥(U i) → ℝ} (hφ : IsNonnegSection L φ) (W : Set X) :
    IsNonnegSectionOn L W φ :=
  ⟨hφ.isSection.isSectionOn W, fun i x _ hi ↦ hφ.nonneg i ⟨x, hi⟩⟩

/-- A real chart-domain family is a non-negative section on `Set.univ` if and only if it is a
non-negative global section. -/
lemma isNonnegSectionOn_univ_iff [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {φ : ∀ i : I, ↥(U i) → ℝ} :
    IsNonnegSectionOn L Set.univ φ ↔ IsNonnegSection L φ := by
  simp only [isNonnegSectionOn_iff, isNonnegSection_iff, isSectionOn_univ_iff, Set.mem_univ,
    forall_const, Subtype.forall]

/-- A chart-domain family $\varphi : \forall i, U_i \to \mathbb{R}$ satisfies `IsPosSection` if it
is a global section of $\mathcal{L}$ with $\varphi_i(x) > 0$ for all $i \in I$ and $x \in U_i$. -/
def IsPosSection [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℝ) (φ : ∀ i : I, ↥(U i) → ℝ) : Prop :=
  IsSection L φ ∧ ∀ (i : I) (x : ↥(U i)), 0 < φ i x

/-- A real chart-domain family satisfies `IsPosSection` if and only if it is a global section taking
strictly positive values on each chart $U_i$. -/
@[grind =] lemma isPosSection_iff [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℝ) (φ : ∀ i : I, ↥(U i) → ℝ) :
    IsPosSection L φ ↔ IsSection L φ ∧ ∀ (i : I) (x : ↥(U i)), 0 < φ i x := by rfl

/-- Every strictly positive global section of $\mathcal{L}$ is a global section. -/
lemma IsPosSection.isSection [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {φ : ∀ i : I, ↥(U i) → ℝ} (hφ : IsPosSection L φ) :
    IsSection L φ := hφ.1

/-- Each chart value $\varphi_i(x)$ of a strictly positive global section is strictly positive on
$U_i$. -/
lemma IsPosSection.pos [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {φ : ∀ i : I, ↥(U i) → ℝ} (hφ : IsPosSection L φ) (i : I)
    (x : ↥(U i)) : 0 < φ i x := hφ.2 i x

/-- Every strictly positive global section of $\mathcal{L}$ is a non-negative global section. -/
lemma IsPosSection.isNonnegSection [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {φ : ∀ i : I, ↥(U i) → ℝ} (hφ : IsPosSection L φ) :
    IsNonnegSection L φ :=
  ⟨hφ.isSection, fun i x ↦ (hφ.pos i x).le⟩

/-- Every strictly positive global section restricts to a strictly positive local section on any
subset $W \subseteq X$. -/
lemma IsPosSection.isPosSectionOn [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {φ : ∀ i : I, ↥(U i) → ℝ} (hφ : IsPosSection L φ) (W : Set X) :
    IsPosSectionOn L W φ :=
  ⟨hφ.isSection.isSectionOn W, fun i x _ hi ↦ hφ.pos i ⟨x, hi⟩⟩

/-- A real chart-domain family is a strictly positive section on `Set.univ` if and only if it is a
strictly positive global section. -/
lemma isPosSectionOn_univ_iff [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {φ : ∀ i : I, ↥(U i) → ℝ} :
    IsPosSectionOn L Set.univ φ ↔ IsPosSection L φ := by
  simp only [isPosSectionOn_iff, isPosSection_iff, isSectionOn_univ_iff, Set.mem_univ,
    forall_const, Subtype.forall]

/-- Non-negative local sections of a real rank-one cocycle $\mathcal{L}$ on $W \subseteq X$ are
closed under pointwise addition. -/
lemma IsNonnegSectionOn.add [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {W : Set X} {φ₁ φ₂ : ∀ i : I, ↥(U i) → ℝ}
    (h₁ : IsNonnegSectionOn L W φ₁) (h₂ : IsNonnegSectionOn L W φ₂) :
    IsNonnegSectionOn L W (φ₁ + φ₂) :=
  ⟨h₁.isSectionOn.add h₂.isSectionOn,
    fun i _ hx hi ↦ add_nonneg (h₁.nonneg i hx hi) (h₂.nonneg i hx hi)⟩

/-- Non-negative global sections of a real rank-one cocycle $\mathcal{L}$ on $X$ are closed under
pointwise addition. -/
lemma IsNonnegSection.add [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {φ₁ φ₂ : ∀ i : I, ↥(U i) → ℝ}
    (h₁ : IsNonnegSection L φ₁) (h₂ : IsNonnegSection L φ₂) :
    IsNonnegSection L (φ₁ + φ₂) :=
  ⟨h₁.isSection.add h₂.isSection, fun i x ↦ add_nonneg (h₁.nonneg i x) (h₂.nonneg i x)⟩

/-- Strictly positive local sections of a real rank-one cocycle $\mathcal{L}$ on $W \subseteq X$ are
closed under pointwise addition. -/
lemma IsPosSectionOn.add [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {W : Set X} {φ₁ φ₂ : ∀ i : I, ↥(U i) → ℝ}
    (h₁ : IsPosSectionOn L W φ₁) (h₂ : IsPosSectionOn L W φ₂) :
    IsPosSectionOn L W (φ₁ + φ₂) :=
  ⟨h₁.isSectionOn.add h₂.isSectionOn,
    fun i _ hx hi ↦ add_pos (h₁.pos i hx hi) (h₂.pos i hx hi)⟩

/-- Strictly positive global sections of a real rank-one cocycle $\mathcal{L}$ on $X$ are closed
under pointwise addition. -/
lemma IsPosSection.add [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℝ} {φ₁ φ₂ : ∀ i : I, ↥(U i) → ℝ}
    (h₁ : IsPosSection L φ₁) (h₂ : IsPosSection L φ₂) :
    IsPosSection L (φ₁ + φ₂) :=
  ⟨h₁.isSection.add h₂.isSection, fun i x ↦ add_pos (h₁.pos i x) (h₂.pos i x)⟩

/-- The pointwise product of non-negative local sections on $W \subseteq X$ is a non-negative local
section of $\mathcal{L}_1 \otimes_{\mathbb{R}} \mathcal{L}_2$ on $W$. -/
lemma IsNonnegSectionOn.mul [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U ℝ} {W : Set X} {φ₁ φ₂ : ∀ i : I, ↥(U i) → ℝ}
    (h₁ : IsNonnegSectionOn L₁ W φ₁) (h₂ : IsNonnegSectionOn L₂ W φ₂) :
    IsNonnegSectionOn (L₁.tensor L₂) W (φ₁ * φ₂) :=
  ⟨h₁.isSectionOn.mul h₂.isSectionOn,
    fun i _ hx hi ↦ mul_nonneg (h₁.nonneg i hx hi) (h₂.nonneg i hx hi)⟩

/-- The pointwise product of non-negative global sections on $X$ is a non-negative global section of
$\mathcal{L}_1 \otimes_{\mathbb{R}} \mathcal{L}_2$. -/
lemma IsNonnegSection.mul [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U ℝ} {φ₁ φ₂ : ∀ i : I, ↥(U i) → ℝ}
    (h₁ : IsNonnegSection L₁ φ₁) (h₂ : IsNonnegSection L₂ φ₂) :
    IsNonnegSection (L₁.tensor L₂) (φ₁ * φ₂) :=
  ⟨h₁.isSection.mul h₂.isSection, fun i x ↦ mul_nonneg (h₁.nonneg i x) (h₂.nonneg i x)⟩

/-- The pointwise product of strictly positive local sections on $W \subseteq X$ is a strictly
positive local section of $\mathcal{L}_1 \otimes_{\mathbb{R}} \mathcal{L}_2$ on $W$. -/
lemma IsPosSectionOn.mul [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U ℝ} {W : Set X} {φ₁ φ₂ : ∀ i : I, ↥(U i) → ℝ}
    (h₁ : IsPosSectionOn L₁ W φ₁) (h₂ : IsPosSectionOn L₂ W φ₂) :
    IsPosSectionOn (L₁.tensor L₂) W (φ₁ * φ₂) :=
  ⟨h₁.isSectionOn.mul h₂.isSectionOn,
    fun i _ hx hi ↦ mul_pos (h₁.pos i hx hi) (h₂.pos i hx hi)⟩

/-- The pointwise product of strictly positive global sections on $X$ is a strictly positive global
section of $\mathcal{L}_1 \otimes_{\mathbb{R}} \mathcal{L}_2$. -/
lemma IsPosSection.mul [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U ℝ} {φ₁ φ₂ : ∀ i : I, ↥(U i) → ℝ}
    (h₁ : IsPosSection L₁ φ₁) (h₂ : IsPosSection L₂ φ₂) :
    IsPosSection (L₁.tensor L₂) (φ₁ * φ₂) :=
  ⟨h₁.isSection.mul h₂.isSection, fun i x ↦ mul_pos (h₁.pos i x) (h₂.pos i x)⟩

/-- Pulling back a non-negative local section on $W \subseteq Y$ along $f : C(X, Y)$ yields a
non-negative local section of $f^*\mathcal{L}$ on $f^{-1}(W)$. -/
lemma IsNonnegSectionOn.pullback [TopologicalSpace X] [TopologicalSpace Y]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) {L : RankOneCocycle V ℝ} {W : Set Y}
    {φ : ∀ i : I, ↥(V i) → ℝ} (hφ : IsNonnegSectionOn L W φ) :
    IsNonnegSectionOn (L.pullback f) (f ⁻¹' W) (pullbackSection f φ) :=
  ⟨hφ.isSectionOn.pullback f, fun i _ hx hi ↦ by
    rw [pullbackSection_apply]
    exact hφ.nonneg i hx hi⟩

/-- Pulling back a non-negative global section on $Y$ along $f : C(X, Y)$ yields a non-negative
global section of $f^*\mathcal{L}$ on $X$. -/
lemma IsNonnegSection.pullback [TopologicalSpace X] [TopologicalSpace Y]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) {L : RankOneCocycle V ℝ}
    {φ : ∀ i : I, ↥(V i) → ℝ} (hφ : IsNonnegSection L φ) :
    IsNonnegSection (L.pullback f) (pullbackSection f φ) :=
  ⟨hφ.isSection.pullback f, fun i ⟨x, hx⟩ ↦ by
    rw [pullbackSection_apply]
    exact hφ.nonneg i ⟨f x, hx⟩⟩

/-- Pulling back a strictly positive local section on $W \subseteq Y$ along $f : C(X, Y)$ yields a
strictly positive local section of $f^*\mathcal{L}$ on $f^{-1}(W)$. -/
lemma IsPosSectionOn.pullback [TopologicalSpace X] [TopologicalSpace Y]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) {L : RankOneCocycle V ℝ} {W : Set Y}
    {φ : ∀ i : I, ↥(V i) → ℝ} (hφ : IsPosSectionOn L W φ) :
    IsPosSectionOn (L.pullback f) (f ⁻¹' W) (pullbackSection f φ) :=
  ⟨hφ.isSectionOn.pullback f, fun i _ hx hi ↦ by
    rw [pullbackSection_apply]
    exact hφ.pos i hx hi⟩

/-- Pulling back a strictly positive global section on $Y$ along $f : C(X, Y)$ yields a strictly
positive global section of $f^*\mathcal{L}$ on $X$. -/
lemma IsPosSection.pullback [TopologicalSpace X] [TopologicalSpace Y]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) {L : RankOneCocycle V ℝ}
    {φ : ∀ i : I, ↥(V i) → ℝ} (hφ : IsPosSection L φ) :
    IsPosSection (L.pullback f) (pullbackSection f φ) :=
  ⟨hφ.isSection.pullback f, fun i ⟨x, hx⟩ ↦ by
    rw [pullbackSection_apply]
    exact hφ.pos i ⟨f x, hx⟩⟩

end PositiveSections

section PositiveCocycleIsomorphisms

variable {I X Y : Type*}

/-- Mixin class asserting that a cocycle isomorphism $\alpha : \mathcal{L}_1 \to \mathcal{L}_2$
between real rank-one transition cocycles on a topological space $X$ relative to an open cover $U$
has locally constant, strictly positive chartwise scaling factors
$(\alpha_i(x) : \mathbb{R}) > 0$ on $U_i$. -/
class IsPositiveCocycleIso [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U ℝ} (α : RankOneCocycleIso L₁ L₂) : Prop extends
    IsLocallyConstantIso α where
  /-- Every chart scaling factor satisfies $(\alpha_i(x) : \mathbb{R}) > 0$ on $U_i$. -/
  scale_pos : ∀ (i : I) (x : ↥(U i)), 0 < (α.scale i x : ℝ)

/-- A real cocycle isomorphism on a topological space $X$ satisfies `IsPositiveCocycleIso` if
and only if it is locally constant and has strictly positive scaling factors. -/
@[grind =] lemma isPositiveCocycleIso_iff [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U ℝ}
    (α : RankOneCocycleIso L₁ L₂) :
    IsPositiveCocycleIso α ↔
      IsLocallyConstantIso α ∧ ∀ (i : I) (x : ↥(U i)), 0 < (α.scale i x : ℝ) :=
  ⟨fun h ↦ ⟨h.toIsLocallyConstantIso, h.scale_pos⟩,
   fun ⟨h₁, h₂⟩ ↦ { toIsLocallyConstantIso := h₁, scale_pos := h₂ }⟩

/-- Every positive real cocycle isomorphism on $X$ has locally constant chartwise scaling maps. -/
lemma IsPositiveCocycleIso.isLocallyConstantIso [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U ℝ}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsPositiveCocycleIso α) : IsLocallyConstantIso α :=
  hα.toIsLocallyConstantIso

namespace RankOneCocycleIso

/-- The identity cocycle isomorphism `RankOneCocycleIso.refl` on a real rank-one cocycle is
positive. -/
instance instIsPositiveCocycleIsoRefl [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℝ) : IsPositiveCocycleIso (refl L) where
  scale_pos _ _ := by
    rw [refl_scale, Units.val_one]
    exact zero_lt_one

/-- The identity cocycle isomorphism `RankOneCocycleIso.refl` on a real rank-one cocycle satisfies
`IsPositiveCocycleIso`. -/
lemma isPositiveCocycleIso_refl [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℝ) : IsPositiveCocycleIso (refl L) := inferInstance

/-- Inverting a positive real cocycle isomorphism preserves `IsPositiveCocycleIso`. -/
instance instIsPositiveCocycleIsoSymm [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U ℝ} (α : RankOneCocycleIso L₁ L₂) [hα : IsPositiveCocycleIso α] :
    IsPositiveCocycleIso α.symm where
  scale_pos i x := by
    simpa only [symm_scale, Units.val_inv_eq_inv_val] using inv_pos.mpr (hα.scale_pos i x)

/-- Composing two positive real cocycle isomorphisms preserves `IsPositiveCocycleIso`. -/
instance instIsPositiveCocycleIsoTrans [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ L₃ : RankOneCocycle U ℝ} (α : RankOneCocycleIso L₁ L₂) (β : RankOneCocycleIso L₂ L₃)
    [hα : IsPositiveCocycleIso α] [hβ : IsPositiveCocycleIso β] :
    IsPositiveCocycleIso (α.trans β) where
  scale_pos i x := by
    rw [trans_scale, Units.val_mul]
    exact mul_pos (hβ.scale_pos i x) (hα.scale_pos i x)

end RankOneCocycleIso

/-- The inverse of a positive real cocycle isomorphism is positive. -/
lemma IsPositiveCocycleIso.symm [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U ℝ} {α : RankOneCocycleIso L₁ L₂}
    (hα : IsPositiveCocycleIso α) : IsPositiveCocycleIso α.symm :=
  { toIsLocallyConstantIso := hα.isLocallyConstantIso.symm
    scale_pos := fun i x ↦ by
      simpa only [RankOneCocycleIso.symm_scale, Units.val_inv_eq_inv_val] using
        inv_pos.mpr (hα.scale_pos i x) }

/-- Inversion preserves `IsPositiveCocycleIso` in both directions. -/
lemma isPositiveCocycleIso_symm_iff [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ : RankOneCocycle U ℝ} (α : RankOneCocycleIso L₁ L₂) :
    IsPositiveCocycleIso α.symm ↔ IsPositiveCocycleIso α :=
  ⟨fun h ↦ α.symm_symm ▸ h.symm, fun h ↦ h.symm⟩

/-- The composition of two positive real cocycle isomorphisms is positive. -/
lemma IsPositiveCocycleIso.trans [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L₁ L₂ L₃ : RankOneCocycle U ℝ} {α : RankOneCocycleIso L₁ L₂} {β : RankOneCocycleIso L₂ L₃}
    (hα : IsPositiveCocycleIso α) (hβ : IsPositiveCocycleIso β) :
    IsPositiveCocycleIso (α.trans β) :=
  { toIsLocallyConstantIso := hα.isLocallyConstantIso.trans hβ.isLocallyConstantIso
    scale_pos := fun i x ↦ by
      rw [RankOneCocycleIso.trans_scale, Units.val_mul]
      exact mul_pos (hβ.scale_pos i x) (hα.scale_pos i x) }

/-- Pulling back a positive real cocycle isomorphism along a continuous map $f : C(X, Y)$ yields a
positive real cocycle isomorphism on $X$. -/
lemma IsPositiveCocycleIso.pullback [TopologicalSpace X] [TopologicalSpace Y]
    {V : I → TopologicalSpace.Opens Y} {L₁ L₂ : RankOneCocycle V ℝ} (f : C(X, Y))
    {α : RankOneCocycleIso L₁ L₂} (hα : IsPositiveCocycleIso α) :
    IsPositiveCocycleIso (α.pullback f) :=
  { toIsLocallyConstantIso := hα.isLocallyConstantIso.pullback f
    scale_pos := fun i ⟨x, hx⟩ ↦ by
      rw [RankOneCocycleIso.pullback_scale]
      exact hα.scale_pos i ⟨f x, hx⟩ }

/-- Transport along a positive real cocycle isomorphism maps non-negative local sections on
$W \subseteq X$ to non-negative local sections on $W$. -/
lemma IsPositiveCocycleIso.map_nonnegSectionOn [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U ℝ}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsPositiveCocycleIso α) {W : Set X}
    {φ : ∀ i : I, ↥(U i) → ℝ} (hφ : IsNonnegSectionOn L₁ W φ) :
    IsNonnegSectionOn L₂ W (α.mapSection φ) :=
  ⟨α.map_sectionOn hφ.isSectionOn, fun i x hx hi ↦ by
    rw [RankOneCocycleIso.mapSection_apply]
    exact mul_nonneg (hα.scale_pos i ⟨x, hi⟩).le (hφ.nonneg i hx hi)⟩

/-- Transport along a positive real cocycle isomorphism preserves non-negative local sections on
$W \subseteq X$ in both directions. -/
lemma IsPositiveCocycleIso.isNonnegSectionOn_mapSection_iff [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U ℝ}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsPositiveCocycleIso α) {W : Set X}
    {φ : ∀ i : I, ↥(U i) → ℝ} :
    IsNonnegSectionOn L₂ W (α.mapSection φ) ↔ IsNonnegSectionOn L₁ W φ :=
  ⟨fun h ↦ α.symm_mapSection φ ▸ hα.symm.map_nonnegSectionOn h, hα.map_nonnegSectionOn⟩

/-- Transport along a positive real cocycle isomorphism maps strictly positive local sections on
$W \subseteq X$ to strictly positive local sections on $W$. -/
lemma IsPositiveCocycleIso.map_posSectionOn [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U ℝ}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsPositiveCocycleIso α) {W : Set X}
    {φ : ∀ i : I, ↥(U i) → ℝ} (hφ : IsPosSectionOn L₁ W φ) :
    IsPosSectionOn L₂ W (α.mapSection φ) :=
  ⟨α.map_sectionOn hφ.isSectionOn, fun i x hx hi ↦ by
    rw [RankOneCocycleIso.mapSection_apply]
    exact mul_pos (hα.scale_pos i ⟨x, hi⟩) (hφ.pos i hx hi)⟩

/-- Transport along a positive real cocycle isomorphism preserves strictly positive local sections
on $W \subseteq X$ in both directions. -/
lemma IsPositiveCocycleIso.isPosSectionOn_mapSection_iff [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U ℝ}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsPositiveCocycleIso α) {W : Set X}
    {φ : ∀ i : I, ↥(U i) → ℝ} :
    IsPosSectionOn L₂ W (α.mapSection φ) ↔ IsPosSectionOn L₁ W φ :=
  ⟨fun h ↦ α.symm_mapSection φ ▸ hα.symm.map_posSectionOn h, hα.map_posSectionOn⟩

/-- Transport along a positive real cocycle isomorphism maps non-negative global sections on $X$ to
non-negative global sections on $X$. -/
lemma IsPositiveCocycleIso.map_nonnegSection [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U ℝ}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsPositiveCocycleIso α) {φ : ∀ i : I, ↥(U i) → ℝ}
    (hφ : IsNonnegSection L₁ φ) : IsNonnegSection L₂ (α.mapSection φ) :=
  ⟨α.map_section hφ.isSection, fun i x ↦ by
    rw [RankOneCocycleIso.mapSection_apply]
    exact mul_nonneg (hα.scale_pos i x).le (hφ.nonneg i x)⟩

/-- Transport along a positive real cocycle isomorphism preserves non-negative global sections on
$X$ in both directions. -/
lemma IsPositiveCocycleIso.isNonnegSection_mapSection_iff [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U ℝ}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsPositiveCocycleIso α) {φ : ∀ i : I, ↥(U i) → ℝ} :
    IsNonnegSection L₂ (α.mapSection φ) ↔ IsNonnegSection L₁ φ :=
  ⟨fun h ↦ α.symm_mapSection φ ▸ hα.symm.map_nonnegSection h, hα.map_nonnegSection⟩

/-- Transport along a positive real cocycle isomorphism maps strictly positive global sections on
$X$ to strictly positive global sections on $X$. -/
lemma IsPositiveCocycleIso.map_posSection [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U ℝ}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsPositiveCocycleIso α) {φ : ∀ i : I, ↥(U i) → ℝ}
    (hφ : IsPosSection L₁ φ) : IsPosSection L₂ (α.mapSection φ) :=
  ⟨α.map_section hφ.isSection, fun i x ↦ by
    rw [RankOneCocycleIso.mapSection_apply]
    exact mul_pos (hα.scale_pos i x) (hφ.pos i x)⟩

/-- Transport along a positive real cocycle isomorphism preserves strictly positive global sections
on $X$ in both directions. -/
lemma IsPositiveCocycleIso.isPosSection_mapSection_iff [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L₁ L₂ : RankOneCocycle U ℝ}
    {α : RankOneCocycleIso L₁ L₂} (hα : IsPositiveCocycleIso α) {φ : ∀ i : I, ↥(U i) → ℝ} :
    IsPosSection L₂ (α.mapSection φ) ↔ IsPosSection L₁ φ :=
  ⟨fun h ↦ α.symm_mapSection φ ▸ hα.symm.map_posSection h, hα.map_posSection⟩

end PositiveCocycleIsomorphisms

section SeminormSection

variable {I X Y E : Type*} [SeminormedAddCommGroup E]

/-- For a seminormed additive commutative group $E$, `absSection` sends a chart-domain family
$\varphi : \forall i, U_i \to E$ to its pointwise norm family $|\varphi|_i(x) = \|\varphi_i(x)\|$.
-/
def absSection [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (φ : ∀ i : I, ↥(U i) → E) : ∀ i : I, ↥(U i) → ℝ :=
  fun i x ↦ ‖φ i x‖

/-- Definitional unfolding of `absSection` as the pointwise norm family
$(i, x) \mapsto \|\varphi_i(x)\|$. -/
lemma absSection_def [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (φ : ∀ i : I, ↥(U i) → E) :
    absSection φ = fun i x ↦ ‖φ i x‖ := by rfl

/-- Evaluating `absSection` at chart $i$ and point $x \in U_i$ gives $\|\varphi_i(x)\|$. -/
@[simp, grind =] lemma absSection_apply [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (φ : ∀ i : I, ↥(U i) → E) (i : I) (x : ↥(U i)) :
    absSection φ i x = ‖φ i x‖ := by rfl

/-- The pointwise norm family of the zero chart-domain family is zero. -/
@[simp, grind =] lemma absSection_zero [TopologicalSpace X] {U : I → TopologicalSpace.Opens X} :
    absSection (0 : ∀ i : I, ↥(U i) → E) = 0 := by
  ext i x
  simp only [absSection_apply, Pi.zero_apply, norm_zero]

/-- Negating a chart-domain family leaves its pointwise norm family `absSection` unchanged. -/
@[simp, grind =] lemma absSection_neg [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (φ : ∀ i : I, ↥(U i) → E) : absSection (-φ) = absSection φ := by
  ext i x
  simp only [absSection_apply, Pi.neg_apply, norm_neg]

/-- Pointwise triangle inequality $|\varphi + \varphi'|_i(x) \le |\varphi|_i(x) + |\varphi'|_i(x)$
for `absSection` over a seminormed additive commutative group $E$. -/
lemma absSection_add_le [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (φ φ' : ∀ i : I, ↥(U i) → E) (i : I) (x : ↥(U i)) :
    absSection (φ + φ') i x ≤ absSection φ i x + absSection φ' i x :=
  norm_add_le (φ i x) (φ' i x)

/-- Taking `absSection` commutes with `pullbackSection` along any continuous map $f : C(X, Y)$. -/
lemma absSection_pullbackSection [TopologicalSpace X] [TopologicalSpace Y]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) (φ : ∀ i : I, ↥(V i) → E) :
    absSection (pullbackSection f φ) = pullbackSection f (absSection φ) := by
  ext i x
  simp only [absSection_apply, pullbackSection_apply]

end SeminormSection

section NormPushout

variable {I X Y : Type*}

/-- Over a normed additive commutative group $E$ on a topological space $X$, the global support
`sectionSupport` of $|\varphi|$ coincides with that of $\varphi$. -/
@[simp, grind =] lemma sectionSupport_absSection [TopologicalSpace X] {E : Type*}
    [NormedAddCommGroup E] {U : I → TopologicalSpace.Opens X} (φ : ∀ i : I, ↥(U i) → E) :
    sectionSupport U (absSection φ) = sectionSupport U φ := by
  ext x
  simp only [mem_sectionSupport, absSection_apply, ne_eq, norm_eq_zero]

namespace RankOneCocycle

/-- For a complex rank-one transition cocycle $\mathcal{L}$ on $X$, `RankOneCocycle.absReal` is its
norm real push-out $|\mathcal{L}|_{\mathbb{R}}$ along `complexNormUnitsHom`, with transitions
$\|(g_{ij}(x) : \mathbb{C})\|$. -/
noncomputable def absReal [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℂ) : RankOneCocycle U ℝ :=
  L.mapUnits complexNormUnitsHom

/-- Definitional unfolding of `RankOneCocycle.absReal` as the unit push-out along
`complexNormUnitsHom`. -/
lemma absReal_def [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℂ) :
    L.absReal = L.mapUnits complexNormUnitsHom := by rfl

/-- The real-coerced chart transition of `RankOneCocycle.absReal` at $(i, j, x)$ equals
$\|(g_{ij}(x) : \mathbb{C})\|$. -/
@[simp, grind =] lemma coe_absReal_transition [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} (L : RankOneCocycle U ℂ) (i j : I)
    (x : ↥(U i ⊓ U j)) :
    ((L.absReal.transition i j x : ℝˣ) : ℝ) = ‖(L.transition i j x : ℂ)‖ := by
  rw [absReal_def, mapUnits_transition, coe_complexNormUnitsHom_apply]

/-- For any locally constant complex rank-one cocycle $\mathcal{L}$ on a topological space $X$, its
norm real push-out $|\mathcal{L}|_{\mathbb{R}}$ is a positive real rank-one cocycle. -/
instance instIsPositiveCocycleAbsReal [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℂ) [IsLocallyConstantCocycle L] : IsPositiveCocycle L.absReal where
  toIsLocallyConstantCocycle :=
    inferInstanceAs (IsLocallyConstantCocycle (L.mapUnits complexNormUnitsHom))
  transition_pos i j x := by
    rw [absReal_def, mapUnits_transition]
    exact complexNormUnitsHom_pos (L.transition i j x)

/-- The norm real push-out of the trivial complex cocycle $\underline{\mathbb{C}}$ relative to $U$
is the trivial real cocycle $\underline{\mathbb{R}}$. -/
@[simp, grind =] lemma absReal_trivial [TopologicalSpace X]
    (U : I → TopologicalSpace.Opens X) (hU : ⨆ i, U i = ⊤) :
    (trivial U ℂ hU).absReal = trivial U ℝ hU :=
  mapUnits_trivial hU complexNormUnitsHom

/-- The norm real push-out `RankOneCocycle.absReal` distributes over tensor products of complex
rank-one transition cocycles. -/
@[simp, grind =] lemma absReal_tensor [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L₁ L₂ : RankOneCocycle U ℂ) :
    (L₁.tensor L₂).absReal = L₁.absReal.tensor L₂.absReal :=
  mapUnits_tensor complexNormUnitsHom L₁ L₂

/-- The norm real push-out `RankOneCocycle.absReal` commutes with duals of complex rank-one
transition cocycles. -/
@[simp, grind =] lemma absReal_inv [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (L : RankOneCocycle U ℂ) :
    L.inv.absReal = L.absReal.inv :=
  mapUnits_inv complexNormUnitsHom L

/-- Base pullback along $f : C(X, Y)$ commutes with the norm real push-out
`RankOneCocycle.absReal`. -/
lemma absReal_pullback [TopologicalSpace X] [TopologicalSpace Y]
    {V : I → TopologicalSpace.Opens Y} (f : C(X, Y)) (L : RankOneCocycle V ℂ) :
    L.absReal.pullback f = (L.pullback f).absReal :=
  pullback_mapUnits f complexNormUnitsHom L

end RankOneCocycle

/-- For any locally constant complex rank-one cocycle $\mathcal{L}$ on a topological space $X$, its
norm real push-out $|\mathcal{L}|_{\mathbb{R}}$ satisfies `IsPositiveCocycle`. -/
lemma IsPositiveCocycle.absReal [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℂ} (hL : IsLocallyConstantCocycle L) : IsPositiveCocycle L.absReal :=
  { toIsLocallyConstantCocycle := hL.mapUnits complexNormUnitsHom
    transition_pos := fun i j x ↦ by
      rw [RankOneCocycle.absReal_def, RankOneCocycle.mapUnits_transition]
      exact complexNormUnitsHom_pos (L.transition i j x) }

/-- Taking `absSection` maps global sections of a complex rank-one cocycle $\mathcal{L}$ to global
sections of $|\mathcal{L}|_{\mathbb{R}}$. -/
lemma IsSection.absReal_absSection [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℂ} {φ : ∀ i : I, ↥(U i) → ℂ} (hφ : IsSection L φ) :
    IsSection L.absReal (absSection φ) := by
  rw [isSection_iff] at hφ ⊢
  intro i j x hi hj
  simp only [absSection_apply, hφ i j x hi hj, norm_mul, RankOneCocycle.coe_absReal_transition]

/-- Taking `absSection` maps locally constant global sections of a complex rank-one cocycle
$\mathcal{L}$ to locally constant global sections of $|\mathcal{L}|_{\mathbb{R}}$. -/
lemma IsLocallyConstantSection.absReal_absSection [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U ℂ} {φ : ∀ i : I, ↥(U i) → ℂ}
    (hφ : IsLocallyConstantSection L φ) :
    IsLocallyConstantSection L.absReal (absSection φ) :=
  (isLocallyConstantSection_iff L.absReal _).mpr
    ⟨hφ.isSection.absReal_absSection, fun i ↦ (hφ.isLocallyConstant i).comp (norm : ℂ → ℝ)⟩

/-- Taking `absSection` maps compactly supported locally constant sections of a complex rank-one
cocycle $\mathcal{L}$ to compactly supported locally constant sections of
$|\mathcal{L}|_{\mathbb{R}}$. -/
lemma IsCompactlySupportedLocallyConstantSection.absReal_absSection [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U ℂ} {φ : ∀ i : I, ↥(U i) → ℂ}
    (hφ : IsCompactlySupportedLocallyConstantSection L φ) :
    IsCompactlySupportedLocallyConstantSection L.absReal (absSection φ) :=
  (isCompactlySupportedLocallyConstantSection_iff L.absReal _).mpr
    ⟨hφ.isLocallyConstantSection.absReal_absSection,
      by simpa only [sectionSupport_absSection] using hφ.isCompact_closure_sectionSupport⟩

/-- For any global section $\varphi$ of a complex rank-one cocycle $\mathcal{L}$, `absSection` is a
non-negative global section of $|\mathcal{L}|_{\mathbb{R}}$. -/
lemma absSection_nonneg [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    {L : RankOneCocycle U ℂ} {φ : ∀ i : I, ↥(U i) → ℂ} (hφ : IsSection L φ) :
    IsNonnegSection L.absReal (absSection φ) :=
  ⟨hφ.absReal_absSection, fun i x ↦ norm_nonneg (φ i x)⟩

/-- Taking `absSection` maps global sections of a positive real rank-one cocycle $\mathcal{L}$ to
global sections of $\mathcal{L}$. -/
lemma IsPositiveCocycle.isSection_absSection [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U ℝ} (hL : IsPositiveCocycle L)
    {φ : ∀ i : I, ↥(U i) → ℝ} (hφ : IsSection L φ) : IsSection L (absSection φ) := by
  rw [isSection_iff] at hφ ⊢
  intro i j x hi hj
  simp only [absSection_apply, hφ i j x hi hj, norm_mul,
    Real.norm_of_nonneg (hL.transition_pos i j ⟨x, hi, hj⟩).le]

/-- Taking `absSection` maps global sections of a positive real rank-one cocycle $\mathcal{L}$ to
non-negative global sections of $\mathcal{L}$. -/
lemma IsPositiveCocycle.isNonnegSection_absSection [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U ℝ} (hL : IsPositiveCocycle L)
    {φ : ∀ i : I, ↥(U i) → ℝ} (hφ : IsSection L φ) : IsNonnegSection L (absSection φ) :=
  ⟨hL.isSection_absSection hφ, fun i x ↦ norm_nonneg (φ i x)⟩

/-- Taking `absSection` maps locally constant global sections of a positive real rank-one cocycle
$\mathcal{L}$ to locally constant global sections of $\mathcal{L}$. -/
lemma IsPositiveCocycle.isLocallyConstantSection_absSection [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U ℝ} (hL : IsPositiveCocycle L)
    {φ : ∀ i : I, ↥(U i) → ℝ} (hφ : IsLocallyConstantSection L φ) :
    IsLocallyConstantSection L (absSection φ) :=
  (isLocallyConstantSection_iff L _).mpr
    ⟨hL.isSection_absSection hφ.isSection, fun i ↦ (hφ.isLocallyConstant i).comp (norm : ℝ → ℝ)⟩

/-- Taking `absSection` maps compactly supported locally constant sections of a positive real
rank-one cocycle $\mathcal{L}$ to compactly supported locally constant sections of $\mathcal{L}$.
-/
lemma IsPositiveCocycle.isCompactlySupportedLocallyConstantSection_absSection [TopologicalSpace X]
    {U : I → TopologicalSpace.Opens X} {L : RankOneCocycle U ℝ} (hL : IsPositiveCocycle L)
    {φ : ∀ i : I, ↥(U i) → ℝ} (hφ : IsCompactlySupportedLocallyConstantSection L φ) :
    IsCompactlySupportedLocallyConstantSection L (absSection φ) :=
  (isCompactlySupportedLocallyConstantSection_iff L _).mpr
    ⟨hL.isLocallyConstantSection_absSection hφ.isLocallyConstantSection,
      by simpa only [sectionSupport_absSection] using hφ.isCompact_closure_sectionSupport⟩

/-- Pointwise multiplication by a complex scalar function $f : X \to \mathbb{C}$ scales
`absSection` by $\|f(x)\|$ on each chart $U_i$. -/
lemma absSection_smul [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (f : X → ℂ) (φ : ∀ i : I, ↥(U i) → ℂ) (i : I) (x : ↥(U i)) :
    absSection (fun j y ↦ f y.val * φ j y) i x = ‖f x.val‖ * absSection φ i x :=
  norm_mul (f x.val) (φ i x)

/-- Pointwise norm `absSection` distributes over pointwise multiplication of complex chart-domain
families. -/
@[simp, grind =] lemma absSection_mul [TopologicalSpace X] {U : I → TopologicalSpace.Opens X}
    (φ₁ φ₂ : ∀ i : I, ↥(U i) → ℂ) :
    absSection (φ₁ * φ₂) = absSection φ₁ * absSection φ₂ := by
  ext i x
  exact norm_mul (φ₁ i x) (φ₂ i x)

end NormPushout

section NonVacuityWitnesses

namespace RankOneCocycle

/-- `intUnitIntervalTorsor` is a positive real rank-one cocycle on $\mathbb{Z} \times [0, 1]$. -/
instance instIsPositiveCocycleIntUnitIntervalTorsor :
    IsPositiveCocycle intUnitIntervalTorsor where
  transition_pos i j p := by
    simp only [intUnitIntervalTorsor_transition_eq, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    exact zpow_pos two_pos _

end RankOneCocycle

/-- `intUnitIntervalTorsor` satisfies `IsPositiveCocycle` on $\mathbb{Z} \times [0, 1]$. -/
lemma isPositiveCocycle_intUnitIntervalTorsor :
    IsPositiveCocycle intUnitIntervalTorsor := inferInstance

namespace RankOneCocycleIso

/-- `witnessRankOneCocycleIso` is a positive real cocycle isomorphism from
$\underline{\mathbb{R}}$ to `intUnitIntervalTorsor` on $\mathbb{Z} \times [0, 1]$. -/
instance instIsPositiveCocycleIsoWitness : IsPositiveCocycleIso witnessRankOneCocycleIso where
  scale_pos i p := by
    simp only [witnessRankOneCocycleIso_scale_eq, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    exact zpow_pos two_pos _

end RankOneCocycleIso

private lemma isPositiveCocycleIso_witness : IsPositiveCocycleIso witnessRankOneCocycleIso :=
  inferInstance

/-- `witnessLocallyConstantSection` is a strictly positive global section of
`intUnitIntervalTorsor` on $\mathbb{Z} \times [0, 1]$. -/
lemma isPosSection_witnessLocallyConstantSection :
    IsPosSection intUnitIntervalTorsor witnessLocallyConstantSection :=
  ⟨isSection_witnessLocallyConstantSection, fun i p ↦ by
    rw [witnessLocallyConstantSection_apply]
    exact zpow_pos two_pos _⟩

/-- `witnessLocallyConstantSection` is a non-negative global section of `intUnitIntervalTorsor`
on $\mathbb{Z} \times [0, 1]$. -/
lemma isNonnegSection_witnessLocallyConstantSection :
    IsNonnegSection intUnitIntervalTorsor witnessLocallyConstantSection :=
  isPosSection_witnessLocallyConstantSection.isNonnegSection

/-- `witnessLocallyConstantSection` is a strictly positive local section of
`intUnitIntervalTorsor` on the nontrivial compact clopen component $\{0\} \times [0, 1]$. -/
lemma isPosSectionOn_witnessLocallyConstantSection :
    IsPosSectionOn intUnitIntervalTorsor zeroUnitIntervalComponent witnessLocallyConstantSection :=
  isPosSection_witnessLocallyConstantSection.isPosSectionOn zeroUnitIntervalComponent

/-- `witnessLocallyConstantSection` is a non-negative local section of `intUnitIntervalTorsor` on
the nontrivial compact clopen component $\{0\} \times [0, 1]$. -/
lemma isNonnegSectionOn_witnessLocallyConstantSection :
    IsNonnegSectionOn intUnitIntervalTorsor zeroUnitIntervalComponent
      witnessLocallyConstantSection :=
  isPosSectionOn_witnessLocallyConstantSection.isNonnegSectionOn

/-- Non-vacuity witness for `IsPositiveCocycle` on $\mathbb{Z} \times [0, 1]$ with a spatially
varying non-identically-$1$ transition cocycle. -/
lemma exists_isPositiveCocycle_nontrivial :
    ∃ L : RankOneCocycle intUnitIntervalCover ℝ,
      (L.transition 1 0 ⟨intUnitIntervalBase, trivial, trivial⟩ : ℝ) ≠ 1 ∧
      (L.transition 1 0 ⟨intUnitIntervalBase, trivial, trivial⟩ : ℝ) ≠
        (L.transition 1 0 ⟨intUnitIntervalShift, trivial, trivial⟩ : ℝ) ∧
      IsPositiveCocycle L :=
  ⟨intUnitIntervalTorsor, intUnitIntervalTorsor_transition_ne_one,
    intUnitIntervalTorsor_transition_ne_shift, isPositiveCocycle_intUnitIntervalTorsor⟩

/-- Non-tautology witness for `IsPositiveCocycle` on $\mathbb{Z} \times [0, 1]$ via the locally
constant sign-alternating transition cocycle $g_{ij}(n, t) = (-1)^{i - j}$. -/
lemma exists_not_isPositiveCocycle :
    ∃ L : RankOneCocycle intUnitIntervalCover ℝ,
      IsLocallyConstantCocycle L ∧ ¬ IsPositiveCocycle L := by
  refine ⟨{
    cover' := iSup_intUnitIntervalCover
    transition := fun i j _ ↦ (-1 : ℝˣ) ^ (i - j)
    transition_self' := fun _ _ ↦ by simp only [sub_self, zpow_zero]
    transition_mul' := fun i j k _ _ _ _ ↦ by rw [← zpow_add, sub_add_sub_cancel]
  }, ⟨fun i j ↦ by
    simpa only [RankOneCocycle.mk_transition, Function.const_def] using
      IsLocallyConstant.const (((-1 : ℝˣ) ^ (i - j) : ℝˣ) : ℝ)⟩, fun h ↦ ?_⟩
  have hpos := h.transition_pos 1 0 ⟨intUnitIntervalBase, trivial, trivial⟩
  norm_num at hpos

/-- Non-vacuity witness for `IsNonnegSectionOn` on $\{0\} \times [0, 1]$ with a nonzero section. -/
lemma exists_isNonnegSectionOn_ne_zero :
    ∃ φ : ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ,
      φ ≠ 0 ∧ IsNonnegSectionOn intUnitIntervalTorsor zeroUnitIntervalComponent φ :=
  ⟨witnessLocallyConstantSection, witnessLocallyConstantSection_ne_zero,
    isNonnegSectionOn_witnessLocallyConstantSection⟩

/-- Non-tautology witness separating `IsNonnegSectionOn` from `IsSectionOn` on
$\{0\} \times [0, 1]$ via the constant negative section $\varphi_i(n, t) = -1$ of
$\underline{\mathbb{R}}$. -/
lemma exists_not_isNonnegSectionOn :
    ∃ φ : ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ,
      IsSectionOn (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover)
        zeroUnitIntervalComponent φ ∧
      ¬ IsNonnegSectionOn
          (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover)
          zeroUnitIntervalComponent φ := by
  refine ⟨fun _ _ ↦ -1, (isSectionOn_iff _ _ _).mpr fun _ _ _ _ _ _ ↦ by
    simp only [RankOneCocycle.trivial_transition, Units.val_one, one_mul], fun h ↦ ?_⟩
  have hge := h.nonneg 0 intUnitIntervalBase_mem_zeroUnitIntervalComponent trivial
  norm_num at hge

/-- Non-vacuity witness for `IsPosSectionOn` on $\{0\} \times [0, 1]$ with a nonzero section. -/
lemma exists_isPosSectionOn_ne_zero :
    ∃ φ : ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ,
      φ ≠ 0 ∧ IsPosSectionOn intUnitIntervalTorsor zeroUnitIntervalComponent φ :=
  ⟨witnessLocallyConstantSection, witnessLocallyConstantSection_ne_zero,
    isPosSectionOn_witnessLocallyConstantSection⟩

/-- Non-tautology witness separating `IsPosSectionOn` from `IsNonnegSectionOn` on
$\{0\} \times [0, 1]$ via the zero section $\varphi_i(n, t) = 0$ of $\underline{\mathbb{R}}$. -/
lemma exists_not_isPosSectionOn :
    ∃ φ : ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ,
      IsNonnegSectionOn (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover)
        zeroUnitIntervalComponent φ ∧
      ¬ IsPosSectionOn (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover)
        zeroUnitIntervalComponent φ := by
  refine ⟨fun _ _ ↦ 0, ⟨(isSectionOn_iff _ _ _).mpr fun _ _ _ _ _ _ ↦ by
    simp only [RankOneCocycle.trivial_transition, Units.val_one, mul_zero],
    fun _ _ _ _ ↦ le_rfl⟩, fun h ↦ ?_⟩
  have hpos := h.pos 0 intUnitIntervalBase_mem_zeroUnitIntervalComponent trivial
  norm_num at hpos

/-- Non-vacuity witness for `IsNonnegSection` on $\mathbb{Z} \times [0, 1]$ with a nonzero section.
-/
lemma exists_isNonnegSection_ne_zero :
    ∃ φ : ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ,
      φ ≠ 0 ∧ IsNonnegSection intUnitIntervalTorsor φ :=
  ⟨witnessLocallyConstantSection, witnessLocallyConstantSection_ne_zero,
    isNonnegSection_witnessLocallyConstantSection⟩

/-- Non-tautology witness separating `IsNonnegSection` from `IsSection` on
$\mathbb{Z} \times [0, 1]$ via the constant negative section $\varphi_i(n, t) = -1$ of
$\underline{\mathbb{R}}$. -/
lemma exists_not_isNonnegSection :
    ∃ φ : ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ,
      IsSection (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover) φ ∧
      ¬ IsNonnegSection (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover)
          φ := by
  refine ⟨fun _ _ ↦ -1, (isSection_iff _ _).mpr fun _ _ _ _ _ ↦ by
    simp only [RankOneCocycle.trivial_transition, Units.val_one, one_mul], fun h ↦ ?_⟩
  have hge := h.nonneg 0 ⟨intUnitIntervalBase, trivial⟩
  norm_num at hge

/-- Non-vacuity witness for `IsPosSection` on $\mathbb{Z} \times [0, 1]$ with a nonzero section. -/
lemma exists_isPosSection_ne_zero :
    ∃ φ : ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ,
      φ ≠ 0 ∧ IsPosSection intUnitIntervalTorsor φ :=
  ⟨witnessLocallyConstantSection, witnessLocallyConstantSection_ne_zero,
    isPosSection_witnessLocallyConstantSection⟩

/-- Non-tautology witness separating `IsPosSection` from `IsNonnegSection` on
$\mathbb{Z} \times [0, 1]$ via the zero section $\varphi_i(n, t) = 0$ of $\underline{\mathbb{R}}$.
-/
lemma exists_not_isPosSection :
    ∃ φ : ∀ i : ℤ, ↥(intUnitIntervalCover i) → ℝ,
      IsNonnegSection (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover)
        φ ∧
      ¬ IsPosSection (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover)
          φ := by
  refine ⟨fun _ _ ↦ 0, ⟨(isSection_iff _ _).mpr fun _ _ _ _ _ ↦ by
    simp only [RankOneCocycle.trivial_transition, Units.val_one, mul_zero],
    fun _ _ ↦ le_rfl⟩, fun h ↦ ?_⟩
  have hpos := h.pos 0 ⟨intUnitIntervalBase, trivial⟩
  norm_num at hpos

/-- Non-vacuity witness for `IsPositiveCocycleIso` on $\mathbb{Z} \times [0, 1]$ with a
non-identically-$1$ scaling factor. -/
lemma exists_isPositiveCocycleIso_nontrivial :
    ∃ α : RankOneCocycleIso
        (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover)
        intUnitIntervalTorsor,
      (α.scale 1 ⟨intUnitIntervalBase, trivial⟩ : ℝ) ≠ 1 ∧ IsPositiveCocycleIso α :=
  ⟨witnessRankOneCocycleIso, witnessRankOneCocycleIso_scale_ne_one, isPositiveCocycleIso_witness⟩

/-- Non-tautology witness separating `IsPositiveCocycleIso` from `IsLocallyConstantIso` on
$\mathbb{Z} \times [0, 1]$ via the locally constant cocycle automorphism $\alpha_i(n, t) = -1$ of
$\underline{\mathbb{R}}$. -/
lemma exists_not_isPositiveCocycleIso :
    ∃ α : RankOneCocycleIso
        (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover)
        (RankOneCocycle.trivial intUnitIntervalCover ℝ iSup_intUnitIntervalCover),
      IsLocallyConstantIso α ∧ ¬ IsPositiveCocycleIso α := by
  refine ⟨{
    scale := fun _ _ ↦ -1
    scale_mul_transition' := fun _ _ _ _ _ ↦ by
      simp only [RankOneCocycle.trivial_transition, mul_one, one_mul]
  }, ⟨fun _ ↦ by
    simpa only [RankOneCocycleIso.mk_scale, Function.const_def] using
      IsLocallyConstant.const ((-1 : ℝˣ) : ℝ)⟩, fun h ↦ ?_⟩
  have hpos := h.scale_pos 0 ⟨intUnitIntervalBase, trivial⟩
  norm_num at hpos

end NonVacuityWitnesses

end PaperLib.RankOneLocalSystem
