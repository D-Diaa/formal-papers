module

public import PaperLib.AlgebraicTopology.Equivariant.SubgroupTransfer.Basic

/-!
# Compatible Transfer Systems, Maximal Compatibility, and Quotient Inflation

This module develops compatible pairs of additive and multiplicative transfer systems, constructs
the maximal compatible transfer system $\mathrm{M}(\mathcal{O})$ on both meet-semilattices and
subgroup lattices, and establishes Rubin's quotient inflation formula together with the Galois
coinsertion between quotient inflation $p^*\mathcal{O}'$ and $N$-fixed-point restriction
$\mathcal{O}^N$ along a normal subgroup $N \trianglelefteq G$, following Blumberg–Hill, Chan,
and Rubin.

## Main declarations

- `PaperLib.AlgebraicTopology.LatticeTransfer.IsEdgeCompatible`,
  `PaperLib.AlgebraicTopology.LatticeTransfer.IsCompatible`: single-edge compatibility and
  compatible pairs of categorical transfer systems on a meet-semilattice `P`, with reduction to
  `LatticeTransfer.resClosure` and closure under binary joins and arbitrary suprema.
- `PaperLib.AlgebraicTopology.LatticeTransfer.maxCompatible`: the maximal categorical transfer
  system compatible with a given `O : LatticeTransfer P`, together with its universal property,
  singleton generator characterization, explicit elementwise formula, and upward domain saturation.
- `PaperLib.AlgebraicTopology.SubgroupTransfer.IsEdgeCompatible`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.IsCompatible`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.maxCompatible`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.IsMaximallyCompatible`: equivariant single-edge
  compatibility, compatible `G`-transfer system pairs, the maximal compatible `G`-transfer system
  `O.maxCompatible`, uniqueness of maximally compatible partners, explicit elementwise formula, and
  agreement with `LatticeTransfer.maxCompatible` under `SubgroupTransfer.toLatticeTransfer`.
- `PaperLib.AlgebraicTopology.SubgroupTransfer.preimageRel`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.inflate`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.fixedPoints`: preimage transfer relation, quotient
  inflation $p^*\mathcal{O}'$, and $N$-fixed-point restriction $\mathcal{O}^N$ along
  `QuotientGroup.mk' N : G →* G ⧸ N`.
- `PaperLib.AlgebraicTopology.SubgroupTransfer.inflate_eq_comp_res`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.inflate_eq_res`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.inflate_apply_iff`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.gciInflateFixedPoints`: Rubin's inflation closure
  formulas, explicit subgroup characterization of inflated transfers, and the Galois coinsertion
  `inflate N ⊣ fixedPoints N` with left inverse `fixedPoints N (inflate N O') = O'`.

## References

- J. Rubin, *Combinatorial $N_\infty$ operads*, Algebraic & Geometric Topology **21** (2021),
  3513–3568. DOI: `10.2140/agt.2021.21.3513`.
- S. Balchin, D. Barnes, and C. Roitzheim, *$N_\infty$-operads and associahedra*, Pacific
  Journal of Mathematics **315** (2021), 285–304. DOI: `10.2140/pjm.2021.315.285`.
- A. J. Blumberg and M. A. Hill, *Bi-incomplete Tambara functors*, in *Equivariant Topology and
  Derived Algebra*, London Mathematical Society Lecture Note Series **474**, Cambridge University
  Press, 2022, pp. 276–313.
-/

public section

namespace PaperLib.AlgebraicTopology

/-! ### 1. Compatible Pairs and Maximal Compatibility on Meet-Semilattices -/

namespace LatticeTransfer

section Compatibility
variable {P : Type*} [SemilatticeInf P]

/-- Single-edge compatibility of `x → y` with an additive categorical transfer system `Oa`:
`Oa x y` holds and for every `z ≤ y`, `Oa (x ⊓ z) x` implies `Oa z y`. -/
def IsEdgeCompatible (Oa : LatticeTransfer P) (x y : P) : Prop :=
  Oa x y ∧ ∀ ⦃z : P⦄, z ≤ y → Oa (x ⊓ z) x → Oa z y

/-- Definitional unfolding of `LatticeTransfer.IsEdgeCompatible`. -/
theorem isEdgeCompatible_def (Oa : LatticeTransfer P) (x y : P) :
    Oa.IsEdgeCompatible x y = (Oa x y ∧ ∀ ⦃z : P⦄, z ≤ y → Oa (x ⊓ z) x → Oa z y) := by rfl

/-- Any `Oa`-compatible edge `x → y` refines the partial order `x ≤ y`. -/
theorem IsEdgeCompatible.le {Oa : LatticeTransfer P} {x y : P}
    (h : Oa.IsEdgeCompatible x y) : x ≤ y :=
  Oa.le_of_apply h.1

/-- Every reflexive edge `x → x` is compatible with `Oa`. -/
@[simp] theorem isEdgeCompatible_self (Oa : LatticeTransfer P) (x : P) :
    Oa.IsEdgeCompatible x x :=
  ⟨Oa.refl_apply x, fun _ hz hxz ↦ by rwa [inf_eq_right.mpr hz] at hxz⟩

/-- Single-edge compatibility with `Oa` is closed under composition. -/
theorem IsEdgeCompatible.trans {Oa : LatticeTransfer P} {x y z : P}
    (hxy : Oa.IsEdgeCompatible x y) (hyz : Oa.IsEdgeCompatible y z) :
    Oa.IsEdgeCompatible x z := by
  refine ⟨Oa.trans_apply hxy.1 hyz.1, fun w hw hxw ↦ hyz.2 hw (hxy.2 inf_le_left ?_)⟩
  rwa [← inf_assoc, inf_eq_left.mpr hxy.le]

/-- Compatibility of a pair `(Oa, Om)` of categorical transfer systems on `P` (in the sense of
Blumberg–Hill and Chan): `Om ≤ Oa`, and for all `x ≤ y` and `z ≤ y`, `Om x y` and `Oa (x ⊓ z) x`
imply `Oa z y`. -/
def IsCompatible (Oa Om : LatticeTransfer P) : Prop :=
  Om ≤ Oa ∧ ∀ ⦃x z y : P⦄, x ≤ y → z ≤ y → Om x y → Oa (x ⊓ z) x → Oa z y

/-- Definitional unfolding of `LatticeTransfer.IsCompatible`. -/
theorem isCompatible_def (Oa Om : LatticeTransfer P) :
    IsCompatible Oa Om =
      (Om ≤ Oa ∧ ∀ ⦃x z y : P⦄, x ≤ y → z ≤ y → Om x y → Oa (x ⊓ z) x → Oa z y) := by rfl

/-- A pair `(Oa, Om)` is compatible if and only if every arrow in `Om` is `Oa`-compatible. -/
theorem isCompatible_iff_forall_isEdgeCompatible {Oa Om : LatticeTransfer P} :
    IsCompatible Oa Om ↔ ∀ ⦃x y : P⦄, Om x y → Oa.IsEdgeCompatible x y :=
  ⟨fun h _ _ hOm ↦ ⟨h.1 hOm, fun _ hz hxz ↦ h.2 (Om.le_of_apply hOm) hz hOm hxz⟩,
    fun h ↦ ⟨fun _ _ hOm ↦ (h hOm).1, fun _ _ _ _ hz hOm hxz ↦ (h hOm).2 hz hxz⟩⟩

/-- Every categorical transfer system `Om` is compatible with the complete transfer system `⊤`. -/
theorem isCompatible_top_left (Om : LatticeTransfer P) : IsCompatible ⊤ Om :=
  isCompatible_iff_forall_isEdgeCompatible.mpr fun _ _ hOm ↦
    ⟨Om.le_of_apply hOm, fun _ hz _ ↦ hz⟩

/-- The trivial categorical transfer system `⊥` is compatible with every `Oa`. -/
theorem isCompatible_bot_right (Oa : LatticeTransfer P) : IsCompatible Oa ⊥ :=
  isCompatible_iff_forall_isEdgeCompatible.mpr fun x _ hbot ↦ by
    cases hbot; exact Oa.isEdgeCompatible_self x

/-- Compatibility with `Oa` is downward-closed in the multiplicative partner `Om`. -/
theorem IsCompatible.mono_right {Oa Om₁ Om₂ : LatticeTransfer P} (h : Om₁ ≤ Om₂)
    (hc : IsCompatible Oa Om₂) : IsCompatible Oa Om₁ :=
  isCompatible_iff_forall_isEdgeCompatible.mpr fun _ _ h₁ ↦
    isCompatible_iff_forall_isEdgeCompatible.mp hc (h h₁)

/-- For a relation `B` refining `≤`, `(Oa, generate B)` is compatible if and only if every arrow in
`resClosure B` is `Oa`-compatible. -/
theorem isCompatible_generate_iff_resClosure {Oa : LatticeTransfer P} {B : P → P → Prop}
    (hB : ∀ ⦃x y : P⦄, B x y → x ≤ y) :
    IsCompatible Oa (generate B) ↔ ∀ ⦃x y : P⦄, resClosure B x y → Oa.IsEdgeCompatible x y := by
  rw [isCompatible_iff_forall_isEdgeCompatible]
  refine ⟨fun hc _ _ hres ↦ ?_, fun hres x y hgen ↦ ?_⟩
  · rcases (resClosure_apply B _ _).mp hres with ⟨x₀, y₀, hB₀, hy, hEq⟩
    exact hEq ▸ hc ((generate B).res_inf_left (generate_of_le hB₀ (hB hB₀)) hy)
  · rw [generate_apply_iff hB, resClosure_reflClosure, compClosure_apply] at hgen
    induction hgen with
    | single h₀ =>
      rcases (reflClosure_apply _ _ _).mp h₀ with hB₀ | rfl
      · exact hres hB₀
      · exact Oa.isEdgeCompatible_self _
    | tail _ h₂ ih =>
      rcases (reflClosure_apply _ _ _).mp h₂ with hB₂ | hEq
      · exact ih.trans (hres hB₂)
      · exact hEq ▸ ih

/-- Compatibility with `Oa` is preserved under arbitrary suprema in `LatticeTransfer P`. -/
theorem isCompatible_sSup {Oa : LatticeTransfer P} {S : Set (LatticeTransfer P)}
    (hS : ∀ Om ∈ S, IsCompatible Oa Om) : IsCompatible Oa (sSup S) := by
  rw [sSup_eq_generate]
  refine (isCompatible_generate_iff_resClosure fun _ _ ⟨Om, _, h⟩ ↦ Om.le_of_apply h).mpr ?_
  intro x y hres
  rcases (resClosure_apply _ x y).mp hres with ⟨x₀, y₀, ⟨Om, hOmS, hOm⟩, hy, rfl⟩
  exact isCompatible_iff_forall_isEdgeCompatible.mp (hS Om hOmS) (Om.res_inf_left hOm hy)

/-- Compatibility with `Oa` is preserved under binary joins `Om₁ ⊔ Om₂`. -/
theorem IsCompatible.sup {Oa Om₁ Om₂ : LatticeTransfer P}
    (h₁ : IsCompatible Oa Om₁) (h₂ : IsCompatible Oa Om₂) :
    IsCompatible Oa (Om₁ ⊔ Om₂) := by
  rw [sup_eq_generate]
  refine (isCompatible_generate_iff_resClosure
    fun _ _ h ↦ h.elim Om₁.le_of_apply Om₂.le_of_apply).mpr ?_
  intro x y hres
  rcases (resClosure_apply _ x y).mp hres with ⟨x₀, y₀, hOm | hOm, hy, rfl⟩
  · exact isCompatible_iff_forall_isEdgeCompatible.mp h₁ (Om₁.res_inf_left hOm hy)
  · exact isCompatible_iff_forall_isEdgeCompatible.mp h₂ (Om₂.res_inf_left hOm hy)

/-- The maximal categorical transfer system `M(O)` compatible with `O : LatticeTransfer P`, defined
as the supremum of all categorical transfer systems `Om` compatible with `O`. -/
def maxCompatible (O : LatticeTransfer P) : LatticeTransfer P :=
  sSup { Om : LatticeTransfer P | IsCompatible O Om }

/-- Definitional unfolding of `LatticeTransfer.maxCompatible`. -/
theorem maxCompatible_def (O : LatticeTransfer P) :
    O.maxCompatible = sSup { Om : LatticeTransfer P | IsCompatible O Om } := by rfl

/-- `(O, O.maxCompatible)` is a compatible pair of categorical transfer systems. -/
theorem isCompatible_maxCompatible (O : LatticeTransfer P) :
    IsCompatible O O.maxCompatible :=
  isCompatible_sSup fun _ h ↦ h

/-- The maximal compatible transfer system `O.maxCompatible` is contained in `O`. -/
theorem maxCompatible_le_self (O : LatticeTransfer P) : O.maxCompatible ≤ O :=
  O.isCompatible_maxCompatible.1

/-- Universal property of `LatticeTransfer.maxCompatible`: `(Oa, Om)` is compatible if and only if
`Om ≤ Oa.maxCompatible`. -/
@[simp, grind =] theorem isCompatible_iff_le_maxCompatible {Oa Om : LatticeTransfer P} :
    IsCompatible Oa Om ↔ Om ≤ Oa.maxCompatible :=
  ⟨fun h ↦ le_sSup h, fun h ↦ Oa.isCompatible_maxCompatible.mono_right h⟩

/-- Uniqueness characterization of `O.maxCompatible` as the greatest `O`-compatible transfer
system. -/
theorem eq_maxCompatible_iff {O Om : LatticeTransfer P} :
    Om = O.maxCompatible ↔ IsCompatible O Om ∧ ∀ Om', IsCompatible O Om' → Om' ≤ Om :=
  ⟨by
      rintro rfl
      exact ⟨O.isCompatible_maxCompatible, fun _ h ↦ isCompatible_iff_le_maxCompatible.mp h⟩,
    fun ⟨hc, hmax⟩ ↦ le_antisymm (isCompatible_iff_le_maxCompatible.mp hc)
      (hmax _ O.isCompatible_maxCompatible)⟩

/-- The maximal compatible partner of `⊤` is `⊤`. -/
@[simp] theorem maxCompatible_top : (⊤ : LatticeTransfer P).maxCompatible = ⊤ :=
  top_unique <| isCompatible_iff_le_maxCompatible.mp (isCompatible_top_left ⊤)

/-- The maximal compatible partner of `⊥` is `⊥`. -/
@[simp] theorem maxCompatible_bot : (⊥ : LatticeTransfer P).maxCompatible = ⊥ :=
  bot_unique (⊥ : LatticeTransfer P).maxCompatible_le_self

/-- For `x ≤ y`, `x → y` lies in `O.maxCompatible` if and only if the singleton-generated transfer
system `generate {(x, y)}` is compatible with `O`. -/
theorem maxCompatible_iff_isCompatible_singleton {O : LatticeTransfer P} {x y : P} (hxy : x ≤ y) :
    O.maxCompatible x y ↔ IsCompatible O (generate (fun u v ↦ u = x ∧ v = y)) := by
  rw [isCompatible_iff_le_maxCompatible,
    generate_le_iff (fun _ _ ⟨hu, hv⟩ ↦ hu ▸ hv ▸ hxy)]
  exact ⟨fun h _ _ ⟨hu, hv⟩ ↦ hu ▸ hv ▸ h, fun h ↦ h ⟨rfl, rfl⟩⟩

/-- Unconditional singleton-generator characterization of `O.maxCompatible x y`. -/
theorem maxCompatible_iff_le_and_isCompatible_singleton (O : LatticeTransfer P) (x y : P) :
    O.maxCompatible x y ↔
      x ≤ y ∧ IsCompatible O (generate (fun u v ↦ u = x ∧ v = y)) :=
  ⟨fun h ↦
    have hxy := O.maxCompatible.le_of_apply h
    ⟨hxy, (maxCompatible_iff_isCompatible_singleton hxy).mp h⟩,
    fun ⟨hxy, hc⟩ ↦ (maxCompatible_iff_isCompatible_singleton hxy).mpr hc⟩

/-- Explicit elementwise formula for `O.maxCompatible`: `x → y` lies in `O.maxCompatible` if and
only if `O x y` holds and for all `u < v` with `v ≤ y`, `O (x ⊓ u) (x ⊓ v)` implies `O u v`. -/
theorem maxCompatible_apply_iff (O : LatticeTransfer P) (x y : P) :
    O.maxCompatible x y ↔
      O x y ∧ ∀ ⦃u v : P⦄, u < v → v ≤ y → O (x ⊓ u) (x ⊓ v) → O u v := by
  refine ⟨fun hm ↦ ⟨O.maxCompatible_le_self hm, fun u v huv hvy hO ↦ ?_⟩, fun ⟨hOxy, hcond⟩ ↦ ?_⟩
  · have hmv : O.maxCompatible (x ⊓ v) v := O.maxCompatible.res_of_le hm hvy
    have hec : O.IsEdgeCompatible (x ⊓ v) v :=
      isCompatible_iff_forall_isEdgeCompatible.mp O.isCompatible_maxCompatible hmv
    refine hec.2 huv.le ?_
    rwa [inf_assoc, inf_eq_right.mpr huv.le]
  · have hxy : x ≤ y := O.le_of_apply hOxy
    rw [maxCompatible_iff_isCompatible_singleton hxy,
      isCompatible_generate_iff_resClosure (fun _ _ ⟨hu, hv⟩ ↦ hu ▸ hv ▸ hxy)]
    intro w v hres
    rcases (resClosure_apply _ w v).mp hres with ⟨_, _, ⟨rfl, rfl⟩, hvy, rfl⟩
    rw [inf_comm]
    refine ⟨O.res_of_le hOxy hvy, fun u huv hO ↦ ?_⟩
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact O.refl_apply u
    · rw [inf_assoc, inf_eq_right.mpr huv] at hO
      exact hcond hlt hvy hO

/-- Upward domain saturation of `O.maxCompatible`: if `x ≤ z ≤ y` and `O.maxCompatible x y`, then
`O.maxCompatible z y`. -/
theorem maxCompatible_of_le_of_maxCompatible {O : LatticeTransfer P} {x z y : P}
    (hxz : x ≤ z) (hzy : z ≤ y) (h : O.maxCompatible x y) : O.maxCompatible z y := by
  have hec : O.IsEdgeCompatible x y :=
    isCompatible_iff_forall_isEdgeCompatible.mp O.isCompatible_maxCompatible h
  have hOzy : O z y := hec.2 hzy (by rw [inf_eq_left.mpr hxz]; exact O.refl_apply x)
  have h' := (O.maxCompatible_apply_iff x y).mp h
  rw [maxCompatible_apply_iff]
  refine ⟨hOzy, fun u v huv hvy hJz ↦ h'.2 huv hvy ?_⟩
  have hres : O ((z ⊓ u) ⊓ (x ⊓ v)) (x ⊓ v) :=
    O.res_of_le hJz (inf_le_inf_right v hxz)
  have hinf : (z ⊓ u) ⊓ (x ⊓ v) = x ⊓ u := by
    calc (z ⊓ u) ⊓ (x ⊓ v)
      _ = (z ⊓ x) ⊓ (u ⊓ v) := inf_inf_inf_comm z u x v
      _ = x ⊓ u := by rw [inf_eq_right.mpr hxz, inf_eq_left.mpr huv.le]
  rwa [hinf] at hres

end Compatibility
end LatticeTransfer

/-! ### 2. Compatible Pairs and Maximal Compatibility on Subgroup Lattices -/

namespace SubgroupTransfer

section Compatibility
variable {G : Type*} [Group G]

/-- Single-edge compatibility of a subgroup inclusion `K → H` with an additive `G`-transfer system
`Oa`: `Oa K H` holds and for every `J ≤ H`, `Oa (K ⊓ J) K` implies `Oa J H`. -/
def IsEdgeCompatible (Oa : SubgroupTransfer G) (K H : Subgroup G) : Prop :=
  Oa K H ∧ ∀ ⦃J : Subgroup G⦄, J ≤ H → Oa (K ⊓ J) K → Oa J H

/-- Definitional unfolding of `SubgroupTransfer.IsEdgeCompatible`. -/
theorem isEdgeCompatible_def (Oa : SubgroupTransfer G) (K H : Subgroup G) :
    Oa.IsEdgeCompatible K H =
      (Oa K H ∧ ∀ ⦃J : Subgroup G⦄, J ≤ H → Oa (K ⊓ J) K → Oa J H) := by rfl

/-- `SubgroupTransfer.IsEdgeCompatible` agrees with `LatticeTransfer.IsEdgeCompatible` on the
underlying categorical transfer system. -/
theorem isEdgeCompatible_iff_toLatticeTransfer (Oa : SubgroupTransfer G) (K H : Subgroup G) :
    Oa.IsEdgeCompatible K H ↔ Oa.toLatticeTransfer.IsEdgeCompatible K H := by
  rw [isEdgeCompatible_def, LatticeTransfer.isEdgeCompatible_def]
  simp only [toLatticeTransfer_apply]

/-- Any `Oa`-compatible edge `K → H` refines subgroup inclusion `K ≤ H`. -/
theorem IsEdgeCompatible.le {Oa : SubgroupTransfer G} {K H : Subgroup G}
    (h : Oa.IsEdgeCompatible K H) : K ≤ H :=
  Oa.le_of_apply h.1

/-- Every reflexive subgroup edge `H → H` is compatible with `Oa`. -/
@[simp] theorem isEdgeCompatible_self (Oa : SubgroupTransfer G) (H : Subgroup G) :
    Oa.IsEdgeCompatible H H :=
  (Oa.isEdgeCompatible_iff_toLatticeTransfer H H).mpr (Oa.toLatticeTransfer.isEdgeCompatible_self H)

/-- Single-edge compatibility with an equivariant transfer system `Oa` is invariant under inner
conjugation by `g : G`. -/
theorem IsEdgeCompatible.conj {Oa : SubgroupTransfer G} {K H : Subgroup G} (g : G)
    (h : Oa.IsEdgeCompatible K H) :
    Oa.IsEdgeCompatible (PaperLib.Subgroup.conjMap g K) (PaperLib.Subgroup.conjMap g H) := by
  refine ⟨Oa.conj_apply g h.1, fun J hJ hKJ ↦ ?_⟩
  have hJ₀ : PaperLib.Subgroup.conjMap g⁻¹ J ≤ H := by
    simpa using PaperLib.Subgroup.conjMap_le_conjMap_iff (g := g⁻¹) |>.mpr hJ
  have hKJ₀ : Oa (K ⊓ PaperLib.Subgroup.conjMap g⁻¹ J) K := by
    rw [← Oa.conj_iff g, PaperLib.Subgroup.conjMap_inf, PaperLib.Subgroup.conjMap_cancel_left]
    exact hKJ
  simpa using Oa.conj_apply g (h.2 hJ₀ hKJ₀)

/-- Conjugating both endpoints by `g : G` preserves `SubgroupTransfer.IsEdgeCompatible`. -/
@[simp, grind =] theorem isEdgeCompatible_conj_iff (Oa : SubgroupTransfer G) (g : G)
    (K H : Subgroup G) :
    Oa.IsEdgeCompatible (PaperLib.Subgroup.conjMap g K) (PaperLib.Subgroup.conjMap g H) ↔
      Oa.IsEdgeCompatible K H :=
  ⟨fun h ↦ by simpa using h.conj g⁻¹, fun h ↦ h.conj g⟩

/-- Single-edge compatibility with `Oa` is closed under subgroup transfer composition. -/
theorem IsEdgeCompatible.trans {Oa : SubgroupTransfer G} {L K H : Subgroup G}
    (h₁ : Oa.IsEdgeCompatible L K) (h₂ : Oa.IsEdgeCompatible K H) :
    Oa.IsEdgeCompatible L H :=
  (Oa.isEdgeCompatible_iff_toLatticeTransfer L H).mpr <|
    LatticeTransfer.IsEdgeCompatible.trans
      ((Oa.isEdgeCompatible_iff_toLatticeTransfer L K).mp h₁)
      ((Oa.isEdgeCompatible_iff_toLatticeTransfer K H).mp h₂)

/-- Compatibility of a pair `(Oa, Om)` of equivariant `G`-transfer systems (in the sense of
Blumberg–Hill and Chan): `Om ≤ Oa`, and for all `K ≤ H` and `J ≤ H`, `Om K H` and `Oa (K ⊓ J) K`
imply `Oa J H`. -/
def IsCompatible (Oa Om : SubgroupTransfer G) : Prop :=
  Om ≤ Oa ∧ ∀ ⦃K J H : Subgroup G⦄, K ≤ H → J ≤ H → Om K H → Oa (K ⊓ J) K → Oa J H

/-- Definitional unfolding of `SubgroupTransfer.IsCompatible`. -/
theorem isCompatible_def (Oa Om : SubgroupTransfer G) :
    IsCompatible Oa Om =
      (Om ≤ Oa ∧ ∀ ⦃K J H : Subgroup G⦄, K ≤ H → J ≤ H → Om K H → Oa (K ⊓ J) K → Oa J H) := by rfl

/-- Compatibility of `G`-transfer systems agrees with compatibility of their underlying categorical
transfer systems on `Subgroup G`. -/
theorem isCompatible_iff_toLatticeTransfer {Oa Om : SubgroupTransfer G} :
    IsCompatible Oa Om ↔
      LatticeTransfer.IsCompatible Oa.toLatticeTransfer Om.toLatticeTransfer := by
  rw [isCompatible_def, LatticeTransfer.isCompatible_def]
  simp only [toLatticeTransfer.le_iff_le, toLatticeTransfer_apply]

/-- A pair `(Oa, Om)` of `G`-transfer systems is compatible if and only if every arrow in `Om` is
`Oa`-compatible. -/
theorem isCompatible_iff_forall_isEdgeCompatible {Oa Om : SubgroupTransfer G} :
    IsCompatible Oa Om ↔ ∀ ⦃K H : Subgroup G⦄, Om K H → Oa.IsEdgeCompatible K H := by
  rw [isCompatible_iff_toLatticeTransfer, LatticeTransfer.isCompatible_iff_forall_isEdgeCompatible]
  simp only [toLatticeTransfer_apply, isEdgeCompatible_iff_toLatticeTransfer]

/-- Every `G`-transfer system `Om` is compatible with the complete `G`-transfer system `⊤`. -/
theorem isCompatible_top_left (Om : SubgroupTransfer G) : IsCompatible ⊤ Om :=
  isCompatible_iff_toLatticeTransfer.mpr <|
    LatticeTransfer.isCompatible_top_left Om.toLatticeTransfer

/-- The trivial `G`-transfer system `⊥` is compatible with every `Oa`. -/
theorem isCompatible_bot_right (Oa : SubgroupTransfer G) : IsCompatible Oa ⊥ :=
  isCompatible_iff_toLatticeTransfer.mpr <|
    LatticeTransfer.isCompatible_bot_right Oa.toLatticeTransfer

/-- Compatibility with `Oa` is downward-closed in the multiplicative partner `Om`. -/
theorem IsCompatible.mono_right {Oa Om₁ Om₂ : SubgroupTransfer G} (h : Om₁ ≤ Om₂)
    (hc : IsCompatible Oa Om₂) : IsCompatible Oa Om₁ :=
  isCompatible_iff_toLatticeTransfer.mpr <|
    LatticeTransfer.IsCompatible.mono_right (toLatticeTransfer.monotone h)
      (isCompatible_iff_toLatticeTransfer.mp hc)

/-- For a subgroup relation `B` refining inclusion, `(Oa, generate B)` is compatible if and only if
every arrow in `resClosure B` is `Oa`-compatible. -/
theorem isCompatible_generate_iff_resClosure {Oa : SubgroupTransfer G}
    {B : Subgroup G → Subgroup G → Prop} (hB : ∀ ⦃K H : Subgroup G⦄, B K H → K ≤ H) :
    IsCompatible Oa (generate B) ↔
      ∀ ⦃K H : Subgroup G⦄, resClosure B K H → Oa.IsEdgeCompatible K H := by
  rw [isCompatible_iff_forall_isEdgeCompatible]
  refine ⟨fun hc _ _ hres ↦ ?_, fun hres K H hgen ↦ ?_⟩
  · rcases (resClosure_apply B _ _).mp hres with ⟨K₀, H₀, hB₀, hH, hEq⟩
    exact hEq ▸ hc ((generate B).res_inf_left (generate_of_le hB₀ (hB hB₀)) hH)
  · rw [generate_apply_comp_conj_res_refl_iff hB, resClosure_reflClosure, compClosure_apply] at hgen
    have hstep : ∀ ⦃X Y : Subgroup G⦄,
        conjClosure (reflClosure (resClosure B)) X Y → Oa.IsEdgeCompatible X Y := by
      intro X Y hconj
      rcases (conjClosure_apply _ X Y).mp hconj with ⟨K₀, H₀, hrefl, g, rfl, rfl⟩
      rcases (reflClosure_apply _ K₀ H₀).mp hrefl with hB₀ | rfl
      · exact (hres hB₀).conj g
      · exact Oa.isEdgeCompatible_self _
    induction hgen with
    | single h₀ => exact hstep h₀
    | tail _ h₂ ih => exact ih.trans (hstep h₂)

/-- Compatibility with `Oa` is preserved under arbitrary suprema in `SubgroupTransfer G`. -/
theorem isCompatible_sSup {Oa : SubgroupTransfer G} {S : Set (SubgroupTransfer G)}
    (hS : ∀ Om ∈ S, IsCompatible Oa Om) : IsCompatible Oa (sSup S) := by
  rw [sSup_eq_generate]
  refine (isCompatible_generate_iff_resClosure fun _ _ ⟨Om, _, h⟩ ↦ Om.le_of_apply h).mpr ?_
  intro K H hres
  rcases (resClosure_apply _ K H).mp hres with ⟨K₀, H₀, ⟨Om, hOmS, hOm⟩, hH, rfl⟩
  exact isCompatible_iff_forall_isEdgeCompatible.mp (hS Om hOmS) (Om.res_inf_left hOm hH)

/-- Compatibility with `Oa` is preserved under binary joins `Om₁ ⊔ Om₂` in `SubgroupTransfer G`. -/
theorem IsCompatible.sup {Oa Om₁ Om₂ : SubgroupTransfer G}
    (h₁ : IsCompatible Oa Om₁) (h₂ : IsCompatible Oa Om₂) :
    IsCompatible Oa (Om₁ ⊔ Om₂) := by
  rw [sup_eq_generate]
  refine (isCompatible_generate_iff_resClosure
    fun _ _ h ↦ h.elim Om₁.le_of_apply Om₂.le_of_apply).mpr ?_
  intro K H hres
  rcases (resClosure_apply _ K H).mp hres with ⟨K₀, H₀, hOm | hOm, hH, rfl⟩
  · exact isCompatible_iff_forall_isEdgeCompatible.mp h₁ (Om₁.res_inf_left hOm hH)
  · exact isCompatible_iff_forall_isEdgeCompatible.mp h₂ (Om₂.res_inf_left hOm hH)

/-- The maximal `G`-transfer system `M(O)` compatible with `O : SubgroupTransfer G`, defined as the
supremum of all `G`-transfer systems `Om` compatible with `O`. -/
def maxCompatible (O : SubgroupTransfer G) : SubgroupTransfer G :=
  sSup { Om : SubgroupTransfer G | IsCompatible O Om }

/-- Definitional unfolding of `SubgroupTransfer.maxCompatible`. -/
theorem maxCompatible_def (O : SubgroupTransfer G) :
    O.maxCompatible = sSup { Om : SubgroupTransfer G | IsCompatible O Om } := by rfl

/-- `(O, O.maxCompatible)` is a compatible pair of `G`-transfer systems. -/
theorem isCompatible_maxCompatible (O : SubgroupTransfer G) :
    IsCompatible O O.maxCompatible :=
  isCompatible_sSup fun _ h ↦ h

/-- The maximal compatible `G`-transfer system `O.maxCompatible` is contained in `O`. -/
theorem maxCompatible_le_self (O : SubgroupTransfer G) : O.maxCompatible ≤ O :=
  O.isCompatible_maxCompatible.1

/-- Universal property of `SubgroupTransfer.maxCompatible`: `(Oa, Om)` is compatible if and only if
`Om ≤ Oa.maxCompatible`. -/
@[simp, grind =] theorem isCompatible_iff_le_maxCompatible {Oa Om : SubgroupTransfer G} :
    IsCompatible Oa Om ↔ Om ≤ Oa.maxCompatible :=
  ⟨fun h ↦ le_sSup h, fun h ↦ Oa.isCompatible_maxCompatible.mono_right h⟩

/-- Uniqueness characterization of `O.maxCompatible` as the greatest `O`-compatible `G`-transfer
system. -/
theorem eq_maxCompatible_iff {O Om : SubgroupTransfer G} :
    Om = O.maxCompatible ↔ IsCompatible O Om ∧ ∀ Om', IsCompatible O Om' → Om' ≤ Om :=
  ⟨by
      rintro rfl
      exact ⟨O.isCompatible_maxCompatible, fun _ h ↦ isCompatible_iff_le_maxCompatible.mp h⟩,
    fun ⟨hc, hmax⟩ ↦ le_antisymm (isCompatible_iff_le_maxCompatible.mp hc)
      (hmax _ O.isCompatible_maxCompatible)⟩

/-- Predicate stating that `Om` is maximally compatible with `Oa`: `(Oa, Om)` is compatible and `Om`
contains every `Oa`-compatible `G`-transfer system. -/
def IsMaximallyCompatible (Oa Om : SubgroupTransfer G) : Prop :=
  IsCompatible Oa Om ∧ ∀ Om', IsCompatible Oa Om' → Om' ≤ Om

/-- Definitional unfolding of `SubgroupTransfer.IsMaximallyCompatible`. -/
theorem isMaximallyCompatible_def (Oa Om : SubgroupTransfer G) :
    IsMaximallyCompatible Oa Om =
      (IsCompatible Oa Om ∧ ∀ Om', IsCompatible Oa Om' → Om' ≤ Om) := by rfl

/-- `Om` is maximally compatible with `Oa` if and only if `Om = Oa.maxCompatible`. -/
@[simp, grind =] theorem isMaximallyCompatible_iff_eq_maxCompatible {Oa Om : SubgroupTransfer G} :
    IsMaximallyCompatible Oa Om ↔ Om = Oa.maxCompatible :=
  eq_maxCompatible_iff.symm

/-- Existence and uniqueness of a maximally compatible `G`-transfer system for every `O`. -/
theorem existsUnique_isMaximallyCompatible (O : SubgroupTransfer G) :
    ∃! Om : SubgroupTransfer G, IsMaximallyCompatible O Om :=
  ⟨O.maxCompatible, isMaximallyCompatible_iff_eq_maxCompatible.mpr rfl,
    fun _ h ↦ isMaximallyCompatible_iff_eq_maxCompatible.mp h⟩

/-- The maximal compatible partner of `⊤` in `SubgroupTransfer G` is `⊤`. -/
@[simp] theorem maxCompatible_top : (⊤ : SubgroupTransfer G).maxCompatible = ⊤ :=
  top_unique <| isCompatible_iff_le_maxCompatible.mp (isCompatible_top_left ⊤)

/-- The maximal compatible partner of `⊥` in `SubgroupTransfer G` is `⊥`. -/
@[simp] theorem maxCompatible_bot : (⊥ : SubgroupTransfer G).maxCompatible = ⊥ :=
  bot_unique (⊥ : SubgroupTransfer G).maxCompatible_le_self

/-- For `K ≤ H`, `K → H` lies in `O.maxCompatible` if and only if the singleton-generated
`G`-transfer system `generate {(K, H)}` is compatible with `O`. -/
theorem maxCompatible_iff_isCompatible_singleton {O : SubgroupTransfer G} {K H : Subgroup G}
    (hKH : K ≤ H) :
    O.maxCompatible K H ↔ IsCompatible O (generate (fun X Y ↦ X = K ∧ Y = H)) := by
  rw [isCompatible_iff_le_maxCompatible,
    generate_le_iff (fun _ _ ⟨hX, hY⟩ ↦ hX ▸ hY ▸ hKH)]
  exact ⟨fun h _ _ ⟨hX, hY⟩ ↦ hX ▸ hY ▸ h, fun h ↦ h ⟨rfl, rfl⟩⟩

/-- Unconditional singleton-generator characterization of `O.maxCompatible K H`. -/
theorem maxCompatible_iff_le_and_isCompatible_singleton (O : SubgroupTransfer G)
    (K H : Subgroup G) :
    O.maxCompatible K H ↔
      K ≤ H ∧ IsCompatible O (generate (fun X Y ↦ X = K ∧ Y = H)) :=
  ⟨fun h ↦
    have hKH := O.maxCompatible.le_of_apply h
    ⟨hKH, (maxCompatible_iff_isCompatible_singleton hKH).mp h⟩,
    fun ⟨hKH, hc⟩ ↦ (maxCompatible_iff_isCompatible_singleton hKH).mpr hc⟩

/-- Explicit elementwise formula for `O.maxCompatible`: `K → H` lies in `O.maxCompatible` if and
only if `O K H` holds and for all `I < J` with `J ≤ H`, `O (K ⊓ I) (K ⊓ J)` implies `O I J`. -/
theorem maxCompatible_apply_iff (O : SubgroupTransfer G) (K H : Subgroup G) :
    O.maxCompatible K H ↔
      O K H ∧ ∀ ⦃I J : Subgroup G⦄, I < J → J ≤ H → O (K ⊓ I) (K ⊓ J) → O I J := by
  refine ⟨fun hm ↦ ⟨O.maxCompatible_le_self hm, fun I J hIJ hJH hO ↦ ?_⟩,
    fun ⟨hOKH, hcond⟩ ↦ ?_⟩
  · have hmJ : O.maxCompatible (K ⊓ J) J := O.maxCompatible.res_of_le hm hJH
    have hec : O.IsEdgeCompatible (K ⊓ J) J :=
      isCompatible_iff_forall_isEdgeCompatible.mp O.isCompatible_maxCompatible hmJ
    refine hec.2 hIJ.le ?_
    rwa [inf_assoc, inf_eq_right.mpr hIJ.le]
  · have hKH : K ≤ H := O.le_of_apply hOKH
    rw [maxCompatible_iff_isCompatible_singleton hKH,
      isCompatible_generate_iff_resClosure (fun _ _ ⟨hX, hY⟩ ↦ hX ▸ hY ▸ hKH)]
    intro X J hres
    rcases (resClosure_apply _ X J).mp hres with ⟨_, _, ⟨rfl, rfl⟩, hJH, rfl⟩
    rw [inf_comm]
    refine ⟨O.res_of_le hOKH hJH, fun I hIJ hO ↦ ?_⟩
    rcases eq_or_lt_of_le hIJ with rfl | hlt
    · exact O.refl_apply I
    · rw [inf_assoc, inf_eq_right.mpr hIJ] at hO
      exact hcond hlt hJH hO

/-- The forgetful embedding `toLatticeTransfer` commutes with `maxCompatible`. -/
theorem toLatticeTransfer_maxCompatible (O : SubgroupTransfer G) :
    O.maxCompatible.toLatticeTransfer = O.toLatticeTransfer.maxCompatible :=
  LatticeTransfer.ext fun K H ↦ by
    rw [toLatticeTransfer_apply, maxCompatible_apply_iff, LatticeTransfer.maxCompatible_apply_iff]
    rfl

/-- Upward domain saturation of `O.maxCompatible` on `SubgroupTransfer G`: if `K ≤ J ≤ H` and
`O.maxCompatible K H`, then `O.maxCompatible J H`. -/
theorem maxCompatible_of_le_of_maxCompatible {O : SubgroupTransfer G} {K J H : Subgroup G}
    (hKJ : K ≤ J) (hJH : J ≤ H) (h : O.maxCompatible K H) : O.maxCompatible J H := by
  have h' : O.toLatticeTransfer.maxCompatible K H := by
    rw [← toLatticeTransfer_maxCompatible]
    exact (toLatticeTransfer_apply O.maxCompatible K H).mpr h
  have h'' : O.maxCompatible.toLatticeTransfer J H := by
    rw [toLatticeTransfer_maxCompatible]
    exact LatticeTransfer.maxCompatible_of_le_of_maxCompatible hKJ hJH h'
  exact (toLatticeTransfer_apply O.maxCompatible J H).mp h''

end Compatibility

/-! ### 3. Quotient Inflation and Fixed-Point Restriction -/

section Inflation
variable {G : Type*} [Group G]

private lemma le_comap_mk' (N : Subgroup G) [N.Normal] (K' : Subgroup (G ⧸ N)) :
    N ≤ K'.comap (QuotientGroup.mk' N) := by
  have hker : N = (⊥ : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N) :=
    (QuotientGroup.ker_mk' N).symm
  exact hker.trans_le (Subgroup.comap_mono bot_le)

private lemma map_comap_mk' (N : Subgroup G) [N.Normal] (K' : Subgroup (G ⧸ N)) :
    (K'.comap (QuotientGroup.mk' N)).map (QuotientGroup.mk' N) = K' :=
  Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) K'

private lemma comap_map_mk' (N : Subgroup G) [N.Normal] (K : Subgroup G) :
    (K.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = K ⊔ N := by
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']

private lemma comap_conjMap_mk' (N : Subgroup G) [N.Normal] (g : G) (K' : Subgroup (G ⧸ N)) :
    (PaperLib.Subgroup.conjMap (QuotientGroup.mk' N g) K').comap (QuotientGroup.mk' N) =
      PaperLib.Subgroup.conjMap g (K'.comap (QuotientGroup.mk' N)) := by
  ext x; simp [PaperLib.Subgroup.mem_conjMap]

/-- Preimage transfer relation `p⁻¹ O` on `Subgroup G` of a quotient transfer system
`O : SubgroupTransfer (G ⧸ N)` along `QuotientGroup.mk' N : G →* G ⧸ N`. -/
def preimageRel (N : Subgroup G) [N.Normal] (O : SubgroupTransfer (G ⧸ N))
    (K H : Subgroup G) : Prop :=
  ∃ K' H' : Subgroup (G ⧸ N),
    O K' H' ∧ K = K'.comap (QuotientGroup.mk' N) ∧ H = H'.comap (QuotientGroup.mk' N)

/-- Definitional unfolding of `SubgroupTransfer.preimageRel`. -/
theorem preimageRel_def (N : Subgroup G) [N.Normal] (O : SubgroupTransfer (G ⧸ N))
    (K H : Subgroup G) :
    preimageRel N O K H =
      (∃ K' H' : Subgroup (G ⧸ N),
        O K' H' ∧ K = K'.comap (QuotientGroup.mk' N) ∧ H = H'.comap (QuotientGroup.mk' N)) := by
  rfl

/-- Every pair in `preimageRel N O` refines subgroup inclusion `K ≤ H`. -/
theorem le_of_preimageRel {N : Subgroup G} [N.Normal] {O : SubgroupTransfer (G ⧸ N)}
    {K H : Subgroup G} (h : preimageRel N O K H) : K ≤ H := by
  rcases h with ⟨K', H', hO, rfl, rfl⟩
  exact Subgroup.comap_mono (O.le_of_apply hO)

/-- Characterization of `preimageRel N O K H` via `N ≤ K`, `N ≤ H`, and quotient images under
`QuotientGroup.mk' N`. -/
theorem preimageRel_iff {N : Subgroup G} [N.Normal] {O : SubgroupTransfer (G ⧸ N)}
    {K H : Subgroup G} :
    preimageRel N O K H ↔
      N ≤ K ∧ N ≤ H ∧ O (K.map (QuotientGroup.mk' N)) (H.map (QuotientGroup.mk' N)) := by
  refine ⟨?_, fun ⟨hNK, hNH, hO⟩ ↦ ?_⟩
  · rintro ⟨K', H', hO, rfl, rfl⟩
    rw [map_comap_mk', map_comap_mk']
    exact ⟨le_comap_mk' N K', le_comap_mk' N H', hO⟩
  · refine ⟨K.map (QuotientGroup.mk' N), H.map (QuotientGroup.mk' N), hO, ?_, ?_⟩
    · rw [comap_map_mk', sup_eq_left.mpr hNK]
    · rw [comap_map_mk', sup_eq_left.mpr hNH]

/-- `preimageRel N O` is already closed under `G`-conjugation:
`conjClosure (preimageRel N O) = preimageRel N O`. -/
theorem conjClosure_preimageRel (N : Subgroup G) [N.Normal] (O : SubgroupTransfer (G ⧸ N)) :
    conjClosure (preimageRel N O) = preimageRel N O := by
  funext K H
  refine propext ⟨fun hconj ↦ ?_, le_conjClosure⟩
  rcases (conjClosure_apply _ K H).mp hconj with ⟨_, _, ⟨K', H', hO, rfl, rfl⟩, g, rfl, rfl⟩
  exact ⟨PaperLib.Subgroup.conjMap (QuotientGroup.mk' N g) K',
    PaperLib.Subgroup.conjMap (QuotientGroup.mk' N g) H',
    O.conj_apply (QuotientGroup.mk' N g) hO,
    (comap_conjMap_mk' N g K').symm, (comap_conjMap_mk' N g H').symm⟩

private lemma inf_sup_normal_eq {N P H : Subgroup G} [N.Normal] (hNP : N ≤ P) :
    (H ⊓ P) ⊔ N = P ⊓ (H ⊔ N) := by
  refine le_antisymm
    (sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_left)) (le_inf hNP le_sup_right))
    fun x hx ↦ ?_
  obtain ⟨hxP, hxHN⟩ := Subgroup.mem_inf.mp hx
  rw [← comap_map_mk' N H, Subgroup.mem_comap, Subgroup.mem_map] at hxHN
  obtain ⟨h, hhH, hpx⟩ := hxHN
  have hnN : h⁻¹ * x ∈ N := by
    rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, hpx, inv_mul_cancel]
  have hhP : h ∈ P := by
    have hmul : x * (h⁻¹ * x)⁻¹ ∈ P := P.mul_mem hxP (P.inv_mem (hNP hnN))
    simpa [mul_assoc] using hmul
  have hhHP : h ∈ (H ⊓ P) ⊔ N :=
    (le_sup_left : H ⊓ P ≤ (H ⊓ P) ⊔ N) ⟨hhH, hhP⟩
  have hnHP : h⁻¹ * x ∈ (H ⊓ P) ⊔ N :=
    (le_sup_right : N ≤ (H ⊓ P) ⊔ N) hnN
  simpa [mul_assoc] using ((H ⊓ P) ⊔ N).mul_mem hhHP hnHP

/-- Explicit subgroup characterization of `resClosure (preimageRel N O) K H`: a pair `(K, H)` lies
in `resClosure (preimageRel N O)` if and only if `(K ⊔ N, H ⊔ N)` lies in `preimageRel N O` and
`K = (K ⊔ N) ⊓ H`. -/
theorem resClosure_preimageRel_iff (N : Subgroup G) [N.Normal] (O : SubgroupTransfer (G ⧸ N))
    (K H : Subgroup G) :
    resClosure (preimageRel N O) K H ↔
      preimageRel N O (K ⊔ N) (H ⊔ N) ∧ K = (K ⊔ N) ⊓ H := by
  rw [resClosure_apply]
  refine ⟨?_, fun ⟨hpre, hK⟩ ↦ ⟨K ⊔ N, H ⊔ N, hpre, le_sup_left, hK.trans (inf_comm _ _)⟩⟩
  rintro ⟨P, Q, hPQ, hHQ, rfl⟩
  obtain ⟨hNP, hNQ, hOPQ⟩ := preimageRel_iff.mp hPQ
  have hK_eq : H ⊓ P = ((H ⊓ P) ⊔ N) ⊓ H :=
    le_antisymm (le_inf le_sup_left inf_le_left)
      (le_inf inf_le_right (inf_le_left.trans (sup_le inf_le_right hNP)))
  have hHN_le : (H ⊔ N).map (QuotientGroup.mk' N) ≤ Q.map (QuotientGroup.mk' N) :=
    Subgroup.map_mono (sup_le hHQ hNQ)
  have hres : O (P.map (QuotientGroup.mk' N) ⊓ (H ⊔ N).map (QuotientGroup.mk' N))
      ((H ⊔ N).map (QuotientGroup.mk' N)) :=
    O.res_of_le hOPQ hHN_le
  have hmap_inf :
      ((P ⊓ (H ⊔ N)).map (QuotientGroup.mk' N)) =
        P.map (QuotientGroup.mk' N) ⊓ (H ⊔ N).map (QuotientGroup.mk' N) := by
    apply Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
    change ((P ⊓ (H ⊔ N)).map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) =
      (P.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) ⊓
        ((H ⊔ N).map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N)
    rw [comap_map_mk', comap_map_mk', comap_map_mk',
      sup_eq_left.mpr (le_inf hNP le_sup_right), sup_eq_left.mpr hNP,
      sup_eq_left.mpr le_sup_right]
  refine ⟨preimageRel_iff.mpr ⟨le_sup_right, le_sup_right, ?_⟩, hK_eq⟩
  rw [inf_sup_normal_eq hNP, hmap_inf]
  exact hres

private lemma reflClosure_resClosure_preimageRel (N : Subgroup G) [N.Normal]
    (O : SubgroupTransfer (G ⧸ N)) :
    reflClosure (resClosure (preimageRel N O)) = resClosure (preimageRel N O) := by
  funext K H
  rw [reflClosure_apply]
  refine propext ⟨fun h ↦ h.elim id fun hEq ↦ ?_, Or.inl⟩
  subst hEq
  rw [resClosure_preimageRel_iff]
  exact ⟨preimageRel_iff.mpr ⟨le_sup_right, le_sup_right, O.refl_apply _⟩,
    (inf_eq_right.mpr le_sup_left).symm⟩

private lemma trans_resClosure_preimageRel {N : Subgroup G} [N.Normal]
    {O : SubgroupTransfer (G ⧸ N)} {L K H : Subgroup G}
    (h₁ : resClosure (preimageRel N O) L K) (h₂ : resClosure (preimageRel N O) K H) :
    resClosure (preimageRel N O) L H := by
  rw [resClosure_preimageRel_iff] at h₁ h₂ ⊢
  obtain ⟨hpre₁, hL⟩ := h₁
  obtain ⟨hpre₂, hK⟩ := h₂
  rw [preimageRel_iff] at hpre₁ hpre₂ ⊢
  have hLK : L ≤ K := hL.trans_le inf_le_right
  have hLNK : L ⊔ N ≤ K ⊔ N := sup_le_sup_right hLK N
  refine ⟨⟨le_sup_right, le_sup_right, O.trans_apply hpre₁.2.2 hpre₂.2.2⟩, ?_⟩
  calc L
    _ = (L ⊔ N) ⊓ K := hL
    _ = (L ⊔ N) ⊓ ((K ⊔ N) ⊓ H) := congrArg ((L ⊔ N) ⊓ ·) hK
    _ = ((L ⊔ N) ⊓ (K ⊔ N)) ⊓ H := (inf_assoc _ _ _).symm
    _ = (L ⊔ N) ⊓ H := by rw [inf_eq_left.mpr hLNK]

/-- Quotient inflation `p^* O : SubgroupTransfer G` of `O : SubgroupTransfer (G ⧸ N)` along the
canonical projection `QuotientGroup.mk' N : G →* G ⧸ N`. -/
def inflate (N : Subgroup G) [N.Normal] (O : SubgroupTransfer (G ⧸ N)) : SubgroupTransfer G :=
  generate (preimageRel N O)

/-- Definitional unfolding of `SubgroupTransfer.inflate`. -/
theorem inflate_def (N : Subgroup G) [N.Normal] (O : SubgroupTransfer (G ⧸ N)) :
    inflate N O = generate (preimageRel N O) := by rfl

/-- Rubin's inflation formula (composition-of-restrictions form):
`⇑(inflate N O) = compClosure (resClosure (preimageRel N O))`. -/
theorem inflate_eq_comp_res (N : Subgroup G) [N.Normal] (O : SubgroupTransfer (G ⧸ N)) :
    ⇑(inflate N O) = compClosure (resClosure (preimageRel N O)) := by
  rw [inflate_def, generate_eq_comp_res_conj_refl (fun _ _ ↦ le_of_preimageRel),
    conjClosure_reflClosure, conjClosure_preimageRel,
    resClosure_reflClosure, reflClosure_resClosure_preimageRel]

/-- Strengthened inflation formula: `resClosure (preimageRel N O)` is already transitive, so
`⇑(inflate N O) = resClosure (preimageRel N O)`. -/
theorem inflate_eq_res (N : Subgroup G) [N.Normal] (O : SubgroupTransfer (G ⧸ N)) :
    ⇑(inflate N O) = resClosure (preimageRel N O) := by
  rw [inflate_eq_comp_res]
  funext K H
  rw [compClosure_apply]
  refine propext ⟨fun h ↦ ?_, Relation.TransGen.single⟩
  induction h with
  | single h₀ => exact h₀
  | tail _ h₂ ih => exact trans_resClosure_preimageRel ih h₂

/-- Explicit elementwise formula for `inflate N O`: `K → H` belongs to `inflate N O` if and only if
`(K ⊔ N, H ⊔ N)` belongs to `preimageRel N O` and `K = (K ⊔ N) ⊓ H`. -/
theorem inflate_apply_iff (N : Subgroup G) [N.Normal] (O : SubgroupTransfer (G ⧸ N))
    (K H : Subgroup G) :
    inflate N O K H ↔ preimageRel N O (K ⊔ N) (H ⊔ N) ∧ K = (K ⊔ N) ⊓ H := by
  have hEq : inflate N O K H = resClosure (preimageRel N O) K H :=
    congrFun₂ (inflate_eq_res N O) K H
  rw [iff_of_eq hEq, resClosure_preimageRel_iff]

/-- On subgroups `K, H` containing `N`, `inflate N O K H` holds if and only if
`preimageRel N O K H` holds. -/
theorem inflate_apply_iff_preimageRel_of_le {N : Subgroup G} [N.Normal]
    (O : SubgroupTransfer (G ⧸ N)) {K H : Subgroup G} (hNK : N ≤ K) (hNH : N ≤ H) :
    inflate N O K H ↔ preimageRel N O K H := by
  rw [inflate_apply_iff, sup_eq_left.mpr hNK, sup_eq_left.mpr hNH]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (inf_eq_left.mpr (le_of_preimageRel h)).symm⟩⟩

/-- The `N`-fixed-point restriction `O^N : SubgroupTransfer (G ⧸ N)` of a `G`-transfer system `O`,
consisting of pairs `(K', H')` whose preimages in `G` belong to `O`. -/
def fixedPoints (N : Subgroup G) [N.Normal] (O : SubgroupTransfer G) :
    SubgroupTransfer (G ⧸ N) where
  rel := { p | O (p.1.comap (QuotientGroup.mk' N)) (p.2.comap (QuotientGroup.mk' N)) }
  le_of_rel {K' H'} h := by
    rw [← map_comap_mk' N K', ← map_comap_mk' N H']
    exact Subgroup.map_mono (O.le_of_apply h)
  refl _ := O.refl_apply _
  conj {K' H'} x h := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
    change O ((PaperLib.Subgroup.conjMap (QuotientGroup.mk' N g) K').comap (QuotientGroup.mk' N))
      ((PaperLib.Subgroup.conjMap (QuotientGroup.mk' N g) H').comap (QuotientGroup.mk' N))
    rw [comap_conjMap_mk', comap_conjMap_mk']
    exact O.conj_apply g h
  res h hL := O.res_of_le h (Subgroup.comap_mono hL)
  trans h₁ h₂ := O.trans_apply h₁ h₂

/-- Pointwise evaluation of `SubgroupTransfer.fixedPoints`. -/
@[simp, grind =] theorem fixedPoints_apply (N : Subgroup G) [N.Normal] (O : SubgroupTransfer G)
    (K' H' : Subgroup (G ⧸ N)) :
    fixedPoints N O K' H' ↔
      O (K'.comap (QuotientGroup.mk' N)) (H'.comap (QuotientGroup.mk' N)) := by rfl

/-- Adjunction `inflate N ⊣ fixedPoints N`: `inflate N O' ≤ O ↔ O' ≤ fixedPoints N O`. -/
theorem inflate_le_iff {N : Subgroup G} [N.Normal] {O' : SubgroupTransfer (G ⧸ N)}
    {O : SubgroupTransfer G} :
    inflate N O' ≤ O ↔ O' ≤ fixedPoints N O := by
  rw [inflate_def, generate_le_iff (fun _ _ ↦ le_of_preimageRel)]
  exact ⟨fun h K' H' hO' ↦ (fixedPoints_apply N O K' H').mpr (h ⟨K', H', hO', rfl, rfl⟩),
    by rintro h _ _ ⟨K', H', hO', rfl, rfl⟩; exact (fixedPoints_apply N O K' H').mp (h hO')⟩

/-- Taking `N`-fixed points of an inflated transfer system recovers the original quotient transfer
system: `fixedPoints N (inflate N O') = O'`. -/
@[simp] theorem fixedPoints_inflate (N : Subgroup G) [N.Normal]
    (O' : SubgroupTransfer (G ⧸ N)) :
    fixedPoints N (inflate N O') = O' := by
  ext K' H'
  rw [fixedPoints_apply,
    inflate_apply_iff_preimageRel_of_le O' (le_comap_mk' N K') (le_comap_mk' N H'),
    preimageRel_iff, map_comap_mk', map_comap_mk']
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨le_comap_mk' N K', le_comap_mk' N H', h⟩⟩

/-- `inflate N` and `fixedPoints N` form a Galois connection between `SubgroupTransfer (G ⧸ N)` and
`SubgroupTransfer G`. -/
theorem gc_inflate_fixedPoints (N : Subgroup G) [N.Normal] :
    GaloisConnection (inflate N) (fixedPoints N) :=
  fun _ _ ↦ inflate_le_iff

/-- `inflate N` and `fixedPoints N` form a `GaloisCoinsertion` (a left-adjoint order-embedding
`inflate N ⊣ fixedPoints N` with `fixedPoints N (inflate N O') = O'`). -/
def gciInflateFixedPoints (N : Subgroup G) [N.Normal] :
    GaloisCoinsertion (inflate N) (fixedPoints N) :=
  (gc_inflate_fixedPoints N).toGaloisCoinsertion fun O' ↦ (fixedPoints_inflate N O').le

/-- Monotonicity of quotient inflation `inflate N`. -/
theorem inflate_mono (N : Subgroup G) [N.Normal] : Monotone (inflate N) :=
  (gc_inflate_fixedPoints N).monotone_l

/-- Monotonicity of `N`-fixed-point restriction `fixedPoints N`. -/
theorem fixedPoints_mono (N : Subgroup G) [N.Normal] : Monotone (fixedPoints N) :=
  (gc_inflate_fixedPoints N).monotone_u

/-- Counit inequality `inflate N (fixedPoints N O) ≤ O`. -/
theorem inflate_fixedPoints_le (N : Subgroup G) [N.Normal] (O : SubgroupTransfer G) :
    inflate N (fixedPoints N O) ≤ O :=
  (gc_inflate_fixedPoints N).l_u_le O

/-- Quotient inflation `inflate N` is injective. -/
theorem inflate_injective (N : Subgroup G) [N.Normal] :
    Function.Injective (inflate N) :=
  (gciInflateFixedPoints N).l_injective

/-- Quotient inflation `inflate N` reflects and preserves the order on transfer systems. -/
@[simp, grind =] theorem inflate_le_inflate_iff {N : Subgroup G} [N.Normal]
    {O₁ O₂ : SubgroupTransfer (G ⧸ N)} :
    inflate N O₁ ≤ inflate N O₂ ↔ O₁ ≤ O₂ :=
  (gciInflateFixedPoints N).l_le_l_iff

end Inflation
end SubgroupTransfer
end PaperLib.AlgebraicTopology
