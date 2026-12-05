module

public import PaperLib.Algebra.VectorLattice.Band
public import PaperLib.Algebra.VectorLattice.OrderConvergence

/-!
# Riesz Subspaces, Unbounded Order Convergence, and Disjoint Nullity in Vector Lattices

Vector sublattices (`VectorSublattice`), majorizing and order-dense sets, generated order ideals
(`idealSpan`), order-Cauchy nets (`IsOrderCauchyNet`), unbounded order convergence
(`UnboundedOrderTendsto`), $uo$-Cauchy nets (`IsUnboundedOrderCauchy`), $uo$-closed sets
(`IsUOClosed`), and the Gao–Troitsky–Xanthos disjoint-nullity theorem.

## Main declarations
- `VectorLattice.IsRieszSubspace`, `VectorLattice.VectorSublattice`, `VectorLattice.IsMajorizing`,
  `VectorLattice.IsOrderDenseSet`, `VectorLattice.idealSpan`,
  `VectorLattice.isOrderIdeal_idealSpan`,
  `VectorLattice.idealSpan_le_iff`, `VectorLattice.bandSpan_idealSpan_eq`,
  `VectorLattice.isLUB_idealSpan_of_mem_bandSpan`,
  `VectorLattice.isLUB_inf_rieszSubspace_of_mem_bandSpan`
- `VectorLattice.IsOrderCauchyNet`, `VectorLattice.UnboundedOrderTendsto`,
  `VectorLattice.IsUnboundedOrderCauchy`, `VectorLattice.IsUOClosed`,
  `VectorLattice.IsUOClosed.mem_of_unboundedOrderTendsto`, `VectorLattice.isUOClosed_positiveCone`,
  `VectorLattice.IsBand.isUOClosed`, `VectorLattice.OrderTendsto.unboundedOrderTendsto`,
  `VectorLattice.UnboundedOrderTendsto.orderTendsto_of_eventually_bdd`,
  `VectorLattice.UnboundedOrderTendsto.unique`, `VectorLattice.UnboundedOrderTendsto.prod_sup`,
  `VectorLattice.UnboundedOrderTendsto.prod_inf`, `VectorLattice.UnboundedOrderTendsto.bandProj`,
  `VectorLattice.UnboundedOrderTendsto.linear_combination`,
  `VectorLattice.UnboundedOrderTendsto.comp_tendsto_atTop`,
  `VectorLattice.UnboundedOrderTendsto.isLUB_of_monotone`,
  `VectorLattice.UnboundedOrderTendsto.orderTendsto_of_monotone`,
  `VectorLattice.UnboundedOrderTendsto.bandProj_toRieszSubspace`,
  `VectorLattice.unboundedOrderTendsto_zero_of_eventually_disjoint`,
  `VectorLattice.unboundedOrderTendsto_zero_of_pairwise_disjoint`
-/

@[expose] public section

namespace VectorLattice

open PaperLib.VectorLattice
private lemma abs_eq_zero' {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {x : E} : |x| = 0 ↔ x = 0 :=
  ⟨fun h ↦ le_antisymm ((le_abs_self x).trans_eq h)
    (neg_nonpos.mp ((neg_le_abs x).trans_eq h)), by rintro rfl; exact abs_zero⟩

private instance instIsDirectedOrderProd {Γ₁ Γ₂ : Type*} [Preorder Γ₁] [IsDirectedOrder Γ₁]
    [Preorder Γ₂] [IsDirectedOrder Γ₂] : IsDirectedOrder (Γ₁ × Γ₂) where
  directed p q :=
    let ⟨a, ha₁, ha₂⟩ := exists_ge_ge p.1 q.1; let ⟨b, hb₁, hb₂⟩ := exists_ge_ge p.2 q.2
    ⟨(a, b), ⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩

/-! ### Section 1: Riesz Subspaces, Majorizing Sets, Order-Dense Sets, and Generated Ideals -/

section RieszSubspaceDefs
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E] {Y : Submodule ℝ E} {x y : E}
/-- A real linear subspace `Y : Submodule ℝ E` is a *Riesz subspace* (vector sublattice) if it is
closed under binary suprema `⊔` and binary infima `⊓`. -/
def IsRieszSubspace (Y : Submodule ℝ E) : Prop :=
  ∀ ⦃x y : E⦄, x ∈ Y → y ∈ Y → x ⊔ y ∈ Y ∧ x ⊓ y ∈ Y

lemma isRieszSubspace_def (Y : Submodule ℝ E) :
    IsRieszSubspace Y = (∀ ⦃x y : E⦄, x ∈ Y → y ∈ Y → x ⊔ y ∈ Y ∧ x ⊓ y ∈ Y) := rfl

@[simp, grind =] lemma isRieszSubspace_iff :
    IsRieszSubspace Y ↔ ∀ ⦃x y : E⦄, x ∈ Y → y ∈ Y → x ⊔ y ∈ Y ∧ x ⊓ y ∈ Y := Iff.rfl

/-- Closure of a Riesz subspace under binary suprema `⊔`. -/
theorem IsRieszSubspace.sup_mem (hY : IsRieszSubspace Y) (hx : x ∈ Y) (hy : y ∈ Y) :
    x ⊔ y ∈ Y := (hY hx hy).1

/-- Closure of a Riesz subspace under binary infima `⊓`. -/
theorem IsRieszSubspace.inf_mem (hY : IsRieszSubspace Y) (hx : x ∈ Y) (hy : y ∈ Y) :
    x ⊓ y ∈ Y := (hY hx hy).2

/-- Every Riesz subspace is closed under positive parts `x⁺`. -/
theorem IsRieszSubspace.posPart_mem (hY : IsRieszSubspace Y) (hx : x ∈ Y) : x⁺ ∈ Y :=
  posPart_def x ▸ hY.sup_mem hx Y.zero_mem

/-- Every Riesz subspace is closed under negative parts `x⁻`. -/
theorem IsRieszSubspace.negPart_mem (hY : IsRieszSubspace Y) (hx : x ∈ Y) : x⁻ ∈ Y :=
  negPart_def x ▸ hY.sup_mem (Y.neg_mem hx) Y.zero_mem

/-- Every Riesz subspace is closed under moduli `|x|`. -/
theorem IsRieszSubspace.abs_mem (hY : IsRieszSubspace Y) (hx : x ∈ Y) : |x| ∈ Y := by
  rw [abs]; exact hY.sup_mem hx (Y.neg_mem hx)

/-- The zero subspace `⊥` is a Riesz subspace. -/
theorem isRieszSubspace_bot : IsRieszSubspace (⊥ : Submodule ℝ E) := fun x y hx hy ↦ by
  rw [Submodule.mem_bot] at hx hy ⊢; rw [hx, hy, sup_idem, inf_idem]; exact ⟨rfl, rfl⟩

/-- The whole space `⊤` is a Riesz subspace. -/
theorem isRieszSubspace_top : IsRieszSubspace (⊤ : Submodule ℝ E) :=
  fun _ _ _ _ ↦ ⟨trivial, trivial⟩

/-- Arbitrary intersections (`sInf`) of Riesz subspaces are Riesz subspaces. -/
theorem isRieszSubspace_sInf {𝒮 : Set (Submodule ℝ E)} (h𝒮 : ∀ Y ∈ 𝒮, IsRieszSubspace Y) :
    IsRieszSubspace (sInf 𝒮) := fun _ _ hx hy ↦
  ⟨Submodule.mem_sInf.mpr fun Y hY ↦
      (h𝒮 Y hY).sup_mem (Submodule.mem_sInf.mp hx Y hY) (Submodule.mem_sInf.mp hy Y hY),
    Submodule.mem_sInf.mpr fun Y hY ↦
      (h𝒮 Y hY).inf_mem (Submodule.mem_sInf.mp hx Y hY) (Submodule.mem_sInf.mp hy Y hY)⟩
section OrderedRieszSubspace
variable [IsOrderedAddMonoid E]
/-- Every order ideal in a real vector lattice is a Riesz subspace. -/
theorem IsOrderIdeal.isRieszSubspace {I : Submodule ℝ E} (hI : IsOrderIdeal I) :
    IsRieszSubspace I := fun _ _ hx hy ↦ ⟨hI.sup_mem hx hy, hI.inf_mem hx hy⟩

/-- Every band in a real vector lattice is a Riesz subspace. -/
theorem IsBand.isRieszSubspace {B : Submodule ℝ E} (hB : IsBand B) :
    IsRieszSubspace B := hB.isOrderIdeal.isRieszSubspace
end OrderedRieszSubspace
end RieszSubspaceDefs

/-- Bundled Riesz subspace (vector sublattice) of a real vector lattice `E`: a real linear
subspace closed under binary suprema `⊔` and binary infima `⊓`. -/
structure VectorSublattice (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E]
    extends Submodule ℝ E where
  /-- Closure of the carrier under binary suprema `⊔`. -/
  sup_mem' : ∀ {x y : E}, x ∈ carrier → y ∈ carrier → x ⊔ y ∈ carrier
  /-- Closure of the carrier under binary infima `⊓`. -/
  inf_mem' : ∀ {x y : E}, x ∈ carrier → y ∈ carrier → x ⊓ y ∈ carrier

section ToRieszSubspace
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
/-- Bundle an unbundled `IsRieszSubspace Y` proof into a `VectorSublattice E`. -/
def IsRieszSubspace.toRieszSubspace {Y : Submodule ℝ E} (hY : IsRieszSubspace Y) :
    VectorSublattice E := ⟨Y, fun hx hy ↦ hY.sup_mem hx hy, fun hx hy ↦ hY.inf_mem hx hy⟩
section OrderedBundles
variable [IsOrderedAddMonoid E] {I B : Submodule ℝ E}
/-- Bundle an order ideal `I` as a `VectorSublattice E`. -/
def IsOrderIdeal.toRieszSubspace (hI : IsOrderIdeal I) : VectorSublattice E :=
  hI.isRieszSubspace.toRieszSubspace

/-- Bundle a band `B` as a `VectorSublattice E`. -/
def IsBand.toRieszSubspace (hB : IsBand B) : VectorSublattice E :=
  hB.isRieszSubspace.toRieszSubspace

/-- Bundle a projection band `B` as a `VectorSublattice E`. -/
def IsProjectionBand.toRieszSubspace (hB : IsProjectionBand B) : VectorSublattice E :=
  hB.isBand.toRieszSubspace
end OrderedBundles
end ToRieszSubspace

namespace VectorSublattice
section SubspaceAPI
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
/-- Membership in a `VectorSublattice` as a `SetLike` instance. -/
instance instSetLike : SetLike (VectorSublattice E) E where
  coe Y := Y.carrier
  coe_injective Y₁ Y₂ h := by cases Y₁; cases Y₂; congr; exact SetLike.coe_injective h

/-- Inclusion partial order on `VectorSublattice E`. -/
instance instPartialOrder : PartialOrder (VectorSublattice E) :=
  PartialOrder.lift (fun Y : VectorSublattice E ↦ (Y : Set E)) SetLike.coe_injective

/-- Additive subgroup membership class on `VectorSublattice E`. -/
instance instAddSubgroupClass : AddSubgroupClass (VectorSublattice E) E where
  add_mem {Y} _ _ ha hb := Y.add_mem' ha hb; zero_mem Y := Y.zero_mem'
  neg_mem {Y} _ ha := Y.toSubmodule.neg_mem ha

/-- Real scalar multiplication membership class on `VectorSublattice E`. -/
instance instSMulMemClass : SMulMemClass (VectorSublattice E) ℝ E where
  smul_mem {Y} r _ hx := Y.smul_mem' r hx

@[ext] theorem ext {Y₁ Y₂ : VectorSublattice E} (h : ∀ x : E, x ∈ Y₁ ↔ x ∈ Y₂) : Y₁ = Y₂ :=
  SetLike.ext h

@[simp, grind =] lemma mem_toSubmodule {Y : VectorSublattice E} {x : E} :
    x ∈ Y.toSubmodule ↔ x ∈ Y := Iff.rfl

@[simp] lemma coe_toSubmodule (Y : VectorSublattice E) : (Y.toSubmodule : Set E) = (Y : Set E) :=
  rfl

@[simp] lemma _root_.VectorLattice.IsRieszSubspace.coe_toRieszSubspace {Y : Submodule ℝ E}
    (hY : IsRieszSubspace Y) : (hY.toRieszSubspace : Set E) = (Y : Set E) := rfl

@[simp, grind =] lemma _root_.VectorLattice.IsRieszSubspace.mem_toRieszSubspace {Y : Submodule ℝ E}
    (hY : IsRieszSubspace Y) {x : E} : x ∈ hY.toRieszSubspace ↔ x ∈ Y := Iff.rfl

@[simp] lemma _root_.VectorLattice.IsOrderIdeal.coe_toRieszSubspace [IsOrderedAddMonoid E]
    {I : Submodule ℝ E} (hI : IsOrderIdeal I) : (hI.toRieszSubspace : Set E) = (I : Set E) := rfl

@[simp, grind =] lemma _root_.VectorLattice.IsOrderIdeal.mem_toRieszSubspace [IsOrderedAddMonoid E]
    {I : Submodule ℝ E} (hI : IsOrderIdeal I) {x : E} : x ∈ hI.toRieszSubspace ↔ x ∈ I := Iff.rfl

@[simp] lemma _root_.VectorLattice.IsBand.coe_toRieszSubspace [IsOrderedAddMonoid E]
    {B : Submodule ℝ E} (hB : IsBand B) : (hB.toRieszSubspace : Set E) = (B : Set E) := rfl

@[simp, grind =] lemma _root_.VectorLattice.IsBand.mem_toRieszSubspace [IsOrderedAddMonoid E]
    {B : Submodule ℝ E} (hB : IsBand B) {x : E} : x ∈ hB.toRieszSubspace ↔ x ∈ B := Iff.rfl

@[simp] lemma _root_.VectorLattice.IsProjectionBand.coe_toRieszSubspace [IsOrderedAddMonoid E]
    {B : Submodule ℝ E} (hB : IsProjectionBand B) :
    (hB.toRieszSubspace : Set E) = (B : Set E) := rfl

@[simp, grind =] lemma _root_.VectorLattice.IsProjectionBand.mem_toRieszSubspace
    [IsOrderedAddMonoid E] {B : Submodule ℝ E} (hB : IsProjectionBand B) {x : E} :
    x ∈ hB.toRieszSubspace ↔ x ∈ B := Iff.rfl

/-- The underlying `Submodule ℝ E` of `Y : VectorSublattice E` satisfies `IsRieszSubspace`. -/
theorem isRieszSubspace (Y : VectorSublattice E) : IsRieszSubspace Y.toSubmodule :=
  fun _ _ hx hy ↦ ⟨Y.sup_mem' hx hy, Y.inf_mem' hx hy⟩

/-- Closure of `Y : VectorSublattice E` under binary suprema `⊔`. -/
theorem sup_mem (Y : VectorSublattice E) {x y : E} (hx : x ∈ Y) (hy : y ∈ Y) : x ⊔ y ∈ Y :=
  Y.sup_mem' hx hy

/-- Closure of `Y : VectorSublattice E` under binary infima `⊓`. -/
theorem inf_mem (Y : VectorSublattice E) {x y : E} (hx : x ∈ Y) (hy : y ∈ Y) : x ⊓ y ∈ Y :=
  Y.inf_mem' hx hy

/-- Closure of `Y : VectorSublattice E` under positive parts `x⁺`. -/
theorem posPart_mem (Y : VectorSublattice E) {x : E} (hx : x ∈ Y) : x⁺ ∈ Y :=
  Y.isRieszSubspace.posPart_mem hx

/-- Closure of `Y : VectorSublattice E` under negative parts `x⁻`. -/
theorem negPart_mem (Y : VectorSublattice E) {x : E} (hx : x ∈ Y) : x⁻ ∈ Y :=
  Y.isRieszSubspace.negPart_mem hx

/-- Closure of `Y : VectorSublattice E` under moduli `|x|`. -/
theorem abs_mem (Y : VectorSublattice E) {x : E} (hx : x ∈ Y) : |x| ∈ Y :=
  Y.isRieszSubspace.abs_mem hx

/-- The zero Riesz subspace `⊥`. -/
instance instBot : Bot (VectorSublattice E) := ⟨isRieszSubspace_bot.toRieszSubspace⟩

/-- The whole Riesz subspace `⊤`. -/
instance instTop : Top (VectorSublattice E) := ⟨isRieszSubspace_top.toRieszSubspace⟩

/-- Default inhabitant `⊥` of `VectorSublattice E`. -/
instance instInhabited : Inhabited (VectorSublattice E) := ⟨⊥⟩

/-- Binary join `⊔` of Riesz subspaces. -/
instance instMax : Max (VectorSublattice E) where
  max Y₁ Y₂ := (isRieszSubspace_sInf
    (𝒮 := {S : Submodule ℝ E | ∃ Z : VectorSublattice E, Y₁ ≤ Z ∧ Y₂ ≤ Z ∧ S = Z.toSubmodule})
    (by rintro _ ⟨Z, -, -, rfl⟩; exact Z.isRieszSubspace)).toRieszSubspace

/-- Binary meet `⊓` of Riesz subspaces (set-theoretic intersection). -/
instance instMin : Min (VectorSublattice E) where
  min Y₁ Y₂ := { toSubmodule := Y₁.toSubmodule ⊓ Y₂.toSubmodule
                 sup_mem' := fun hx hy ↦ ⟨Y₁.sup_mem hx.1 hy.1, Y₂.sup_mem hx.2 hy.2⟩
                 inf_mem' := fun hx hy ↦ ⟨Y₁.inf_mem hx.1 hy.1, Y₂.inf_mem hx.2 hy.2⟩ }

/-- Arbitrary infimum `sInf` of Riesz subspaces (set-theoretic intersection). -/
instance instInfSet : InfSet (VectorSublattice E) where
  sInf S := (isRieszSubspace_sInf (𝒮 := toSubmodule '' S)
    (by rintro _ ⟨Y, -, rfl⟩; exact Y.isRieszSubspace)).toRieszSubspace

/-- Arbitrary supremum `sSup` of Riesz subspaces. -/
instance instSupSet : SupSet (VectorSublattice E) where
  sSup S := sInf {Z : VectorSublattice E | ∀ Y ∈ S, Y ≤ Z}

@[simp] lemma coe_bot : ((⊥ : VectorSublattice E) : Set E) = {0} := rfl

@[simp, grind =] lemma mem_bot {x : E} : x ∈ (⊥ : VectorSublattice E) ↔ x = 0 := Submodule.mem_bot ℝ

@[simp] lemma coe_top : ((⊤ : VectorSublattice E) : Set E) = Set.univ := rfl

@[simp] lemma mem_top (x : E) : x ∈ (⊤ : VectorSublattice E) := trivial

@[simp, grind =] lemma mem_inf {Y₁ Y₂ : VectorSublattice E} {x : E} :
    x ∈ Y₁ ⊓ Y₂ ↔ x ∈ Y₁ ∧ x ∈ Y₂ := Iff.rfl

@[simp, grind =] lemma mem_sInf {S : Set (VectorSublattice E)} {x : E} :
    x ∈ sInf S ↔ ∀ Y ∈ S, x ∈ Y := by
  change x ∈ sInf (toSubmodule '' S) ↔ ∀ Y ∈ S, x ∈ Y; simp [Submodule.mem_sInf]

/-- `VectorSublattice E` forms a complete lattice under inclusion. -/
instance instCompleteLattice : CompleteLattice (VectorSublattice E) where
  __ := (inferInstance : PartialOrder (VectorSublattice E))
  sup := (· ⊔ ·); inf := (· ⊓ ·); sSup := sSup; sInf := sInf; top := ⊤; bot := ⊥
  le_sup_left _ _ _ hx := Submodule.mem_sInf.mpr fun _ ⟨_, hZ₁, _, hEq⟩ ↦ hEq ▸ hZ₁ hx
  le_sup_right _ _ _ hx := Submodule.mem_sInf.mpr fun _ ⟨_, _, hZ₂, hEq⟩ ↦ hEq ▸ hZ₂ hx
  sup_le _ _ Z h₁ h₂ _ hx := Submodule.mem_sInf.mp hx Z.toSubmodule ⟨Z, h₁, h₂, rfl⟩
  inf_le_left _ _ _ hx := (mem_inf.mp hx).1; inf_le_right _ _ _ hx := (mem_inf.mp hx).2
  le_inf _ _ _ h₁ h₂ _ hx := mem_inf.mpr ⟨h₁ hx, h₂ hx⟩
  isLUB_sSup _ := ⟨fun Y hY _ hx ↦ mem_sInf.mpr fun _ hZ ↦ hZ Y hY hx,
    fun Z hZ _ hx ↦ mem_sInf.mp hx Z fun _ hY ↦ hZ hY⟩
  isGLB_sInf _ := ⟨fun Y hY _ hx ↦ mem_sInf.mp hx Y hY,
    fun _ hZ _ hx ↦ mem_sInf.mpr fun _ hY ↦ hZ hY hx⟩
  le_top _ _ _ := trivial; bot_le Y _ hx := (mem_bot.mp hx) ▸ zero_mem Y

/-- Canonical inherited `Lattice` structure on `↥Y` for a `VectorSublattice` `Y`. -/
instance instLattice (Y : VectorSublattice E) : Lattice ↥Y where
  __ := (inferInstance : PartialOrder ↥Y)
  sup a b := ⟨(a : E) ⊔ (b : E), Y.sup_mem a.2 b.2⟩
  inf a b := ⟨(a : E) ⊓ (b : E), Y.inf_mem a.2 b.2⟩
  le_sup_left _ _ := le_sup_left; le_sup_right _ _ := le_sup_right; sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left; inf_le_right _ _ := inf_le_right; le_inf _ _ _ := le_inf

@[simp, norm_cast] lemma coe_sup {Y : VectorSublattice E} (a b : ↥Y) :
    ((a ⊔ b : ↥Y) : E) = (a : E) ⊔ (b : E) := rfl

@[simp, norm_cast] lemma coe_inf {Y : VectorSublattice E} (a b : ↥Y) :
    ((a ⊓ b : ↥Y) : E) = (a : E) ⊓ (b : E) := rfl

@[simp, norm_cast] lemma coe_posPart {Y : VectorSublattice E} (a : ↥Y) :
    ((a⁺ : ↥Y) : E) = (a : E)⁺ := rfl

@[simp, norm_cast] lemma coe_negPart {Y : VectorSublattice E} (a : ↥Y) :
    ((a⁻ : ↥Y) : E) = (a : E)⁻ := rfl

@[simp, norm_cast] lemma coe_abs {Y : VectorSublattice E} (a : ↥Y) :
    ((|a| : ↥Y) : E) = |(a : E)| := rfl

/-- Coercion from `↥Y` to `E` reflects and preserves `≤`. -/
lemma coe_le_coe {Y : VectorSublattice E} {a b : ↥Y} : (a : E) ≤ (b : E) ↔ a ≤ b := Iff.rfl

/-- Canonical inherited `IsOrderedAddMonoid` instance on `↥Y`. -/
instance instIsOrderedAddMonoid [IsOrderedAddMonoid E] (Y : VectorSublattice E) :
    IsOrderedAddMonoid ↥Y where add_le_add_left _ _ hab c := add_le_add_left (α := E) hab (c : E)

/-- Canonical inherited `PosSMulMono ℝ` instance on `↥Y`. -/
instance instPosSMulMono [PosSMulMono ℝ E] (Y : VectorSublattice E) : PosSMulMono ℝ ↥Y :=
  ⟨fun _ hr _ _ hab ↦ smul_le_smul_of_nonneg_left (α := ℝ) (β := E) hab hr⟩

/-- Any Riesz subspace of an Archimedean vector lattice is Archimedean. -/
instance instIsArchimedeanLatticeGroup [IsArchimedeanLatticeGroup E] (Y : VectorSublattice E) :
    IsArchimedeanLatticeGroup ↥Y where
  eq_zero_of_forall_nsmul_le _ _ ha hb hbound :=
    Subtype.ext (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le ha hb fun n ↦ hbound n)
end SubspaceAPI
end VectorSublattice

section MajorizingAndOrderDense
variable {E : Type*} [Preorder E]
/-- A subset `S : Set E` is *majorizing* (cofinal) in `E` if `∀ x, ∃ y ∈ S, x ≤ y`. -/
def IsMajorizing (S : Set E) : Prop := ∀ x : E, ∃ y ∈ S, x ≤ y

lemma isMajorizing_def (S : Set E) : IsMajorizing S = (∀ x : E, ∃ y ∈ S, x ≤ y) := rfl

@[simp, grind =] lemma isMajorizing_iff {S : Set E} :
    IsMajorizing S ↔ ∀ x : E, ∃ y ∈ S, x ≤ y := Iff.rfl

/-- A subset `S : Set E` is *order-dense* in `E` if `∀ x > 0, ∃ y ∈ S, 0 < y ≤ x`. -/
def IsOrderDenseSet [Zero E] (S : Set E) : Prop := ∀ x : E, 0 < x → ∃ y ∈ S, 0 < y ∧ y ≤ x

lemma isOrderDenseSet_def [Zero E] (S : Set E) :
    IsOrderDenseSet S = (∀ x : E, 0 < x → ∃ y ∈ S, 0 < y ∧ y ≤ x) := rfl

@[simp, grind =] lemma isOrderDenseSet_iff [Zero E] {S : Set E} :
    IsOrderDenseSet S ↔ ∀ x : E, 0 < x → ∃ y ∈ S, 0 < y ∧ y ≤ x := Iff.rfl
end MajorizingAndOrderDense

section IdealSpan
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]
/-- The order ideal $I_Y = \{z \in E \mid \exists y \in Y^+,\, |z| \le y\}$ generated by `Y`. -/
def idealSpan (Y : VectorSublattice E) : Submodule ℝ E where
  carrier := {z : E | ∃ y ∈ Y, 0 ≤ y ∧ |z| ≤ y}
  zero_mem' := ⟨0, zero_mem Y, le_rfl, by simp⟩
  add_mem' := fun {z₁ z₂} ⟨y₁, hy₁, hy₁0, hz₁⟩ ⟨y₂, hy₂, hy₂0, hz₂⟩ ↦
    ⟨y₁ + y₂, add_mem hy₁ hy₂, add_nonneg hy₁0 hy₂0, (abs_add_le z₁ z₂).trans (add_le_add hz₁ hz₂)⟩
  smul_mem' := fun r z ⟨y, hy, hy0, hz⟩ ↦
    ⟨|r| • y, SMulMemClass.smul_mem |r| hy, smul_nonneg (abs_nonneg r) hy0,
      (VectorLattice.abs_smul r z).trans_le (smul_le_smul_of_nonneg_left hz (abs_nonneg r))⟩

lemma idealSpan_def (Y : VectorSublattice E) :
    (idealSpan Y : Set E) = {z : E | ∃ y ∈ Y, 0 ≤ y ∧ |z| ≤ y} := rfl

@[simp, grind =] lemma mem_idealSpan_iff {Y : VectorSublattice E} {z : E} :
    z ∈ idealSpan Y ↔ ∃ y ∈ Y, 0 ≤ y ∧ |z| ≤ y := Iff.rfl

/-- `idealSpan Y` is an order ideal of `E`. -/
theorem isOrderIdeal_idealSpan (Y : VectorSublattice E) : IsOrderIdeal (idealSpan Y) :=
  isOrderIdeal_iff.mpr fun _ _ hxz ⟨y, hy, hy0, hzy⟩ ↦ ⟨y, hy, hy0, hxz.trans hzy⟩

/-- Every Riesz subspace `Y` is contained in `idealSpan Y`. -/
theorem subset_idealSpan (Y : VectorSublattice E) : (Y : Set E) ⊆ (idealSpan Y : Set E) :=
  fun y hy ↦ ⟨|y|, Y.abs_mem hy, abs_nonneg y, le_rfl⟩

/-- Universal property of `idealSpan Y`: for any order ideal `J`, `idealSpan Y ≤ J ↔ Y ⊆ J`. -/
theorem idealSpan_le_iff {Y : VectorSublattice E} {J : Submodule ℝ E} (hJ : IsOrderIdeal J) :
    idealSpan Y ≤ J ↔ (Y : Set E) ⊆ (J : Set E) :=
  ⟨fun h ↦ (subset_idealSpan Y).trans h,
    fun h _ ⟨_, hyY, hy0, hzy⟩ ↦ hJ.mem_of_abs_le (hzy.trans_eq (abs_of_nonneg hy0).symm) (h hyY)⟩

/-- `idealSpan Y` generates the same band in `E` as `Y`. -/
theorem bandSpan_idealSpan_eq (Y : VectorSublattice E) :
    bandSpan (idealSpan Y : Set E) = bandSpan (Y : Set E) :=
  le_antisymm
    ((bandSpan_le_iff (isBand_bandSpan _)).mpr <|
      (idealSpan_le_iff (isBand_bandSpan _).isOrderIdeal).mpr (subset_bandSpan _))
    ((bandSpan_le_iff (isBand_bandSpan _)).mpr <| (subset_idealSpan Y).trans (subset_bandSpan _))

/-- Every `0 ≤ x ∈ bandSpan Y` in an Archimedean space is `sup {z ∈ idealSpan Y | 0 ≤ z ≤ x}`. -/
theorem isLUB_idealSpan_of_mem_bandSpan [IsArchimedeanLatticeGroup E] {Y : VectorSublattice E}
    {x : E} (hx : x ∈ bandSpan (Y : Set E)) (hx0 : 0 ≤ x) :
    IsLUB {z : E | z ∈ idealSpan Y ∧ 0 ≤ z ∧ z ≤ x} x := by
  let S : Set E := {z : E | z ∈ idealSpan Y ∧ 0 ≤ z ∧ z ≤ x}
  refine ⟨fun _ hz ↦ hz.2.2, fun u hu ↦ ?_⟩
  set w := x - (x ⊓ u); have hw0 : 0 ≤ w := sub_nonneg.mpr inf_le_left
  rw [bandSpan_eq_doubleDisjointComplement] at hx
  have hwD : w ∈ disjointComplementSubmodule (disjointComplement (Y : Set E)) :=
    (isBand_disjointComplementSubmodule (disjointComplement (Y : Set E))).isOrderIdeal
      |>.mem_of_nonneg_of_le hw0 (sub_le_self x (le_inf hx0 (hu ⟨(idealSpan Y).zero_mem,
        le_rfl, hx0⟩))) hx
  have hwYd : w ∈ disjointComplement (Y : Set E) := mem_disjointComplement_iff.mpr fun y hy ↦ by
    set z := w ⊓ |y|; have hz0 : 0 ≤ z := le_inf hw0 (abs_nonneg y)
    have hzI : z ∈ idealSpan Y :=
      ⟨|y|, Y.abs_mem hy, abs_nonneg y, (abs_of_nonneg hz0).trans_le inf_le_right⟩
    have hnsmul : ∀ k : ℕ, k • z ≤ x := fun k ↦ by
      induction k with
      | zero => simpa using hx0
      | succ k ih =>
        have hkS : k • z ∈ S := ⟨(idealSpan Y).nsmul_mem hzI k, nsmul_nonneg hz0 k, ih⟩
        exact (succ_nsmul z k).trans_le
          ((add_le_add (le_inf ih (hu hkS)) inf_le_left).trans_eq (add_sub_cancel _ x))
    have hz_eq : z = 0 := IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hz0 hx0 hnsmul
    rwa [disjoint_iff, abs_of_nonneg hw0]
  exact (sub_eq_zero.mp (disjoint_self_iff.mp
    (mem_disjointComplementSubmodule_iff.mp hwD w hwYd))).le.trans inf_le_right

/-- Every `0 ≤ x ∈ bandSpan Y` in an Archimedean space satisfies `x = sup {y ⊓ x | y ∈ Y⁺}`. -/
theorem isLUB_inf_rieszSubspace_of_mem_bandSpan [IsArchimedeanLatticeGroup E]
    {Y : VectorSublattice E} {x : E} (hx : x ∈ bandSpan (Y : Set E)) (hx0 : 0 ≤ x) :
    IsLUB {w : E | ∃ y ∈ Y, 0 ≤ y ∧ w = y ⊓ x} x :=
  ⟨by rintro _ ⟨_, _, _, rfl⟩; exact inf_le_right, fun u hu ↦
    (isLUB_idealSpan_of_mem_bandSpan hx hx0).2 fun z ⟨⟨y, hyY, hy0, hzy⟩, _, hzx⟩ ↦
      (le_inf ((le_abs_self z).trans hzy) hzx).trans (hu ⟨y, hyY, hy0, rfl⟩)⟩
end IdealSpan
/-! ### Section 2: Order-Cauchy Nets and Unbounded Order Convergence -/
private lemma orderTendsto_comp_cofinal {Γ Λ E : Type*} [Preorder Γ] [Preorder Λ]
    [AddCommGroup E] [Lattice E] {x : Γ → E} {a : E} {φ : Λ → Γ} (hx : OrderTendsto x a)
    (hφ : ∀ α₀ : Γ, ∃ β₀ : Λ, ∀ β ≥ β₀, α₀ ≤ φ β) : OrderTendsto (x ∘ φ) a := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := orderTendsto_iff.mp hx
  refine orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs; obtain ⟨β₀, hβ₀⟩ := hφ α₀
  exact ⟨β₀, fun β hβ ↦ hα₀ (φ β) (hβ₀ β hβ)⟩
section UODefs
variable {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E] {x : Γ → E} {a : E}
/-- A net `x : Γ → E` is *order-Cauchy* if `(q.1, q.2) ↦ x q.1 - x q.2` order-converges to `0`. -/
def IsOrderCauchyNet (x : Γ → E) : Prop := OrderTendsto (fun q : Γ × Γ ↦ x q.1 - x q.2) 0

lemma isOrderCauchyNet_def (x : Γ → E) :
    IsOrderCauchyNet x = OrderTendsto (fun q : Γ × Γ ↦ x q.1 - x q.2) 0 := rfl

@[simp, grind =] lemma isOrderCauchyNet_iff :
    IsOrderCauchyNet x ↔ OrderTendsto (fun q : Γ × Γ ↦ x q.1 - x q.2) 0 := Iff.rfl

/-- Every order-convergent net on a directed preorder is order-Cauchy. -/
theorem OrderTendsto.isOrderCauchyNet [IsDirectedOrder Γ] [IsOrderedAddMonoid E]
    (hx : OrderTendsto x a) : IsOrderCauchyNet x := by
  obtain ⟨_, ⟨s₀, hs₀⟩, _, _, hbound⟩ := orderTendsto_iff.mp hx; obtain ⟨γ₀, _⟩ := hbound s₀ hs₀
  simpa only [isOrderCauchyNet_iff, Function.comp_apply, sub_self] using
    (orderTendsto_comp_cofinal (Λ := Γ × Γ) hx fun α₀ ↦
      ⟨(α₀, γ₀), fun _ hq ↦ (Prod.mk_le_mk.mp hq).1⟩).sub
    (orderTendsto_comp_cofinal (Λ := Γ × Γ) hx fun α₀ ↦
      ⟨(γ₀, α₀), fun _ hq ↦ (Prod.mk_le_mk.mp hq).2⟩)

/-- `x : Γ → E` *unbounded order-converges* to `a` if `|x α - a| ⊓ u →^o 0` for all `u ≥ 0`. -/
def UnboundedOrderTendsto (x : Γ → E) (a : E) : Prop :=
  ∀ u : E, 0 ≤ u → OrderTendsto (fun α ↦ |x α - a| ⊓ u) 0

lemma unboundedOrderTendsto_def (x : Γ → E) (a : E) :
    UnboundedOrderTendsto x a = (∀ u : E, 0 ≤ u → OrderTendsto (fun α ↦ |x α - a| ⊓ u) 0) := rfl

@[simp, grind =] lemma unboundedOrderTendsto_iff :
    UnboundedOrderTendsto x a ↔ ∀ u : E, 0 ≤ u → OrderTendsto (fun α ↦ |x α - a| ⊓ u) 0 := Iff.rfl

/-- `x : Γ → E` is *unbounded order-Cauchy* if `(q.1, q.2) ↦ x q.1 - x q.2` $uo$-tends to `0`. -/
def IsUnboundedOrderCauchy (x : Γ → E) : Prop :=
  UnboundedOrderTendsto (fun q : Γ × Γ ↦ x q.1 - x q.2) 0

lemma isUnboundedOrderCauchy_def (x : Γ → E) :
    IsUnboundedOrderCauchy x = UnboundedOrderTendsto (fun q : Γ × Γ ↦ x q.1 - x q.2) 0 := rfl

@[simp, grind =] lemma isUnboundedOrderCauchy_iff :
    IsUnboundedOrderCauchy x ↔ UnboundedOrderTendsto (fun q : Γ × Γ ↦ x q.1 - x q.2) 0 := Iff.rfl

/-- Translation equivalence: `x_α →^{uo} a` if and only if `(x_α - a) →^{uo} 0`. -/
theorem unboundedOrderTendsto_sub_zero_iff :
    UnboundedOrderTendsto x a ↔ UnboundedOrderTendsto (fun α ↦ x α - a) 0 := by
  simp only [unboundedOrderTendsto_iff, sub_zero]

/-- Unbounded order convergence is preserved by negation. -/
theorem UnboundedOrderTendsto.neg (hx : UnboundedOrderTendsto x a) :
    UnboundedOrderTendsto (fun α ↦ -x α) (-a) := fun u hu ↦ by
  have hEq : (fun α ↦ |-x α - -a| ⊓ u) = fun α ↦ |x α - a| ⊓ u :=
    funext fun α ↦ by rw [show -x α - -a = -(x α - a) by abel, abs_neg]
  rw [hEq]; exact hx u hu
end UODefs
/-! ### Section 3: Full Calculus of Unbounded Order Convergence -/

section UOCalculus
private lemma unboundedOrderTendsto_comp_cofinal {Γ Λ E : Type*} [Preorder Γ] [Preorder Λ]
    [AddCommGroup E] [Lattice E] {x : Γ → E} {a : E} {φ : Λ → Γ}
    (hx : UnboundedOrderTendsto x a) (hφ : ∀ α₀ : Γ, ∃ β₀ : Λ, ∀ β ≥ β₀, α₀ ≤ φ β) :
    UnboundedOrderTendsto (x ∘ φ) a := fun u hu ↦ orderTendsto_comp_cofinal (hx u hu) hφ

/-- Subnet/cofinal `atTop` reindexing preserves `UnboundedOrderTendsto`. -/
theorem UnboundedOrderTendsto.comp_tendsto_atTop {Γ Λ E : Type*} [Preorder Γ]
    [Preorder Λ] [Nonempty Λ] [IsDirectedOrder Λ] [AddCommGroup E] [Lattice E]
    {x : Γ → E} {a : E} {φ : Λ → Γ}
    (hx : UnboundedOrderTendsto x a) (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop) :
    UnboundedOrderTendsto (x ∘ φ) a :=
  unboundedOrderTendsto_comp_cofinal hx fun α₀ ↦ Filter.mem_atTop_sets.mp (hφ (Filter.mem_atTop α₀))

private lemma orderTendsto_zero_of_nonneg_le {Γ E : Type*} [Preorder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {f g : Γ → E}
    (hg : OrderTendsto g 0) (hf0 : ∀ α, 0 ≤ f α) (hle : ∀ α, f α ≤ g α) : OrderTendsto f 0 := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := orderTendsto_iff.mp hg
  refine orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs; exact ⟨α₀, fun α hα ↦ by
    rw [sub_zero, abs_of_nonneg (hf0 α)]
    exact (hle α).trans <| (le_abs_self _).trans <| by simpa only [sub_zero] using hα₀ α hα⟩

private lemma nonempty_of_unboundedOrderTendsto {Γ E : Type*} [Preorder Γ]
    [AddCommGroup E] [Lattice E] {x : Γ → E} {a : E} (hx : UnboundedOrderTendsto x a) :
    Nonempty Γ :=
  let ⟨_, ⟨s, hs⟩, _, _, hbound⟩ := orderTendsto_iff.mp (hx 0 le_rfl)
  let ⟨α₀, _⟩ := hbound s hs; ⟨α₀⟩

section OrderedGroupCalculus
variable {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
/-- Order convergence implies unbounded order convergence. -/
theorem OrderTendsto.unboundedOrderTendsto {x : Γ → E} {a : E} (hx : OrderTendsto x a) :
    UnboundedOrderTendsto x a := fun u hu ↦ by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := orderTendsto_iff.mp hx
  refine orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs; exact ⟨α₀, fun α hα ↦ by
    rw [sub_zero, abs_of_nonneg (le_inf (abs_nonneg _) hu)]; exact inf_le_left.trans (hα₀ α hα)⟩

/-- Every order-Cauchy net is unbounded order-Cauchy. -/
theorem IsOrderCauchyNet.isUnboundedOrderCauchy {x : Γ → E} (hx : IsOrderCauchyNet x) :
    IsUnboundedOrderCauchy x := OrderTendsto.unboundedOrderTendsto hx

/-- A constant net on a nonempty preorder unbounded order-converges to its value. -/
theorem unboundedOrderTendsto_const [Nonempty Γ] (a : E) :
    UnboundedOrderTendsto (fun _ : Γ ↦ a) a :=
  OrderTendsto.unboundedOrderTendsto (orderTendsto_const a)

private lemma unboundedOrderTendsto_of_abs_le {x y : Γ → E} {a b : E}
    (hx : UnboundedOrderTendsto x a) (hle : ∀ α, |y α - b| ≤ |x α - a|) :
    UnboundedOrderTendsto y b := fun u hu ↦
  orderTendsto_zero_of_nonneg_le (hx u hu) (fun _ ↦ le_inf (abs_nonneg _) hu)
    fun α ↦ inf_le_inf_right u (hle α)

/-- Unbounded order convergence is preserved by lattice modulus `|·|`. -/
theorem UnboundedOrderTendsto.abs {x : Γ → E} {a : E} (hx : UnboundedOrderTendsto x a) :
    UnboundedOrderTendsto (fun α ↦ |x α|) |a| :=
  unboundedOrderTendsto_of_abs_le hx fun α ↦ abs_abs_sub_abs_le (x α) a

/-- Unbounded order convergence is preserved by positive part `x⁺`. -/
theorem UnboundedOrderTendsto.posPart {x : Γ → E} {a : E} (hx : UnboundedOrderTendsto x a) :
    UnboundedOrderTendsto (fun α ↦ (x α)⁺) a⁺ :=
  unboundedOrderTendsto_of_abs_le hx fun α ↦ by
    simpa only [posPart_def] using abs_sup_sub_sup_le_abs (x α) a 0

/-- Unbounded order convergence is preserved by negative part `x⁻`. -/
theorem UnboundedOrderTendsto.negPart {x : Γ → E} {a : E} (hx : UnboundedOrderTendsto x a) :
    UnboundedOrderTendsto (fun α ↦ (x α)⁻) a⁻ := by simpa only [posPart_neg] using hx.neg.posPart

/-- Unbounded order convergence is preserved by real scalar multiplication. -/
theorem UnboundedOrderTendsto.smul [Module ℝ E] [PosSMulMono ℝ E] {x : Γ → E} {a : E}
    (r : ℝ) (hx : UnboundedOrderTendsto x a) :
    UnboundedOrderTendsto (fun α ↦ r • x α) (r • a) := fun u hu ↦ by
  let _ : Nonempty Γ := nonempty_of_unboundedOrderTendsto hx
  rcases eq_or_ne r 0 with rfl | hr
  · have hEq : (fun α : Γ ↦ |(0 : ℝ) • x α - (0 : ℝ) • a| ⊓ u) = fun _ ↦ 0 :=
      funext fun _ ↦ by simp [inf_eq_left.mpr hu]
    rw [hEq]; exact orderTendsto_const 0
  · have hpos : 0 < |r| := abs_pos.mpr hr
    have hscaled := (hx (|r|⁻¹ • u) (smul_nonneg (inv_nonneg.mpr hpos.le) hu)).smul |r|
    have hEq : (fun α ↦ |r| • (|x α - a| ⊓ (|r|⁻¹ • u))) = fun α ↦ |r • x α - r • a| ⊓ u :=
      funext fun _ ↦ by
        rw [smul_inf_of_nonneg hpos.le, smul_inv_smul₀ hpos.ne', ← smul_sub,
          VectorLattice.abs_smul]
    rwa [hEq, smul_zero] at hscaled

section DirectedCalculus
variable [IsDirectedOrder Γ] {x y : Γ → E} {a b : E}
/-- Eventually order-bounded $uo$-convergent nets on a directed preorder are order-convergent. -/
theorem UnboundedOrderTendsto.orderTendsto_of_eventually_bdd (hx : UnboundedOrderTendsto x a)
    (hbdd : ∃ α₀ : Γ, ∃ v : E, 0 ≤ v ∧ ∀ α ≥ α₀, |x α| ≤ v) : OrderTendsto x a := by
  obtain ⟨α₀, v, hv0, hv⟩ := hbdd; set u := v + |a|
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := orderTendsto_iff.mp (hx u (add_nonneg hv0 (abs_nonneg a)))
  refine orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₁, hα₁⟩ := hbound s hs; obtain ⟨α₂, h₀, h₁⟩ := exists_ge_ge α₀ α₁
  refine ⟨α₂, fun α hα ↦ ?_⟩
  have hle_u : |x α - a| ≤ u := (sub_eq_add_neg (x α) a ▸ abs_add_le (x α) (-a)).trans
    ((abs_neg a).symm ▸ add_le_add_left (hv α (h₀.trans hα)) |a|)
  exact (le_abs_self _).trans <|
    by simpa only [inf_eq_left.mpr hle_u, sub_zero] using hα₁ α (h₁.trans hα)

/-- Limits under unbounded order convergence on a directed preorder are unique. -/
theorem UnboundedOrderTendsto.unique (ha : UnboundedOrderTendsto x a)
    (hb : UnboundedOrderTendsto x b) : a = b := by
  let _ : Nonempty Γ := nonempty_of_unboundedOrderTendsto ha
  set u := |a - b|; have hu : 0 ≤ u := abs_nonneg (a - b)
  have hsum : OrderTendsto (fun α ↦ (|x α - a| ⊓ u) + (|x α - b| ⊓ u)) 0 := by
    simpa only [add_zero] using (ha u hu).add (hb u hu)
  have hconst0 : OrderTendsto (fun _ : Γ ↦ u) 0 :=
    orderTendsto_zero_of_nonneg_le hsum (fun _ ↦ hu) fun α ↦ by
      have htri : u ≤ |x α - a| + |x α - b| :=
        (show |a - b| = |(a - x α) + (x α - b)| by abel_nf).trans_le
          ((abs_add_le _ _).trans_eq (by rw [abs_sub_comm a (x α)]))
      exact (inf_idem u).symm.trans_le <| (inf_le_inf_right u htri).trans
        (inf_add_le_add_inf (abs_nonneg _) (abs_nonneg _) hu)
  exact sub_eq_zero.mp (abs_eq_zero'.mp ((orderTendsto_const u).unique hconst0))

private lemma unboundedOrderTendsto_of_abs_le_add {z : Γ → E} {c : E}
    (hx : UnboundedOrderTendsto x a) (hy : UnboundedOrderTendsto y b)
    (hle : ∀ α, |z α - c| ≤ |x α - a| + |y α - b|) : UnboundedOrderTendsto z c := fun u hu ↦ by
  have hsum : OrderTendsto (fun α ↦ (|x α - a| ⊓ u) + (|y α - b| ⊓ u)) 0 := by
    simpa only [add_zero] using (hx u hu).add (hy u hu)
  exact orderTendsto_zero_of_nonneg_le hsum (fun _ ↦ le_inf (abs_nonneg _) hu) fun α ↦
    (inf_le_inf_right u (hle α)).trans (inf_add_le_add_inf (abs_nonneg _) (abs_nonneg _) hu)

/-- Unbounded order convergence is preserved by addition of nets on a directed preorder. -/
theorem UnboundedOrderTendsto.add (hx : UnboundedOrderTendsto x a)
    (hy : UnboundedOrderTendsto y b) : UnboundedOrderTendsto (fun α ↦ x α + y α) (a + b) :=
  unboundedOrderTendsto_of_abs_le_add hx hy fun α ↦
    (show |x α + y α - (a + b)| = |(x α - a) + (y α - b)| by abel_nf).trans_le (abs_add_le _ _)

/-- Unbounded order convergence is preserved by subtraction of nets on a directed preorder. -/
theorem UnboundedOrderTendsto.sub (hx : UnboundedOrderTendsto x a)
    (hy : UnboundedOrderTendsto y b) : UnboundedOrderTendsto (fun α ↦ x α - y α) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Every $uo$-convergent net on a directed preorder is $uo$-Cauchy. -/
theorem UnboundedOrderTendsto.isUnboundedOrderCauchy (hx : UnboundedOrderTendsto x a) :
    IsUnboundedOrderCauchy x := by
  let ⟨γ₀⟩ := nonempty_of_unboundedOrderTendsto hx
  simpa only [isUnboundedOrderCauchy_iff, Function.comp_apply, sub_self] using
    (unboundedOrderTendsto_comp_cofinal (Λ := Γ × Γ) hx fun α₀ ↦
      ⟨(α₀, γ₀), fun _ hq ↦ (Prod.mk_le_mk.mp hq).1⟩).sub
    (unboundedOrderTendsto_comp_cofinal (Λ := Γ × Γ) hx fun α₀ ↦
      ⟨(γ₀, α₀), fun _ hq ↦ (Prod.mk_le_mk.mp hq).2⟩)

/-- Unbounded order convergence is preserved by real linear combinations on a directed preorder. -/
theorem UnboundedOrderTendsto.linear_combination [Module ℝ E] [PosSMulMono ℝ E]
    (hx : UnboundedOrderTendsto x a) (hy : UnboundedOrderTendsto y b) (r s : ℝ) :
    UnboundedOrderTendsto (fun α ↦ r • x α + s • y α) (r • a + s • b) := (hx.smul r).add (hy.smul s)

/-- Unbounded order convergence is preserved by binary suprema `⊔` on a directed preorder. -/
theorem UnboundedOrderTendsto.sup (hx : UnboundedOrderTendsto x a)
    (hy : UnboundedOrderTendsto y b) : UnboundedOrderTendsto (fun α ↦ x α ⊔ y α) (a ⊔ b) :=
  unboundedOrderTendsto_of_abs_le_add hx hy fun α ↦
    ((show |(x α ⊔ y α) - (a ⊔ b)| = |((x α ⊔ y α) - (a ⊔ y α)) + ((a ⊔ y α) - (a ⊔ b))| by
        abel_nf).trans_le (abs_add_le _ _)).trans
      (add_le_add (abs_sup_sub_sup_le_abs (x α) a (y α))
        (by simpa only [sup_comm] using abs_sup_sub_sup_le_abs (y α) b a))

/-- Unbounded order convergence is preserved by binary infima `⊓` on a directed preorder. -/
theorem UnboundedOrderTendsto.inf (hx : UnboundedOrderTendsto x a)
    (hy : UnboundedOrderTendsto y b) : UnboundedOrderTendsto (fun α ↦ x α ⊓ y α) (a ⊓ b) :=
  unboundedOrderTendsto_of_abs_le_add hx hy fun α ↦
    ((show |(x α ⊓ y α) - (a ⊓ b)| = |((x α ⊓ y α) - (a ⊓ y α)) + ((a ⊓ y α) - (a ⊓ b))| by
        abel_nf).trans_le (abs_add_le _ _)).trans
      (add_le_add (abs_inf_sub_inf_le_abs (x α) a (y α))
        (by simpa only [inf_comm] using abs_inf_sub_inf_le_abs (y α) b a))
end DirectedCalculus
end OrderedGroupCalculus
end UOCalculus
section ProductNets
variable {Γ₁ Γ₂ E : Type*} [Preorder Γ₁] [IsDirectedOrder Γ₁] [Preorder Γ₂] [IsDirectedOrder Γ₂]
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x : Γ₁ → E} {y : Γ₂ → E} {a b : E}
/-- Product-net binary supremum `⊔` preserves `UnboundedOrderTendsto`. -/
theorem UnboundedOrderTendsto.prod_sup (hx : UnboundedOrderTendsto x a)
    (hy : UnboundedOrderTendsto y b) :
    UnboundedOrderTendsto (fun q : Γ₁ × Γ₂ ↦ x q.1 ⊔ y q.2) (a ⊔ b) :=
  let ⟨γ₁⟩ := nonempty_of_unboundedOrderTendsto hx; let ⟨γ₂⟩ := nonempty_of_unboundedOrderTendsto hy
  (unboundedOrderTendsto_comp_cofinal hx fun α₀ ↦
    ⟨(α₀, γ₂), fun _ hq ↦ (Prod.mk_le_mk.mp hq).1⟩).sup
  (unboundedOrderTendsto_comp_cofinal hy fun β₀ ↦
    ⟨(γ₁, β₀), fun _ hq ↦ (Prod.mk_le_mk.mp hq).2⟩)

/-- Product-net binary infimum `⊓` preserves `UnboundedOrderTendsto`. -/
theorem UnboundedOrderTendsto.prod_inf (hx : UnboundedOrderTendsto x a)
    (hy : UnboundedOrderTendsto y b) :
    UnboundedOrderTendsto (fun q : Γ₁ × Γ₂ ↦ x q.1 ⊓ y q.2) (a ⊓ b) :=
  let ⟨γ₁⟩ := nonempty_of_unboundedOrderTendsto hx; let ⟨γ₂⟩ := nonempty_of_unboundedOrderTendsto hy
  (unboundedOrderTendsto_comp_cofinal hx fun α₀ ↦
    ⟨(α₀, γ₂), fun _ hq ↦ (Prod.mk_le_mk.mp hq).1⟩).inf
  (unboundedOrderTendsto_comp_cofinal hy fun β₀ ↦
    ⟨(γ₁, β₀), fun _ hq ↦ (Prod.mk_le_mk.mp hq).2⟩)
end ProductNets

section MonotoneUO
private lemma unboundedOrderTendsto_zero_of_eventually_eq_zero {Γ E : Type*} [Preorder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {z : Γ → E} {α₀ : Γ}
    (hz : ∀ α ≥ α₀, z α = 0) : UnboundedOrderTendsto z 0 :=
  OrderTendsto.unboundedOrderTendsto <| orderTendsto_iff.mpr
    ⟨{0}, Set.singleton_nonempty 0, directedOn_singleton 0, isGLB_singleton,
      fun _ hs ↦ ⟨α₀, fun α hα ↦ by rw [Set.mem_singleton_iff.mp hs, hz α hα, sub_zero, abs_zero]⟩⟩
variable {Γ E : Type*} [Preorder Γ] [IsDirectedOrder Γ]
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x : Γ → E} {a : E}
/-- Monotone $uo$-convergent nets on a directed preorder have their limit as `IsLUB`. -/
theorem UnboundedOrderTendsto.isLUB_of_monotone (hmono : Monotone x)
    (hx : UnboundedOrderTendsto x a) : IsLUB (Set.range x) a := by
  let _ : Nonempty Γ := nonempty_of_unboundedOrderTendsto hx
  refine ⟨fun _ ⟨α₀, hEq⟩ ↦ hEq ▸ sub_nonpos.mp (posPart_eq_zero.mp <|
    (((unboundedOrderTendsto_const (x α₀)).sub hx).posPart).unique
      (unboundedOrderTendsto_zero_of_eventually_eq_zero fun α hα ↦
        posPart_eq_zero.mpr (sub_nonpos.mpr (hmono hα)))), fun b hb ↦
    sub_nonpos.mp (posPart_eq_zero.mp <|
      ((hx.sub (unboundedOrderTendsto_const b)).posPart).unique
        (unboundedOrderTendsto_zero_of_eventually_eq_zero (α₀ := Classical.arbitrary Γ) fun α _ ↦
          posPart_eq_zero.mpr (sub_nonpos.mpr (hb ⟨α, rfl⟩))))⟩

/-- Antitone $uo$-convergent nets on a directed preorder have their limit as `IsGLB`. -/
theorem UnboundedOrderTendsto.isGLB_of_antitone (hanti : Antitone x)
    (hx : UnboundedOrderTendsto x a) : IsGLB (Set.range x) a := by
  have hlub : IsLUB (Set.range fun α ↦ -x α) (-a) :=
    hx.neg.isLUB_of_monotone fun _ _ h ↦ neg_le_neg (hanti h)
  rw [show (fun α ↦ -x α) = Neg.neg ∘ x from rfl, Set.range_comp] at hlub
  exact isLUB_neg_iff_isGLB.mp hlub

/-- Any monotone $uo$-convergent net on a directed preorder order-converges to its $uo$-limit. -/
theorem UnboundedOrderTendsto.orderTendsto_of_monotone (hmono : Monotone x)
    (hx : UnboundedOrderTendsto x a) : OrderTendsto x a := by
  let ⟨α₀⟩ := nonempty_of_unboundedOrderTendsto hx; have hlub := hx.isLUB_of_monotone hmono
  exact hx.orderTendsto_of_eventually_bdd
    ⟨α₀, |x α₀| ⊔ |a|, le_sup_of_le_left (abs_nonneg _), fun α hα ↦ abs_le'.mpr
      ⟨(hlub.1 ⟨α, rfl⟩).trans ((le_abs_self a).trans le_sup_right),
        (neg_le_neg (hmono hα)).trans ((neg_le_abs (x α₀)).trans le_sup_left)⟩⟩

/-- Any antitone $uo$-convergent net on a directed preorder order-converges to its $uo$-limit. -/
theorem UnboundedOrderTendsto.orderTendsto_of_antitone (hanti : Antitone x)
    (hx : UnboundedOrderTendsto x a) : OrderTendsto x a := by
  simpa only [neg_neg] using
    (hx.neg.orderTendsto_of_monotone fun _ _ h ↦ neg_le_neg (hanti h)).neg
end MonotoneUO

/-! ### Section 4: $uo$-Closed Sets, Kelley Lift, and Projection-Band Preservation -/

section UOClosed
universe u w
/-- A subset `A : Set E` is *$uo$-closed* in `E : Type u` if it contains the limit of every
nonempty directed net in `A` indexed in `Type u` that $uo$-converges in `E`. -/
def IsUOClosed {E : Type u} [AddCommGroup E] [Lattice E] (A : Set E) : Prop :=
  ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → E) (a : E),
    (∀ α, x α ∈ A) → UnboundedOrderTendsto x a → a ∈ A

lemma isUOClosed_def {E : Type u} [AddCommGroup E] [Lattice E] (A : Set E) :
    IsUOClosed A = (∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
      (x : Γ → E) (a : E), (∀ α, x α ∈ A) → UnboundedOrderTendsto x a → a ∈ A) := rfl

@[simp, grind =] lemma isUOClosed_iff {E : Type u} [AddCommGroup E] [Lattice E] {A : Set E} :
    IsUOClosed A ↔ ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
      (x : Γ → E) (a : E), (∀ α, x α ∈ A) → UnboundedOrderTendsto x a → a ∈ A := Iff.rfl

private structure UOKelleyIndex {E : Type u} (P : Type u) (Q : Finset P → E → Prop) : Type u where
  (reqs : Finset P) (val : E) (mem : Q reqs val)

private lemma exists_ge_finset {Γ α : Type*} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
    (f : α → Γ) (s : Finset α) : ∃ γ : Γ, ∀ p ∈ s, f p ≤ γ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary Γ, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨γ₁, hγ₁⟩ := ih; obtain ⟨γ, h₁, h₂⟩ := exists_ge_ge (f p) γ₁
    exact ⟨γ, fun q hq ↦ (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ h₁)
      fun h ↦ (hγ₁ q h).trans h₂⟩

/-- **Universe-polymorphic Kelley lift**: if `A : Set E` (`E : Type u`) is $uo$-closed, then `A`
contains the limit of every nonempty directed net `x : Γ → E` in `A` indexed by `Γ : Type w` in
any universe `w` that $uo$-converges in `E`. -/
theorem IsUOClosed.mem_of_unboundedOrderTendsto {E : Type u} {Γ : Type w}
    [AddCommGroup E] [Lattice E] [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
    {A : Set E} (hA : IsUOClosed A) {x : Γ → E} {a : E}
    (hxA : ∀ α : Γ, x α ∈ A) (hx : UnboundedOrderTendsto x a) : a ∈ A := by
  classical
  let hU : ∀ u : ↥(positiveCone E), OrderTendsto (fun α ↦ |x α - a| ⊓ u.1) 0 :=
    fun u ↦ hx u.1 (mem_positiveCone.mp u.2)
  let S : ↥(positiveCone E) → Set E := fun u ↦ (orderTendsto_iff.mp (hU u)).choose
  have hS : ∀ u : ↥(positiveCone E), (S u).Nonempty ∧ DirectedOn (· ≥ ·) (S u) ∧
      IsGLB (S u) 0 ∧ ∀ s ∈ S u, ∃ α₀ : Γ, ∀ α ≥ α₀, |(|x α - a| ⊓ u.1) - 0| ≤ s :=
    fun u ↦ (orderTendsto_iff.mp (hU u)).choose_spec
  let P : Type u := Σ u : ↥(positiveCone E), ↥(S u)
  let α₀ : P → Γ := fun p ↦ ((hS p.1).2.2.2 p.2.1 p.2.2).choose
  have hα₀ : ∀ (p : P) (α : Γ), α₀ p ≤ α → |(|x α - a| ⊓ p.1.1) - 0| ≤ p.2.1 :=
    fun p ↦ ((hS p.1).2.2.2 p.2.1 p.2.2).choose_spec
  let Δ : Type u := UOKelleyIndex P (fun R e ↦ ∃ α : Γ, (∀ p ∈ R, α₀ p ≤ α) ∧ x α = e)
  let _ : Preorder Δ :=
    { le := fun δ₁ δ₂ ↦ δ₁.reqs ⊆ δ₂.reqs
      le_refl := fun _ ↦ Finset.Subset.refl _, le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂ }
  let γ₀ : Γ := Classical.arbitrary Γ; have _ : Nonempty Δ := ⟨⟨∅, x γ₀, γ₀, by simp, rfl⟩⟩
  have hdirΔ : IsDirectedOrder Δ := ⟨fun δ₁ δ₂ ↦
    let ⟨γ, hγ⟩ := exists_ge_finset α₀ (δ₁.reqs ∪ δ₂.reqs)
    ⟨⟨δ₁.reqs ∪ δ₂.reqs, x γ, γ, hγ, rfl⟩, Finset.subset_union_left, Finset.subset_union_right⟩⟩
  have hy : UnboundedOrderTendsto (fun δ : Δ ↦ δ.val) a := fun u hu ↦ by
    let u' : ↥(positiveCone E) := ⟨u, mem_positiveCone.mpr hu⟩
    refine orderTendsto_iff.mpr ⟨S u', (hS u').1, (hS u').2.1, (hS u').2.2.1, fun s hs ↦ ?_⟩
    let p₀ : P := ⟨u', ⟨s, hs⟩⟩
    refine ⟨⟨{p₀}, x (α₀ p₀), α₀ p₀, by simp, rfl⟩, fun δ hδ ↦ ?_⟩
    obtain ⟨α, hα, hEq⟩ := δ.mem; dsimp only; rw [← hEq]
    exact hα₀ p₀ α (hα p₀ (hδ (Finset.mem_singleton_self p₀)))
  exact hA (fun δ : Δ ↦ δ.val) a (fun δ ↦ let ⟨α, _, hEq⟩ := δ.mem; hEq ▸ hxA α) hy

/-- The positive cone `positiveCone E` is $uo$-closed in every lattice-ordered abelian group. -/
theorem isUOClosed_positiveCone {E : Type u} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] :
    IsUOClosed (positiveCone E) :=
  fun _ _ _ _ x _ hxA hx ↦ mem_positiveCone.mpr <| negPart_eq_zero.mp <| hx.negPart.unique <| by
    have hEq : (fun α ↦ (x α)⁻) = fun _ ↦ 0 :=
      funext fun α ↦ negPart_eq_zero.mpr (mem_positiveCone.mp (hxA α))
    rw [hEq]; exact unboundedOrderTendsto_const 0

/-- Every band `B : Submodule ℝ E` in a real vector lattice is $uo$-closed. -/
theorem IsBand.isUOClosed {E : Type u} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] {B : Submodule ℝ E} (hB : IsBand B) : IsUOClosed (B : Set E) := by
  have hnonneg : ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
      (x : Γ → E) (a : E), (∀ α, x α ∈ B ∧ 0 ≤ x α) → 0 ≤ a →
      UnboundedOrderTendsto x a → a ∈ B := fun Γ _ _ _ x a hxB ha0 hx ↦ by
    let y : Γ → E := fun α ↦ x α ⊓ a
    have hyB : ∀ α, y α ∈ B := fun α ↦
      hB.isOrderIdeal.mem_of_nonneg_of_le (le_inf (hxB α).2 ha0) inf_le_left (hxB α).1
    have hy_ord : OrderTendsto y a := by
      obtain ⟨S, hne, hdir, hglb, hbound⟩ := orderTendsto_iff.mp (hx a ha0)
      refine orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
      obtain ⟨α₀, hα₀⟩ := hbound s hs; refine ⟨α₀, fun α hα ↦ ?_⟩
      have hle_diff : |y α - a| ≤ |x α - a| := by
        simpa only [y, inf_idem] using abs_inf_sub_inf_le_abs (x α) a a
      have hle_a : |y α - a| ≤ a := (abs_of_nonpos (sub_nonpos.mpr inf_le_right)).trans_le
        ((neg_sub _ _).trans_le (sub_le_self a (le_inf (hxB α).2 ha0)))
      exact (le_inf hle_diff hle_a).trans <|
        (le_abs_self _).trans <| by simpa only [sub_zero] using hα₀ α hα
    refine hB.lub_mem (S := {b : E | b ∈ B ∧ 0 ≤ b ∧ b ≤ a}) (fun _ hb ↦ hb.1)
      ⟨fun _ hb ↦ hb.2.2, fun w hw ↦ ?_⟩
    have hyw : ∀ α, y α ⊔ w = w := fun α ↦
      sup_eq_right.mpr (hw ⟨hyB α, le_inf (hxB α).2 ha0, inf_le_right⟩)
    exact le_sup_left.trans_eq ((hy_ord.sup (orderTendsto_const w)).unique
      (by simpa only [hyw] using orderTendsto_const (Γ := Γ) w))
  intro Γ _ _ _ x a hxB hx; rw [← posPart_sub_negPart a]
  exact B.sub_mem
    (hnonneg (fun α ↦ (x α)⁺) a⁺
      (fun α ↦ ⟨hB.isOrderIdeal.posPart_mem (hxB α), posPart_nonneg _⟩) (posPart_nonneg a)
      hx.posPart)
    (hnonneg (fun α ↦ (x α)⁻) a⁻
      (fun α ↦ ⟨hB.isOrderIdeal.negPart_mem (hxB α), negPart_nonneg _⟩) (negPart_nonneg a)
      hx.negPart)
end UOClosed

section BandProjUO
variable {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]
/-- Band projections preserve unbounded order convergence in `E`. -/
theorem UnboundedOrderTendsto.bandProj {B : Submodule ℝ E} (hB : IsProjectionBand B)
    {x : Γ → E} {a : E} (hx : UnboundedOrderTendsto x a) :
    UnboundedOrderTendsto (fun α ↦ VectorLattice.bandProj B hB (x α))
      (VectorLattice.bandProj B hB a) :=
  unboundedOrderTendsto_of_abs_le hx fun α ↦ by
    rw [← map_sub]; exact (isFragment_bandProj B hB (x α - a)).abs_le

private lemma orderTendsto_toRieszSubspace_of_coe {B : Submodule ℝ E} (hB : IsProjectionBand B)
    {z : Γ → ↥(hB.toRieszSubspace)} {b : ↥(hB.toRieszSubspace)}
    (hE : OrderTendsto (fun α ↦ (z α : E)) (b : E)) : OrderTendsto z b := by
  let P := VectorLattice.bandProj B hB
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := orderTendsto_iff.mp hE
  let f : E → ↥(hB.toRieszSubspace) := fun s ↦ ⟨P s, bandProj_mem B hB s⟩
  refine orderTendsto_iff.mpr ⟨f '' S, hne.image f, ?_,
    ⟨fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ bandProj_nonneg B hB (hglb.1 hs), fun w hw ↦ hglb.2 fun s hs ↦
      (show (w : E) ≤ P s from hw ⟨s, hs, rfl⟩).trans (bandProj_le B hB (hglb.1 hs))⟩, ?_⟩
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩; obtain ⟨s₃, hs₃, h₁, h₂⟩ := hdir _ hs₁ _ hs₂
    exact ⟨f s₃, ⟨s₃, hs₃, rfl⟩, bandProj_mono B hB h₁, bandProj_mono B hB h₂⟩
  · rintro _ ⟨s, hs, rfl⟩; obtain ⟨α₀, hα₀⟩ := hbound s hs; refine ⟨α₀, fun α hα ↦ ?_⟩
    change |(z α : E) - (b : E)| ≤ P s
    rw [← (bandProj_eq_self_iff hB).mpr
      (hB.isBand.isOrderIdeal.abs_mem (B.sub_mem (z α).2 b.2))]
    exact bandProj_mono B hB (hα₀ α hα)

/-- Band projections map $uo$-convergent nets in `E` to $uo$-convergent nets in
`↥(hB.toRieszSubspace)`. -/
theorem UnboundedOrderTendsto.bandProj_toRieszSubspace {B : Submodule ℝ E}
    (hB : IsProjectionBand B) {x : Γ → E} {a : E} (hx : UnboundedOrderTendsto x a) :
    UnboundedOrderTendsto
      (fun α ↦ (⟨VectorLattice.bandProj B hB (x α), bandProj_mem B hB (x α)⟩ :
        ↥(hB.toRieszSubspace)))
      ⟨VectorLattice.bandProj B hB a, bandProj_mem B hB a⟩ :=
  fun u hu ↦ orderTendsto_toRieszSubspace_of_coe hB ((hx.bandProj hB) (u : E) hu)
end BandProjUO

/-! ### Section 5: Gao–Troitsky–Xanthos Disjoint Nullity Theorem -/

section DisjointNullity
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
private lemma le_posPart_sub_of_inf_eq_zero {a b u : E} (hau : a ≤ u) (hinf : a ⊓ b = 0) :
    a ≤ (u - b)⁺ := by
  have heq : a = (a - b)⁺ :=
    calc a = a + -(a ⊓ b) := by rw [hinf, neg_zero, add_zero]
      _ = a + ((-b) ⊔ (-a)) := by rw [neg_inf, sup_comm]
      _ = (a + (-b)) ⊔ (a + (-a)) := (OrderIso.addLeft a).map_sup (-b) (-a)
      _ = (a - b)⁺ := by rw [← sub_eq_add_neg, add_neg_cancel, posPart_def]
  rw [heq, posPart_def, posPart_def]; exact sup_le_sup_right (sub_le_sub_right hau b) 0

private lemma eq_zero_of_forall_le_posPart_sub [IsArchimedeanLatticeGroup E] {v u : E}
    (hv0 : 0 ≤ v) (hvu : v ≤ u) (hstep : ∀ m : ℕ, v ≤ (u - m • v)⁺) : v = 0 := by
  refine IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hv0 (hv0.trans hvu) fun n ↦ ?_
  induction n with
  | zero => simpa using hv0.trans hvu
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | _
    · simpa using hvu
    · have hsup : (u - m • v)⁺ + m • v = u ⊔ m • v :=
        le_antisymm (add_le_of_le_sub_right
            (sup_le (sub_le_sub_right le_sup_left _) (sub_nonneg.mpr le_sup_right)))
          (sup_le ((sub_add_cancel u (m • v)).symm.trans_le (add_le_add_left (le_posPart _) _))
            ((zero_add (m • v)).symm.trans_le (add_le_add_left (posPart_nonneg _) _)))
      rw [succ_nsmul']
      exact (add_le_add_left (hstep m) (m • v)).trans_eq (hsup.trans (sup_eq_left.mpr ih))

/-- **Gao–Troitsky–Xanthos Disjoint Nullity Theorem**: in an Archimedean lattice-ordered abelian
group `E`, if `∀ β, ∃ α₀, ∀ α ≥ α₀, Disjoint (x α) (x β)`, then `UnboundedOrderTendsto x 0`. -/
theorem unboundedOrderTendsto_zero_of_eventually_disjoint {Γ : Type*} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] [IsArchimedeanLatticeGroup E] {x : Γ → E}
    (hdisj : ∀ β : Γ, ∃ α₀ : Γ, ∀ α ≥ α₀, Disjoint (x α) (x β)) :
    UnboundedOrderTendsto x 0 := fun u hu ↦ by
  let z : Γ → E := fun α ↦ |x α - 0| ⊓ u
  have hz0 : ∀ α, 0 ≤ z α := fun _ ↦ le_inf (abs_nonneg _) hu
  have hzu : ∀ α, z α ≤ u := fun _ ↦ inf_le_right
  let S : Set E := {s : E | ∃ α₀ : Γ, ∀ α ≥ α₀, z α ≤ s}
  have huS : u ∈ S := ⟨Classical.arbitrary Γ, fun α _ ↦ hzu α⟩
  refine orderTendsto_iff.mpr ⟨S, ⟨u, huS⟩, ?_, ⟨fun _ ⟨α₀, hα₀⟩ ↦ (hz0 α₀).trans (hα₀ α₀ le_rfl),
    ?_⟩, fun _ ⟨α₀, hα₀⟩ ↦ ⟨α₀, fun α hα ↦ by rw [sub_zero, abs_of_nonneg (hz0 α)]; exact hα₀ α hα⟩⟩
  · rintro s₁ ⟨α₁, hα₁⟩ s₂ ⟨α₂, hα₂⟩; obtain ⟨α₃, h₁, h₂⟩ := exists_ge_ge α₁ α₂
    exact ⟨s₁ ⊓ s₂, ⟨α₃, fun α hα ↦ le_inf (hα₁ α (h₁.trans hα)) (hα₂ α (h₂.trans hα))⟩,
      inf_le_left, inf_le_right⟩
  · intro w hw
    have hwpos_le : ∀ s ∈ S, w⁺ ≤ s := fun s hs ↦
      sup_le (hw hs) (let ⟨α₀, hα₀⟩ := hs; (hz0 α₀).trans (hα₀ α₀ le_rfl))
    have hv_zero : ∀ β : Γ, w⁺ ⊓ z β = 0 := fun β ↦ by
      refine eq_zero_of_forall_le_posPart_sub (le_inf (posPart_nonneg w) (hz0 β))
        (inf_le_right.trans (hzu β)) fun m ↦ ?_
      obtain ⟨α_β, hα_β⟩ := hdisj β
      have hmS : (u - m • z β)⁺ ∈ S := ⟨α_β, fun α hα ↦ by
        have hzz : z α ⊓ z β = 0 := le_antisymm
          ((inf_le_inf (inf_le_left.trans (by simp)) (inf_le_left.trans (by simp))).trans_eq
            ((disjoint_iff (x α) (x β)).mp (hα_β α hα))) (le_inf (hz0 α) (hz0 β))
        exact le_posPart_sub_of_inf_eq_zero (hzu α)
          (by simpa using nsmul_inf_nsmul_eq_zero hzz 1 m)⟩
      exact (inf_le_left.trans (hwpos_le _ hmS)).trans
        (sup_le_sup_right (sub_le_sub_left (nsmul_le_nsmul_right inf_le_right m) u) 0)
    refine posPart_eq_zero.mp (eq_zero_of_forall_le_posPart_sub (posPart_nonneg w)
      (hwpos_le u huS) fun m ↦ hwpos_le _ ⟨Classical.arbitrary Γ, fun α _ ↦ ?_⟩)
    have hzw : z α ⊓ w⁺ = 0 := (inf_comm (z α) w⁺).trans (hv_zero α)
    exact le_posPart_sub_of_inf_eq_zero (hzu α) (by simpa using nsmul_inf_nsmul_eq_zero hzw 1 m)

/-- **Gao–Troitsky–Xanthos Pairwise Disjoint Sequence Corollary**: every pairwise disjoint
sequence `x : ℕ → E` in an Archimedean lattice-ordered abelian group $uo$-converges to `0`. -/
theorem unboundedOrderTendsto_zero_of_pairwise_disjoint [IsArchimedeanLatticeGroup E]
    {x : ℕ → E} (hpair : Pairwise (fun m n ↦ Disjoint (x m) (x n))) :
    UnboundedOrderTendsto x 0 :=
  unboundedOrderTendsto_zero_of_eventually_disjoint fun k ↦
    ⟨k + 1, fun _ hn ↦ hpair (Nat.ne_of_gt hn)⟩
end DisjointNullity

/-! ### Section 6: Non-Vacuity and Separation Witnesses -/
section Witnesses
/-- Bundled Riesz subspace $c_{00} \subseteq (\mathbb{N} \to \mathbb{R})$ of finitely supported
real sequences. -/
def finitelySupportedRieszSubspace : VectorSublattice (ℕ → ℝ) :=
  IsOrderIdeal.toRieszSubspace (I :=
    { carrier := {f : ℕ → ℝ | {n : ℕ | f n ≠ 0}.Finite}, zero_mem' := by simp
      add_mem' := fun hf hg ↦ (hf.union hg).subset fun n hn ↦ by
        by_contra h; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hn (by simp [h.1, h.2])
      smul_mem' := fun _ _ hf ↦ hf.subset fun _ hn hfn ↦ hn (by simp [hfn]) })
    (isOrderIdeal_iff.mpr fun f _ hfg hg ↦ hg.subset fun n hfn hgn ↦
      hfn (abs_eq_zero.mp (le_antisymm (by simpa [hgn] using hfg n) (abs_nonneg (f n)))))

/-- Every single-coordinate pulse `Pi.single n r` belongs to `finitelySupportedRieszSubspace`. -/
theorem pi_single_mem_finitelySupportedRieszSubspace (n : ℕ) (r : ℝ) :
    (Pi.single n r : ℕ → ℝ) ∈ finitelySupportedRieszSubspace :=
  (Set.finite_singleton n).subset fun _ hk ↦ by
    by_contra hne; exact hk (Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hne r)

/-- Positive witness: `finitelySupportedRieszSubspace` is order-dense in `ℕ → ℝ`. -/
theorem isOrderDenseSet_finitelySupportedRieszSubspace :
    IsOrderDenseSet (finitelySupportedRieszSubspace : Set (ℕ → ℝ)) :=
  isOrderDenseSet_iff.mpr fun f hf ↦ by
    have hex : ∃ n : ℕ, 0 < f n := by
      by_contra h; push Not at h; exact hf.ne' (funext fun n ↦ le_antisymm (h n) (hf.le n))
    obtain ⟨n, hn⟩ := hex
    refine ⟨Pi.single n (f n), pi_single_mem_finitelySupportedRieszSubspace n (f n), ?_, ?_⟩
    · refine lt_of_le_of_ne (fun k ↦ ?_) fun h0 ↦ hn.ne' (by simpa using (congrFun h0 n).symm)
      change 0 ≤ (Pi.single n (f n) : ℕ → ℝ) k
      by_cases hkn : k = n <;> [subst hkn; skip]
      · simp [hn.le]
      · rw [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hkn]
    · intro k; by_cases hkn : k = n <;> [subst hkn; skip]
      · simp
      · rw [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hkn]; exact hf.le k

/-- Negative witness: `finitelySupportedRieszSubspace` is not majorizing in `ℕ → ℝ`. -/
theorem not_isMajorizing_finitelySupportedRieszSubspace :
    ¬ IsMajorizing (finitelySupportedRieszSubspace : Set (ℕ → ℝ)) := fun hmaj ↦ by
  obtain ⟨g, hg_fin, hle⟩ := isMajorizing_iff.mp hmaj (fun _ : ℕ ↦ (1 : ℝ))
  exact Set.infinite_univ (hg_fin.subset fun n _ hgn ↦ by linarith [hle n])

/-- The `n`-th standard basis vector `Pi.single n 1` inside `↥finitelySupportedRieszSubspace`. -/
def singleFinSupp (n : ℕ) : ↥finitelySupportedRieszSubspace :=
  ⟨Pi.single n (1 : ℝ), pi_single_mem_finitelySupportedRieszSubspace n 1⟩

@[simp] lemma coe_singleFinSupp (n : ℕ) : (singleFinSupp n : ℕ → ℝ) = Pi.single n (1 : ℝ) := rfl

private lemma pairwise_disjoint_pi_single (c : ℕ → ℝ) :
    Pairwise (fun m n : ℕ ↦ Disjoint (Pi.single m (c m) : ℕ → ℝ) (Pi.single n (c n))) :=
  fun m n hmn ↦ (disjoint_iff _ _).mpr <| funext fun k ↦ by
    change min |(Pi.single m (c m) : ℕ → ℝ) k| |(Pi.single n (c n) : ℕ → ℝ) k| = 0
    by_cases hkm : k = m <;> [subst hkm; skip]
    · rw [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hmn, abs_zero, min_eq_right (abs_nonneg _)]
    · rw [Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hkm, abs_zero, min_eq_left (abs_nonneg _)]

/-- Positive witness: `n ↦ Pi.single n (1 : ℝ)` in `ℕ → ℝ` $uo$-converges to `0`. -/
theorem unboundedOrderTendsto_pi_single_zero :
    UnboundedOrderTendsto (fun n : ℕ ↦ (Pi.single n (1 : ℝ) : ℕ → ℝ)) 0 :=
  unboundedOrderTendsto_zero_of_pairwise_disjoint (pairwise_disjoint_pi_single fun _ ↦ 1)

/-- Separation witness (part 1): `singleFinSupp` in $c_{00}$ $uo$-converges to `0`. -/
theorem unboundedOrderTendsto_singleFinSupp_zero : UnboundedOrderTendsto singleFinSupp 0 :=
  unboundedOrderTendsto_zero_of_pairwise_disjoint fun _ _ hmn ↦ (disjoint_iff _ _).mpr <|
    Subtype.ext <| (disjoint_iff _ _).mp (pairwise_disjoint_pi_single (fun _ ↦ 1) hmn)

/-- Separation witness (part 2): `singleFinSupp` does NOT order-converge to `0`. -/
theorem not_orderTendsto_singleFinSupp_zero : ¬ OrderTendsto singleFinSupp 0 := fun hord ↦ by
  obtain ⟨N, u, _, hu⟩ := hord.eventually_bdd; classical
  let s : Finset ℕ := u.2.toFinset; let m : ℕ := max N (s.sup id + 1)
  have hms : m ∉ s := fun hmem ↦ by have hle : m ≤ s.sup id := Finset.le_sup (f := id) hmem; omega
  have hum0 : (u : ℕ → ℝ) m = 0 := by by_contra hne; exact hms (u.2.mem_toFinset.mpr hne)
  have hbound : |(singleFinSupp m : ℕ → ℝ) m| ≤ (u : ℕ → ℝ) m := hu m (le_max_left _ _) m
  rw [coe_singleFinSupp, Pi.single_eq_same, abs_one, hum0] at hbound; linarith

/-- Separation witness in `ℕ → ℝ` (part 1): `(n, r) ↦ |r| • Pi.single n 1` $uo$-converges to `0`. -/
theorem unboundedOrderTendsto_scaled_pi_single_zero :
    UnboundedOrderTendsto (fun q : ℕ × ℝ ↦ |q.2| • (Pi.single q.1 (1 : ℝ) : ℕ → ℝ)) 0 :=
  unboundedOrderTendsto_zero_of_eventually_disjoint fun b ↦
    ⟨(b.1 + 1, b.2), fun a ha ↦ disjoint_smul_left |a.2| <| disjoint_smul_right |b.2| <|
      pairwise_disjoint_pi_single (fun _ ↦ 1) (Nat.ne_of_gt ha.1)⟩

/-- Separation witness in `ℕ → ℝ` (part 2): `(n, r) ↦ |r| • Pi.single n 1` does NOT $o$-converge. -/
theorem not_orderTendsto_scaled_pi_single_zero :
    ¬ OrderTendsto (fun q : ℕ × ℝ ↦ |q.2| • (Pi.single q.1 (1 : ℝ) : ℕ → ℝ)) 0 := fun hord ↦ by
  obtain ⟨q₀, u, _, hu⟩ := hord.eventually_bdd; let r : ℝ := max q₀.2 (u q₀.1 + 1)
  have hbound : |(|r| • (Pi.single q₀.1 (1 : ℝ) : ℕ → ℝ)) q₀.1| ≤ u q₀.1 :=
    hu (q₀.1, r) ⟨le_rfl, le_max_left _ _⟩ q₀.1
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, abs_abs] at hbound
  linarith [(le_max_right q₀.2 (u q₀.1 + 1)).trans (le_abs_self r)]

/-- Negative witness: `Set.Ioi (0 : ℝ)` is not $uo$-closed in `ℝ`. -/
theorem not_isUOClosed_Ioi_zero_real : ¬ IsUOClosed (Set.Ioi (0 : ℝ)) := fun hclosed ↦
  (lt_irrefl (0 : ℝ)) <| isUOClosed_iff.mp hclosed (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) 0
    (fun n ↦ inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
    (OrderTendsto.unboundedOrderTendsto orderTendsto_inv_succ_real)
end Witnesses
end VectorLattice
