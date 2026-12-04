module

public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Categorical and Equivariant Subgroup Transfer Systems

This module develops categorical transfer systems `PaperLib.AlgebraicTopology.LatticeTransfer P` on
a meet-semilattice `P` and equivariant subgroup transfer systems
`PaperLib.AlgebraicTopology.SubgroupTransfer G` on the subgroup lattice of a group `G`, following
Rubin (*Combinatorial $N_\infty$ operads*) and Balchin–Barnes–Roitzheim.

We construct the complete lattice structures on `LatticeTransfer P` and `SubgroupTransfer G`,
define the reflexive, conjugation, restriction, and transitive composition closure operators on
binary relations, prove Rubin's commutation identities and explicit 4-stage generation formulas
`generate_eq_comp_res_conj_refl` and `generate_eq_comp_conj_res_refl`, and establish the exact
characterization of the transposition-generated transfer system on
$\Sigma_3 = \mathrm{Perm}(\mathrm{Fin}\;3)$.

## Main declarations

- `PaperLib.Subgroup.conjMap`: inner conjugation `H ↦ g H g⁻¹` on `Subgroup G`, with preservation
  of lattice operations and cardinality.
- `PaperLib.AlgebraicTopology.LatticeTransfer`: categorical transfer systems on a meet-semilattice
  `P`, equipped with `CoeFun`, `CompleteLattice`, `LatticeTransfer.reflClosure`,
  `LatticeTransfer.resClosure`, `LatticeTransfer.compClosure`, `LatticeTransfer.generate`, and
  `LatticeTransfer.generate_apply_iff`.
- `PaperLib.AlgebraicTopology.SubgroupTransfer`: equivariant `G`-transfer systems on `Subgroup G`,
  equipped with `CoeFun`, `SubgroupTransfer.toLatticeTransfer`, `CompleteLattice`, `Finite`
  (for `[Finite G]`), `SubgroupTransfer.reflClosure`, `SubgroupTransfer.conjClosure`,
  `SubgroupTransfer.resClosure`, `SubgroupTransfer.compClosure`, and `SubgroupTransfer.generate`.
- `PaperLib.AlgebraicTopology.SubgroupTransfer.conjClosure_resClosure`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.generate_eq_comp_res_conj_refl`,
  `PaperLib.AlgebraicTopology.SubgroupTransfer.generate_eq_comp_conj_res_refl`: Rubin's closure
  commutation and explicit generation theorems.
- `PaperLib.AlgebraicTopology.sigma3SwapSubgroup`,
  `PaperLib.AlgebraicTopology.sigma3TranspositionTransfer`,
  `PaperLib.AlgebraicTopology.sigma3TranspositionTransfer_apply_iff`,
  `PaperLib.AlgebraicTopology.sigma3TranspositionTransfer_bot_top`,
  `PaperLib.AlgebraicTopology.not_sigma3TranspositionTransfer_alternating_top`: concrete
  $\Sigma_3$ transposition-transfer benchmark characterization.

## References

- J. Rubin, *Combinatorial $N_\infty$ operads*, Algebraic & Geometric Topology **21** (2021),
  3513–3568. DOI: `10.2140/agt.2021.21.3513`.
- S. Balchin, D. Barnes, and C. Roitzheim, *$N_\infty$-operads and associahedra*, Pacific
  Journal of Mathematics **315** (2021), 285–304. DOI: `10.2140/pjm.2021.315.285`.
-/

public section

/-! ### 1. Subgroup Conjugation Helper -/

namespace PaperLib.Subgroup

open _root_.Subgroup

section ConjMap
variable {G : Type*} [Group G]

/-- Inner conjugation `g H g⁻¹` of a subgroup `H ≤ G` by `g : G`. -/
def conjMap (g : G) (H : _root_.Subgroup G) : _root_.Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

/-- Definitional unfolding of `PaperLib.Subgroup.conjMap`. -/
theorem conjMap_def (g : G) (H : _root_.Subgroup G) :
    conjMap g H = H.map (MulAut.conj g).toMonoidHom := by rfl

/-- Membership in `PaperLib.Subgroup.conjMap g H`: `x ∈ g H g⁻¹ ↔ g⁻¹ * x * g ∈ H`. -/
@[simp, grind =] theorem mem_conjMap {g x : G} {H : _root_.Subgroup G} :
    x ∈ conjMap g H ↔ g⁻¹ * x * g ∈ H := by
  rw [conjMap_def, mem_map]
  refine ⟨fun ⟨h, hh, hgh⟩ ↦ ?_, fun hx ↦ ⟨g⁻¹ * x * g, hx, ?_⟩⟩
  · rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hgh
    suffices g⁻¹ * x * g = h by rwa [this]
    rw [← hgh]; group
  · rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group

/-- Conjugating a subgroup by `1 : G` is the identity. -/
@[simp, grind =] theorem conjMap_one (H : _root_.Subgroup G) : conjMap (1 : G) H = H := by
  ext x; simp

/-- Conjugating by a product `g₁ * g₂` composes subgroup conjugations. -/
@[simp, grind =] theorem conjMap_mul (g₁ g₂ : G) (H : _root_.Subgroup G) :
    conjMap (g₁ * g₂) H = conjMap g₁ (conjMap g₂ H) := by ext x; simp [mul_assoc]

/-- Conjugating by `g⁻¹` cancels conjugation by `g`. -/
@[simp, grind =] theorem conjMap_inv_cancel_left (g : G) (H : _root_.Subgroup G) :
    conjMap g⁻¹ (conjMap g H) = H := by rw [← conjMap_mul, inv_mul_cancel, conjMap_one]

/-- Conjugating by `g` cancels conjugation by `g⁻¹`. -/
@[simp, grind =] theorem conjMap_cancel_left (g : G) (H : _root_.Subgroup G) :
    conjMap g (conjMap g⁻¹ H) = H := by rw [← conjMap_mul, mul_inv_cancel, conjMap_one]

/-- Conjugation preserves subgroup inclusion. -/
@[simp, grind =] theorem conjMap_le_conjMap_iff {g : G} {K H : _root_.Subgroup G} :
    conjMap g K ≤ conjMap g H ↔ K ≤ H := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hmem : g * x * g⁻¹ ∈ conjMap g K := by rw [mem_conjMap]; simpa [mul_assoc] using hx
    have hmemH := h hmem; rw [mem_conjMap] at hmemH; simpa [mul_assoc] using hmemH
  · rw [mem_conjMap] at hx ⊢; exact h hx

/-- Subgroup conjugation by `g : G` is injective. -/
@[simp, grind =] theorem conjMap_inj {g : G} {K H : _root_.Subgroup G} :
    conjMap g K = conjMap g H ↔ K = H :=
  ⟨fun h ↦ le_antisymm (conjMap_le_conjMap_iff.mp h.le) (conjMap_le_conjMap_iff.mp h.ge),
    congrArg (conjMap g)⟩

/-- Conjugating the trivial subgroup `⊥` yields `⊥`. -/
@[simp, grind =] theorem conjMap_bot (g : G) : conjMap g (⊥ : _root_.Subgroup G) = ⊥ := by
  ext x; simp only [mem_conjMap, mem_bot]
  exact ⟨fun h ↦ by simpa [mul_assoc] using congrArg (fun y ↦ g * y * g⁻¹) h, fun h ↦ by simp [h]⟩

/-- Conjugating the whole group `⊤` yields `⊤`. -/
@[simp, grind =] theorem conjMap_top (g : G) : conjMap g (⊤ : _root_.Subgroup G) = ⊤ := by
  ext x; simp

/-- Conjugation distributes over subgroup intersections `⊓`. -/
@[simp, grind =] theorem conjMap_inf (g : G) (K H : _root_.Subgroup G) :
    conjMap g (K ⊓ H) = conjMap g K ⊓ conjMap g H := by ext x; simp

/-- Conjugation distributes over subgroup joins `⊔`. -/
@[simp, grind =] theorem conjMap_sup (g : G) (K H : _root_.Subgroup G) :
    conjMap g (K ⊔ H) = conjMap g K ⊔ conjMap g H := by
  refine le_antisymm ?_ (sup_le (conjMap_le_conjMap_iff.mpr le_sup_left)
    (conjMap_le_conjMap_iff.mpr le_sup_right))
  have hle : K ⊔ H ≤ conjMap g⁻¹ (conjMap g K ⊔ conjMap g H) :=
    sup_le
      (fun x hx ↦ mem_conjMap.mpr <|
        (le_sup_left : conjMap g K ≤ conjMap g K ⊔ conjMap g H)
          (mem_conjMap.mpr (by simpa [mul_assoc] using hx)))
      (fun x hx ↦ mem_conjMap.mpr <|
        (le_sup_right : conjMap g H ≤ conjMap g K ⊔ conjMap g H)
          (mem_conjMap.mpr (by simpa [mul_assoc] using hx)))
  simpa using (conjMap_le_conjMap_iff (g := g)).mpr hle

/-- Conjugation preserves the `Nat.card` of a subgroup. -/
theorem natCard_conjMap (g : G) (H : _root_.Subgroup G) :
    Nat.card ↥(conjMap g H) = Nat.card ↥H :=
  Nat.card_congr ((MulAut.conj g).subgroupMap H).toEquiv.symm

/-- Conjugating the cyclic subgroup `zpowers x` yields `zpowers (g * x * g⁻¹)`. -/
@[simp, grind =] theorem conjMap_zpowers (g x : G) :
    conjMap g (zpowers x) = zpowers (g * x * g⁻¹) :=
  MonoidHom.map_zpowers (MulAut.conj g).toMonoidHom x

/-- Normal subgroups are fixed by `PaperLib.Subgroup.conjMap`. -/
theorem conjMap_eq_self_of_normal (g : G) (H : _root_.Subgroup G) [hN : H.Normal] :
    conjMap g H = H := by
  ext x; rw [mem_conjMap]
  exact ⟨fun hx ↦ by simpa [mul_assoc] using hN.conj_mem _ hx g,
    fun hx ↦ by simpa using hN.conj_mem _ hx g⁻¹⟩

end ConjMap
end PaperLib.Subgroup

namespace PaperLib.AlgebraicTopology

/-! ### 2. Categorical Transfer Systems on Meet-Semilattices -/

/-- A categorical transfer system on a meet-semilattice `P`: a wide, transitive relation refining
`≤` and closed under restriction (pullback) along `z ≤ y`. -/
structure LatticeTransfer (P : Type*) [SemilatticeInf P] where
  /-- Underlying transfer relation on `P`. -/
  rel : Set (P × P)
  /-- Every transfer refines the partial order on `P`. -/
  le_of_rel : ∀ {x y : P}, (x, y) ∈ rel → x ≤ y
  /-- Every element transfers to itself. -/
  refl : ∀ x : P, (x, x) ∈ rel
  /-- Transfers restrict along `z ≤ y` to `(x ⊓ z) → z`. -/
  res : ∀ {x y z : P}, (x, y) ∈ rel → z ≤ y → (x ⊓ z, z) ∈ rel
  /-- Transfers compose transitively. -/
  trans : ∀ {x y z : P}, (x, y) ∈ rel → (y, z) ∈ rel → (x, z) ∈ rel

namespace LatticeTransfer

section Basic
variable {P : Type*} [SemilatticeInf P]

/-- Coerce a `LatticeTransfer P` to its underlying binary relation `P → P → Prop`. -/
instance instCoeFun : CoeFun (LatticeTransfer P) (fun _ ↦ P → P → Prop) where
  coe O x y := (x, y) ∈ O.rel

/-- Evaluation of a constructed `LatticeTransfer`. -/
@[simp] theorem mk_apply (rel : Set (P × P)) (hle hrefl hres htrans) (x y : P) :
    (⟨rel, hle, hrefl, hres, htrans⟩ : LatticeTransfer P) x y ↔ (x, y) ∈ rel := Iff.rfl

/-- Extensionality of categorical transfer systems by their transfer relations. -/
@[ext] theorem ext {O₁ O₂ : LatticeTransfer P} (h : ∀ x y, O₁ x y ↔ O₂ x y) : O₁ = O₂ := by
  cases O₁; cases O₂; congr; ext ⟨x, y⟩; exact h x y

/-- Every transfer in `O` refines the partial order on `P`. -/
theorem le_of_apply (O : LatticeTransfer P) {x y : P} (h : O x y) : x ≤ y := O.le_of_rel h

/-- Reflexivity of `O : LatticeTransfer P`. -/
@[simp] theorem refl_apply (O : LatticeTransfer P) (x : P) : O x x := O.refl x

/-- Restriction of `O x y` along `z ≤ y` to `(x ⊓ z) → z`. -/
theorem res_of_le (O : LatticeTransfer P) {x y z : P} (h : O x y) (hz : z ≤ y) : O (x ⊓ z) z :=
  O.res h hz

/-- Commuted restriction of `O x y` along `z ≤ y` to `(z ⊓ x) → z`. -/
theorem res_inf_left (O : LatticeTransfer P) {x y z : P} (h : O x y) (hz : z ≤ y) : O (z ⊓ x) z :=
  inf_comm z x ▸ O.res h hz

/-- Transitivity of `O : LatticeTransfer P`. -/
theorem trans_apply (O : LatticeTransfer P) {x y z : P} (h₁ : O x y) (h₂ : O y z) : O x z :=
  O.trans h₁ h₂

/-! #### Complete Lattice Structure on `LatticeTransfer P` -/

/-- Infimum of a set of categorical transfer systems on `P`. -/
instance instInfSet : InfSet (LatticeTransfer P) where
  sInf S :=
    { rel := { p | p.1 ≤ p.2 ∧ ∀ O ∈ S, O p.1 p.2 }
      le_of_rel := fun h ↦ h.1
      refl := fun x ↦ ⟨le_rfl, fun O _ ↦ O.refl x⟩
      res := fun h hz ↦ ⟨inf_le_right, fun O hO ↦ O.res (h.2 O hO) hz⟩
      trans := fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, fun O hO ↦ O.trans (h₁.2 O hO) (h₂.2 O hO)⟩ }

/-- Categorical transfer systems on `P` form a complete lattice ordered by relation inclusion. -/
instance instCompleteLattice : CompleteLattice (LatticeTransfer P) where
  le O₁ O₂ := ∀ ⦃x y : P⦄, O₁ x y → O₂ x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ _ _ h := h₂₃ (h₁₂ h)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun _ _ ↦ ⟨fun h ↦ h₁₂ h, fun h ↦ h₂₁ h⟩
  bot :=
    { rel := { p | p.1 = p.2 }
      le_of_rel := fun h ↦ h.le
      refl := fun _ ↦ rfl
      res := fun {x y z} h hz ↦ by change x = y at h; exact h ▸ inf_eq_right.mpr hz
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }
  bot_le O x _ h := by change x = _ at h; exact h ▸ O.refl _
  top :=
    { rel := { p | p.1 ≤ p.2 }
      le_of_rel := fun h ↦ h
      refl := fun _ ↦ le_rfl
      res := fun _ _ ↦ inf_le_right
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }
  le_top O _ _ h := O.le_of_rel h
  inf O₁ O₂ :=
    { rel := { p | O₁ p.1 p.2 ∧ O₂ p.1 p.2 }
      le_of_rel := fun h ↦ O₁.le_of_rel h.1
      refl := fun x ↦ ⟨O₁.refl x, O₂.refl x⟩
      res := fun h hz ↦ ⟨O₁.res h.1 hz, O₂.res h.2 hz⟩
      trans := fun h₁ h₂ ↦ ⟨O₁.trans h₁.1 h₂.1, O₂.trans h₁.2 h₂.2⟩ }
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  sInf := sInf
  isGLB_sInf _ :=
    ⟨fun O hO _ _ h ↦ h.2 O hO, fun O hO _ _ h ↦ ⟨O.le_of_rel h, fun T hT ↦ hO hT h⟩⟩
  sSup S := sInf { T : LatticeTransfer P | ∀ O ∈ S, ∀ ⦃x y : P⦄, O x y → T x y }
  isLUB_sSup _ :=
    ⟨fun O hO _ _ h ↦ ⟨O.le_of_rel h, fun T hT ↦ hT O hO h⟩,
      fun T hT _ _ h ↦ h.2 T fun O hO _ _ hOxy ↦ hT hO hOxy⟩
  sup O₁ O₂ :=
    sInf { T : LatticeTransfer P |
      (∀ ⦃x y : P⦄, O₁ x y → T x y) ∧ (∀ ⦃x y : P⦄, O₂ x y → T x y) }
  le_sup_left O₁ _ _ _ h := ⟨O₁.le_of_rel h, fun _ hT ↦ hT.1 h⟩
  le_sup_right _ O₂ _ _ h := ⟨O₂.le_of_rel h, fun _ hT ↦ hT.2 h⟩
  sup_le _ _ T h₁ h₂ _ _ h := h.2 T ⟨h₁, h₂⟩

/-- `LatticeTransfer P` is inhabited by the trivial transfer system `⊥`. -/
instance instInhabited : Inhabited (LatticeTransfer P) := ⟨⊥⟩

/-- On a finite meet-semilattice `P`, `LatticeTransfer P` is finite. -/
instance instFinite [Finite P] : Finite (LatticeTransfer P) :=
  Finite.of_injective (fun O : LatticeTransfer P ↦ ⇑O) fun _ _ h ↦
    ext fun x y ↦ iff_of_eq (congrFun₂ h x y)

/-- Pointwise characterization of the partial order on `LatticeTransfer P`. -/
theorem le_def {O₁ O₂ : LatticeTransfer P} : O₁ ≤ O₂ ↔ ∀ ⦃x y : P⦄, O₁ x y → O₂ x y := Iff.rfl

/-- The bottom transfer system `⊥` consists solely of identity relations `x = y`. -/
@[simp, grind =] theorem bot_apply (x y : P) : (⊥ : LatticeTransfer P) x y ↔ x = y := Iff.rfl

/-- The top transfer system `⊤` is the full partial-order relation `x ≤ y`. -/
@[simp, grind =] theorem top_apply (x y : P) : (⊤ : LatticeTransfer P) x y ↔ x ≤ y := Iff.rfl

/-- Binary meet `O₁ ⊓ O₂` is pointwise conjunction. -/
@[simp, grind =] theorem inf_apply (O₁ O₂ : LatticeTransfer P) (x y : P) :
    (O₁ ⊓ O₂) x y ↔ O₁ x y ∧ O₂ x y := Iff.rfl

/-- Infimum `sInf S` of a set of categorical transfer systems. -/
@[grind =] theorem sInf_apply (S : Set (LatticeTransfer P)) (x y : P) :
    sInf S x y ↔ x ≤ y ∧ ∀ O ∈ S, O x y := Iff.rfl

/-- On a nonempty family `S`, `sInf S x y` reduces to `∀ O ∈ S, O x y`. -/
theorem sInf_apply_of_nonempty {S : Set (LatticeTransfer P)} (hS : S.Nonempty) (x y : P) :
    sInf S x y ↔ ∀ O ∈ S, O x y :=
  ⟨fun h O hO ↦ h.2 O hO, fun h ↦ let ⟨O₀, hO₀⟩ := hS; ⟨O₀.le_of_apply (h O₀ hO₀), h⟩⟩

/-- Supremum `sSup S` as the infimum of upper bounds of `S`. -/
theorem sSup_def (S : Set (LatticeTransfer P)) :
    sSup S = sInf { T : LatticeTransfer P | ∀ O ∈ S, O ≤ T } := rfl

/-- Binary join `O₁ ⊔ O₂` as the infimum of common upper bounds of `O₁` and `O₂`. -/
theorem sup_def (O₁ O₂ : LatticeTransfer P) :
    O₁ ⊔ O₂ = sInf { T : LatticeTransfer P | O₁ ≤ T ∧ O₂ ≤ T } := rfl

/-- Criterion for a categorical transfer system to be `⊤`. -/
theorem eq_top_iff {O : LatticeTransfer P} : O = ⊤ ↔ ∀ ⦃x y : P⦄, x ≤ y → O x y :=
  ⟨by rintro rfl _ _ hxy; exact hxy, fun h ↦ top_unique fun _ _ hxy ↦ h hxy⟩

/-- Criterion for a categorical transfer system to be `⊥`. -/
theorem eq_bot_iff {O : LatticeTransfer P} : O = ⊥ ↔ ∀ ⦃x y : P⦄, O x y → x = y :=
  ⟨by rintro rfl _ _ hxy; exact hxy, fun h ↦ bot_unique fun _ _ hxy ↦ h hxy⟩

end Basic

/-! #### Closure Operators and Generation on `LatticeTransfer P` -/

section RelationClosures
variable {P : Type*}

/-- Reflexive closure of a binary relation `B : P → P → Prop`. -/
def reflClosure (B : P → P → Prop) (x y : P) : Prop := B x y ∨ x = y

/-- Definitional unfolding of `LatticeTransfer.reflClosure`. -/
theorem reflClosure_def (B : P → P → Prop) (x y : P) : reflClosure B x y = (B x y ∨ x = y) := by
  rfl

/-- Pointwise characterization of `LatticeTransfer.reflClosure`. -/
@[grind =] theorem reflClosure_apply (B : P → P → Prop) (x y : P) :
    reflClosure B x y ↔ B x y ∨ x = y := by rfl

/-- Every pair in `B` belongs to `LatticeTransfer.reflClosure B`. -/
theorem le_reflClosure {B : P → P → Prop} {x y : P} (h : B x y) : reflClosure B x y := Or.inl h

/-- Monotonicity of `LatticeTransfer.reflClosure`. -/
theorem reflClosure_mono {B₁ B₂ : P → P → Prop} (h : ∀ ⦃x y⦄, B₁ x y → B₂ x y)
    {x y : P} (hxy : reflClosure B₁ x y) : reflClosure B₂ x y := hxy.imp (fun hB ↦ h hB) id

/-- Transitive composition closure of `B : P → P → Prop` via `Relation.TransGen`. -/
def compClosure (B : P → P → Prop) (x y : P) : Prop := Relation.TransGen B x y

/-- Definitional unfolding of `LatticeTransfer.compClosure`. -/
theorem compClosure_def (B : P → P → Prop) (x y : P) :
    compClosure B x y = Relation.TransGen B x y := by rfl

/-- Pointwise characterization of `LatticeTransfer.compClosure`. -/
@[grind =] theorem compClosure_apply (B : P → P → Prop) (x y : P) :
    compClosure B x y ↔ Relation.TransGen B x y := by rfl

/-- Every pair in `B` belongs to `LatticeTransfer.compClosure B`. -/
theorem le_compClosure {B : P → P → Prop} {x y : P} (h : B x y) : compClosure B x y :=
  Relation.TransGen.single h

/-- Monotonicity of `LatticeTransfer.compClosure`. -/
theorem compClosure_mono {B₁ B₂ : P → P → Prop} (h : ∀ ⦃x y⦄, B₁ x y → B₂ x y)
    {x y : P} (hxy : compClosure B₁ x y) : compClosure B₂ x y := by
  induction hxy with
  | single h₀ => exact Relation.TransGen.single (h h₀)
  | tail _ h₂ ih => exact ih.tail (h h₂)

/-- `LatticeTransfer.compClosure` commutes with `LatticeTransfer.reflClosure`. -/
theorem compClosure_reflClosure (B : P → P → Prop) :
    compClosure (reflClosure B) = reflClosure (compClosure B) := by
  funext x y
  refine propext ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | single h₀ => exact h₀.imp Relation.TransGen.single id
    | tail _ h₂ ih =>
      rcases ih with h₁ | rfl
      · exact h₂.elim (fun h₂ ↦ Or.inl (h₁.tail h₂)) fun hEq ↦ hEq ▸ Or.inl h₁
      · exact h₂.imp Relation.TransGen.single id
  · rintro (h | rfl)
    · exact compClosure_mono (fun _ _ hB ↦ Or.inl hB) h
    · exact Relation.TransGen.single (Or.inr rfl)

end RelationClosures

section Generate
variable {P : Type*} [SemilatticeInf P]

/-- Pullback (restriction) closure of a binary relation `B : P → P → Prop` along meets. -/
def resClosure (B : P → P → Prop) (x y : P) : Prop := ∃ x₀ y₀, B x₀ y₀ ∧ y ≤ y₀ ∧ x = y ⊓ x₀

/-- Definitional unfolding of `LatticeTransfer.resClosure`. -/
theorem resClosure_def (B : P → P → Prop) (x y : P) :
    resClosure B x y = (∃ x₀ y₀, B x₀ y₀ ∧ y ≤ y₀ ∧ x = y ⊓ x₀) := by rfl

/-- Pointwise characterization of `LatticeTransfer.resClosure`. -/
@[grind =] theorem resClosure_apply (B : P → P → Prop) (x y : P) :
    resClosure B x y ↔ ∃ x₀ y₀, B x₀ y₀ ∧ y ≤ y₀ ∧ x = y ⊓ x₀ := by rfl

/-- Equivalent formulation of `LatticeTransfer.resClosure` with `x = x₀ ⊓ y`. -/
theorem resClosure_iff_inf_right (B : P → P → Prop) (x y : P) :
    resClosure B x y ↔ ∃ x₀ y₀, B x₀ y₀ ∧ y ≤ y₀ ∧ x = x₀ ⊓ y := by
  simp_rw [resClosure_apply, inf_comm y]

/-- Monotonicity of `LatticeTransfer.resClosure`. -/
theorem resClosure_mono {B₁ B₂ : P → P → Prop} (h : ∀ ⦃x y⦄, B₁ x y → B₂ x y)
    {x y : P} (hxy : resClosure B₁ x y) : resClosure B₂ x y := by
  rcases hxy with ⟨x₀, y₀, hB, hy, hx⟩; exact ⟨x₀, y₀, h hB, hy, hx⟩

/-- Every pair `B x y` with `x ≤ y` belongs to `LatticeTransfer.resClosure B`. -/
theorem le_resClosure_of_le {B : P → P → Prop} {x y : P} (hB : B x y) (hle : x ≤ y) :
    resClosure B x y := ⟨x, y, hB, le_rfl, (inf_eq_right.mpr hle).symm⟩

/-- `LatticeTransfer.resClosure` commutes with `LatticeTransfer.reflClosure`. -/
theorem resClosure_reflClosure (B : P → P → Prop) :
    resClosure (reflClosure B) = reflClosure (resClosure B) := by
  funext x y; refine propext ⟨?_, ?_⟩
  · rintro ⟨x₀, y₀, hB | rfl, hy, rfl⟩
    · exact Or.inl ⟨x₀, y₀, hB, hy, rfl⟩
    · exact Or.inr (inf_eq_left.mpr hy)
  · rintro (⟨x₀, y₀, hB, hy, rfl⟩ | rfl)
    · exact ⟨x₀, y₀, Or.inl hB, hy, rfl⟩
    · exact ⟨x, x, Or.inr rfl, le_rfl, (inf_idem x).symm⟩

/-- The categorical transfer system on `P` generated by a binary relation `B`. -/
def generate (B : P → P → Prop) : LatticeTransfer P :=
  sInf { T : LatticeTransfer P | ∀ ⦃x y : P⦄, B x y → x ≤ y → T x y }

/-- Definitional unfolding of `LatticeTransfer.generate`. -/
theorem generate_def (B : P → P → Prop) :
    generate B = sInf { T : LatticeTransfer P | ∀ ⦃x y : P⦄, B x y → x ≤ y → T x y } := by rfl

/-- Any generating pair `B x y` with `x ≤ y` belongs to `LatticeTransfer.generate B`. -/
theorem generate_of_le {B : P → P → Prop} {x y : P} (hB : B x y) (hle : x ≤ y) : generate B x y :=
  ⟨hle, fun _ hT ↦ hT hB hle⟩

/-- Any transfer system `O` whose relation is contained in `B` satisfies `O ≤ generate B`. -/
theorem le_generate_of_le {O : LatticeTransfer P} {B : P → P → Prop}
    (h : ∀ ⦃x y : P⦄, O x y → B x y) : O ≤ generate B :=
  fun _ _ hO ↦ generate_of_le (h hO) (O.le_of_rel hO)

/-- Monotonicity of `LatticeTransfer.generate` with respect to relation inclusion. -/
theorem generate_mono {B₁ B₂ : P → P → Prop}
    (h : ∀ ⦃x y : P⦄, B₁ x y → B₂ x y) : generate B₁ ≤ generate B₂ :=
  fun _ _ hgen ↦ ⟨hgen.1, fun T hT ↦ hgen.2 T fun _ _ hB hle ↦ hT (h hB) hle⟩

/-- Galois characterization of `generate B ≤ T` when `B` refines `≤`. -/
theorem generate_le_iff {B : P → P → Prop} (hB : ∀ ⦃x y : P⦄, B x y → x ≤ y)
    {T : LatticeTransfer P} : generate B ≤ T ↔ ∀ ⦃x y : P⦄, B x y → T x y :=
  ⟨fun h _ _ hxy ↦ h (generate_of_le hxy (hB hxy)),
    fun h _ _ hgen ↦ hgen.2 T fun _ _ hxy _ ↦ h hxy⟩

/-- Binary join `O₁ ⊔ O₂` is generated by the pointwise disjunction of `O₁` and `O₂`. -/
theorem sup_eq_generate (O₁ O₂ : LatticeTransfer P) :
    O₁ ⊔ O₂ = generate (fun x y ↦ O₁ x y ∨ O₂ x y) := by
  refine le_antisymm
    (sup_le (le_generate_of_le fun _ _ h ↦ Or.inl h) (le_generate_of_le fun _ _ h ↦ Or.inr h)) ?_
  refine (generate_le_iff fun _ _ h ↦ h.elim O₁.le_of_rel O₂.le_of_rel).mpr fun _ _ h ↦ ?_
  exact h.elim (fun h₁ ↦ (le_sup_left : O₁ ≤ O₁ ⊔ O₂) h₁)
    (fun h₂ ↦ (le_sup_right : O₂ ≤ O₁ ⊔ O₂) h₂)

/-- Arbitrary supremum `sSup S` is generated by the existential union of relations in `S`. -/
theorem sSup_eq_generate (S : Set (LatticeTransfer P)) :
    sSup S = generate (fun x y ↦ ∃ O ∈ S, O x y) := by
  refine le_antisymm (sSup_le fun O hO ↦ le_generate_of_le fun _ _ h ↦ ⟨O, hO, h⟩) ?_
  refine (generate_le_iff fun _ _ ⟨O, _, h⟩ ↦ O.le_of_rel h).mpr fun _ _ ⟨O, hO, h⟩ ↦ ?_
  exact (le_sSup hO : O ≤ sSup S) h

private lemma le_of_compClosure_resClosure_reflClosure {B : P → P → Prop}
    {x y : P} (h : compClosure (resClosure (reflClosure B)) x y) : x ≤ y := by
  induction h with
  | single h₀ => rcases h₀ with ⟨_, _, _, _, rfl⟩; exact inf_le_left
  | tail _ h₂ ih => rcases h₂ with ⟨_, _, _, _, rfl⟩; exact ih.trans inf_le_left

private lemma res_resClosure {B : P → P → Prop} {x y z : P}
    (h : resClosure B x y) (hz : z ≤ y) : resClosure B (x ⊓ z) z := by
  rcases h with ⟨x₀, y₀, hB, hy, rfl⟩; refine ⟨x₀, y₀, hB, hz.trans hy, ?_⟩
  rw [inf_comm _ z, ← inf_assoc, inf_eq_left.mpr hz]

private lemma res_compClosure_resClosure_reflClosure {B : P → P → Prop}
    {x y z : P} (h : compClosure (resClosure (reflClosure B)) x y) (hz : z ≤ y) :
    compClosure (resClosure (reflClosure B)) (x ⊓ z) z := by
  induction h generalizing z with
  | single h₀ => exact Relation.TransGen.single (res_resClosure h₀ hz)
  | tail h₁ h₂ ih =>
    have hxw : x ≤ _ := le_of_compClosure_resClosure_reflClosure h₁
    have step1 := ih (inf_le_left (b := z))
    rw [← inf_assoc, inf_eq_left.mpr hxw] at step1
    exact step1.tail (res_resClosure h₂ hz)

/-- Explicit 3-stage closure formula for `LatticeTransfer.generate B` when `B` refines `≤`. -/
theorem generate_apply_iff {B : P → P → Prop} (hB : ∀ ⦃x y : P⦄, B x y → x ≤ y) (x y : P) :
    generate B x y ↔ compClosure (resClosure (reflClosure B)) x y := by
  let O_cl : LatticeTransfer P :=
    { rel := { p | compClosure (resClosure (reflClosure B)) p.1 p.2 }
      le_of_rel := le_of_compClosure_resClosure_reflClosure
      refl := fun a ↦ Relation.TransGen.single ⟨a, a, Or.inr rfl, le_rfl, (inf_idem a).symm⟩
      res := res_compClosure_resClosure_reflClosure
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle : generate B ≤ O_cl := (generate_le_iff hB).mpr fun a b hab ↦
      Relation.TransGen.single (le_resClosure_of_le (Or.inl hab) (hB hab))
    exact hle h
  · induction h with
    | single h₀ =>
      rcases h₀ with ⟨x₀, y₀, hB₀ | rfl, hy, rfl⟩
      · exact (generate B).res_inf_left (generate_of_le hB₀ (hB hB₀)) hy
      · rw [inf_eq_left.mpr hy]; exact (generate B).refl _
    | tail _ h₂ ih =>
      rcases h₂ with ⟨x₀, y₀, hB₀ | rfl, hy, hEq⟩
      · exact (generate B).trans ih
          (hEq ▸ (generate B).res_inf_left (generate_of_le hB₀ (hB hB₀)) hy)
      · rw [inf_eq_left.mpr hy] at hEq; exact hEq ▸ ih

/-- Explicit 3-stage closure equality for `LatticeTransfer.generate B` when `B` refines `≤`. -/
theorem generate_eq_comp_res_refl {B : P → P → Prop} (hB : ∀ ⦃x y : P⦄, B x y → x ≤ y) :
    ⇑(generate B) = compClosure (resClosure (reflClosure B)) := by
  funext x y; exact propext (generate_apply_iff hB x y)

/-- Explicit 3-stage closure equality for `LatticeTransfer.generate B` with `reflClosure`
outermost. -/
theorem generate_eq_refl_comp_res {B : P → P → Prop} (hB : ∀ ⦃x y : P⦄, B x y → x ≤ y) :
    ⇑(generate B) = reflClosure (compClosure (resClosure B)) := by
  rw [generate_eq_comp_res_refl hB, resClosure_reflClosure, compClosure_reflClosure]

end Generate
end LatticeTransfer

/-! ### 3. Equivariant Subgroup Transfer Systems -/

/-- An equivariant `G`-transfer system on `Subgroup G`: a wide, transitive relation refining
subgroup inclusion `≤`, preserved under inner conjugation, and closed under restriction (meets). -/
structure SubgroupTransfer (G : Type*) [Group G] where
  /-- Underlying transfer relation on subgroups of `G`. -/
  rel : Set (Subgroup G × Subgroup G)
  /-- Every transfer refines subgroup inclusion. -/
  le_of_rel : ∀ {K H : Subgroup G}, (K, H) ∈ rel → K ≤ H
  /-- Every subgroup transfers to itself. -/
  refl : ∀ H : Subgroup G, (H, H) ∈ rel
  /-- Transfers are preserved under conjugation by elements of `G`. -/
  conj : ∀ {K H : Subgroup G} (g : G), (K, H) ∈ rel →
    (PaperLib.Subgroup.conjMap g K, PaperLib.Subgroup.conjMap g H) ∈ rel
  /-- Transfers restrict along `L ≤ H` to `(K ⊓ L) → L`. -/
  res : ∀ {K H L : Subgroup G}, (K, H) ∈ rel → L ≤ H → (K ⊓ L, L) ∈ rel
  /-- Transfers compose transitively. -/
  trans : ∀ {L K H : Subgroup G}, (L, K) ∈ rel → (K, H) ∈ rel → (L, H) ∈ rel

namespace SubgroupTransfer

section Basic
variable {G : Type*} [Group G]

/-- Coerce a `SubgroupTransfer G` to its underlying relation on `Subgroup G`. -/
instance instCoeFun : CoeFun (SubgroupTransfer G)
    (fun _ ↦ Subgroup G → Subgroup G → Prop) where
  coe O K H := (K, H) ∈ O.rel

/-- Evaluation of a constructed `SubgroupTransfer`. -/
@[simp] theorem mk_apply (rel : Set (Subgroup G × Subgroup G)) (hle hrefl hconj hres htrans)
    (K H : Subgroup G) :
    (⟨rel, hle, hrefl, hconj, hres, htrans⟩ : SubgroupTransfer G) K H ↔ (K, H) ∈ rel := Iff.rfl

/-- Extensionality of equivariant transfer systems by their transfer relations. -/
@[ext] theorem ext {O₁ O₂ : SubgroupTransfer G} (h : ∀ K H, O₁ K H ↔ O₂ K H) : O₁ = O₂ := by
  cases O₁; cases O₂; congr; ext ⟨K, H⟩; exact h K H

/-- Every transfer in `O` refines subgroup inclusion. -/
theorem le_of_apply (O : SubgroupTransfer G) {K H : Subgroup G} (h : O K H) : K ≤ H :=
  O.le_of_rel h

/-- Reflexivity of `O : SubgroupTransfer G`. -/
@[simp] theorem refl_apply (O : SubgroupTransfer G) (H : Subgroup G) : O H H := O.refl H

/-- Conjugation invariance of `O : SubgroupTransfer G`. -/
theorem conj_apply (O : SubgroupTransfer G) {K H : Subgroup G} (g : G) (h : O K H) :
    O (PaperLib.Subgroup.conjMap g K) (PaperLib.Subgroup.conjMap g H) := O.conj g h

/-- Conjugating both arguments by `g : G` preserves `O` as an equivalence. -/
@[simp, grind =] theorem conj_iff (O : SubgroupTransfer G) (g : G) (K H : Subgroup G) :
    O (PaperLib.Subgroup.conjMap g K) (PaperLib.Subgroup.conjMap g H) ↔ O K H :=
  ⟨fun h ↦ by simpa using O.conj_apply g⁻¹ h, O.conj_apply g⟩

/-- Restriction of `O K H` along `L ≤ H` to `(K ⊓ L) → L`. -/
theorem res_of_le (O : SubgroupTransfer G) {K H L : Subgroup G} (h : O K H) (hL : L ≤ H) :
    O (K ⊓ L) L := O.res h hL

/-- Commuted restriction of `O K H` along `L ≤ H` to `(L ⊓ K) → L`. -/
theorem res_inf_left (O : SubgroupTransfer G) {K H L : Subgroup G} (h : O K H) (hL : L ≤ H) :
    O (L ⊓ K) L := inf_comm L K ▸ O.res h hL

/-- Transitivity of `O : SubgroupTransfer G`. -/
theorem trans_apply (O : SubgroupTransfer G) {L K H : Subgroup G} (h₁ : O L K) (h₂ : O K H) :
    O L H := O.trans h₁ h₂

/-! #### Complete Lattice Structure and Order Embedding -/

/-- Infimum of a set of equivariant `G`-transfer systems. -/
instance instInfSet : InfSet (SubgroupTransfer G) where
  sInf S :=
    { rel := { p | p.1 ≤ p.2 ∧ ∀ O ∈ S, O p.1 p.2 }
      le_of_rel := fun h ↦ h.1
      refl := fun H ↦ ⟨le_rfl, fun O _ ↦ O.refl H⟩
      conj := fun g h ↦
        ⟨PaperLib.Subgroup.conjMap_le_conjMap_iff.mpr h.1, fun O hO ↦ O.conj g (h.2 O hO)⟩
      res := fun h hL ↦ ⟨inf_le_right, fun O hO ↦ O.res (h.2 O hO) hL⟩
      trans := fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, fun O hO ↦ O.trans (h₁.2 O hO) (h₂.2 O hO)⟩ }

/-- Equivariant `G`-transfer systems form a complete lattice ordered by relation inclusion. -/
instance instCompleteLattice : CompleteLattice (SubgroupTransfer G) where
  le O₁ O₂ := ∀ ⦃K H : Subgroup G⦄, O₁ K H → O₂ K H
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ _ _ h := h₂₃ (h₁₂ h)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun _ _ ↦ ⟨fun h ↦ h₁₂ h, fun h ↦ h₂₁ h⟩
  bot :=
    { rel := { p | p.1 = p.2 }
      le_of_rel := fun h ↦ h.le
      refl := fun _ ↦ rfl
      conj := fun g h ↦ congrArg (PaperLib.Subgroup.conjMap g) h
      res := fun {K H L} h hL ↦ by change K = H at h; exact h ▸ inf_eq_right.mpr hL
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }
  bot_le O K _ h := by change K = _ at h; exact h ▸ O.refl _
  top :=
    { rel := { p | p.1 ≤ p.2 }
      le_of_rel := fun {K H} h ↦ show K ≤ H from h
      refl := fun H ↦ show H ≤ H from le_rfl
      conj := fun {K H} g h ↦
        show PaperLib.Subgroup.conjMap g K ≤ PaperLib.Subgroup.conjMap g H from
          PaperLib.Subgroup.conjMap_le_conjMap_iff.mpr h
      res := fun {K H L} _ _ ↦ show K ⊓ L ≤ L from inf_le_right
      trans := fun {L K H} h₁ h₂ ↦ show L ≤ H from le_trans h₁ h₂ }
  le_top O _ _ h := O.le_of_rel h
  inf O₁ O₂ :=
    { rel := { p | O₁ p.1 p.2 ∧ O₂ p.1 p.2 }
      le_of_rel := fun h ↦ O₁.le_of_rel h.1
      refl := fun H ↦ ⟨O₁.refl H, O₂.refl H⟩
      conj := fun g h ↦ ⟨O₁.conj g h.1, O₂.conj g h.2⟩
      res := fun h hL ↦ ⟨O₁.res h.1 hL, O₂.res h.2 hL⟩
      trans := fun h₁ h₂ ↦ ⟨O₁.trans h₁.1 h₂.1, O₂.trans h₁.2 h₂.2⟩ }
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  sInf := sInf
  isGLB_sInf _ :=
    ⟨fun O hO _ _ h ↦ h.2 O hO, fun O hO _ _ h ↦ ⟨O.le_of_rel h, fun T hT ↦ hO hT h⟩⟩
  sSup S := sInf { T : SubgroupTransfer G | ∀ O ∈ S, ∀ ⦃K H : Subgroup G⦄, O K H → T K H }
  isLUB_sSup _ :=
    ⟨fun O hO _ _ h ↦ ⟨O.le_of_rel h, fun T hT ↦ hT O hO h⟩,
      fun T hT _ _ h ↦ h.2 T fun O hO _ _ hOKH ↦ hT hO hOKH⟩
  sup O₁ O₂ :=
    sInf { T : SubgroupTransfer G |
      (∀ ⦃K H : Subgroup G⦄, O₁ K H → T K H) ∧ (∀ ⦃K H : Subgroup G⦄, O₂ K H → T K H) }
  le_sup_left O₁ _ _ _ h := ⟨O₁.le_of_rel h, fun _ hT ↦ hT.1 h⟩
  le_sup_right _ O₂ _ _ h := ⟨O₂.le_of_rel h, fun _ hT ↦ hT.2 h⟩
  sup_le _ _ T h₁ h₂ _ _ h := h.2 T ⟨h₁, h₂⟩

/-- `SubgroupTransfer G` is inhabited by the trivial transfer system `⊥`. -/
instance instInhabited : Inhabited (SubgroupTransfer G) := ⟨⊥⟩

/-- Forgetful order embedding from `SubgroupTransfer G` into `LatticeTransfer (Subgroup G)`. -/
@[expose] def toLatticeTransfer : SubgroupTransfer G ↪o LatticeTransfer (Subgroup G) where
  toFun O := ⟨O.rel, O.le_of_rel, O.refl, O.res, O.trans⟩
  inj' _ _ h := ext fun K H ↦ iff_of_eq (congrArg (fun T : LatticeTransfer (Subgroup G) ↦ T K H) h)
  map_rel_iff' := Iff.rfl

/-- Pointwise evaluation of `SubgroupTransfer.toLatticeTransfer`. -/
@[simp, grind =] theorem toLatticeTransfer_apply (O : SubgroupTransfer G) (K H : Subgroup G) :
    O.toLatticeTransfer K H ↔ O K H := Iff.rfl

/-- `SubgroupTransfer.toLatticeTransfer` preserves arbitrary infima. -/
theorem toLatticeTransfer_sInf (S : Set (SubgroupTransfer G)) :
    (sInf S).toLatticeTransfer = sInf (toLatticeTransfer '' S) :=
  LatticeTransfer.ext fun _ _ ↦
    ⟨fun ⟨hKH, hS⟩ ↦ ⟨hKH, by rintro _ ⟨O, hO, rfl⟩; exact hS O hO⟩,
      fun ⟨hKH, hS⟩ ↦ ⟨hKH, fun O hO ↦ hS O.toLatticeTransfer ⟨O, hO, rfl⟩⟩⟩

/-- `SubgroupTransfer.toLatticeTransfer` preserves arbitrary suprema. -/
theorem toLatticeTransfer_sSup (S : Set (SubgroupTransfer G)) :
    (sSup S).toLatticeTransfer = sSup (toLatticeTransfer '' S) := by
  let W : LatticeTransfer (Subgroup G) := sSup (toLatticeTransfer '' S)
  refine le_antisymm ?_ (sSup_le ?_)
  · have hconj : ∀ (g : G) {K H : Subgroup G}, W K H →
        W (PaperLib.Subgroup.conjMap g K) (PaperLib.Subgroup.conjMap g H) := by
      intro g
      let Wg : LatticeTransfer (Subgroup G) :=
        { rel := { p | W (PaperLib.Subgroup.conjMap g p.1) (PaperLib.Subgroup.conjMap g p.2) }
          le_of_rel := fun h ↦ PaperLib.Subgroup.conjMap_le_conjMap_iff.mp (W.le_of_rel h)
          refl := fun H ↦ W.refl _
          res := fun {K H L} h hL ↦ by
            change W (PaperLib.Subgroup.conjMap g (K ⊓ L)) (PaperLib.Subgroup.conjMap g L)
            rw [PaperLib.Subgroup.conjMap_inf]
            exact W.res h (PaperLib.Subgroup.conjMap_le_conjMap_iff.mpr hL)
          trans := fun h₁ h₂ ↦ W.trans h₁ h₂ }
      have hle : W ≤ Wg := by
        refine sSup_le ?_
        rintro _ ⟨O, hO, rfl⟩ K H hKH
        exact (le_sSup ⟨O, hO, rfl⟩ : O.toLatticeTransfer ≤ W) (O.conj g hKH)
      intro K H hKH
      exact hle hKH
    let W' : SubgroupTransfer G :=
      { rel := W.rel
        le_of_rel := W.le_of_rel
        refl := W.refl
        conj := fun g h ↦ hconj g h
        res := W.res
        trans := W.trans }
    have hle' : sSup S ≤ W' :=
      sSup_le fun O hO K H hKH ↦ (le_sSup ⟨O, hO, rfl⟩ : O.toLatticeTransfer ≤ W) hKH
    exact fun K H hKH ↦ hle' hKH
  · rintro _ ⟨O, hO, rfl⟩ K H hKH
    exact (le_sSup hO : O ≤ sSup S) hKH

/-- For a finite group `G`, the lattice `SubgroupTransfer G` of `G`-transfer systems is finite. -/
instance instFinite [Finite G] : Finite (SubgroupTransfer G) :=
  have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  Finite.of_injective (fun O : SubgroupTransfer G ↦ ⇑O) fun _ _ h ↦
    ext fun K H ↦ iff_of_eq (congrFun₂ h K H)

/-- Pointwise characterization of the partial order on `SubgroupTransfer G`. -/
theorem le_def {O₁ O₂ : SubgroupTransfer G} :
    O₁ ≤ O₂ ↔ ∀ ⦃K H : Subgroup G⦄, O₁ K H → O₂ K H := Iff.rfl

/-- The bottom `G`-transfer system `⊥` consists solely of identity subgroup relations `K = H`. -/
@[simp, grind =] theorem bot_apply (K H : Subgroup G) : (⊥ : SubgroupTransfer G) K H ↔ K = H :=
  Iff.rfl

/-- The complete `G`-transfer system `⊤` consists of all subgroup inclusions `K ≤ H`. -/
@[simp, grind =] theorem top_apply (K H : Subgroup G) : (⊤ : SubgroupTransfer G) K H ↔ K ≤ H :=
  Iff.rfl

/-- Binary meet `O₁ ⊓ O₂` on `SubgroupTransfer G` is pointwise conjunction. -/
@[simp, grind =] theorem inf_apply (O₁ O₂ : SubgroupTransfer G) (K H : Subgroup G) :
    (O₁ ⊓ O₂) K H ↔ O₁ K H ∧ O₂ K H := Iff.rfl

/-- Infimum `sInf S` of a family of `G`-transfer systems. -/
@[grind =] theorem sInf_apply (S : Set (SubgroupTransfer G)) (K H : Subgroup G) :
    sInf S K H ↔ K ≤ H ∧ ∀ O ∈ S, O K H := Iff.rfl

/-- On a nonempty family `S`, `sInf S K H` reduces to `∀ O ∈ S, O K H`. -/
theorem sInf_apply_of_nonempty {S : Set (SubgroupTransfer G)} (hS : S.Nonempty)
    (K H : Subgroup G) : sInf S K H ↔ ∀ O ∈ S, O K H :=
  ⟨fun h O hO ↦ h.2 O hO, fun h ↦ let ⟨O₀, hO₀⟩ := hS; ⟨O₀.le_of_apply (h O₀ hO₀), h⟩⟩

/-- Supremum `sSup S` as the infimum of upper bounds of `S`. -/
theorem sSup_def (S : Set (SubgroupTransfer G)) :
    sSup S = sInf { T : SubgroupTransfer G | ∀ O ∈ S, O ≤ T } := rfl

/-- Binary join `O₁ ⊔ O₂` as the infimum of common upper bounds of `O₁` and `O₂`. -/
theorem sup_def (O₁ O₂ : SubgroupTransfer G) :
    O₁ ⊔ O₂ = sInf { T : SubgroupTransfer G | O₁ ≤ T ∧ O₂ ≤ T } := rfl

/-- Criterion for a `G`-transfer system to equal `⊤`. -/
theorem eq_top_iff {O : SubgroupTransfer G} : O = ⊤ ↔ ∀ ⦃K H : Subgroup G⦄, K ≤ H → O K H :=
  ⟨by rintro rfl _ _ hKH; exact hKH, fun h ↦ top_unique fun _ _ hKH ↦ h hKH⟩

/-- Criterion for a `G`-transfer system to equal `⊥`. -/
theorem eq_bot_iff {O : SubgroupTransfer G} : O = ⊥ ↔ ∀ ⦃K H : Subgroup G⦄, O K H → K = H :=
  ⟨by rintro rfl _ _ hKH; exact hKH, fun h ↦ bot_unique fun _ _ hKH ↦ h hKH⟩

/-! #### Closure Operators and Rubin's Generation Theorem -/

/-- Reflexive closure of a subgroup relation `B : Subgroup G → Subgroup G → Prop`. -/
def reflClosure (B : Subgroup G → Subgroup G → Prop) (K H : Subgroup G) : Prop := B K H ∨ K = H

/-- Definitional unfolding of `SubgroupTransfer.reflClosure`. -/
theorem reflClosure_def (B : Subgroup G → Subgroup G → Prop) (K H : Subgroup G) :
    reflClosure B K H = (B K H ∨ K = H) := by rfl

/-- Pointwise characterization of `SubgroupTransfer.reflClosure`. -/
@[grind =] theorem reflClosure_apply (B : Subgroup G → Subgroup G → Prop)
    (K H : Subgroup G) : reflClosure B K H ↔ B K H ∨ K = H := by rfl

/-- Every pair in `B` belongs to `SubgroupTransfer.reflClosure B`. -/
theorem le_reflClosure {B : Subgroup G → Subgroup G → Prop} {K H : Subgroup G} (h : B K H) :
    reflClosure B K H := Or.inl h

/-- Monotonicity of `SubgroupTransfer.reflClosure`. -/
theorem reflClosure_mono {B₁ B₂ : Subgroup G → Subgroup G → Prop}
    (h : ∀ ⦃K H⦄, B₁ K H → B₂ K H) {K H : Subgroup G} (hKH : reflClosure B₁ K H) :
    reflClosure B₂ K H := hKH.imp (fun hB ↦ h hB) id

/-- Conjugation closure of a subgroup relation `B : Subgroup G → Subgroup G → Prop`. -/
def conjClosure (B : Subgroup G → Subgroup G → Prop) (K H : Subgroup G) : Prop :=
  ∃ K₀ H₀, B K₀ H₀ ∧ ∃ g : G,
    K = PaperLib.Subgroup.conjMap g K₀ ∧ H = PaperLib.Subgroup.conjMap g H₀

/-- Definitional unfolding of `SubgroupTransfer.conjClosure`. -/
theorem conjClosure_def (B : Subgroup G → Subgroup G → Prop) (K H : Subgroup G) :
    conjClosure B K H =
      (∃ K₀ H₀, B K₀ H₀ ∧ ∃ g : G,
        K = PaperLib.Subgroup.conjMap g K₀ ∧ H = PaperLib.Subgroup.conjMap g H₀) := by rfl

/-- Pointwise characterization of `SubgroupTransfer.conjClosure`. -/
@[grind =] theorem conjClosure_apply (B : Subgroup G → Subgroup G → Prop)
    (K H : Subgroup G) :
    conjClosure B K H ↔
      ∃ K₀ H₀, B K₀ H₀ ∧ ∃ g : G,
        K = PaperLib.Subgroup.conjMap g K₀ ∧ H = PaperLib.Subgroup.conjMap g H₀ := by
  rfl

/-- Every pair in `B` belongs to `SubgroupTransfer.conjClosure B` (via `g = 1`). -/
theorem le_conjClosure {B : Subgroup G → Subgroup G → Prop} {K H : Subgroup G} (h : B K H) :
    conjClosure B K H :=
  ⟨K, H, h, 1, (PaperLib.Subgroup.conjMap_one K).symm, (PaperLib.Subgroup.conjMap_one H).symm⟩

/-- Monotonicity of `SubgroupTransfer.conjClosure`. -/
theorem conjClosure_mono {B₁ B₂ : Subgroup G → Subgroup G → Prop}
    (h : ∀ ⦃K H⦄, B₁ K H → B₂ K H) {K H : Subgroup G} (hKH : conjClosure B₁ K H) :
    conjClosure B₂ K H := by
  rcases hKH with ⟨K₀, H₀, hB, g, hK, hH⟩; exact ⟨K₀, H₀, h hB, g, hK, hH⟩

/-- Pullback (restriction) closure of `B : Subgroup G → Subgroup G → Prop` along `H ≤ H₀`. -/
def resClosure (B : Subgroup G → Subgroup G → Prop) (K H : Subgroup G) : Prop :=
  ∃ K₀ H₀, B K₀ H₀ ∧ H ≤ H₀ ∧ K = H ⊓ K₀

/-- Definitional unfolding of `SubgroupTransfer.resClosure`. -/
theorem resClosure_def (B : Subgroup G → Subgroup G → Prop) (K H : Subgroup G) :
    resClosure B K H = (∃ K₀ H₀, B K₀ H₀ ∧ H ≤ H₀ ∧ K = H ⊓ K₀) := by rfl

/-- Pointwise characterization of `SubgroupTransfer.resClosure`. -/
@[grind =] theorem resClosure_apply (B : Subgroup G → Subgroup G → Prop) (K H : Subgroup G) :
    resClosure B K H ↔ ∃ K₀ H₀, B K₀ H₀ ∧ H ≤ H₀ ∧ K = H ⊓ K₀ := by rfl

/-- Equivalent formulation of `SubgroupTransfer.resClosure` with `K = K₀ ⊓ H`. -/
theorem resClosure_iff_inf_right (B : Subgroup G → Subgroup G → Prop) (K H : Subgroup G) :
    resClosure B K H ↔ ∃ K₀ H₀, B K₀ H₀ ∧ H ≤ H₀ ∧ K = K₀ ⊓ H := by
  simp_rw [resClosure_apply, inf_comm H]

/-- Every pair `B K H` with `K ≤ H` belongs to `SubgroupTransfer.resClosure B`. -/
theorem le_resClosure_of_le {B : Subgroup G → Subgroup G → Prop} {K H : Subgroup G}
    (hB : B K H) (hle : K ≤ H) : resClosure B K H :=
  ⟨K, H, hB, le_rfl, (inf_eq_right.mpr hle).symm⟩

/-- Monotonicity of `SubgroupTransfer.resClosure`. -/
theorem resClosure_mono {B₁ B₂ : Subgroup G → Subgroup G → Prop}
    (h : ∀ ⦃K H⦄, B₁ K H → B₂ K H) {K H : Subgroup G} (hKH : resClosure B₁ K H) :
    resClosure B₂ K H := by
  rcases hKH with ⟨K₀, H₀, hB, hH, hK⟩; exact ⟨K₀, H₀, h hB, hH, hK⟩

/-- Transitive composition closure of `B : Subgroup G → Subgroup G → Prop`. -/
def compClosure (B : Subgroup G → Subgroup G → Prop) (K H : Subgroup G) : Prop :=
  Relation.TransGen B K H

/-- Definitional unfolding of `SubgroupTransfer.compClosure`. -/
theorem compClosure_def (B : Subgroup G → Subgroup G → Prop) (K H : Subgroup G) :
    compClosure B K H = Relation.TransGen B K H := by rfl

/-- Pointwise characterization of `SubgroupTransfer.compClosure`. -/
@[grind =] theorem compClosure_apply (B : Subgroup G → Subgroup G → Prop)
    (K H : Subgroup G) : compClosure B K H ↔ Relation.TransGen B K H := by rfl

/-- Every pair in `B` belongs to `SubgroupTransfer.compClosure B`. -/
theorem le_compClosure {B : Subgroup G → Subgroup G → Prop} {K H : Subgroup G} (h : B K H) :
    compClosure B K H := Relation.TransGen.single h

/-- Monotonicity of `SubgroupTransfer.compClosure`. -/
theorem compClosure_mono {B₁ B₂ : Subgroup G → Subgroup G → Prop}
    (h : ∀ ⦃K H⦄, B₁ K H → B₂ K H) {K H : Subgroup G} (hKH : compClosure B₁ K H) :
    compClosure B₂ K H := LatticeTransfer.compClosure_mono h hKH

/-- Rubin's commutation law between conjugation closure and restriction closure:
`conjClosure (resClosure B) = resClosure (conjClosure B)`. -/
theorem conjClosure_resClosure (B : Subgroup G → Subgroup G → Prop) :
    conjClosure (resClosure B) = resClosure (conjClosure B) := by
  funext K H; refine propext ⟨?_, ?_⟩
  · rintro ⟨K₁, H₁, ⟨K₀, H₀, hB, hH₁, rfl⟩, g, rfl, rfl⟩
    exact ⟨PaperLib.Subgroup.conjMap g K₀, PaperLib.Subgroup.conjMap g H₀,
      ⟨K₀, H₀, hB, g, rfl, rfl⟩, PaperLib.Subgroup.conjMap_le_conjMap_iff.mpr hH₁,
      PaperLib.Subgroup.conjMap_inf g H₁ K₀⟩
  · rintro ⟨K₁, H₁, ⟨K₀, H₀, hB, g, rfl, rfl⟩, hH, rfl⟩
    refine ⟨PaperLib.Subgroup.conjMap g⁻¹ H ⊓ K₀, PaperLib.Subgroup.conjMap g⁻¹ H,
      ⟨K₀, H₀, hB, ?_, rfl⟩, g, ?_, ?_⟩
    · simpa using PaperLib.Subgroup.conjMap_le_conjMap_iff (g := g⁻¹) |>.mpr hH
    · simp [PaperLib.Subgroup.conjMap_inf]
    · simp

/-- `SubgroupTransfer.conjClosure` commutes with `SubgroupTransfer.reflClosure`. -/
theorem conjClosure_reflClosure (B : Subgroup G → Subgroup G → Prop) :
    conjClosure (reflClosure B) = reflClosure (conjClosure B) := by
  funext K H; refine propext ⟨?_, ?_⟩
  · rintro ⟨K₀, H₀, hB | rfl, g, rfl, rfl⟩
    · exact Or.inl ⟨K₀, H₀, hB, g, rfl, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨K₀, H₀, hB, g, rfl, rfl⟩ | rfl)
    · exact ⟨K₀, H₀, Or.inl hB, g, rfl, rfl⟩
    · exact ⟨K, K, Or.inr rfl, 1, (PaperLib.Subgroup.conjMap_one K).symm,
        (PaperLib.Subgroup.conjMap_one K).symm⟩

/-- `SubgroupTransfer.resClosure` commutes with `SubgroupTransfer.reflClosure`. -/
theorem resClosure_reflClosure (B : Subgroup G → Subgroup G → Prop) :
    resClosure (reflClosure B) = reflClosure (resClosure B) :=
  LatticeTransfer.resClosure_reflClosure B

/-- `SubgroupTransfer.compClosure` commutes with `SubgroupTransfer.reflClosure`. -/
theorem compClosure_reflClosure (B : Subgroup G → Subgroup G → Prop) :
    compClosure (reflClosure B) = reflClosure (compClosure B) :=
  LatticeTransfer.compClosure_reflClosure B

/-- The `G`-transfer system generated by a binary subgroup relation `B`. -/
def generate (B : Subgroup G → Subgroup G → Prop) : SubgroupTransfer G :=
  sInf { T : SubgroupTransfer G | ∀ ⦃K H : Subgroup G⦄, B K H → K ≤ H → T K H }

/-- Definitional unfolding of `SubgroupTransfer.generate`. -/
theorem generate_def (B : Subgroup G → Subgroup G → Prop) :
    generate B = sInf { T : SubgroupTransfer G | ∀ ⦃K H : Subgroup G⦄, B K H → K ≤ H → T K H } := by
  rfl

/-- Any generating pair `B K H` with `K ≤ H` belongs to `SubgroupTransfer.generate B`. -/
theorem generate_of_le {B : Subgroup G → Subgroup G → Prop} {K H : Subgroup G}
    (hB : B K H) (hle : K ≤ H) : generate B K H := ⟨hle, fun _ hT ↦ hT hB hle⟩

/-- Any `G`-transfer system `O` whose relation is contained in `B` satisfies `O ≤ generate B`. -/
theorem le_generate_of_le {O : SubgroupTransfer G} {B : Subgroup G → Subgroup G → Prop}
    (h : ∀ ⦃K H : Subgroup G⦄, O K H → B K H) : O ≤ generate B :=
  fun _ _ hO ↦ generate_of_le (h hO) (O.le_of_rel hO)

/-- Monotonicity of `SubgroupTransfer.generate` with respect to relation inclusion. -/
theorem generate_mono {B₁ B₂ : Subgroup G → Subgroup G → Prop}
    (h : ∀ ⦃K H : Subgroup G⦄, B₁ K H → B₂ K H) : generate B₁ ≤ generate B₂ :=
  fun _ _ hgen ↦ ⟨hgen.1, fun T hT ↦ hgen.2 T fun _ _ hB hle ↦ hT (h hB) hle⟩

/-- Galois characterization of `generate B ≤ T` when `B` refines subgroup inclusion. -/
theorem generate_le_iff {B : Subgroup G → Subgroup G → Prop}
    (hB : ∀ ⦃K H : Subgroup G⦄, B K H → K ≤ H) {T : SubgroupTransfer G} :
    generate B ≤ T ↔ ∀ ⦃K H : Subgroup G⦄, B K H → T K H :=
  ⟨fun h _ _ hKH ↦ h (generate_of_le hKH (hB hKH)),
    fun h _ _ hgen ↦ hgen.2 T fun _ _ hKH _ ↦ h hKH⟩

/-- Binary join `O₁ ⊔ O₂` is generated by the pointwise disjunction of `O₁` and `O₂`. -/
theorem sup_eq_generate (O₁ O₂ : SubgroupTransfer G) :
    O₁ ⊔ O₂ = generate (fun K H ↦ O₁ K H ∨ O₂ K H) := by
  refine le_antisymm
    (sup_le (le_generate_of_le fun _ _ h ↦ Or.inl h) (le_generate_of_le fun _ _ h ↦ Or.inr h)) ?_
  refine (generate_le_iff fun _ _ h ↦ h.elim O₁.le_of_rel O₂.le_of_rel).mpr fun _ _ h ↦ ?_
  exact h.elim (fun h₁ ↦ (le_sup_left : O₁ ≤ O₁ ⊔ O₂) h₁)
    (fun h₂ ↦ (le_sup_right : O₂ ≤ O₁ ⊔ O₂) h₂)

/-- Arbitrary supremum `sSup S` is generated by the existential union of relations in `S`. -/
theorem sSup_eq_generate (S : Set (SubgroupTransfer G)) :
    sSup S = generate (fun K H ↦ ∃ O ∈ S, O K H) := by
  refine le_antisymm (sSup_le fun O hO ↦ le_generate_of_le fun _ _ h ↦ ⟨O, hO, h⟩) ?_
  refine (generate_le_iff fun _ _ ⟨O, _, h⟩ ↦ O.le_of_rel h).mpr fun _ _ ⟨O, hO, h⟩ ↦ ?_
  exact (le_sSup hO : O ≤ sSup S) h

private lemma conj_resClosure_conjClosure {B : Subgroup G → Subgroup G → Prop}
    {K H : Subgroup G} (g : G) (h : resClosure (conjClosure B) K H) :
    resClosure (conjClosure B)
      (PaperLib.Subgroup.conjMap g K) (PaperLib.Subgroup.conjMap g H) := by
  rcases h with ⟨K₁, H₁, ⟨K₀, H₀, hB, g₀, rfl, rfl⟩, hH, rfl⟩
  refine ⟨PaperLib.Subgroup.conjMap (g * g₀) K₀, PaperLib.Subgroup.conjMap (g * g₀) H₀,
    ⟨K₀, H₀, hB, g * g₀, rfl, rfl⟩, ?_, ?_⟩
  · simpa [PaperLib.Subgroup.conjMap_mul] using
      PaperLib.Subgroup.conjMap_le_conjMap_iff (g := g) |>.mpr hH
  · simp [PaperLib.Subgroup.conjMap_mul, PaperLib.Subgroup.conjMap_inf]

private lemma conj_compClosure_res_conj {B : Subgroup G → Subgroup G → Prop}
    {K H : Subgroup G} (g : G) (h : compClosure (resClosure (conjClosure B)) K H) :
    compClosure (resClosure (conjClosure B))
      (PaperLib.Subgroup.conjMap g K) (PaperLib.Subgroup.conjMap g H) := by
  induction h with
  | single h₀ => exact Relation.TransGen.single (conj_resClosure_conjClosure g h₀)
  | tail _ h₂ ih => exact ih.tail (conj_resClosure_conjClosure g h₂)

/-- Rubin's generation theorem (restriction-after-conjugation form): for any subgroup relation `B`
refining `≤`, `⇑(generate B) = compClosure (resClosure (conjClosure (reflClosure B)))`. -/
theorem generate_eq_comp_res_conj_refl {B : Subgroup G → Subgroup G → Prop}
    (hB : ∀ ⦃K H : Subgroup G⦄, B K H → K ≤ H) :
    ⇑(generate B) = compClosure (resClosure (conjClosure (reflClosure B))) := by
  have hB₁ : ∀ ⦃K H : Subgroup G⦄, conjClosure (reflClosure B) K H → K ≤ H := by
    rintro K H ⟨K₀, H₀, hB₀ | rfl, g, rfl, rfl⟩
    · exact PaperLib.Subgroup.conjMap_le_conjMap_iff.mpr (hB hB₀)
    · exact le_rfl
  have hrefl_idem : LatticeTransfer.reflClosure (conjClosure (reflClosure B)) =
      conjClosure (reflClosure B) := by
    funext K H; rw [conjClosure_reflClosure]; exact propext ⟨fun h ↦ h.elim id Or.inr, Or.inl⟩
  let L := LatticeTransfer.generate (conjClosure (reflClosure B))
  have hL_rel : ⇑L = compClosure (resClosure (conjClosure (reflClosure B))) := by
    funext K H
    have hiff := LatticeTransfer.generate_apply_iff hB₁ K H
    change L K H ↔ LatticeTransfer.compClosure (LatticeTransfer.resClosure
      (LatticeTransfer.reflClosure (conjClosure (reflClosure B)))) K H at hiff
    rw [hrefl_idem] at hiff; exact propext hiff
  let O_cl : SubgroupTransfer G :=
    { rel := { p | compClosure (resClosure (conjClosure (reflClosure B))) p.1 p.2 }
      le_of_rel := fun h ↦ L.le_of_rel ((iff_of_eq (congrFun₂ hL_rel _ _)).mpr h)
      refl := fun H ↦ (iff_of_eq (congrFun₂ hL_rel _ _)).mp (L.refl H)
      conj := fun g h ↦ conj_compClosure_res_conj g h
      res := fun h hL ↦
        (iff_of_eq (congrFun₂ hL_rel _ _)).mp
          (L.res ((iff_of_eq (congrFun₂ hL_rel _ _)).mpr h) hL)
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }
  funext K H; refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle : generate B ≤ O_cl := (generate_le_iff hB).mpr fun A C hAC ↦
      Relation.TransGen.single (le_resClosure_of_le (le_conjClosure (Or.inl hAC)) (hB hAC))
    exact hle h
  · induction h with
    | single h₀ =>
      rcases h₀ with ⟨K₁, H₁, ⟨K₀, H₀, hB₀ | rfl, g, rfl, rfl⟩, hH, rfl⟩
      · exact (generate B).res_inf_left
          ((generate B).conj_apply g (generate_of_le hB₀ (hB hB₀))) hH
      · rw [inf_eq_left.mpr hH]; exact (generate B).refl _
    | tail _ h₂ ih =>
      rcases h₂ with ⟨K₁, H₁, ⟨K₀, H₀, hB₀ | rfl, g, rfl, rfl⟩, hH, hEq⟩
      · exact (generate B).trans ih
          (hEq ▸ (generate B).res_inf_left
            ((generate B).conj_apply g (generate_of_le hB₀ (hB hB₀))) hH)
      · rw [inf_eq_left.mpr hH] at hEq; exact hEq ▸ ih

/-- Pointwise Rubin generation characterization (restriction-after-conjugation form). -/
theorem generate_apply_iff {B : Subgroup G → Subgroup G → Prop}
    (hB : ∀ ⦃K H : Subgroup G⦄, B K H → K ≤ H) (K H : Subgroup G) :
    generate B K H ↔ compClosure (resClosure (conjClosure (reflClosure B))) K H :=
  iff_of_eq (congrFun₂ (generate_eq_comp_res_conj_refl hB) K H)

/-- Rubin's generation theorem (conjugation-after-restriction form): for any subgroup relation `B`
refining `≤`, `⇑(generate B) = compClosure (conjClosure (resClosure (reflClosure B)))`. -/
theorem generate_eq_comp_conj_res_refl {B : Subgroup G → Subgroup G → Prop}
    (hB : ∀ ⦃K H : Subgroup G⦄, B K H → K ≤ H) :
    ⇑(generate B) = compClosure (conjClosure (resClosure (reflClosure B))) := by
  rw [generate_eq_comp_res_conj_refl hB, conjClosure_resClosure]

/-- Pointwise Rubin generation characterization (conjugation-after-restriction form). -/
theorem generate_apply_comp_conj_res_refl_iff {B : Subgroup G → Subgroup G → Prop}
    (hB : ∀ ⦃K H : Subgroup G⦄, B K H → K ≤ H) (K H : Subgroup G) :
    generate B K H ↔ compClosure (conjClosure (resClosure (reflClosure B))) K H :=
  iff_of_eq (congrFun₂ (generate_eq_comp_conj_res_refl hB) K H)

/-- Rubin's generation theorem with `reflClosure` outermost: for any subgroup relation `B`
refining `≤`, `⇑(generate B) = reflClosure (compClosure (resClosure (conjClosure B)))`. -/
theorem generate_eq_refl_comp_res_conj {B : Subgroup G → Subgroup G → Prop}
    (hB : ∀ ⦃K H : Subgroup G⦄, B K H → K ≤ H) :
    ⇑(generate B) = reflClosure (compClosure (resClosure (conjClosure B))) := by
  rw [generate_eq_comp_res_conj_refl hB, conjClosure_reflClosure, resClosure_reflClosure,
    compClosure_reflClosure]

end Basic
end SubgroupTransfer

/-! ### 4. Concrete $\Sigma_3$ Transposition-Transfer Benchmark -/

section Sigma3

/-- The transposition subgroup `⟨(0 1)⟩ ≤ Equiv.Perm (Fin 3)` of order `2` in $\Sigma_3$. -/
def sigma3SwapSubgroup : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.sigma3SwapSubgroup`. -/
theorem sigma3SwapSubgroup_def : sigma3SwapSubgroup = Subgroup.zpowers (Equiv.swap 0 1) := by rfl

/-- The $\Sigma_3$-transfer system generated by the single transfer `⟨(0 1)⟩ → ⊤`. -/
def sigma3TranspositionTransfer : SubgroupTransfer (Equiv.Perm (Fin 3)) :=
  SubgroupTransfer.generate (fun K H ↦ K = sigma3SwapSubgroup ∧ H = ⊤)

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.sigma3TranspositionTransfer`. -/
theorem sigma3TranspositionTransfer_def :
    sigma3TranspositionTransfer =
      SubgroupTransfer.generate (fun K H ↦ K = sigma3SwapSubgroup ∧ H = ⊤) := by rfl

private lemma swap_zero_one_not_mem_alternating :
    Equiv.swap (0 : Fin 3) 1 ∉ alternatingGroup (Fin 3) := by
  rw [Equiv.Perm.mem_alternatingGroup]; decide

private lemma alternating_fin_three_ne_top :
    alternatingGroup (Fin 3) ≠ (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
  fun h ↦ swap_zero_one_not_mem_alternating (h ▸ Subgroup.mem_top _)

private lemma exists_conj_swap_of_sq_eq_one :
    ∀ τ : Equiv.Perm (Fin 3), τ ≠ 1 → τ ^ 2 = 1 →
      ∃ g : Equiv.Perm (Fin 3), g * Equiv.swap 0 1 * g⁻¹ = τ := by decide

private lemma sigma3TranspositionTransfer_of_natCard_eq_two
    {K : Subgroup (Equiv.Perm (Fin 3))} (hK : Nat.card ↥K = 2) :
    sigma3TranspositionTransfer K ⊤ := by
  have hnt : Nontrivial ↥K := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨τ, hτK⟩, hτ1⟩ := exists_ne (1 : ↥K)
  have hτ_ne : τ ≠ 1 := fun h ↦ hτ1 (Subtype.ext h)
  have hzle : Subgroup.zpowers τ ≤ K := Subgroup.zpowers_le.mpr hτK
  have hz_dvd : Nat.card ↥(Subgroup.zpowers τ) ∣ 2 := hK ▸ Subgroup.card_dvd_of_le hzle
  have hz_gt : 1 < Nat.card ↥(Subgroup.zpowers τ) := by
    rw [Finite.one_lt_card_iff_nontrivial]
    exact ⟨⟨1, one_mem _⟩, ⟨τ, Subgroup.mem_zpowers τ⟩, fun h ↦ hτ_ne (Subtype.mk.inj h.symm)⟩
  have hz_card : Nat.card ↥(Subgroup.zpowers τ) = 2 := by
    have hle2 := Nat.le_of_dvd (by omega) hz_dvd; omega
  have hz_eq : Subgroup.zpowers τ = K := Subgroup.eq_of_le_of_card_ge hzle (by omega)
  have hτ_sq : τ ^ 2 = 1 := by rw [← hz_card, Nat.card_zpowers]; exact pow_orderOf_eq_one τ
  obtain ⟨g, hg⟩ := exists_conj_swap_of_sq_eq_one τ hτ_ne hτ_sq
  have hconj : PaperLib.Subgroup.conjMap g sigma3SwapSubgroup = K := by
    rw [sigma3SwapSubgroup_def, PaperLib.Subgroup.conjMap_zpowers, hg, hz_eq]
  have hgen : sigma3TranspositionTransfer sigma3SwapSubgroup ⊤ :=
    SubgroupTransfer.generate_of_le ⟨rfl, rfl⟩ le_top
  simpa [hconj] using sigma3TranspositionTransfer.conj_apply g hgen

private lemma eq_one_of_fix_one_two :
    ∀ x : Equiv.Perm (Fin 3), x 1 = 1 → x 2 = 2 → x = 1 := by decide

/-- The trivial-to-top transfer `⊥ → ⊤` belongs to `sigma3TranspositionTransfer`, obtained by
restricting `⟨(0 1)⟩ → ⊤` along `⟨(0 2)⟩` and composing with `⟨(0 2)⟩ → ⊤`. -/
theorem sigma3TranspositionTransfer_bot_top : sigma3TranspositionTransfer ⊥ ⊤ := by
  let C₂ : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 2)
  have hC₁_top : sigma3TranspositionTransfer sigma3SwapSubgroup ⊤ :=
    SubgroupTransfer.generate_of_le ⟨rfl, rfl⟩ le_top
  have hconj_C₂ : PaperLib.Subgroup.conjMap (Equiv.swap 1 2) sigma3SwapSubgroup = C₂ := by
    rw [sigma3SwapSubgroup_def, PaperLib.Subgroup.conjMap_zpowers]; congr 1; decide
  have hC₂_top : sigma3TranspositionTransfer C₂ ⊤ := by
    simpa [hconj_C₂] using sigma3TranspositionTransfer.conj_apply (Equiv.swap 1 2) hC₁_top
  have hstab₁ : sigma3SwapSubgroup ≤ MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) := by
    rw [sigma3SwapSubgroup_def, Subgroup.zpowers_le, MulAction.mem_stabilizer_iff]; decide
  have hstab₂ : C₂ ≤ MulAction.stabilizer (Equiv.Perm (Fin 3)) (1 : Fin 3) := by
    rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff]; decide
  have hinf : sigma3SwapSubgroup ⊓ C₂ = ⊥ := by
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    rw [Subgroup.mem_inf] at hx
    have hx2 : x 2 = 2 := MulAction.mem_stabilizer_iff.mp (hstab₁ hx.1)
    have hx1 : x 1 = 1 := MulAction.mem_stabilizer_iff.mp (hstab₂ hx.2)
    exact Subgroup.mem_bot.mpr (eq_one_of_fix_one_two x hx1 hx2)
  have hbot_C₂ : sigma3TranspositionTransfer ⊥ C₂ :=
    hinf ▸ sigma3TranspositionTransfer.res_of_le hC₁_top le_top
  exact sigma3TranspositionTransfer.trans_apply hbot_C₂ hC₂_top

private def sigma3OmitAlternatingTransfer : SubgroupTransfer (Equiv.Perm (Fin 3)) where
  rel := { p | p.1 ≤ p.2 ∧ ¬ (p.1 = alternatingGroup (Fin 3) ∧ p.2 = ⊤) }
  le_of_rel h := h.1
  refl H := ⟨le_rfl, fun ⟨hA, hT⟩ ↦ alternating_fin_three_ne_top (hA.symm.trans hT)⟩
  conj g h := by
    refine ⟨PaperLib.Subgroup.conjMap_le_conjMap_iff.mpr h.1, fun ⟨hK, hH⟩ ↦ h.2 ⟨?_, ?_⟩⟩
    · rw [← PaperLib.Subgroup.conjMap_eq_self_of_normal g (alternatingGroup (Fin 3))] at hK
      exact PaperLib.Subgroup.conjMap_inj.mp hK
    · rw [← PaperLib.Subgroup.conjMap_top g] at hH; exact PaperLib.Subgroup.conjMap_inj.mp hH
  res {K H L} h hL := by
    refine ⟨inf_le_right, fun ⟨hKL, hLtop⟩ ↦ h.2 ⟨?_, top_le_iff.mp (hLtop ▸ hL)⟩⟩
    dsimp only at hKL hLtop ⊢; rw [hLtop, inf_top_eq] at hKL; exact hKL
  trans {L K H} h₁ h₂ := by
    refine ⟨h₁.1.trans h₂.1, fun ⟨hLA, hHtop⟩ ↦ ?_⟩
    subst hLA; subst hHtop
    have hmul : (alternatingGroup (Fin 3)).relIndex K * K.index = 2 := by
      simpa [alternatingGroup.index_eq_two] using Subgroup.relIndex_mul_index h₁.1
    have hK_dvd : K.index ∣ 2 := ⟨_, ((Nat.mul_comm _ _).trans hmul).symm⟩
    have hK_le : K.index ≤ 2 := Nat.le_of_dvd (by omega) hK_dvd
    have hK_pos : 0 < K.index := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hmul)
    rcases (by omega : K.index = 1 ∨ K.index = 2) with hK1 | hK2
    · exact h₁.2 ⟨rfl, Subgroup.index_eq_one.mp hK1⟩
    · exact h₂.2 ⟨Equiv.Perm.eq_alternatingGroup_of_index_eq_two hK2, rfl⟩

private lemma sigma3TranspositionTransfer_le_omitAlternating :
    sigma3TranspositionTransfer ≤ sigma3OmitAlternatingTransfer := by
  refine (SubgroupTransfer.generate_le_iff (fun _ _ ⟨_, hH⟩ ↦ hH ▸ le_top)).mpr ?_
  rintro K H ⟨rfl, rfl⟩
  refine ⟨le_top, fun ⟨hEq, _⟩ ↦ swap_zero_one_not_mem_alternating ?_⟩
  rw [← hEq, sigma3SwapSubgroup_def]; exact Subgroup.mem_zpowers _

/-- The alternating-to-top inclusion `A₃ → ⊤` is excluded from `sigma3TranspositionTransfer`
(whereas `⊥ → ⊤` is present, witnessing failure of upward domain closure). -/
theorem not_sigma3TranspositionTransfer_alternating_top :
    ¬ sigma3TranspositionTransfer (alternatingGroup (Fin 3)) ⊤ :=
  fun hA ↦ (sigma3TranspositionTransfer_le_omitAlternating hA).2 ⟨rfl, rfl⟩

private lemma dvd_six_strict_between_aux :
    ∀ k ∈ Finset.range 7, ∀ h ∈ Finset.range 7,
      1 < k → k < h → k ∣ h → h ∣ 6 → (k = 2 ∧ h = 6) ∨ (k = 3 ∧ h = 6) := by decide

private lemma dvd_six_strict_between {k h : ℕ} (hk1 : 1 < k) (hkh : k < h)
    (hkd : k ∣ h) (hhd : h ∣ 6) : (k = 2 ∧ h = 6) ∨ (k = 3 ∧ h = 6) := by
  have hh6 : h ≤ 6 := Nat.le_of_dvd (by omega) hhd
  exact dvd_six_strict_between_aux k (Finset.mem_range.mpr (by omega))
    h (Finset.mem_range.mpr (by omega)) hk1 hkh hkd hhd

/-- Exact characterization of `sigma3TranspositionTransfer`: a pair `(K, H)` of subgroups of
$\Sigma_3 = \mathrm{Perm}(\mathrm{Fin}\;3)$ is a transfer in `sigma3TranspositionTransfer` if and
only if `K ≤ H` and `(K, H) ≠ (alternatingGroup (Fin 3), ⊤)`. -/
@[grind =] theorem sigma3TranspositionTransfer_apply_iff
    (K H : Subgroup (Equiv.Perm (Fin 3))) :
    sigma3TranspositionTransfer K H ↔ K ≤ H ∧ ¬ (K = alternatingGroup (Fin 3) ∧ H = ⊤) := by
  refine ⟨fun h ↦ sigma3TranspositionTransfer_le_omitAlternating h, fun ⟨hKH, hnot⟩ ↦ ?_⟩
  have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]; decide
  have hdvdH : Nat.card ↥H ∣ 6 := by
    have hdvd_top := Subgroup.card_dvd_of_le (le_top : H ≤ ⊤)
    rwa [Subgroup.card_top, hcardG] at hdvd_top
  have hdvdKH : Nat.card ↥K ∣ Nat.card ↥H := Subgroup.card_dvd_of_le hKH
  have hKpos : 0 < Nat.card ↥K := Nat.card_pos
  have hHpos : 0 < Nat.card ↥H := Nat.card_pos
  have hHle6 : Nat.card ↥H ≤ 6 := Nat.le_of_dvd (by omega) hdvdH
  have hKleH : Nat.card ↥K ≤ Nat.card ↥H := Nat.le_of_dvd hHpos hdvdKH
  rcases (by omega : Nat.card ↥K = 1 ∨ Nat.card ↥K = Nat.card ↥H ∨
      (1 < Nat.card ↥K ∧ Nat.card ↥K < Nat.card ↥H)) with hK1 | hKeq | ⟨hKgt1, hKltH⟩
  · have hKbot : K = ⊥ := Subgroup.card_eq_one.mp hK1
    subst hKbot
    simpa using sigma3TranspositionTransfer.res_of_le sigma3TranspositionTransfer_bot_top le_top
  · have hEq : K = H := Subgroup.eq_of_le_of_card_ge hKH hKeq.ge
    subst hEq; exact sigma3TranspositionTransfer.refl K
  · have hcases := dvd_six_strict_between hKgt1 hKltH hdvdKH hdvdH
    have hH6 : Nat.card ↥H = 6 := hcases.elim And.right And.right
    have hHtop : H = ⊤ := Subgroup.eq_top_of_card_eq H (hH6.trans hcardG.symm)
    subst hHtop
    rcases hcases with ⟨hK2, _⟩ | ⟨hK3, _⟩
    · exact sigma3TranspositionTransfer_of_natCard_eq_two hK2
    · exfalso
      have hidx : K.index * 3 = 6 := by
        have hmul := K.index_mul_card; rwa [hK3, hcardG] at hmul
      exact hnot ⟨Equiv.Perm.eq_alternatingGroup_of_index_eq_two (by omega), rfl⟩

end Sigma3
end PaperLib.AlgebraicTopology
