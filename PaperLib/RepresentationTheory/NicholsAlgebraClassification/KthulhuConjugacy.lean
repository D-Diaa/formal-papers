module

public import PaperLib.Algebra.Quandle.Subrack
public import PaperLib.RepresentationTheory.Modular.RegularTrace
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Conjugacy-Class Quandles, $p$-Unipotent Elements, and Kthulhu Conjugacy Classes

Under standard Lean axioms, group-theoretic and rack-theoretic foundation for the
Andruskiewitsch–Fantino–Graña–
Vendramin and Andruskiewitsch–Carnovale–García rack collapse framework:

- Left conjugation action `NicholsAlgebra.conjAct`, conjugacy class `NicholsAlgebra.conjClass`,
  canonical `Subquandle` `NicholsAlgebra.conjClassSubquandle`, `Quandle (conjClass G σ)`, and
  functorial shelf homomorphisms (`conjClassMapHom`, `conjClassSubgroupHom`, `conjClassToConj`).
- Monoid $p$-unipotence `NicholsAlgebra.IsPUnipotentElem`, prime-power characterization, transport,
  unconditional $p$-unipotence of `TauCeti.pPart`, and disjointness from
  `MonoidAlgebra.IsPRegularElem`.
- Rack square `NicholsAlgebra.rackSqOp`, decomposable rack pairs `IsDecomposableRackSet`, rack
  types $C$, $D$, $F$, and kthulhu conjugacy classes `IsKthulhuConjClass`.
- Unified injective shelf-homomorphism permanence, subgroup permanence, surjective homomorphism
  permanence, central $p$-regular Jordan reduction, cardinality bounds, and concrete witnesses on
  trivial/abelian groups, $\mathfrak{S}_3$, $\mathrm{D}_{16} \times \mathrm{D}_{16}$, and
  $(\mathrm{D}_{16} \times \mathrm{D}_{16}) \times \mathrm{Perm}(\mathbb{N})$.

## Main declarations

- **Conjugation & quandle**: `conjAct`, `conjClass`, `conjClassSubquandle`, `instQuandleConjClass`,
  `conjClassMapHom`, `conjClassSubgroupHom`, `conjClassToConj`.
- **$p$-unipotence**: `IsPUnipotentElem`, `isPUnipotentElem_iff_exists_pow_eq_one`,
  `IsPUnipotentElem.map`, `IsPUnipotentElem.of_mulEquiv`, `isPUnipotentElem_pPart`,
  `eq_one_of_isPUnipotentElem_of_isPRegularElem`.
- **Rack types & kthulhu**: `rackSqOp`, `rackSqOp_ne_self_iff_mul_sq_ne`, `IsDecomposableRackSet`,
  `IsTypeCRackSet`, `IsTypeCConjClass`, `IsTypeDRackSet`, `IsTypeDConjClass`, `IsTypeFRackSet`,
  `IsTypeFConjClass`, `IsKthulhuConjClass`.
- **Permanence & Jordan reduction**: `IsType{C,D,F}ConjClass.of_injective_shelfHom`,
  `not_isKthulhuConjClass_of_injective_shelfHom`, `IsKthulhuConjClass.subgroup`,
  `IsType{C,D,F}ConjClass.of_surjective`, `IsKthulhuConjClass.of_surjective`,
  `not_isKthulhuConjClass_map_of_centralizer_pSingularPart`.
- **Witnesses**: `not_isTypeCRackSet_of_encard_le_five`, `not_isTypeFRackSet_of_encard_le_three`,
  `isKthulhuConjClass_one`, `isKthulhuConjClass_of_commGroup`, `isKthulhuConjClass_perm_fin_three`,
  `isTypeFConjClass_dihedral_eight_prod`, `dihedralPermNatWitness`,
  `not_isKthulhuConjClass_dihedralPermNatWitness`.
-/

@[expose] public section

open scoped Quandles

namespace NicholsAlgebra

/-! ### Conjugation Action and Conjugacy-Class Subquandle -/

section ConjClass

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- Left conjugation action `g ◃ h = g * h * g⁻¹` in a group `G`. -/
def conjAct (g h : G) : G := g * h * g⁻¹

lemma conjAct_def : (conjAct : G → G → G) = fun g h ↦ g * h * g⁻¹ := rfl

lemma conjAct_apply (g h : G) : conjAct g h = g * h * g⁻¹ := rfl

@[simp, grind =] lemma conjAct_one_left (h : G) : conjAct (1 : G) h = h := by simp [conjAct_apply]

@[simp, grind =] lemma conjAct_one_right (g : G) : conjAct g (1 : G) = 1 := by simp [conjAct_apply]

@[simp, grind =] lemma conjAct_self (g : G) : conjAct g g = g := by simp [conjAct_apply]

lemma conjAct_mul_left (g₁ g₂ h : G) : conjAct (g₁ * g₂) h = conjAct g₁ (conjAct g₂ h) := by
  simp only [conjAct_apply]; group

lemma conjAct_mul_right (g h₁ h₂ : G) : conjAct g (h₁ * h₂) = conjAct g h₁ * conjAct g h₂ := by
  simp only [conjAct_apply]; group

@[simp, grind =] lemma conjAct_inv_cancel (g h : G) : conjAct g⁻¹ (conjAct g h) = h := by
  simp only [conjAct_apply]; group

@[simp, grind =] lemma conjAct_cancel_inv (g h : G) : conjAct g (conjAct g⁻¹ h) = h := by
  simp only [conjAct_apply]; group

/-- Self-distributivity of group conjugation `conjAct`. -/
lemma conjAct_conjAct (g h k : G) :
    conjAct g (conjAct h k) = conjAct (conjAct g h) (conjAct g k) := by
  simp only [conjAct_apply]; group

/-- `conjAct g h = h` holds iff `g` and `h` commute. -/
lemma conjAct_eq_self_iff_commute (g h : G) : conjAct g h = h ↔ Commute g h :=
  mul_inv_eq_iff_eq_mul

/-- Right injectivity of `conjAct g` for every `g : G`. -/
lemma conjAct_right_injective (g : G) : Function.Injective (conjAct g) := fun _ _ h ↦ by
  simpa only [conjAct_inv_cancel] using congrArg (conjAct g⁻¹) h

@[simp, grind =] lemma map_conjAct (f : G →* H) (g h : G) :
    f (conjAct g h) = conjAct (f g) (f h) := by simp [conjAct_apply]

variable (G) in
/-- Conjugacy class $\mathcal{O}_\sigma^G = \{g \sigma g^{-1} \mid g \in G\}$ as a subset of `G`.
-/
def conjClass (σ : G) : Set G := {τ : G | ∃ g : G, conjAct g σ = τ}

variable (G) in
lemma conjClass_def (σ : G) : conjClass G σ = {τ : G | ∃ g : G, conjAct g σ = τ} := rfl

@[simp, grind =] lemma mem_conjClass_iff {σ τ : G} :
    τ ∈ conjClass G σ ↔ ∃ g : G, conjAct g σ = τ := Iff.rfl

/-- Every element lies in its own conjugacy class. -/
lemma self_mem_conjClass (σ : G) : σ ∈ conjClass G σ := ⟨1, conjAct_one_left σ⟩

/-- Every conjugacy class is closed under left conjugation by all elements of `G`. -/
lemma conjAct_mem_conjClass {σ τ : G} (g : G) (hτ : τ ∈ conjClass G σ) :
    conjAct g τ ∈ conjClass G σ := by
  rcases hτ with ⟨h, rfl⟩; exact ⟨g * h, conjAct_mul_left g h σ⟩

variable (G) in
@[simp] lemma conjClass_one : conjClass G (1 : G) = {1} := by
  ext τ; simp [mem_conjClass_iff, eq_comm]

/-- In a commutative group, every conjugacy class is a singleton. -/
lemma conjClass_eq_singleton_of_commGroup {A : Type*} [CommGroup A] (σ : A) :
    conjClass A σ = {σ} := by
  ext τ; simp only [mem_conjClass_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ (conjAct_eq_self_iff_commute g σ).mpr (Commute.all g σ),
    fun h ↦ ⟨1, by rw [conjAct_one_left, h]⟩⟩

/-- Group homomorphisms carry conjugacy classes into conjugacy classes. -/
lemma map_mem_conjClass (f : G →* H) {σ τ : G} (hτ : τ ∈ conjClass G σ) :
    f τ ∈ conjClass H (f σ) := by
  rcases hτ with ⟨g, rfl⟩; exact ⟨f g, (map_conjAct f g σ).symm⟩

/-- Surjective group homomorphisms map conjugacy classes onto conjugacy classes. -/
lemma image_conjClass_of_surjective {f : G →* H} (hf : Function.Surjective f) (σ : G) :
    f '' conjClass G σ = conjClass H (f σ) := by
  ext y; refine ⟨fun ⟨_, hτ, h⟩ ↦ h ▸ map_mem_conjClass f hτ, ?_⟩
  rintro ⟨q, rfl⟩; obtain ⟨g, rfl⟩ := hf q; exact ⟨conjAct g σ, ⟨g, rfl⟩, map_conjAct f g σ⟩

variable (G) in
/-- The conjugacy class $\mathcal{O}_\sigma^G$ as a canonical `Subquandle` of `Quandle.Conj G`. -/
def conjClassSubquandle (σ : G) : Subquandle (Quandle.Conj G) where
  carrier := {x : Quandle.Conj G | (x : G) ∈ conjClass G σ}
  act_mem' {x y} _ hy := by
    let gx : G := x; let gy : G := y
    change ((x ◃ y : Quandle.Conj G) : G) ∈ conjClass G σ
    rw [Quandle.conj_act_eq_conj]; exact conjAct_mem_conjClass gx (hy : gy ∈ conjClass G σ)
  invAct_mem' {x y} _ hy := by
    let gx : G := x; let gy : G := y
    change ((x ◃⁻¹ y : Quandle.Conj G) : G) ∈ conjClass G σ
    rw [Quandle.conj_invAct_eq]
    simpa only [conjAct_apply, inv_inv] using conjAct_mem_conjClass gx⁻¹ (hy : gy ∈ conjClass G σ)

@[simp, grind =] lemma mem_conjClassSubquandle_iff {σ : G} {x : Quandle.Conj G} :
    x ∈ conjClassSubquandle G σ ↔ (x : G) ∈ conjClass G σ := Iff.rfl

variable (G) in
/-- Canonical conjugation quandle structure on the subtype `conjClass G σ`. -/
instance instQuandleConjClass (σ : G) : Quandle (conjClass G σ) where
  act x y := ⟨conjAct x.1 y.1, conjAct_mem_conjClass x.1 y.2⟩
  self_distrib := Subtype.ext (conjAct_conjAct _ _ _)
  invAct x y := ⟨conjAct x.1⁻¹ y.1, conjAct_mem_conjClass x.1⁻¹ y.2⟩
  left_inv x y := Subtype.ext (conjAct_inv_cancel x.1 y.1)
  right_inv x y := Subtype.ext (conjAct_cancel_inv x.1 y.1)
  fix := Subtype.ext (conjAct_self _)

@[simp, grind =] lemma coe_conjClass_act {σ : G} (x y : conjClass G σ) :
    ((x ◃ y : conjClass G σ) : G) = conjAct x.1 y.1 := rfl

@[simp, grind =] lemma coe_conjClass_invAct {σ : G} (x y : conjClass G σ) :
    ((x ◃⁻¹ y : conjClass G σ) : G) = conjAct x.1⁻¹ y.1 := rfl

/-- Functorial shelf homomorphism `conjClass G σ →◃ conjClass H (f σ)` induced by `f : G →* H`. -/
def conjClassMapHom (f : G →* H) (σ : G) : conjClass G σ →◃ conjClass H (f σ) where
  toFun x := ⟨f x.1, map_mem_conjClass f x.2⟩
  map_act' := Subtype.ext (map_conjAct f _ _)

lemma conjClassMapHom_def (f : G →* H) (σ : G) (x : conjClass G σ) :
    conjClassMapHom f σ x = ⟨f x.1, map_mem_conjClass f x.2⟩ := rfl

@[simp, grind =] lemma conjClassMapHom_apply (f : G →* H) (σ : G) (x : conjClass G σ) :
    (conjClassMapHom f σ x : H) = f x.1 := rfl

@[simp] lemma conjClassMapHom_id (σ : G) :
    conjClassMapHom (MonoidHom.id G) σ = ShelfHom.id (conjClass G σ) := by ext x; rfl

/-- Composition law for `NicholsAlgebra.conjClassMapHom`. -/
lemma conjClassMapHom_comp (g : H →* K) (f : G →* H) (σ : G) :
    conjClassMapHom (g.comp f) σ = (conjClassMapHom g (f σ)).comp (conjClassMapHom f σ) := by
  ext x; rfl

/-- `conjClassMapHom f σ` is injective whenever `f` is injective. -/
lemma conjClassMapHom_injective {f : G →* H} (hf : Function.Injective f) (σ : G) :
    Function.Injective (conjClassMapHom f σ) :=
  fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))

/-- `conjClassMapHom f σ` is surjective whenever `f` is surjective. -/
lemma conjClassMapHom_surjective {f : G →* H} (hf : Function.Surjective f) (σ : G) :
    Function.Surjective (conjClassMapHom f σ) := fun ⟨y, hy⟩ ↦ by
  rw [← image_conjClass_of_surjective hf σ] at hy; rcases hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩

/-- Canonical injective shelf homomorphism `conjClass L σ →◃ conjClass G (σ : G)` induced by a
subgroup `L ≤ G`. -/
def conjClassSubgroupHom (L : Subgroup G) (σ : L) : conjClass L σ →◃ conjClass G (σ : G) :=
  conjClassMapHom L.subtype σ

lemma conjClassSubgroupHom_def (L : Subgroup G) (σ : L) :
    conjClassSubgroupHom L σ = conjClassMapHom L.subtype σ := rfl

@[simp, grind =] lemma conjClassSubgroupHom_apply (L : Subgroup G) (σ : L) (x : conjClass L σ) :
    (conjClassSubgroupHom L σ x : G) = x.1.1 := rfl

/-- `conjClassSubgroupHom L σ` is injective. -/
lemma conjClassSubgroupHom_injective (L : Subgroup G) (σ : L) :
    Function.Injective (conjClassSubgroupHom L σ) :=
  conjClassMapHom_injective Subtype.val_injective σ

variable (G) in
/-- Canonical injective shelf homomorphism `conjClass G σ →◃ Quandle.Conj G`. -/
def conjClassToConj (σ : G) : conjClass G σ →◃ Quandle.Conj G where
  toFun x := (x.1 : Quandle.Conj G)
  map_act' := by
    intro x y
    change (conjAct x.1 y.1 : Quandle.Conj G) = (x.1 : Quandle.Conj G) ◃ (y.1 : Quandle.Conj G)
    rw [Quandle.conj_act_eq_conj, conjAct_apply]

variable (G) in
lemma conjClassToConj_def (σ : G) (x : conjClass G σ) :
    conjClassToConj G σ x = (x.1 : Quandle.Conj G) := rfl

variable (G) in
@[simp, grind =] lemma conjClassToConj_apply (σ : G) (x : conjClass G σ) :
    (conjClassToConj G σ x : G) = x.1 := rfl

variable (G) in
/-- `conjClassToConj G σ` is injective. -/
lemma conjClassToConj_injective (σ : G) :
    Function.Injective (conjClassToConj G σ) := fun _ _ h ↦ Subtype.ext h
end ConjClass

/-! ### $p$-Unipotent Elements -/

section PUnipotent
/-- An element `u` of a monoid `G` is `$p$-unipotent` if it has finite order equal to a power of
`p`. -/
def IsPUnipotentElem {G : Type*} [Monoid G] (p : ℕ) (u : G) : Prop :=
  IsOfFinOrder u ∧ ∃ k : ℕ, orderOf u = p ^ k

lemma isPUnipotentElem_def {G : Type*} [Monoid G] (p : ℕ) (u : G) :
    IsPUnipotentElem p u = (IsOfFinOrder u ∧ ∃ k : ℕ, orderOf u = p ^ k) := rfl

@[simp, grind =] lemma isPUnipotentElem_iff {G : Type*} [Monoid G] (p : ℕ) (u : G) :
    IsPUnipotentElem p u ↔ IsOfFinOrder u ∧ ∃ k : ℕ, orderOf u = p ^ k := Iff.rfl

/-- The identity element is $p$-unipotent for every `p : ℕ`. -/
lemma isPUnipotentElem_one {G : Type*} [Monoid G] (p : ℕ) : IsPUnipotentElem p (1 : G) :=
  ⟨IsOfFinOrder.one, 0, by simp⟩

/-- For prime `p`, an element `u` of a monoid is $p$-unipotent iff `u ^ (p ^ k) = 1` for some
`k : ℕ`. -/
theorem isPUnipotentElem_iff_exists_pow_eq_one {G : Type*} [Monoid G] {p : ℕ} [Fact p.Prime]
    {u : G} : IsPUnipotentElem p u ↔ ∃ k : ℕ, u ^ p ^ k = 1 := by
  have hp : p.Prime := Fact.out
  refine ⟨fun ⟨_, k, hk⟩ ↦ ⟨k, hk ▸ pow_orderOf_eq_one u⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  have hfin : IsOfFinOrder u := isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ k, pow_pos hp.pos k, hk⟩
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hk)
  exact ⟨hfin, m, hm⟩

/-- For prime `p`, monoid homomorphisms preserve $p$-unipotent elements. -/
theorem IsPUnipotentElem.map {G H : Type*} [Monoid G] [Monoid H] {p : ℕ} [Fact p.Prime] {u : G}
    (hu : IsPUnipotentElem p u) (f : G →* H) : IsPUnipotentElem p (f u) := by
  rw [isPUnipotentElem_iff_exists_pow_eq_one] at hu ⊢
  rcases hu with ⟨k, hk⟩; exact ⟨k, by rw [← map_pow, hk, map_one]⟩

/-- Multiplicative isomorphisms preserve $p$-unipotent elements for arbitrary `p : ℕ`. -/
theorem IsPUnipotentElem.of_mulEquiv {G H : Type*} [Monoid G] [Monoid H] {p : ℕ} {u : G}
    (e : G ≃* H) (hu : IsPUnipotentElem p u) : IsPUnipotentElem p (e u) := by
  rcases hu with ⟨hfin, k, hk⟩
  exact ⟨e.toMonoidHom.isOfFinOrder hfin, k, by rw [e.orderOf_eq u, hk]⟩

/-- For prime `p`, `TauCeti.pPart p x` is unconditionally $p$-unipotent for every element `x` of a
group `G`. -/
theorem isPUnipotentElem_pPart {G : Type*} [Group G] (p : ℕ) [Fact p.Prime] (x : G) :
    IsPUnipotentElem p (TauCeti.pPart p x) := by
  have hp : p.Prime := Fact.out
  have hord : orderOf (TauCeti.pPart p x) = p ^ (orderOf x).factorization p :=
    TauCeti.orderOf_pPart p x
  exact ⟨orderOf_pos_iff.mp (hord ▸ pow_pos hp.pos _), (orderOf x).factorization p, hord⟩

/-- For prime `p`, the only element of a group that is both $p$-unipotent and $p$-regular is `1`.
-/
theorem eq_one_of_isPUnipotentElem_of_isPRegularElem {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    {z : G} (hu : IsPUnipotentElem p z) (hr : MonoidAlgebra.IsPRegularElem p z) : z = 1 := by
  have hp : p.Prime := Fact.out
  rcases hu with ⟨_, k, hk⟩
  have hndvd : ¬ p ∣ orderOf z := ((MonoidAlgebra.isPRegularElem_of_prime_iff hp z).mp hr).2
  cases k with
  | zero => rw [pow_zero] at hk; exact orderOf_eq_one_iff.mp hk
  | succ m => exact absurd (hk ▸ dvd_pow_self p (Nat.succ_ne_zero m)) hndvd
end PUnipotent

/-! ### Rack Types $C$, $D$, $F$, and Kthulhu Conjugacy Classes -/

section RackTypes
variable {G H : Type*} [Group G] [Group H]

/-- Iterated conjugation square operator `rackSqOp r s = conjAct r (conjAct s (conjAct r s))`
measuring the type-$D$ rack condition `(r * s) ^ 2 ≠ (s * r) ^ 2`. -/
def rackSqOp (r s : G) : G := conjAct r (conjAct s (conjAct r s))

lemma rackSqOp_def :
    (rackSqOp : G → G → G) = fun r s ↦ conjAct r (conjAct s (conjAct r s)) := rfl

lemma rackSqOp_apply (r s : G) : rackSqOp r s = conjAct r (conjAct s (conjAct r s)) := rfl

@[simp, grind =] lemma map_rackSqOp (f : G →* H) (r s : G) :
    f (rackSqOp r s) = rackSqOp (f r) (f s) := by simp only [rackSqOp_apply, map_conjAct]

/-- Characterization of `rackSqOp r s ≠ s` via the group commutator square
`(r * s) ^ 2 ≠ (s * r) ^ 2`. -/
theorem rackSqOp_ne_self_iff_mul_sq_ne (r s : G) :
    rackSqOp r s ≠ s ↔ (r * s) ^ 2 ≠ (s * r) ^ 2 := by
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : r * s * r * s * r⁻¹ * s⁻¹ * r⁻¹ = s := by
      simpa only [rackSqOp_apply, conjAct_apply, mul_assoc] using h
    calc (r * s) ^ 2 = (r * s * r * s * r⁻¹ * s⁻¹ * r⁻¹) * (r * s * r) := by simp only [sq]; group
      _ = s * (r * s * r) := by rw [h']
      _ = (s * r) ^ 2 := by simp only [sq]; group
  · have hsq : r * s * r * s = s * r * s * r := by simpa only [sq, mul_assoc] using h
    calc rackSqOp r s = (r * s * r * s) * r⁻¹ * s⁻¹ * r⁻¹ := by
          simp only [rackSqOp_apply, conjAct_apply]; group
      _ = (s * r * s * r) * r⁻¹ * s⁻¹ * r⁻¹ := by rw [hsq]
      _ = s := by group

/-- A pair of disjoint nonempty subsets `R, S ⊆ X` forms a decomposable rack pair in `X` if
`R` and `S` are each invariant under left conjugation by all elements of `R ∪ S`. -/
def IsDecomposableRackSet (X R S : Set G) : Prop :=
  R ⊆ X ∧ S ⊆ X ∧ R.Nonempty ∧ S.Nonempty ∧ Disjoint R S ∧
    (∀ a ∈ R ∪ S, ∀ b ∈ R, conjAct a b ∈ R) ∧ (∀ a ∈ R ∪ S, ∀ b ∈ S, conjAct a b ∈ S)

lemma isDecomposableRackSet_def (X R S : Set G) :
    IsDecomposableRackSet X R S =
      (R ⊆ X ∧ S ⊆ X ∧ R.Nonempty ∧ S.Nonempty ∧ Disjoint R S ∧
        (∀ a ∈ R ∪ S, ∀ b ∈ R, conjAct a b ∈ R) ∧ (∀ a ∈ R ∪ S, ∀ b ∈ S, conjAct a b ∈ S)) := rfl

@[grind =] lemma isDecomposableRackSet_iff (X R S : Set G) :
    IsDecomposableRackSet X R S ↔
      R ⊆ X ∧ S ⊆ X ∧ R.Nonempty ∧ S.Nonempty ∧ Disjoint R S ∧
        (∀ a ∈ R ∪ S, ∀ b ∈ R, conjAct a b ∈ R) ∧ (∀ a ∈ R ∪ S, ∀ b ∈ S, conjAct a b ∈ S) :=
  Iff.rfl

lemma IsDecomposableRackSet.left_subset {X R S : Set G} (h : IsDecomposableRackSet X R S) :
    R ⊆ X := h.1

lemma IsDecomposableRackSet.right_subset {X R S : Set G} (h : IsDecomposableRackSet X R S) :
    S ⊆ X := h.2.1

lemma IsDecomposableRackSet.left_nonempty {X R S : Set G} (h : IsDecomposableRackSet X R S) :
    R.Nonempty := h.2.2.1

lemma IsDecomposableRackSet.right_nonempty {X R S : Set G} (h : IsDecomposableRackSet X R S) :
    S.Nonempty := h.2.2.2.1

lemma IsDecomposableRackSet.disjoint {X R S : Set G} (h : IsDecomposableRackSet X R S) :
    Disjoint R S := h.2.2.2.2.1

lemma IsDecomposableRackSet.act_left {X R S : Set G} (h : IsDecomposableRackSet X R S)
    {a b : G} (ha : a ∈ R ∪ S) (hb : b ∈ R) : conjAct a b ∈ R := h.2.2.2.2.2.1 a ha b hb

lemma IsDecomposableRackSet.act_right {X R S : Set G} (h : IsDecomposableRackSet X R S)
    {a b : G} (ha : a ∈ R ∪ S) (hb : b ∈ S) : conjAct a b ∈ S := h.2.2.2.2.2.2 a ha b hb

/-- A subset `X ⊆ G` is of **type $C$** (Andruskiewitsch–Carnovale–García 2017) if it contains a
decomposable rack pair `(R, S)` whose components are single orbits under `⟨R ∪ S⟩`, with nontrivial
cross-action `∃ r ∈ R, ∃ s ∈ S, conjAct r s ≠ s` and cardinality bound
`2 < min |R| |S| ∨ 4 < max |R| |S|`. -/
def IsTypeCRackSet (X : Set G) : Prop :=
  ∃ R S : Set G, IsDecomposableRackSet X R S ∧
    (∀ r₁ ∈ R, ∀ r₂ ∈ R, ∃ g ∈ Subgroup.closure (R ∪ S), conjAct g r₁ = r₂) ∧
    (∀ s₁ ∈ S, ∀ s₂ ∈ S, ∃ g ∈ Subgroup.closure (R ∪ S), conjAct g s₁ = s₂) ∧
    (∃ r ∈ R, ∃ s ∈ S, conjAct r s ≠ s) ∧ (2 < min R.encard S.encard ∨ 4 < max R.encard S.encard)

lemma isTypeCRackSet_def (X : Set G) :
    IsTypeCRackSet X =
      (∃ R S : Set G, IsDecomposableRackSet X R S ∧
        (∀ r₁ ∈ R, ∀ r₂ ∈ R, ∃ g ∈ Subgroup.closure (R ∪ S), conjAct g r₁ = r₂) ∧
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, ∃ g ∈ Subgroup.closure (R ∪ S), conjAct g s₁ = s₂) ∧
        (∃ r ∈ R, ∃ s ∈ S, conjAct r s ≠ s) ∧
        (2 < min R.encard S.encard ∨ 4 < max R.encard S.encard)) := rfl

@[grind =] lemma isTypeCRackSet_iff (X : Set G) :
    IsTypeCRackSet X ↔
      ∃ R S : Set G, IsDecomposableRackSet X R S ∧
        (∀ r₁ ∈ R, ∀ r₂ ∈ R, ∃ g ∈ Subgroup.closure (R ∪ S), conjAct g r₁ = r₂) ∧
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, ∃ g ∈ Subgroup.closure (R ∪ S), conjAct g s₁ = s₂) ∧
        (∃ r ∈ R, ∃ s ∈ S, conjAct r s ≠ s) ∧
        (2 < min R.encard S.encard ∨ 4 < max R.encard S.encard) := Iff.rfl

variable (G) in
/-- The conjugacy class $\mathcal{O}_\sigma^G$ is of **type $C$**. -/
def IsTypeCConjClass (σ : G) : Prop := IsTypeCRackSet (conjClass G σ)

variable (G) in
lemma isTypeCConjClass_def (σ : G) : IsTypeCConjClass G σ = IsTypeCRackSet (conjClass G σ) := rfl

variable (G) in
@[grind =] lemma isTypeCConjClass_iff (σ : G) :
    IsTypeCConjClass G σ ↔ IsTypeCRackSet (conjClass G σ) := Iff.rfl

/-- A subset `X ⊆ G` is of **type $D$** (Andruskiewitsch–Fantino–Graña–Vendramin 2011) if it
contains a decomposable rack pair `(R, S)` with `r ∈ R`, `s ∈ S` satisfying `rackSqOp r s ≠ s`. -/
def IsTypeDRackSet (X : Set G) : Prop :=
  ∃ R S : Set G, IsDecomposableRackSet X R S ∧ ∃ r ∈ R, ∃ s ∈ S, rackSqOp r s ≠ s

lemma isTypeDRackSet_def (X : Set G) :
    IsTypeDRackSet X =
      (∃ R S : Set G, IsDecomposableRackSet X R S ∧ ∃ r ∈ R, ∃ s ∈ S, rackSqOp r s ≠ s) := rfl

@[grind =] lemma isTypeDRackSet_iff (X : Set G) :
    IsTypeDRackSet X ↔
      ∃ R S : Set G, IsDecomposableRackSet X R S ∧ ∃ r ∈ R, ∃ s ∈ S, rackSqOp r s ≠ s := Iff.rfl

variable (G) in
/-- The conjugacy class $\mathcal{O}_\sigma^G$ is of **type $D$**. -/
def IsTypeDConjClass (σ : G) : Prop := IsTypeDRackSet (conjClass G σ)

variable (G) in
lemma isTypeDConjClass_def (σ : G) : IsTypeDConjClass G σ = IsTypeDRackSet (conjClass G σ) := rfl

variable (G) in
@[grind =] lemma isTypeDConjClass_iff (σ : G) :
    IsTypeDConjClass G σ ↔ IsTypeDRackSet (conjClass G σ) := Iff.rfl

/-- A subset `X ⊆ G` is of **type $F$** (Andruskiewitsch–Carnovale–García 2015) if it contains
four pairwise disjoint mutually conjugation-invariant subsets `R 0, R 1, R 2, R 3 ⊆ X` with
representatives `r i ∈ R i` satisfying `conjAct (r i) (r j) ≠ r j` for all `i ≠ j`. -/
def IsTypeFRackSet (X : Set G) : Prop :=
  ∃ (R : Fin 4 → Set G) (r : Fin 4 → G),
    (∀ i, R i ⊆ X) ∧ (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
    (∀ i j, ∀ a ∈ R i, ∀ b ∈ R j, conjAct a b ∈ R j) ∧
    (∀ i, r i ∈ R i) ∧ (∀ i j, i ≠ j → conjAct (r i) (r j) ≠ r j)

lemma isTypeFRackSet_def (X : Set G) :
    IsTypeFRackSet X =
      (∃ (R : Fin 4 → Set G) (r : Fin 4 → G),
        (∀ i, R i ⊆ X) ∧ (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
        (∀ i j, ∀ a ∈ R i, ∀ b ∈ R j, conjAct a b ∈ R j) ∧
        (∀ i, r i ∈ R i) ∧ (∀ i j, i ≠ j → conjAct (r i) (r j) ≠ r j)) := rfl

@[grind =] lemma isTypeFRackSet_iff (X : Set G) :
    IsTypeFRackSet X ↔
      ∃ (R : Fin 4 → Set G) (r : Fin 4 → G),
        (∀ i, R i ⊆ X) ∧ (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
        (∀ i j, ∀ a ∈ R i, ∀ b ∈ R j, conjAct a b ∈ R j) ∧
        (∀ i, r i ∈ R i) ∧ (∀ i j, i ≠ j → conjAct (r i) (r j) ≠ r j) := Iff.rfl

variable (G) in
/-- The conjugacy class $\mathcal{O}_\sigma^G$ is of **type $F$**. -/
def IsTypeFConjClass (σ : G) : Prop := IsTypeFRackSet (conjClass G σ)

variable (G) in
lemma isTypeFConjClass_def (σ : G) : IsTypeFConjClass G σ = IsTypeFRackSet (conjClass G σ) := rfl

variable (G) in
@[grind =] lemma isTypeFConjClass_iff (σ : G) :
    IsTypeFConjClass G σ ↔ IsTypeFRackSet (conjClass G σ) := Iff.rfl

variable (G) in
/-- A conjugacy class $\mathcal{O}_\sigma^G$ is **kthulhu** if it is not of type $C$, not of
type $D$, and not of type $F$. -/
def IsKthulhuConjClass (σ : G) : Prop :=
  ¬ IsTypeCConjClass G σ ∧ ¬ IsTypeDConjClass G σ ∧ ¬ IsTypeFConjClass G σ

variable (G) in
lemma isKthulhuConjClass_def (σ : G) :
    IsKthulhuConjClass G σ =
      (¬ IsTypeCConjClass G σ ∧ ¬ IsTypeDConjClass G σ ∧ ¬ IsTypeFConjClass G σ) := rfl

variable (G) in
@[simp, grind =] lemma isKthulhuConjClass_iff (σ : G) :
    IsKthulhuConjClass G σ ↔
      ¬ IsTypeCConjClass G σ ∧ ¬ IsTypeDConjClass G σ ∧ ¬ IsTypeFConjClass G σ := Iff.rfl
end RackTypes

/-! ### standard Lean axioms Permanence Theorems -/

section Permanence

variable {G H Q : Type*} [Group G] [Group H] [Group Q]

private lemma shelfHom_map_conjAct {τ : H} {σ : G}
    (f : conjClass H τ →◃ conjClass G σ) (x y : conjClass H τ) :
    (f (x ◃ y) : G) = conjAct (f x).1 (f y).1 :=
  congrArg Subtype.val (f.map_act (x := x) (y := y))

private lemma shelfHom_map_rackSqOp {τ : H} {σ : G}
    (f : conjClass H τ →◃ conjClass G σ) (x y : conjClass H τ) :
    (f (x ◃ (y ◃ (x ◃ y))) : G) = rackSqOp (f x).1 (f y).1 := by
  simp only [rackSqOp_apply, f.map_act, coe_conjClass_act]

private lemma shelfHom_img_decomposable {τ : H} {σ : G}
    (f : conjClass H τ →◃ conjClass G σ) (hf : Function.Injective f)
    {R S : Set H} (hRS : IsDecomposableRackSet (conjClass H τ) R S) :
    IsDecomposableRackSet (conjClass G σ)
      {y : G | ∃ x : conjClass H τ, x.1 ∈ R ∧ (f x).1 = y}
      {y : G | ∃ x : conjClass H τ, x.1 ∈ S ∧ (f x).1 = y} := by
  refine ⟨fun _ ⟨x, _, h⟩ ↦ h ▸ (f x).2, fun _ ⟨x, _, h⟩ ↦ h ▸ (f x).2, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hRS.left_nonempty
    exact ⟨(f ⟨r, hRS.left_subset hr⟩).1, ⟨⟨r, hRS.left_subset hr⟩, hr, rfl⟩⟩
  · obtain ⟨s, hs⟩ := hRS.right_nonempty
    exact ⟨(f ⟨s, hRS.right_subset hs⟩).1, ⟨⟨s, hRS.right_subset hs⟩, hs, rfl⟩⟩
  · rw [Set.disjoint_left]; rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hfx⟩
    exact Set.disjoint_left.mp hRS.disjoint hx₁ (hf (Subtype.ext hfx.symm) ▸ hx₂)
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) _ ⟨y, hy, rfl⟩
    · exact ⟨x ◃ y, hRS.act_left (Or.inl hx) hy, shelfHom_map_conjAct f x y⟩
    · exact ⟨x ◃ y, hRS.act_left (Or.inr hx) hy, shelfHom_map_conjAct f x y⟩
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) _ ⟨y, hy, rfl⟩
    · exact ⟨x ◃ y, hRS.act_right (Or.inl hx) hy, shelfHom_map_conjAct f x y⟩
    · exact ⟨x ◃ y, hRS.act_right (Or.inr hx) hy, shelfHom_map_conjAct f x y⟩

private lemma shelfHom_img_encard {τ : H} {σ : G}
    (f : conjClass H τ →◃ conjClass G σ) (hf : Function.Injective f)
    {A : Set H} (hA : A ⊆ conjClass H τ) :
    ({y : G | ∃ x : conjClass H τ, x.1 ∈ A ∧ (f x).1 = y}).encard = A.encard := by
  have hφ : Function.Injective (fun x : conjClass H τ ↦ (f x).1) :=
    Subtype.val_injective.comp hf
  have h1 : {y : G | ∃ x : conjClass H τ, x.1 ∈ A ∧ (f x).1 = y} =
      (fun x : conjClass H τ ↦ (f x).1) '' (Subtype.val ⁻¹' A) := rfl
  have h2 : (Subtype.val : conjClass H τ → H) '' (Subtype.val ⁻¹' A) = A :=
    Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hA)
  rw [h1, hφ.encard_image, ← Subtype.val_injective.encard_image, h2]

private lemma shelfHom_intertwine_closure {τ : H} {σ : G}
    (f : conjClass H τ →◃ conjClass G σ) {A : Set H} (hA : A ⊆ conjClass H τ)
    {g : H} (hg : g ∈ Subgroup.closure A) :
    ∃ g' ∈ Subgroup.closure {y : G | ∃ x : conjClass H τ, x.1 ∈ A ∧ (f x).1 = y},
      ∀ x : conjClass H τ,
        conjAct g' (f x).1 = (f ⟨conjAct g x.1, conjAct_mem_conjClass g x.2⟩).1 := by
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    let xa : conjClass H τ := ⟨a, hA ha⟩
    exact ⟨(f xa).1, Subgroup.subset_closure ⟨xa, ha, rfl⟩,
      fun x ↦ (shelfHom_map_conjAct f xa x).symm⟩
  | one =>
    refine ⟨1, Subgroup.one_mem _, fun x ↦ ?_⟩
    rw [conjAct_one_left]
    exact congrArg (fun z : conjClass H τ ↦ (f z).1) (Subtype.ext (conjAct_one_left x.1).symm)
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    obtain ⟨g₁', hg₁', h₁⟩ := ih₁; obtain ⟨g₂', hg₂', h₂⟩ := ih₂
    refine ⟨g₁' * g₂', Subgroup.mul_mem _ hg₁' hg₂', fun x ↦ ?_⟩
    rw [conjAct_mul_left, h₂ x, h₁ ⟨conjAct g₂ x.1, conjAct_mem_conjClass g₂ x.2⟩]
    exact congrArg (fun z : conjClass H τ ↦ (f z).1) (Subtype.ext (conjAct_mul_left g₁ g₂ x.1).symm)
  | inv g _ ih =>
    obtain ⟨g', hg', h⟩ := ih
    refine ⟨g'⁻¹, Subgroup.inv_mem _ hg', fun x ↦ ?_⟩
    let y : conjClass H τ := ⟨conjAct g⁻¹ x.1, conjAct_mem_conjClass g⁻¹ x.2⟩
    have hxy : (⟨conjAct g y.1, conjAct_mem_conjClass g y.2⟩ : conjClass H τ) = x :=
      Subtype.ext (conjAct_cancel_inv g x.1)
    rw [← (by simpa only [hxy] using h y : conjAct g' (f y).1 = (f x).1), conjAct_inv_cancel]

/-- Type $C$ transfers forward along any injective shelf homomorphism between conjugacy classes. -/
theorem IsTypeCConjClass.of_injective_shelfHom {τ : H} {σ : G}
    (f : conjClass H τ →◃ conjClass G σ) (hf : Function.Injective f)
    (hC : IsTypeCConjClass H τ) : IsTypeCConjClass G σ := by
  rcases hC with ⟨R, S, hRS, htrR, htrS, ⟨r, hr, s, hs, hne⟩, hcard⟩
  let R' : Set G := {y : G | ∃ x : conjClass H τ, x.1 ∈ R ∧ (f x).1 = y}
  let S' : Set G := {y : G | ∃ x : conjClass H τ, x.1 ∈ S ∧ (f x).1 = y}
  have hunion : {y : G | ∃ x : conjClass H τ, x.1 ∈ R ∪ S ∧ (f x).1 = y} = R' ∪ S' := by
    ext y
    exact ⟨fun ⟨x, hx, h⟩ ↦ hx.elim (fun h' ↦ Or.inl ⟨x, h', h⟩) (fun h' ↦ Or.inr ⟨x, h', h⟩),
      fun h ↦ h.elim (fun ⟨x, h', e⟩ ↦ ⟨x, Or.inl h', e⟩) (fun ⟨x, h', e⟩ ↦ ⟨x, Or.inr h', e⟩)⟩
  have hsub : R ∪ S ⊆ conjClass H τ := Set.union_subset hRS.left_subset hRS.right_subset
  have htr : ∀ {A : Set H},
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, ∃ g ∈ Subgroup.closure (R ∪ S), conjAct g a₁ = a₂) →
      ∀ y₁ ∈ {y : G | ∃ x : conjClass H τ, x.1 ∈ A ∧ (f x).1 = y},
      ∀ y₂ ∈ {y : G | ∃ x : conjClass H τ, x.1 ∈ A ∧ (f x).1 = y},
      ∃ g' ∈ Subgroup.closure (R' ∪ S'), conjAct g' y₁ = y₂ := by
    rintro A hA _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    obtain ⟨g, hg, hgx⟩ := hA x₁.1 hx₁ x₂.1 hx₂
    obtain ⟨g', hg', hact⟩ := shelfHom_intertwine_closure f hsub hg
    rw [hunion] at hg'
    exact ⟨g', hg', (hact x₁).trans (congrArg (fun z : conjClass H τ ↦ (f z).1) (Subtype.ext hgx))⟩
  refine ⟨R', S', shelfHom_img_decomposable f hf hRS, htr htrR, htr htrS, ?_, ?_⟩
  · let xr : conjClass H τ := ⟨r, hRS.left_subset hr⟩
    let xs : conjClass H τ := ⟨s, hRS.right_subset hs⟩
    refine ⟨(f xr).1, ⟨xr, hr, rfl⟩, (f xs).1, ⟨xs, hs, rfl⟩, fun heq ↦ hne ?_⟩
    rw [← shelfHom_map_conjAct f xr xs] at heq; exact congrArg Subtype.val (hf (Subtype.ext heq))
  · rwa [shelfHom_img_encard f hf hRS.left_subset, shelfHom_img_encard f hf hRS.right_subset]

/-- Type $D$ transfers forward along any injective shelf homomorphism between conjugacy classes. -/
theorem IsTypeDConjClass.of_injective_shelfHom {τ : H} {σ : G}
    (f : conjClass H τ →◃ conjClass G σ) (hf : Function.Injective f)
    (hD : IsTypeDConjClass H τ) : IsTypeDConjClass G σ := by
  rcases hD with ⟨R, S, hRS, r, hr, s, hs, hsq⟩
  let xr : conjClass H τ := ⟨r, hRS.left_subset hr⟩
  let xs : conjClass H τ := ⟨s, hRS.right_subset hs⟩
  refine ⟨_, _, shelfHom_img_decomposable f hf hRS,
    (f xr).1, ⟨xr, hr, rfl⟩, (f xs).1, ⟨xs, hs, rfl⟩, fun heq ↦ hsq ?_⟩
  rw [← shelfHom_map_rackSqOp f xr xs] at heq; exact congrArg Subtype.val (hf (Subtype.ext heq))

/-- Type $F$ transfers forward along any injective shelf homomorphism between conjugacy classes. -/
theorem IsTypeFConjClass.of_injective_shelfHom {τ : H} {σ : G}
    (f : conjClass H τ →◃ conjClass G σ) (hf : Function.Injective f)
    (hF : IsTypeFConjClass H τ) : IsTypeFConjClass G σ := by
  rcases hF with ⟨R, r, hRsub, hRdisj, hRact, hrR, hne⟩
  let R' : Fin 4 → Set G := fun i ↦ {y : G | ∃ x : conjClass H τ, x.1 ∈ R i ∧ (f x).1 = y}
  let xr : Fin 4 → conjClass H τ := fun i ↦ ⟨r i, hRsub i (hrR i)⟩
  refine ⟨R', fun i ↦ (f (xr i)).1, fun _ _ ⟨x, _, h⟩ ↦ h ▸ (f x).2, ?_, ?_,
    fun i ↦ ⟨xr i, hrR i, rfl⟩, ?_⟩
  · intro i j hij; rw [Set.disjoint_left]; rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hfx⟩
    exact Set.disjoint_left.mp (hRdisj i j hij) hx₁ (hf (Subtype.ext hfx.symm) ▸ hx₂)
  · rintro i j _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x ◃ y, hRact i j x.1 hx y.1 hy, shelfHom_map_conjAct f x y⟩
  · intro i j hij heq
    rw [← shelfHom_map_conjAct f (xr i) (xr j)] at heq
    exact hne i j hij (congrArg Subtype.val (hf (Subtype.ext heq)))

/-- Non-kthulhu conjugacy classes transfer forward along any injective shelf homomorphism. -/
theorem not_isKthulhuConjClass_of_injective_shelfHom {τ : H} {σ : G}
    (f : conjClass H τ →◃ conjClass G σ) (hf : Function.Injective f)
    (hnk : ¬ IsKthulhuConjClass H τ) : ¬ IsKthulhuConjClass G σ := fun hk ↦
  hnk ⟨fun hC ↦ hk.1 (hC.of_injective_shelfHom f hf),
    fun hD ↦ hk.2.1 (hD.of_injective_shelfHom f hf),
    fun hF ↦ hk.2.2 (hF.of_injective_shelfHom f hf)⟩

/-- Type $C$ transfers from a subgroup `L ≤ G` to the ambient group `G`. -/
theorem IsTypeCConjClass.of_subgroup {L : Subgroup G} {σ : L} (hC : IsTypeCConjClass L σ) :
    IsTypeCConjClass G (σ : G) :=
  hC.of_injective_shelfHom (conjClassSubgroupHom L σ) (conjClassSubgroupHom_injective L σ)

/-- Type $D$ transfers from a subgroup `L ≤ G` to the ambient group `G`. -/
theorem IsTypeDConjClass.of_subgroup {L : Subgroup G} {σ : L} (hD : IsTypeDConjClass L σ) :
    IsTypeDConjClass G (σ : G) :=
  hD.of_injective_shelfHom (conjClassSubgroupHom L σ) (conjClassSubgroupHom_injective L σ)

/-- Type $F$ transfers from a subgroup `L ≤ G` to the ambient group `G`. -/
theorem IsTypeFConjClass.of_subgroup {L : Subgroup G} {σ : L} (hF : IsTypeFConjClass L σ) :
    IsTypeFConjClass G (σ : G) :=
  hF.of_injective_shelfHom (conjClassSubgroupHom L σ) (conjClassSubgroupHom_injective L σ)

/-- Every subgroup conjugacy class inside a kthulhu conjugacy class of `G` is kthulhu. -/
theorem IsKthulhuConjClass.subgroup {L : Subgroup G} {σ : L} (hk : IsKthulhuConjClass G (σ : G)) :
    IsKthulhuConjClass L σ :=
  ⟨fun hC ↦ hk.1 hC.of_subgroup, fun hD ↦ hk.2.1 hD.of_subgroup, fun hF ↦ hk.2.2 hF.of_subgroup⟩

/-- Non-kthulhu conjugacy classes transfer from a subgroup `L ≤ G` to `G`. -/
theorem not_isKthulhuConjClass_of_subgroup {L : Subgroup G} {σ : L}
    (hnk : ¬ IsKthulhuConjClass L σ) : ¬ IsKthulhuConjClass G (σ : G) := fun hk ↦ hnk hk.subgroup

private lemma conjAct_mem_of_mem_closure_of_finite {A B : Set H} (hA : A.Finite)
    (hact : ∀ a ∈ B, ∀ b ∈ A, conjAct a b ∈ A) {g : H} (hg : g ∈ Subgroup.closure B) :
    ∀ b ∈ A, conjAct g b ∈ A := by
  induction hg using Subgroup.closure_induction with
  | mem a ha => exact hact a ha
  | one => intro b hb; rwa [conjAct_one_left]
  | mul g₁ g₂ _ _ ih₁ ih₂ => intro b hb; rw [conjAct_mul_left]; exact ih₁ _ (ih₂ b hb)
  | inv g _ ih =>
    intro b hb
    have : Finite A := hA.to_subtype
    let φ : A → A := fun u ↦ ⟨conjAct g u.1, ih u.1 u.2⟩
    have hφ : Function.Injective φ := fun _ _ h ↦
      Subtype.ext (conjAct_right_injective g (congrArg Subtype.val h))
    obtain ⟨c, hc⟩ := Finite.surjective_of_injective hφ ⟨b, hb⟩
    have hcb : conjAct g c.1 = b := congrArg Subtype.val hc
    rw [← hcb, conjAct_inv_cancel]; exact c.2

private lemma pullback_decomposable_of_surjective (ϖ : H →* Q) (hsurj : Function.Surjective ϖ)
    {x : H} {R S : Set Q} (hRS : IsDecomposableRackSet (conjClass Q (ϖ x)) R S) :
    IsDecomposableRackSet (conjClass H x) (conjClass H x ∩ ϖ ⁻¹' R) (conjClass H x ∩ ϖ ⁻¹' S) ∧
      ϖ '' (conjClass H x ∩ ϖ ⁻¹' R) = R ∧ ϖ '' (conjClass H x ∩ ϖ ⁻¹' S) = S := by
  have himg : ϖ '' conjClass H x = conjClass Q (ϖ x) := image_conjClass_of_surjective hsurj x
  have himgR : ϖ '' (conjClass H x ∩ ϖ ⁻¹' R) = R := by
    rw [Set.image_inter_preimage, himg, Set.inter_eq_right.mpr hRS.left_subset]
  have himgS : ϖ '' (conjClass H x ∩ ϖ ⁻¹' S) = S := by
    rw [Set.image_inter_preimage, himg, Set.inter_eq_right.mpr hRS.right_subset]
  refine ⟨⟨Set.inter_subset_left, Set.inter_subset_left, ?_, ?_, ?_, ?_, ?_⟩, himgR, himgS⟩
  · obtain ⟨r, hr⟩ := hRS.left_nonempty
    rw [← himgR] at hr; rcases hr with ⟨r', hr', _⟩; exact ⟨r', hr'⟩
  · obtain ⟨s, hs⟩ := hRS.right_nonempty
    rw [← himgS] at hs; rcases hs with ⟨s', hs', _⟩; exact ⟨s', hs'⟩
  · rw [Set.disjoint_left]; intro _ haR haS; exact Set.disjoint_left.mp hRS.disjoint haR.2 haS.2
  · intro a ha b hb
    have ha' : ϖ a ∈ R ∪ S := ha.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
    exact ⟨conjAct_mem_conjClass a hb.1,
      by simpa only [Set.mem_preimage, map_conjAct] using hRS.act_left ha' hb.2⟩
  · intro a ha b hb
    have ha' : ϖ a ∈ R ∪ S := ha.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
    exact ⟨conjAct_mem_conjClass a hb.1,
      by simpa only [Set.mem_preimage, map_conjAct] using hRS.act_right ha' hb.2⟩

private lemma image_orbit_eq_of_trans (ϖ : H →* Q) {K' : Subgroup H} {A : Set H} {B : Set Q}
    {U : Set Q} (hK'map : K'.map ϖ = Subgroup.closure U) (himgA : ϖ '' A = B)
    (htr : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ w ∈ Subgroup.closure U, conjAct w b₁ = b₂)
    {a₁ : H} (ha₁ : a₁ ∈ A) (hsub : {y : H | ∃ g ∈ K', conjAct g a₁ = y} ⊆ A) :
    ϖ '' {y : H | ∃ g ∈ K', conjAct g a₁ = y} = B := by
  refine Set.Subset.antisymm (himgA ▸ Set.image_mono hsub) fun q hq ↦ ?_
  obtain ⟨w, hw, hwq⟩ := htr (ϖ a₁) (himgA ▸ ⟨a₁, ha₁, rfl⟩) q hq
  rw [← hK'map, Subgroup.mem_map] at hw; rcases hw with ⟨g, hg, rfl⟩
  exact ⟨conjAct g a₁, ⟨g, hg, rfl⟩, by rw [map_conjAct, hwq]⟩

/-- Type $C$ pulls back along any surjective group homomorphism from a finite conjugacy class. -/
theorem IsTypeCConjClass.of_surjective (ϖ : H →* Q) (hsurj : Function.Surjective ϖ) {x : H}
    (hfin : (conjClass H x).Finite) (hC : IsTypeCConjClass Q (ϖ x)) :
    IsTypeCConjClass H x := by
  classical
  rcases hC with ⟨R, S, hRS, htrR, htrS, ⟨r, hr, s, hs, hne⟩, hcard⟩
  let R₀ : Set H := conjClass H x ∩ ϖ ⁻¹' R
  let S₀ : Set H := conjClass H x ∩ ϖ ⁻¹' S
  obtain ⟨hRS₀, himgR₀, himgS₀⟩ := pullback_decomposable_of_surjective ϖ hsurj hRS
  let P : Set H → Set H → Prop := fun R' S' ↦
    R' ⊆ R₀ ∧ S' ⊆ S₀ ∧ ϖ '' R' = R ∧ ϖ '' S' = S ∧
      (∀ a ∈ R' ∪ S', ∀ b ∈ R', conjAct a b ∈ R') ∧ (∀ a ∈ R' ∪ S', ∀ b ∈ S', conjAct a b ∈ S')
  have hex : ∃ n : ℕ, ∃ R' S' : Set H, P R' S' ∧ (R' ∪ S').ncard = n :=
    ⟨(R₀ ∪ S₀).ncard, R₀, S₀,
      ⟨Set.Subset.rfl, Set.Subset.rfl, himgR₀, himgS₀, hRS₀.2.2.2.2.2.1, hRS₀.2.2.2.2.2.2⟩, rfl⟩
  obtain ⟨R', S', ⟨hR'sub, hS'sub, himgR', himgS', hactR', hactS'⟩, hncard⟩ := Nat.find_spec hex
  have hR'X : R' ⊆ conjClass H x := hR'sub.trans Set.inter_subset_left
  have hS'X : S' ⊆ conjClass H x := hS'sub.trans Set.inter_subset_left
  have hfinR' : R'.Finite := hfin.subset hR'X
  have hfinS' : S'.Finite := hfin.subset hS'X
  have hdisj' : Disjoint R' S' := hRS₀.disjoint.mono hR'sub hS'sub
  have hR'ne : R'.Nonempty := by
    obtain ⟨q, hq⟩ := hRS.left_nonempty
    rw [← himgR'] at hq; rcases hq with ⟨a, ha, _⟩; exact ⟨a, ha⟩
  have hS'ne : S'.Nonempty := by
    obtain ⟨q, hq⟩ := hRS.right_nonempty
    rw [← himgS'] at hq; rcases hq with ⟨b, hb, _⟩; exact ⟨b, hb⟩
  let K' : Subgroup H := Subgroup.closure (R' ∪ S')
  have hK'map : K'.map ϖ = Subgroup.closure (R ∪ S) := by
    rw [MonoidHom.map_closure, Set.image_union, himgR', himgS']
  have horbit_eq : ∀ r₁ ∈ R', ∀ s₁ ∈ S',
      {y : H | ∃ g ∈ K', conjAct g r₁ = y} = R' ∧
        {y : H | ∃ g ∈ K', conjAct g s₁ = y} = S' := by
    intro r₁ hr₁ s₁ hs₁
    let R'' : Set H := {y : H | ∃ g ∈ K', conjAct g r₁ = y}
    let S'' : Set H := {y : H | ∃ g ∈ K', conjAct g s₁ = y}
    have hR''sub : R'' ⊆ R' := fun _ ⟨g, hg, h⟩ ↦
      h ▸ conjAct_mem_of_mem_closure_of_finite hfinR' hactR' hg r₁ hr₁
    have hS''sub : S'' ⊆ S' := fun _ ⟨g, hg, h⟩ ↦
      h ▸ conjAct_mem_of_mem_closure_of_finite hfinS' hactS' hg s₁ hs₁
    have hsubU : R'' ∪ S'' ⊆ R' ∪ S' := Set.union_subset_union hR''sub hS''sub
    have hP'' : P R'' S'' := by
      refine ⟨hR''sub.trans hR'sub, hS''sub.trans hS'sub,
        image_orbit_eq_of_trans ϖ hK'map himgR' htrR hr₁ hR''sub,
        image_orbit_eq_of_trans ϖ hK'map himgS' htrS hs₁ hS''sub, ?_, ?_⟩
      · rintro a ha _ ⟨g, hg, rfl⟩
        exact ⟨a * g, K'.mul_mem (Subgroup.subset_closure (hsubU ha)) hg, conjAct_mul_left a g r₁⟩
      · rintro a ha _ ⟨g, hg, rfl⟩
        exact ⟨a * g, K'.mul_mem (Subgroup.subset_closure (hsubU ha)) hg, conjAct_mul_left a g s₁⟩
    have hle : (R' ∪ S').ncard ≤ (R'' ∪ S'').ncard := by
      rw [hncard]; exact Nat.find_min' hex ⟨R'', S'', hP'', rfl⟩
    have hunion_eq : R'' ∪ S'' = R' ∪ S' :=
      Set.eq_of_subset_of_ncard_le hsubU hle (hfinR'.union hfinS')
    refine ⟨Set.Subset.antisymm hR''sub fun y hy ↦ ?_, Set.Subset.antisymm hS''sub fun y hy ↦ ?_⟩
    · have hyU : y ∈ R'' ∪ S'' := hunion_eq.symm ▸ (Or.inl hy : y ∈ R' ∪ S')
      exact hyU.resolve_right fun hyS'' ↦ Set.disjoint_left.mp hdisj' hy (hS''sub hyS'')
    · have hyU : y ∈ R'' ∪ S'' := hunion_eq.symm ▸ (Or.inr hy : y ∈ R' ∪ S')
      exact hyU.resolve_left fun hyR'' ↦ Set.disjoint_left.mp hdisj' (hR''sub hyR'') hy
  refine ⟨R', S', ⟨hR'X, hS'X, hR'ne, hS'ne, hdisj', hactR', hactS'⟩, ?_, ?_, ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂; obtain ⟨s₁, hs₁⟩ := hS'ne
    exact ((horbit_eq r₁ hr₁ s₁ hs₁).1.symm ▸ hr₂ : r₂ ∈ {y : H | ∃ g ∈ K', conjAct g r₁ = y})
  · intro s₁ hs₁ s₂ hs₂; obtain ⟨r₁, hr₁⟩ := hR'ne
    exact ((horbit_eq r₁ hr₁ s₁ hs₁).2.symm ▸ hs₂ : s₂ ∈ {y : H | ∃ g ∈ K', conjAct g s₁ = y})
  · rw [← himgR'] at hr; rw [← himgS'] at hs
    rcases hr with ⟨r', hr', rfl⟩; rcases hs with ⟨s', hs', rfl⟩
    exact ⟨r', hr', s', hs', fun heq ↦ hne (by simpa only [map_conjAct] using congrArg ϖ heq)⟩
  · have hleR : R.encard ≤ R'.encard := himgR' ▸ Set.encard_image_le ϖ R'
    have hleS : S.encard ≤ S'.encard := himgS' ▸ Set.encard_image_le ϖ S'
    rcases hcard with hmin | hmax
    · exact Or.inl (lt_of_lt_of_le hmin
        (le_min (min_le_left _ _ |>.trans hleR) (min_le_right _ _ |>.trans hleS)))
    · exact Or.inr (lt_of_lt_of_le hmax
        (max_le (hleR.trans (le_max_left _ _)) (hleS.trans (le_max_right _ _))))

/-- Type $D$ pulls back along any surjective group homomorphism (without finiteness). -/
theorem IsTypeDConjClass.of_surjective (ϖ : H →* Q) (hsurj : Function.Surjective ϖ) {x : H}
    (hD : IsTypeDConjClass Q (ϖ x)) : IsTypeDConjClass H x := by
  rcases hD with ⟨R, S, hRS, r, hr, s, hs, hsq⟩
  obtain ⟨hRS₀, himgR, himgS⟩ := pullback_decomposable_of_surjective ϖ hsurj hRS
  rw [← himgR] at hr; rw [← himgS] at hs
  rcases hr with ⟨r', hr', rfl⟩; rcases hs with ⟨s', hs', rfl⟩
  exact ⟨_, _, hRS₀, r', hr', s', hs', fun heq ↦
    hsq (by simpa only [map_rackSqOp] using congrArg ϖ heq)⟩

/-- Type $F$ pulls back along any surjective group homomorphism (without finiteness). -/
theorem IsTypeFConjClass.of_surjective (ϖ : H →* Q) (hsurj : Function.Surjective ϖ) {x : H}
    (hF : IsTypeFConjClass Q (ϖ x)) : IsTypeFConjClass H x := by
  classical
  rcases hF with ⟨R, r, hRsub, hRdisj, hRact, hrR, hne⟩
  have himg : ϖ '' conjClass H x = conjClass Q (ϖ x) := image_conjClass_of_surjective hsurj x
  have hlift : ∀ i : Fin 4, ∃ a ∈ conjClass H x, ϖ a = r i := fun i ↦
    (himg.symm ▸ hRsub i (hrR i) : r i ∈ ϖ '' conjClass H x)
  refine ⟨fun i ↦ conjClass H x ∩ ϖ ⁻¹' (R i), fun i ↦ (hlift i).choose,
    fun _ ↦ Set.inter_subset_left, ?_, ?_, ?_, ?_⟩
  · intro i j hij; rw [Set.disjoint_left]; intro _ ha₁ ha₂
    exact Set.disjoint_left.mp (hRdisj i j hij) ha₁.2 ha₂.2
  · intro i j a ha b hb
    exact ⟨conjAct_mem_conjClass a hb.1,
      by simpa only [Set.mem_preimage, map_conjAct] using hRact i j (ϖ a) ha.2 (ϖ b) hb.2⟩
  · intro i
    exact ⟨(hlift i).choose_spec.1,
      by simpa only [Set.mem_preimage, (hlift i).choose_spec.2] using hrR i⟩
  · intro i j hij heq; apply hne i j hij
    simpa only [map_conjAct, (hlift i).choose_spec.2, (hlift j).choose_spec.2] using congrArg ϖ heq

/-- Kthulhu conjugacy classes descend along any surjective group homomorphism from a finite
conjugacy class. -/
theorem IsKthulhuConjClass.of_surjective (ϖ : H →* Q) (hsurj : Function.Surjective ϖ) {x : H}
    (hfin : (conjClass H x).Finite) (hk : IsKthulhuConjClass H x) :
    IsKthulhuConjClass Q (ϖ x) :=
  ⟨fun hC ↦ hk.1 (hC.of_surjective ϖ hsurj hfin),
    fun hD ↦ hk.2.1 (hD.of_surjective ϖ hsurj),
    fun hF ↦ hk.2.2 (hF.of_surjective ϖ hsurj)⟩

/-- Non-kthulhu conjugacy classes pull back along any surjective group homomorphism from a finite
conjugacy class. -/
theorem not_isKthulhuConjClass_of_surjective (ϖ : H →* Q) (hsurj : Function.Surjective ϖ) {x : H}
    (hfin : (conjClass H x).Finite) (hnk : ¬ IsKthulhuConjClass Q (ϖ x)) :
    ¬ IsKthulhuConjClass H x := fun hk ↦ hnk (hk.of_surjective ϖ hsurj hfin)

/-- **Central $p$-regular Jordan reduction**: if $\pi : G \to^* Q$ has central $p$-regular kernel,
$L \le G$ centralizes the $p$-free part `TauCeti.pFreePart p x` and contains the $p$-part
`TauCeti.pPart p x`, and the conjugacy class of `TauCeti.pPart p x` in `L` is not kthulhu, then
$\mathcal{O}_{\pi(x)}^Q$ is not kthulhu. -/
theorem not_isKthulhuConjClass_map_of_centralizer_pSingularPart
    (π : G →* Q) (p : ℕ) [Fact p.Prime] (hkerZ : π.ker ≤ Subgroup.center G)
    (hkerReg : ∀ z ∈ π.ker, MonoidAlgebra.IsPRegularElem p z) {x : G} {L : Subgroup G}
    (hL : ∀ k ∈ L, Commute (TauCeti.pFreePart p x) k) (hu : TauCeti.pPart p x ∈ L)
    (hnk : ¬ IsKthulhuConjClass L ⟨TauCeti.pPart p x, hu⟩) :
    ¬ IsKthulhuConjClass Q (π x) := by
  let s : G := TauCeti.pFreePart p x; let u : G := TauCeti.pPart p x
  have hsu : s * u = x := TauCeti.pFreePart_mul_pPart p x
  let f : conjClass L ⟨u, hu⟩ →◃ conjClass Q (π x) :=
    { toFun := fun v ↦ ⟨π (s * v.1.1), by
        rcases v.2 with ⟨g, hg⟩
        have hgv : conjAct g.1 u = v.1.1 := congrArg Subtype.val hg
        have hgs : conjAct g.1 s = s := (conjAct_eq_self_iff_commute g.1 s).mpr (hL g.1 g.2).symm
        exact ⟨π g.1, by rw [← map_conjAct, ← hsu, conjAct_mul_right, hgs, hgv]⟩⟩
      map_act' := by
        intro v₁ v₂; apply Subtype.ext
        change π (s * conjAct v₁.1.1 v₂.1.1) = conjAct (π (s * v₁.1.1)) (π (s * v₂.1.1))
        rw [← map_conjAct]; congr 1
        have h1 : conjAct v₁.1.1 s = s :=
          (conjAct_eq_self_iff_commute _ _).mpr (hL v₁.1.1 v₁.1.2).symm
        have h2 : conjAct s (conjAct v₁.1.1 v₂.1.1) = conjAct v₁.1.1 v₂.1.1 :=
          (conjAct_eq_self_iff_commute _ _).mpr
            (((hL v₁.1.1 v₁.1.2).mul_right (hL v₂.1.1 v₂.1.2)).mul_right
              (hL v₁.1.1 v₁.1.2).inv_right)
        rw [conjAct_mul_left, conjAct_mul_right, h1, conjAct_mul_right, conjAct_self, h2] }
  have hpv : ∀ v : conjClass L ⟨u, hu⟩, IsPUnipotentElem p v.1.1 := fun v ↦ by
    rcases v.2 with ⟨g, hg⟩
    exact (congrArg Subtype.val hg : (MulAut.conj g.1) u = v.1.1) ▸
      (isPUnipotentElem_pPart p x).of_mulEquiv (MulAut.conj g.1)
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ hfv
    have hπ : π (s * v₁.1.1) = π (s * v₂.1.1) := congrArg Subtype.val hfv
    have hπv : π v₁.1.1 = π v₂.1.1 := mul_left_cancel (by simpa only [map_mul] using hπ)
    let z : G := v₁.1.1⁻¹ * v₂.1.1
    have hz_ker : z ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hπv, inv_mul_cancel]
    have hz_comm : Commute v₁.1.1 z := Subgroup.mem_center_iff.mp (hkerZ hz_ker) v₁.1.1
    obtain ⟨a, ha⟩ := isPUnipotentElem_iff_exists_pow_eq_one.mp (hpv v₁)
    obtain ⟨b, hb⟩ := isPUnipotentElem_iff_exists_pow_eq_one.mp (hpv v₂)
    have ha' : v₁.1.1 ^ p ^ (a + b) = 1 := by rw [pow_add, pow_mul, ha, one_pow]
    have hb' : v₂.1.1 ^ p ^ (a + b) = 1 := by rw [add_comm, pow_add, pow_mul, hb, one_pow]
    have hz_pow : z ^ p ^ (a + b) = 1 := by
      have hmul : (v₁.1.1 * z) ^ p ^ (a + b) = 1 := (mul_inv_cancel_left v₁.1.1 v₂.1.1).symm ▸ hb'
      rwa [hz_comm.mul_pow, ha', one_mul] at hmul
    exact Subtype.ext (Subtype.ext (inv_mul_eq_one.mp
      (eq_one_of_isPUnipotentElem_of_isPRegularElem
        (isPUnipotentElem_iff_exists_pow_eq_one.mpr ⟨a + b, hz_pow⟩) (hkerReg z hz_ker))))
  exact not_isKthulhuConjClass_of_injective_shelfHom f hf_inj hnk

end Permanence

/-! ### Cardinality Obstructions and Concrete Witnesses -/

section Witnesses

variable {G : Type*} [Group G]

/-- Any subset `X ⊆ G` of cardinality at most `5` is not of type $C$. -/
theorem not_isTypeCRackSet_of_encard_le_five {X : Set G} (hX : X.encard ≤ 5) :
    ¬ IsTypeCRackSet X := by
  rintro ⟨R, S, hRS, _, _, _, hcard⟩
  have hsum : R.encard + S.encard ≤ 5 := by
    rw [← Set.encard_union_eq hRS.disjoint]
    exact (Set.encard_le_encard (Set.union_subset hRS.left_subset hRS.right_subset)).trans hX
  have hR1 : 1 ≤ R.encard := Set.one_le_encard_iff_nonempty.mpr hRS.left_nonempty
  have hS1 : 1 ≤ S.encard := Set.one_le_encard_iff_nonempty.mpr hRS.right_nonempty
  rcases hcard with hmin | hmax
  · have hR3 : 3 ≤ R.encard := Order.add_one_le_of_lt (lt_of_lt_of_le hmin (min_le_left _ _))
    have hS3 : 3 ≤ S.encard := Order.add_one_le_of_lt (lt_of_lt_of_le hmin (min_le_right _ _))
    exact absurd ((add_le_add hR3 hS3).trans hsum) (by decide)
  · rcases lt_max_iff.mp hmax with hR4 | hS4
    · exact absurd ((add_le_add (Order.add_one_le_of_lt hR4) hS1).trans hsum) (by decide)
    · exact absurd ((add_le_add hR1 (Order.add_one_le_of_lt hS4)).trans hsum) (by decide)

/-- Any subset `X ⊆ G` of cardinality at most `3` is not of type $F$. -/
theorem not_isTypeFRackSet_of_encard_le_three {X : Set G} (hX : X.encard ≤ 3) :
    ¬ IsTypeFRackSet X := by
  rintro ⟨R, r, hRsub, hRdisj, _, hrR, _⟩
  have hr_inj : Function.Injective r := fun i j hij ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hRdisj i j hne) (hrR i) (hij ▸ hrR j)
  have h4 : (4 : ℕ∞) ≤ X.encard := by
    have hrange : Set.range r ⊆ X := fun _ ⟨i, hi⟩ ↦ hi ▸ hRsub i (hrR i)
    calc (4 : ℕ∞) = (Set.univ : Set (Fin 4)).encard := by simp
      _ = (r '' Set.univ).encard := (hr_inj.encard_image Set.univ).symm
      _ = (Set.range r).encard := by rw [Set.image_univ]
      _ ≤ X.encard := Set.encard_le_encard hrange
  exact absurd (h4.trans hX) (by decide)

private lemma isKthulhuConjClass_of_conjClass_eq_singleton {σ : G}
    (hσ : conjClass G σ = {σ}) : IsKthulhuConjClass G σ := by
  have hcard1 : (conjClass G σ).encard = 1 := by rw [hσ, Set.encard_singleton]
  refine ⟨not_isTypeCRackSet_of_encard_le_five (by rw [hcard1]; decide), ?_,
    not_isTypeFRackSet_of_encard_le_three (by rw [hcard1]; decide)⟩
  rintro ⟨R, S, hRS, r, hr, s, hs, _⟩
  have hr_eq : r = σ := Set.mem_singleton_iff.mp (hσ ▸ hRS.left_subset hr)
  have hs_eq : s = σ := Set.mem_singleton_iff.mp (hσ ▸ hRS.right_subset hs)
  exact Set.disjoint_left.mp hRS.disjoint hr (hr_eq ▸ hs_eq ▸ hs)

variable (G) in
/-- The trivial conjugacy class $\mathcal{O}_1^G = \{1\}$ is kthulhu in every group `G`. -/
theorem isKthulhuConjClass_one : IsKthulhuConjClass G (1 : G) :=
  isKthulhuConjClass_of_conjClass_eq_singleton (conjClass_one G)

/-- Every conjugacy class in a commutative group is kthulhu. -/
theorem isKthulhuConjClass_of_commGroup {A : Type*} [CommGroup A] (σ : A) :
    IsKthulhuConjClass A σ :=
  isKthulhuConjClass_of_conjClass_eq_singleton (conjClass_eq_singleton_of_commGroup σ)

private lemma isKthulhuConjClass_swap_fin_three :
    IsKthulhuConjClass (Equiv.Perm (Fin 3)) (Equiv.swap (0 : Fin 3) 1) := by
  have hcl : conjClass (Equiv.Perm (Fin 3)) (Equiv.swap 0 1) =
      {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by
    ext τ; simp only [mem_conjClass_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert τ; decide
  have hcard2 : ({Equiv.swap (0 : Fin 3) 2, Equiv.swap 1 2} : Set _).encard ≤ 2 :=
    (Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; decide)
  have hcard3 : (conjClass (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)).encard ≤ 3 := by
    rw [hcl]; exact (Set.encard_insert_le _ _).trans (add_le_add hcard2 le_rfl)
  have hback : ∀ a ∈ conjClass (Equiv.Perm (Fin 3)) (Equiv.swap 0 1),
      ∀ b ∈ conjClass (Equiv.Perm (Fin 3)) (Equiv.swap 0 1),
      a ≠ b → conjAct (conjAct a b) a = b := by
    intro a ha b hb; rw [hcl] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
  refine ⟨not_isTypeCRackSet_of_encard_le_five (hcard3.trans (by decide)), ?_,
    not_isTypeFRackSet_of_encard_le_three hcard3⟩
  rintro ⟨R, S, hRS, r, hr, s, hs, _⟩
  have hrs : r ≠ s := fun h ↦ Set.disjoint_left.mp hRS.disjoint hr (h ▸ hs)
  exact Set.disjoint_left.mp hRS.disjoint
    (hback r (hRS.left_subset hr) s (hRS.right_subset hs) hrs ▸
      hRS.act_left (Or.inr (hRS.act_right (Or.inl hr) hs)) hr) hs

/-- Every conjugacy class in the nonabelian symmetric group $\mathfrak{S}_3$ is kthulhu. -/
theorem isKthulhuConjClass_perm_fin_three (σ : Equiv.Perm (Fin 3)) :
    IsKthulhuConjClass (Equiv.Perm (Fin 3)) σ := by
  have hcases : σ = 1 ∨ (∃ g, conjAct g (Equiv.swap 0 1) = σ) ∨
      (∃ g, conjAct g (Equiv.swap 0 1 * Equiv.swap 1 2) = σ) := by revert σ; decide
  rcases hcases with rfl | ⟨g, rfl⟩ | ⟨g, rfl⟩
  · exact isKthulhuConjClass_one (Equiv.Perm (Fin 3))
  · exact IsKthulhuConjClass.of_surjective (MulAut.conj g).toMonoidHom (MulAut.conj g).surjective
      (Set.toFinite _) isKthulhuConjClass_swap_fin_three
  · let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hc3 : conjClass (Equiv.Perm (Fin 3)) c = {c, Equiv.swap 0 2 * Equiv.swap 2 1} := by
      ext τ; simp only [mem_conjClass_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert τ; decide
    have hcard2 : (conjClass (Equiv.Perm (Fin 3)) c).encard ≤ 2 := by
      rw [hc3]; exact (Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; decide)
    have hcomm : ∀ a ∈ conjClass (Equiv.Perm (Fin 3)) c,
        ∀ b ∈ conjClass (Equiv.Perm (Fin 3)) c, conjAct a b = b := fun a ha b hb ↦ by
      rw [hc3] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    have hkc : IsKthulhuConjClass (Equiv.Perm (Fin 3)) c := by
      refine ⟨not_isTypeCRackSet_of_encard_le_five (hcard2.trans (by decide)), ?_,
        not_isTypeFRackSet_of_encard_le_three (hcard2.trans (by decide))⟩
      rintro ⟨R, S, hRS, r, hr, s, hs, hsq⟩
      have hr' := hRS.left_subset hr; have hs' := hRS.right_subset hs
      exact hsq (by rw [rackSqOp_apply, hcomm r hr' s hs', hcomm s hs' s hs', hcomm r hr' s hs'])
    exact IsKthulhuConjClass.of_surjective (MulAut.conj g).toMonoidHom (MulAut.conj g).surjective
      (Set.toFinite _) hkc

/-- Concrete finite type-$F$ witness: the conjugacy class of `(sr 0, sr 0)` in
`DihedralGroup 8 × DihedralGroup 8` is of type $F$ (and hence non-kthulhu). -/
theorem isTypeFConjClass_dihedral_eight_prod :
    IsTypeFConjClass (DihedralGroup 8 × DihedralGroup 8)
      (DihedralGroup.sr 0, DihedralGroup.sr 0) := by
  let S_of : Bool → Set (DihedralGroup 8) :=
    fun b ↦ if b then {DihedralGroup.sr 2, DihedralGroup.sr 6}
      else {DihedralGroup.sr 0, DihedralGroup.sr 4}
  let c1 : Fin 4 → Bool := ![false, false, true, true]
  let c2 : Fin 4 → Bool := ![false, true, false, true]
  let r : Fin 4 → DihedralGroup 8 × DihedralGroup 8 :=
    ![(DihedralGroup.sr 0, DihedralGroup.sr 0), (DihedralGroup.sr 0, DihedralGroup.sr 2),
      (DihedralGroup.sr 2, DihedralGroup.sr 0), (DihedralGroup.sr 2, DihedralGroup.sr 2)]
  have hmemS : ∀ (t : Bool) (x : DihedralGroup 8),
      x ∈ S_of t → x ∈ conjClass (DihedralGroup 8) (DihedralGroup.sr 0) := fun t x hx ↦ by
    cases t
    · rcases hx with rfl | rfl; exacts [self_mem_conjClass _, ⟨DihedralGroup.r 2, by decide⟩]
    · rcases hx with rfl | rfl
      exacts [⟨DihedralGroup.r 3, by decide⟩, ⟨DihedralGroup.r 1, by decide⟩]
  have hdisjS : ∀ {t₁ t₂ : Bool}, t₁ ≠ t₂ → Disjoint (S_of t₁) (S_of t₂) := fun {t₁ t₂} ht ↦ by
    rw [Set.disjoint_left]
    cases t₁ <;> cases t₂ <;> first | exact absurd rfl ht |
      (rintro _ (rfl | rfl) (h | h) <;> exact absurd h (by decide))
  have hactS : ∀ (t₁ t₂ : Bool) (a : DihedralGroup 8), a ∈ S_of t₁ →
      ∀ b ∈ S_of t₂, conjAct a b ∈ S_of t₂ := fun t₁ t₂ a ha b hb ↦ by
    cases t₁ <;> cases t₂ <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp only [S_of, Bool.false_eq_true, ↓reduceIte, Set.mem_insert_iff,
        Set.mem_singleton_iff] <;> decide
  refine ⟨fun i ↦ S_of (c1 i) ×ˢ S_of (c2 i), r, ?_, ?_, ?_, ?_, ?_⟩
  · intro i p hp
    obtain ⟨g₁, hg₁⟩ := hmemS (c1 i) p.1 hp.1; obtain ⟨g₂, hg₂⟩ := hmemS (c2 i) p.2 hp.2
    exact ⟨(g₁, g₂), Prod.ext hg₁ hg₂⟩
  · intro i j hij
    have hdiff : c1 i ≠ c1 j ∨ c2 i ≠ c2 j := by revert i j hij; decide
    rw [Set.disjoint_left]; intro p hpi hpj
    exact hdiff.elim (fun h ↦ Set.disjoint_left.mp (hdisjS h) hpi.1 hpj.1)
      (fun h ↦ Set.disjoint_left.mp (hdisjS h) hpi.2 hpj.2)
  · intro i j a ha b hb
    exact ⟨hactS (c1 i) (c1 j) a.1 ha.1 b.1 hb.1, hactS (c2 i) (c2 j) a.2 ha.2 b.2 hb.2⟩
  · intro i; fin_cases i <;> simp [r, S_of, c1, c2]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (dsimp [r]; decide)

/-- Concrete non-kthulhu element `((sr 0, sr 0), swap 0 1)` in
`(DihedralGroup 8 × DihedralGroup 8) × Equiv.Perm ℕ`. -/
def dihedralPermNatWitness : (DihedralGroup 8 × DihedralGroup 8) × Equiv.Perm ℕ :=
  ((DihedralGroup.sr 0, DihedralGroup.sr 0), Equiv.swap 0 1)

lemma dihedralPermNatWitness_def :
    dihedralPermNatWitness = ((DihedralGroup.sr 0, DihedralGroup.sr 0), Equiv.swap 0 1) := rfl

@[simp, grind =] lemma dihedralPermNatWitness_fst :
    dihedralPermNatWitness.1 = (DihedralGroup.sr 0, DihedralGroup.sr 0) := rfl

@[simp, grind =] lemma dihedralPermNatWitness_snd :
    dihedralPermNatWitness.2 = Equiv.swap 0 1 := rfl

/-- The conjugacy class of `NicholsAlgebra.dihedralPermNatWitness` is of type $F$ and hence
non-kthulhu. -/
theorem not_isKthulhuConjClass_dihedralPermNatWitness :
    ¬ IsKthulhuConjClass ((DihedralGroup 8 × DihedralGroup 8) × Equiv.Perm ℕ)
      dihedralPermNatWitness :=
  fun hk ↦ hk.2.2 (IsTypeFConjClass.of_surjective
    (MonoidHom.fst (DihedralGroup 8 × DihedralGroup 8) (Equiv.Perm ℕ))
    Prod.fst_surjective isTypeFConjClass_dihedral_eight_prod)

end Witnesses

end NicholsAlgebra
