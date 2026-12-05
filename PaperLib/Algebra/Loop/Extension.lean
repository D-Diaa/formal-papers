module

public import PaperLib.Algebra.Loop.InnerMapping
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Loop Extensions, Nuclear Actions, Factor Sets, and Extension Classes
Exact and nuclear loop extensions, extension equivalence, the Loop Short Five Lemma, equivalence
transfer of nuclearity and loop varieties, normalized sections and factor sets, right loop actions
and the section-independent nuclear quotient action, Cartesian factor-set extensions
`Loop.CartesianExt` with commutativity and inverse-property characterizations, bundled nuclear
extensions `Loop.NuclearExtension`, extension classes `Loop.NuclearExtClass`, and `[Nontrivial]`
separating witnesses.

## Main declarations
- `Loop.IsExtension`, `Loop.IsNuclearExtension`, `Loop.AreEquivalentExtensions`,
  `Loop.bijective_of_comp_inl_of_proj_comp`, `Loop.areEquivalentExtensions_of_hom`,
  `Loop.IsNuclearExtension.of_equiv`, `Loop.IsCommutative.of_equiv`,
  `Loop.HasTwoSidedInverses.of_equiv`, `Loop.HasInverseProperty.of_equiv`,
  `Loop.IsLeftBol.of_equiv`: loop extensions, Short Five Lemma, and equivalence transfer.
- `Loop.IsNormalizedSection`, `Loop.exists_normalizedSection`, `Loop.sectionFactorSet`,
  `Loop.addSectionFactorSet`, `Loop.existsUnique_section_mul_inl`: sections and factor sets.
- `Loop.IsRightLoopAction`, `Loop.IsRightLoopAction.toAddEquiv`, `Loop.trivialRightAction`,
  `Loop.isRightLoopAction_trivialRightAction`, `Loop.addNuclearAction`,
  `Loop.inl_mul_eq_mul_inl_addNuclearAction`, `Loop.isRightLoopAction_addNuclearAction`,
  `Loop.addNuclearAction_eq_of_conj_eq`, `Loop.addNuclearAction_eq_of_areEquivalentExtensions`,
  `Loop.addNuclearAction_eq_trivial_of_isCommutative`, `Loop.nuclear_section_mul_inl_mul`: right
  loop actions, nuclear quotient action, and nuclear coset multiplication.
- `Loop.CartesianExt`, `Loop.IsNormalizedFactorSet`, `Loop.CartesianExt.loopOfAction`,
  `Loop.CartesianExt.inl`, `Loop.CartesianExt.proj`, `Loop.CartesianExt.sec`,
  `Loop.CartesianExt.isNuclearExtension`, `Loop.CartesianExt.addNuclearAction_eq`,
  `Loop.CartesianExt.isNormalizedSection_sec`, `Loop.CartesianExt.addSectionFactorSet_sec`,
  `Loop.areEquivalentExtensions_cartesianExt_of_section`: Cartesian factor-set extensions.
- `Loop.CartesianExt.isCommutative_iff`, `Loop.CartesianExt.hasTwoSidedInverses_iff`,
  `Loop.CartesianExt.hasLeftInverseProperty_iff`, `Loop.CartesianExt.hasRightInverseProperty_iff`,
  `Loop.CartesianExt.hasInverseProperty_iff`, `Loop.NuclearExtension`,
  `Loop.NuclearExtension.equivSetoid`, `Loop.NuclearExtClass`, `Loop.NuclearExtClass.mk`,
  `Loop.NuclearExtClass.mk_eq_mk_iff`, `Loop.NuclearExtension.ofCartesianExt`,
  `Loop.bolNuclearExtension`, `Loop.exists_nonNuclear_extension`: characterizations, classes, and
  `[Nontrivial]` witnesses.
-/

@[expose] public section

universe u v

namespace Loop

/-! ### Exact and Nuclear Loop Extensions, Short Five Lemma, and Equivalence Transfer -/
section Extensions
variable {K L Q : Type*} [Loop K] [Loop L] [Loop Q]
/-- A pair of loop homomorphisms `i : K →* L` and `p : L →* Q` forms a short exact loop extension
`1 → K → L → Q → 1` if `i` is injective, `p` is surjective, and `Set.range i = {x | p x = 1}`. -/
def IsExtension (i : K →* L) (p : L →* Q) : Prop :=
  Function.Injective i ∧ Function.Surjective p ∧ Set.range i = {x : L | p x = 1}

/-- A loop extension `(i, p)` is nuclear if the image of `i` lies in `Loop.nucleus L`. -/
def IsNuclearExtension (i : K →* L) (p : L →* Q) : Prop :=
  IsExtension i p ∧ Set.range i ⊆ nucleus L

section BasicAPI
variable {i : K →* L} {p : L →* Q}
@[simp, grind =] theorem isExtension_iff :
    IsExtension i p ↔
      Function.Injective i ∧ Function.Surjective p ∧ Set.range i = {x : L | p x = 1} := Iff.rfl

theorem IsExtension.injective (h : IsExtension i p) : Function.Injective i := h.1

theorem IsExtension.surjective (h : IsExtension i p) : Function.Surjective p := h.2.1

theorem IsExtension.range_eq_ker (h : IsExtension i p) : Set.range i = {x : L | p x = 1} := h.2.2

theorem IsExtension.mem_range_iff (h : IsExtension i p) {x : L} : x ∈ Set.range i ↔ p x = 1 := by
  rw [h.2.2]; rfl

theorem IsExtension.proj_inl (h : IsExtension i p) (k : K) : p (i k) = 1 :=
  h.mem_range_iff.mp ⟨k, rfl⟩

theorem IsExtension.exists_inl_eq (h : IsExtension i p) {x : L} (hx : p x = 1) :
    ∃ k : K, i k = x := h.mem_range_iff.mpr hx

/-- The kernel image `Set.range i` of any loop extension is a normal subloop of `L`. -/
theorem IsExtension.isNormalSubloop_range (h : IsExtension i p) : IsNormalSubloop (Set.range i) :=
  by rw [h.2.2]; exact isNormalSubloop_ker p

@[simp, grind =] theorem isNuclearExtension_iff :
    IsNuclearExtension i p ↔ IsExtension i p ∧ Set.range i ⊆ nucleus L := Iff.rfl

theorem IsNuclearExtension.isExtension (h : IsNuclearExtension i p) : IsExtension i p := h.1

theorem IsNuclearExtension.range_subset_nucleus (h : IsNuclearExtension i p) :
    Set.range i ⊆ nucleus L := h.2

theorem IsNuclearExtension.inl_mem_nucleus (h : IsNuclearExtension i p) (k : K) :
    i k ∈ nucleus L := h.2 ⟨k, rfl⟩
end BasicAPI
end Extensions

section ExtensionEquiv
variable {K L L₁ L₂ L₃ Q : Type*} [Loop K] [Loop L] [Loop L₁] [Loop L₂] [Loop L₃] [Loop Q]
/-- Two loop extensions `(i₁, p₁)` and `(i₂, p₂)` of `Q` by `K` are equivalent if there is a
multiplicative isomorphism `φ : L₁ ≃* L₂` intertwining the inclusions and projections. -/
def AreEquivalentExtensions (i₁ : K →* L₁) (p₁ : L₁ →* Q) (i₂ : K →* L₂) (p₂ : L₂ →* Q) : Prop :=
  ∃ φ : L₁ ≃* L₂, (∀ k : K, φ (i₁ k) = i₂ k) ∧ ∀ x : L₁, p₂ (φ x) = p₁ x

theorem areEquivalentExtensions_iff {i₁ : K →* L₁} {p₁ : L₁ →* Q}
    {i₂ : K →* L₂} {p₂ : L₂ →* Q} :
    AreEquivalentExtensions i₁ p₁ i₂ p₂ ↔
      ∃ φ : L₁ ≃* L₂, (∀ k : K, φ (i₁ k) = i₂ k) ∧ ∀ x : L₁, p₂ (φ x) = p₁ x := Iff.rfl

/-- Equivalence of loop extensions is reflexive. -/
theorem AreEquivalentExtensions.refl (i : K →* L) (p : L →* Q) :
    AreEquivalentExtensions i p i p := ⟨MulEquiv.refl L, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Equivalence of loop extensions is symmetric. -/
theorem AreEquivalentExtensions.symm {i₁ : K →* L₁} {p₁ : L₁ →* Q}
    {i₂ : K →* L₂} {p₂ : L₂ →* Q} (h : AreEquivalentExtensions i₁ p₁ i₂ p₂) :
    AreEquivalentExtensions i₂ p₂ i₁ p₁ := by
  obtain ⟨φ, hi, hp⟩ := h
  exact ⟨φ.symm, fun k ↦ φ.injective (by rw [MulEquiv.apply_symm_apply, hi]),
    fun y ↦ by rw [← hp (φ.symm y), MulEquiv.apply_symm_apply]⟩

/-- Equivalence of loop extensions is transitive. -/
theorem AreEquivalentExtensions.trans {i₁ : K →* L₁} {p₁ : L₁ →* Q}
    {i₂ : K →* L₂} {p₂ : L₂ →* Q} {i₃ : K →* L₃} {p₃ : L₃ →* Q}
    (h₁₂ : AreEquivalentExtensions i₁ p₁ i₂ p₂) (h₂₃ : AreEquivalentExtensions i₂ p₂ i₃ p₃) :
    AreEquivalentExtensions i₁ p₁ i₃ p₃ := by
  obtain ⟨φ, hφi, hφp⟩ := h₁₂; obtain ⟨ψ, hψi, hψp⟩ := h₂₃
  exact ⟨φ.trans ψ, fun k ↦ by simp only [MulEquiv.trans_apply, hφi, hψi],
    fun x ↦ by simp only [MulEquiv.trans_apply, hψp, hφp]⟩

/-- Loop Short Five Lemma: any homomorphism `φ : L₁ →* L₂` commuting with the inclusions and
projections of two loop extensions is bijective. -/
theorem bijective_of_comp_inl_of_proj_comp {i₁ : K →* L₁} {p₁ : L₁ →* Q}
    {i₂ : K →* L₂} {p₂ : L₂ →* Q} (h₁ : IsExtension i₁ p₁) (h₂ : IsExtension i₂ p₂)
    (φ : L₁ →* L₂) (hi : ∀ k : K, φ (i₁ k) = i₂ k) (hp : ∀ x : L₁, p₂ (φ x) = p₁ x) :
    Function.Bijective φ := by
  constructor
  · intro x y hxy; let d := Quasigroup.ldiv x y
    have hφd : φ d = 1 := Quasigroup.mul_left_cancel (x := φ x) <| by
      rw [← map_mul, Quasigroup.mul_ldiv_cancel, hxy, mul_one]
    obtain ⟨k, hk⟩ := h₁.exists_inl_eq (by rw [← hp d, hφd, map_one])
    have hk1 : k = 1 := h₂.injective <| by rw [← hi k, hk, hφd, map_one]
    have hd1 : d = 1 := by rw [← hk, hk1, map_one]
    calc x = x * d := by rw [hd1, mul_one]
      _ = y := Quasigroup.mul_ldiv_cancel x y
  · intro y; obtain ⟨x, hx⟩ := h₁.surjective (p₂ y)
    have hp2d : p₂ (Quasigroup.ldiv (φ x) y) = 1 := Quasigroup.mul_left_cancel (x := p₂ (φ x)) <|
      by rw [← map_mul, Quasigroup.mul_ldiv_cancel, hp x, hx, mul_one]
    obtain ⟨k, hk⟩ := h₂.exists_inl_eq hp2d
    exact ⟨x * i₁ k, by rw [map_mul, hi k, hk, Quasigroup.mul_ldiv_cancel]⟩

/-- Any loop homomorphism intertwining two loop extensions induces an equivalence of extensions. -/
theorem areEquivalentExtensions_of_hom {i₁ : K →* L₁} {p₁ : L₁ →* Q}
    {i₂ : K →* L₂} {p₂ : L₂ →* Q} (h₁ : IsExtension i₁ p₁) (h₂ : IsExtension i₂ p₂)
    (φ : L₁ →* L₂) (hi : ∀ k : K, φ (i₁ k) = i₂ k) (hp : ∀ x : L₁, p₂ (φ x) = p₁ x) :
    AreEquivalentExtensions i₁ p₁ i₂ p₂ :=
  ⟨MulEquiv.ofBijective φ (bijective_of_comp_inl_of_proj_comp h₁ h₂ φ hi hp), hi, hp⟩

private theorem map_mem_nucleus (e : L₁ ≃* L₂) {a : L₁} (ha : a ∈ nucleus L₁) :
    e a ∈ nucleus L₂ := by
  have han := mem_nucleus_iff.mp ha; rw [mem_nucleus_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
    obtain ⟨u, rfl⟩ := e.surjective x <;> obtain ⟨v, rfl⟩ := e.surjective y <;>
    simp only [← map_mul]
  · rw [han.1]
  · rw [han.2.1]
  · rw [han.2.2]

/-- Exactness of loop extensions is invariant under equivalence of extensions. -/
theorem IsExtension.of_equiv {i₁ : K →* L₁} {p₁ : L₁ →* Q} {i₂ : K →* L₂} {p₂ : L₂ →* Q}
    (h₁ : IsExtension i₁ p₁) (heq : AreEquivalentExtensions i₁ p₁ i₂ p₂) : IsExtension i₂ p₂ := by
  obtain ⟨φ, hi, hp⟩ := heq
  refine ⟨fun _ _ hk ↦ h₁.injective (φ.injective (by rw [hi, hi, hk])),
    fun q ↦ let ⟨x, hx⟩ := h₁.surjective q; ⟨φ x, by rw [hp, hx]⟩, Set.ext fun y ↦ ?_⟩
  change y ∈ Set.range i₂ ↔ p₂ y = 1
  exact ⟨by rintro ⟨k, rfl⟩; rw [← hi k, hp, h₁.proj_inl], fun hy ↦ by
    obtain ⟨k, hk⟩ := h₁.exists_inl_eq (by rw [← hp, MulEquiv.apply_symm_apply, hy])
    exact ⟨k, by rw [← hi k, hk, MulEquiv.apply_symm_apply]⟩⟩

/-- Nuclearity of loop extensions is invariant under equivalence of extensions. -/
theorem IsNuclearExtension.of_equiv {i₁ : K →* L₁} {p₁ : L₁ →* Q} {i₂ : K →* L₂} {p₂ : L₂ →* Q}
    (h₁ : IsNuclearExtension i₁ p₁) (heq : AreEquivalentExtensions i₁ p₁ i₂ p₂) :
    IsNuclearExtension i₂ p₂ := by
  refine ⟨h₁.1.of_equiv heq, ?_⟩; obtain ⟨φ, hi, _⟩ := heq
  rintro _ ⟨k, rfl⟩; rw [← hi k]; exact map_mem_nucleus φ (h₁.inl_mem_nucleus k)
end ExtensionEquiv

section VarietyTransfer
variable {L₁ L₂ : Type*} [Loop L₁] [Loop L₂]
/-- Commutativity transfers across multiplicative loop isomorphisms. -/
theorem IsCommutative.of_equiv (h : IsCommutative L₁) (e : L₁ ≃* L₂) : IsCommutative L₂ := by
  intro x y; obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨b, rfl⟩ := e.surjective y
  rw [← map_mul, ← map_mul, h]

/-- The two-sided inverse property transfers across multiplicative loop isomorphisms. -/
theorem HasTwoSidedInverses.of_equiv (h : HasTwoSidedInverses L₁) (e : L₁ ≃* L₂) :
    HasTwoSidedInverses L₂ := by
  intro x; obtain ⟨a, rfl⟩ := e.surjective x
  change leftInv (e.toMonoidHom a) = rightInv (e.toMonoidHom a)
  rw [← map_leftInv, ← map_rightInv, h a]

/-- The left inverse property transfers across multiplicative loop isomorphisms. -/
theorem HasLeftInverseProperty.of_equiv (h : HasLeftInverseProperty L₁) (e : L₁ ≃* L₂) :
    HasLeftInverseProperty L₂ := by
  intro x y; obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨b, rfl⟩ := e.surjective y
  change leftInv (e.toMonoidHom a) * (e.toMonoidHom a * e.toMonoidHom b) = e.toMonoidHom b
  rw [← map_leftInv, ← map_mul, ← map_mul, h a b]

/-- The right inverse property transfers across multiplicative loop isomorphisms. -/
theorem HasRightInverseProperty.of_equiv (h : HasRightInverseProperty L₁) (e : L₁ ≃* L₂) :
    HasRightInverseProperty L₂ := by
  intro x y; obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨b, rfl⟩ := e.surjective y
  change (e.toMonoidHom b * e.toMonoidHom a) * rightInv (e.toMonoidHom a) = e.toMonoidHom b
  rw [← map_rightInv, ← map_mul, ← map_mul, h a b]

/-- The inverse property transfers across multiplicative loop isomorphisms. -/
theorem HasInverseProperty.of_equiv (h : HasInverseProperty L₁) (e : L₁ ≃* L₂) :
    HasInverseProperty L₂ := ⟨h.1.of_equiv e, h.2.of_equiv e⟩

/-- The left Bol identity transfers across multiplicative loop isomorphisms. -/
theorem IsLeftBol.of_equiv (h : IsLeftBol L₁) (e : L₁ ≃* L₂) : IsLeftBol L₂ := by
  intro x y z; obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨b, rfl⟩ := e.surjective y
  obtain ⟨c, rfl⟩ := e.surjective z; simp only [← map_mul]; exact congrArg e (h a b c)

/-- The right Bol identity transfers across multiplicative loop isomorphisms. -/
theorem IsRightBol.of_equiv (h : IsRightBol L₁) (e : L₁ ≃* L₂) : IsRightBol L₂ := by
  intro x y z; obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨b, rfl⟩ := e.surjective y
  obtain ⟨c, rfl⟩ := e.surjective z; simp only [← map_mul]; exact congrArg e (h a b c)

/-- The Moufang identity transfers across multiplicative loop isomorphisms. -/
theorem IsMoufang.of_equiv (h : IsMoufang L₁) (e : L₁ ≃* L₂) : IsMoufang L₂ := by
  intro x y z; obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨b, rfl⟩ := e.surjective y
  obtain ⟨c, rfl⟩ := e.surjective z; simp only [← map_mul]; exact congrArg e (h a b c)
end VarietyTransfer

/-! ### Normalized Sections and Factor Sets -/
section Sections
variable {K L Q : Type*} [Loop K] [Loop L] [Loop Q]
/-- A function `s : Q → L` is a normalized section of `p : L →* Q` if `p (s x) = x` for all
`x : Q` and `s 1 = 1`. -/
def IsNormalizedSection (p : L →* Q) (s : Q → L) : Prop := (∀ x : Q, p (s x) = x) ∧ s 1 = 1

@[simp, grind =] theorem isNormalizedSection_iff {p : L →* Q} {s : Q → L} :
    IsNormalizedSection p s ↔ (∀ x : Q, p (s x) = x) ∧ s 1 = 1 := Iff.rfl

theorem IsNormalizedSection.proj_apply {p : L →* Q} {s : Q → L} (hs : IsNormalizedSection p s)
    (x : Q) : p (s x) = x := hs.1 x

theorem IsNormalizedSection.map_one {p : L →* Q} {s : Q → L} (hs : IsNormalizedSection p s) :
    s 1 = 1 := hs.2

theorem IsNormalizedSection.injective {p : L →* Q} {s : Q → L} (hs : IsNormalizedSection p s) :
    Function.Injective s := fun x y hxy ↦ by rw [← hs.1 x, ← hs.1 y, hxy]

/-- Every surjective loop homomorphism admits a normalized section. -/
theorem exists_normalizedSection {p : L →* Q} (hp : Function.Surjective p) :
    ∃ s : Q → L, IsNormalizedSection p s := by
  classical
  refine ⟨fun q ↦ if q = 1 then 1 else (hp q).choose, fun q ↦ ?_, by simp⟩
  by_cases hq : q = 1 <;> simp [hq, (hp q).choose_spec]

/-- For a normalized section `s` of `p`, `p (Quasigroup.ldiv (s (p e)) e) = 1`. -/
theorem proj_ldiv_section_eq_one {p : L →* Q} {s : Q → L} (hs : IsNormalizedSection p s) (e : L) :
    p (Quasigroup.ldiv (s (p e)) e) = 1 :=
  Quasigroup.mul_left_cancel (x := p e) <| by
    calc p e * p (Quasigroup.ldiv (s (p e)) e)
        = p (s (p e) * Quasigroup.ldiv (s (p e)) e) := by rw [map_mul, hs.1]
      _ = p e * 1 := by rw [Quasigroup.mul_ldiv_cancel, mul_one]

section FactorSet
variable {i : K →* L} {p : L →* Q} (hext : IsExtension i p) {s : Q → L}
  (hs : IsNormalizedSection p s)
/-- The multiplicative factor set `f : Q × Q → K` associated with a normalized section `s` of a
loop extension `(i, p)`, uniquely characterized by `s x * s y = s (x * y) * i (f (x, y))`. -/
noncomputable def sectionFactorSet (xy : Q × Q) : K :=
  (hext.exists_inl_eq (x := Quasigroup.ldiv (s (xy.1 * xy.2)) (s xy.1 * s xy.2)) <| by
    have h := proj_ldiv_section_eq_one hs (s xy.1 * s xy.2); rwa [map_mul, hs.1, hs.1] at h).choose

/-- Characterizing equation of `Loop.sectionFactorSet`. -/
theorem sectionFactorSet_spec (x y : Q) :
    s x * s y = s (x * y) * i (sectionFactorSet hext hs (x, y)) := by
  have hspec := (hext.exists_inl_eq (x := Quasigroup.ldiv (s (x * y)) (s x * s y)) <| by
    have h := proj_ldiv_section_eq_one hs (s x * s y); rwa [map_mul, hs.1, hs.1] at h).choose_spec
  change i (sectionFactorSet hext hs (x, y)) = Quasigroup.ldiv (s (x * y)) (s x * s y) at hspec
  rw [hspec, Quasigroup.mul_ldiv_cancel]

/-- Uniqueness characterization of `Loop.sectionFactorSet`. -/
theorem sectionFactorSet_eq_iff {x y : Q} {k : K} :
    sectionFactorSet hext hs (x, y) = k ↔ s x * s y = s (x * y) * i k :=
  ⟨by rintro rfl; exact sectionFactorSet_spec hext hs x y,
   fun h ↦ hext.injective (Quasigroup.mul_left_cancel (x := s (x * y))
     (by rw [← sectionFactorSet_spec hext hs x y, h]))⟩

@[simp] theorem sectionFactorSet_one_left (y : Q) : sectionFactorSet hext hs (1, y) = 1 :=
  (sectionFactorSet_eq_iff hext hs).mpr <| by rw [hs.2, one_mul, one_mul, map_one, mul_one]

@[simp] theorem sectionFactorSet_one_right (x : Q) : sectionFactorSet hext hs (x, 1) = 1 :=
  (sectionFactorSet_eq_iff hext hs).mpr <| by rw [hs.2, mul_one, mul_one, map_one, mul_one]
end FactorSet
end Sections

section AddSections
variable {Z L Q : Type*} [AddCommGroup Z] [Loop L] [Loop Q] {i : Multiplicative Z →* L}
  {p : L →* Q}
/-- The additive factor set `f : Q × Q → Z` associated with a normalized section `s` of an
extension with abelian kernel `Multiplicative Z`. -/
noncomputable def addSectionFactorSet (hext : IsExtension i p) {s : Q → L}
    (hs : IsNormalizedSection p s) (xy : Q × Q) : Z :=
  Multiplicative.toAdd (sectionFactorSet hext hs xy)

theorem addSectionFactorSet_def (hext : IsExtension i p) {s : Q → L}
    (hs : IsNormalizedSection p s) (xy : Q × Q) :
    addSectionFactorSet hext hs xy = Multiplicative.toAdd (sectionFactorSet hext hs xy) := rfl

/-- Characterizing equation of `Loop.addSectionFactorSet`. -/
theorem addSectionFactorSet_spec (hext : IsExtension i p) {s : Q → L}
    (hs : IsNormalizedSection p s) (x y : Q) :
    s x * s y = s (x * y) * i (Multiplicative.ofAdd (addSectionFactorSet hext hs (x, y))) :=
  sectionFactorSet_spec hext hs x y

/-- Uniqueness characterization of `Loop.addSectionFactorSet`. -/
theorem addSectionFactorSet_eq_iff (hext : IsExtension i p) {s : Q → L}
    (hs : IsNormalizedSection p s) {x y : Q} {z : Z} :
    addSectionFactorSet hext hs (x, y) = z ↔ s x * s y = s (x * y) * i (Multiplicative.ofAdd z) :=
  (show addSectionFactorSet hext hs (x, y) = z ↔
      sectionFactorSet hext hs (x, y) = Multiplicative.ofAdd z from
    ⟨fun h ↦ by rw [← h]; rfl, fun h ↦ congrArg Multiplicative.toAdd h⟩).trans
    (sectionFactorSet_eq_iff hext hs)

@[simp] theorem addSectionFactorSet_one_left (hext : IsExtension i p) {s : Q → L}
    (hs : IsNormalizedSection p s) (y : Q) : addSectionFactorSet hext hs (1, y) = 0 :=
  by rw [addSectionFactorSet_def, sectionFactorSet_one_left]; rfl

@[simp] theorem addSectionFactorSet_one_right (hext : IsExtension i p) {s : Q → L}
    (hs : IsNormalizedSection p s) (x : Q) : addSectionFactorSet hext hs (x, 1) = 0 :=
  by rw [addSectionFactorSet_def, sectionFactorSet_one_right]; rfl

/-- Unique coset decomposition: relative to a normalized section `s`, every element `e : L` writes
uniquely as `s (p e) * i (Multiplicative.ofAdd z)` for `z : Z`. -/
theorem existsUnique_section_mul_inl (hext : IsExtension i p) {s : Q → L}
    (hs : IsNormalizedSection p s) (e : L) :
    ∃! z : Z, e = s (p e) * i (Multiplicative.ofAdd z) := by
  obtain ⟨k, hk⟩ := hext.exists_inl_eq (proj_ldiv_section_eq_one hs e)
  refine ⟨Multiplicative.toAdd k, by
      change e = s (p e) * i k; rw [hk, Quasigroup.mul_ldiv_cancel], fun z hz ↦ ?_⟩
  have h1 : i (Multiplicative.ofAdd z) = i k := Quasigroup.mul_left_cancel (x := s (p e)) <| by
    rw [← hz, hk, Quasigroup.mul_ldiv_cancel]
  exact congrArg Multiplicative.toAdd (hext.injective h1)
end AddSections

/-! ### Right Loop Actions and the Nuclear Quotient Action -/
section RightLoopAction
variable {Q Z : Type*} [MulOneClass Q] [AddCommGroup Z]
/-- A family `ρ : Q → (Z →+ Z)` is a right loop action of `Q` on `Z` if `ρ 1 = id` and
`ρ (x * y) = (ρ y).comp (ρ x)` for all `x, y : Q`. -/
def IsRightLoopAction (ρ : Q → (Z →+ Z)) : Prop :=
  ρ 1 = AddMonoidHom.id Z ∧ ∀ x y : Q, ρ (x * y) = (ρ y).comp (ρ x)

@[simp, grind =] theorem isRightLoopAction_iff {ρ : Q → (Z →+ Z)} :
    IsRightLoopAction ρ ↔ ρ 1 = AddMonoidHom.id Z ∧ ∀ x y : Q, ρ (x * y) = (ρ y).comp (ρ x) :=
  Iff.rfl

theorem IsRightLoopAction.map_one {ρ : Q → (Z →+ Z)} (hρ : IsRightLoopAction ρ) :
    ρ 1 = AddMonoidHom.id Z := hρ.1

theorem IsRightLoopAction.apply_one {ρ : Q → (Z →+ Z)} (hρ : IsRightLoopAction ρ) (z : Z) :
    ρ 1 z = z := by rw [hρ.1]; rfl

theorem IsRightLoopAction.map_mul {ρ : Q → (Z →+ Z)} (hρ : IsRightLoopAction ρ) (x y : Q) :
    ρ (x * y) = (ρ y).comp (ρ x) := hρ.2 x y

theorem IsRightLoopAction.apply_mul {ρ : Q → (Z →+ Z)} (hρ : IsRightLoopAction ρ) (x y : Q)
    (z : Z) : ρ (x * y) z = ρ y (ρ x z) := by rw [hρ.2 x y]; rfl
end RightLoopAction

section RightLoopActionEquiv
variable {Q Z : Type*} [Loop Q] [AddCommGroup Z] {ρ : Q → (Z →+ Z)}
/-- For a loop `Q`, a right loop action satisfies `ρ (leftInv x) = ρ (rightInv x)` even without
assuming two-sided inverses in `Q`. -/
theorem IsRightLoopAction.apply_leftInv_eq_rightInv (hρ : IsRightLoopAction ρ) (x : Q) :
    ρ (leftInv x) = ρ (rightInv x) := by
  ext z
  calc ρ (leftInv x) z = ρ (rightInv x) (ρ x (ρ (leftInv x) z)) := by
        rw [← hρ.apply_mul x (rightInv x), mul_rightInv, hρ.apply_one]
    _ = ρ (rightInv x) z := by rw [← hρ.apply_mul (leftInv x) x z, leftInv_mul, hρ.apply_one]

/-- Every right loop action `ρ : Q → (Z →+ Z)` of a loop `Q` automatically takes values in
automorphisms `Z ≃+ Z`, with inverse `ρ (rightInv x)`. -/
def IsRightLoopAction.toAddEquiv (hρ : IsRightLoopAction ρ) (x : Q) : Z ≃+ Z where
  toFun := ρ x
  invFun := ρ (rightInv x)
  left_inv z := by rw [← hρ.apply_mul x (rightInv x) z, mul_rightInv, hρ.apply_one]
  right_inv z := by
    rw [← hρ.apply_leftInv_eq_rightInv x, ← hρ.apply_mul (leftInv x) x z, leftInv_mul,
      hρ.apply_one]
  map_add' := map_add (ρ x)

@[simp, grind =] theorem IsRightLoopAction.toAddEquiv_apply (hρ : IsRightLoopAction ρ) (x : Q)
    (z : Z) : hρ.toAddEquiv x z = ρ x z := rfl

@[grind =] theorem IsRightLoopAction.toAddEquiv_toAddMonoidHom (hρ : IsRightLoopAction ρ)
    (x : Q) : (hρ.toAddEquiv x).toAddMonoidHom = ρ x := AddMonoidHom.ext fun _ ↦ rfl

@[simp, grind =] theorem IsRightLoopAction.toAddEquiv_symm_apply (hρ : IsRightLoopAction ρ)
    (x : Q) (z : Z) : (hρ.toAddEquiv x).symm z = ρ (rightInv x) z := rfl
end RightLoopActionEquiv

/-- The trivial right action of `Q` on `Z`, acting by `AddEquiv.refl Z` for every `q : Q`. -/
def trivialRightAction (Q Z : Type*) [AddCommGroup Z] : Q → (Z ≃+ Z) := fun _ ↦ AddEquiv.refl Z

theorem trivialRightAction_def (Q Z : Type*) [AddCommGroup Z] :
    trivialRightAction Q Z = fun _ ↦ AddEquiv.refl Z := rfl

@[simp, grind =] theorem trivialRightAction_apply {Q Z : Type*} [AddCommGroup Z] (q : Q) (z : Z) :
    trivialRightAction Q Z q z = z := rfl

@[simp, grind =] theorem trivialRightAction_symm_apply {Q Z : Type*} [AddCommGroup Z]
    (q : Q) (z : Z) : (trivialRightAction Q Z q).symm z = z := rfl

/-- The trivial right action satisfies `Loop.IsRightLoopAction`. -/
theorem isRightLoopAction_trivialRightAction (Q Z : Type*) [MulOneClass Q] [AddCommGroup Z] :
    IsRightLoopAction (fun q : Q ↦ (trivialRightAction Q Z q).toAddMonoidHom) :=
  ⟨rfl, fun _ _ ↦ rfl⟩

section NuclearAction
variable {Z L Q : Type*} [AddCommGroup Z] [Loop L] [Loop Q] {i : Multiplicative Z →* L}
  {p : L →* Q} (hnuc : IsNuclearExtension i p)

/-- Conjugation endomorphism `Z →+ Z` induced by an element `e : L` of an abelian nuclear
extension `1 → Multiplicative Z → L → Q → 1`. -/
noncomputable def addNuclearConjHom (e : L) : Z →+ Z where
  toFun z :=
    Multiplicative.toAdd
      (hnuc.1.isNormalSubloop_range.conjInnerPerm_mem e ⟨Multiplicative.ofAdd z, rfl⟩).choose
  map_zero' := by
    have h1 := (hnuc.1.isNormalSubloop_range.conjInnerPerm_mem e
      ⟨Multiplicative.ofAdd (0 : Z), rfl⟩).choose_spec.trans <| by
        rw [show i (Multiplicative.ofAdd (0 : Z)) = 1 from map_one i, conjInnerPerm_one]
    exact congrArg Multiplicative.toAdd (hnuc.1.injective (h1.trans (map_one i).symm))
  map_add' z₁ z₂ := by
    let mem (z : Z) :=
      hnuc.1.isNormalSubloop_range.conjInnerPerm_mem e ⟨Multiplicative.ofAdd z, rfl⟩
    let c₁ := (mem z₁).choose; let c₂ := (mem z₂).choose; let c₁₂ := (mem (z₁ + z₂)).choose
    have h1 : i c₁ = conjInnerPerm e (i (Multiplicative.ofAdd z₁)) := (mem z₁).choose_spec
    have h2 : i c₂ = conjInnerPerm e (i (Multiplicative.ofAdd z₂)) := (mem z₂).choose_spec
    have h12 : i c₁₂ = conjInnerPerm e (i (Multiplicative.ofAdd (z₁ + z₂))) :=
      (mem (z₁ + z₂)).choose_spec
    have hmul : i c₁₂ = i (c₁ * c₂) := by
      rw [h12, ofAdd_add, map_mul,
        conjInnerPerm_mul_of_mem_nucleus hnuc.2
          (fun _ hn ↦ hnuc.1.isNormalSubloop_range.conjInnerPerm_mem e hn) ⟨_, rfl⟩ ⟨_, rfl⟩,
        ← h1, ← h2, map_mul]
    exact congrArg Multiplicative.toAdd (hnuc.1.injective hmul)

/-- Conjugation identity for `Loop.addNuclearConjHom`. -/
theorem inl_mul_eq_mul_inl_addNuclearConjHom (e : L) (z : Z) :
    i (Multiplicative.ofAdd z) * e = e * i (Multiplicative.ofAdd (addNuclearConjHom hnuc e z)) := by
  have hspec := (hnuc.1.isNormalSubloop_range.conjInnerPerm_mem e
    ⟨Multiplicative.ofAdd z, rfl⟩).choose_spec
  change i (Multiplicative.ofAdd (addNuclearConjHom hnuc e z)) =
    conjInnerPerm e (i (Multiplicative.ofAdd z)) at hspec
  rw [hspec, mul_conjInnerPerm]

/-- Elements of `L` with the same image in `Q` induce the same conjugation endomorphism on `Z`. -/
theorem addNuclearConjHom_eq_of_proj_eq {e₁ e₂ : L} (hp : p e₁ = p e₂) :
    addNuclearConjHom hnuc e₁ = addNuclearConjHom hnuc e₂ := by
  have hd : p (Quasigroup.ldiv e₁ e₂) = 1 := Quasigroup.mul_left_cancel (x := p e₁) <| by
    rw [← map_mul, Quasigroup.mul_ldiv_cancel, hp, mul_one]
  obtain ⟨k, hk⟩ := hnuc.1.exists_inl_eq hd
  have he₂ : e₁ * i k = e₂ := by rw [hk, Quasigroup.mul_ldiv_cancel]
  ext z
  let a := i (Multiplicative.ofAdd z)
  let w := i (Multiplicative.ofAdd (addNuclearConjHom hnuc e₁ z))
  have ha := mem_nucleus_iff.mp (hnuc.inl_mem_nucleus (Multiplicative.ofAdd z))
  have hk_nuc := mem_nucleus_iff.mp (hnuc.inl_mem_nucleus k)
  have hw_nuc := mem_nucleus_iff.mp
    (hnuc.inl_mem_nucleus (Multiplicative.ofAdd (addNuclearConjHom hnuc e₁ z)))
  have hcomm : w * i k = i k * w := by rw [← map_mul, ← map_mul, mul_comm]
  have hmul : a * e₂ = e₂ * w := by
    calc a * e₂ = (a * e₁) * i k := by rw [← he₂, ha.1 e₁ (i k)]
      _ = e₁ * (w * i k) := by rw [inl_mul_eq_mul_inl_addNuclearConjHom hnuc e₁ z, hk_nuc.2.2]
      _ = e₂ * w := by rw [hcomm, ← hw_nuc.2.2, he₂]
  exact congrArg Multiplicative.toAdd (hnuc.1.injective (Quasigroup.mul_left_cancel (x := e₂)
    (hmul.symm.trans (inl_mul_eq_mul_inl_addNuclearConjHom hnuc e₂ z))))

/-- The descended right loop action `Q → (Z →+ Z)` of an abelian nuclear extension. -/
noncomputable def addNuclearActionHom (q : Q) : Z →+ Z :=
  addNuclearConjHom hnuc (hnuc.1.surjective q).choose

/-- `Loop.addNuclearActionHom` satisfies `Loop.IsRightLoopAction`. -/
theorem isRightLoopAction_addNuclearActionHom : IsRightLoopAction (addNuclearActionHom hnuc) := by
  constructor
  · have h1 : addNuclearConjHom hnuc (1 : L) = AddMonoidHom.id Z := by
      ext z; have h := inl_mul_eq_mul_inl_addNuclearConjHom hnuc 1 z
      rw [mul_one, one_mul] at h
      exact (congrArg Multiplicative.toAdd (hnuc.1.injective h)).symm
    rw [addNuclearActionHom, addNuclearConjHom_eq_of_proj_eq hnuc
      ((hnuc.1.surjective 1).choose_spec.trans (map_one p).symm), h1]
  · intro x y
    let e₁ := (hnuc.1.surjective x).choose; let e₂ := (hnuc.1.surjective y).choose
    have hp12 : p (e₁ * e₂) = x * y := by
      rw [map_mul, (hnuc.1.surjective x).choose_spec, (hnuc.1.surjective y).choose_spec]
    have hxy := addNuclearConjHom_eq_of_proj_eq hnuc
      ((hnuc.1.surjective (x * y)).choose_spec.trans hp12.symm)
    ext z
    change addNuclearActionHom hnuc (x * y) z =
      addNuclearActionHom hnuc y (addNuclearActionHom hnuc x z)
    rw [addNuclearActionHom, hxy]
    let a := i (Multiplicative.ofAdd z)
    let b := i (Multiplicative.ofAdd (addNuclearConjHom hnuc e₁ z))
    let c := i (Multiplicative.ofAdd (addNuclearConjHom hnuc e₂ (addNuclearConjHom hnuc e₁ z)))
    have ha := mem_nucleus_iff.mp (hnuc.inl_mem_nucleus (Multiplicative.ofAdd z))
    have hb := mem_nucleus_iff.mp
      (hnuc.inl_mem_nucleus (Multiplicative.ofAdd (addNuclearConjHom hnuc e₁ z)))
    have hc := mem_nucleus_iff.mp
      (hnuc.inl_mem_nucleus (Multiplicative.ofAdd
        (addNuclearConjHom hnuc e₂ (addNuclearConjHom hnuc e₁ z))))
    have hmul : a * (e₁ * e₂) = (e₁ * e₂) * c := by
      calc a * (e₁ * e₂) = (e₁ * b) * e₂ := by
            rw [← ha.1 e₁ e₂, inl_mul_eq_mul_inl_addNuclearConjHom hnuc e₁ z]
        _ = e₁ * (e₂ * c) := by rw [hb.2.1 e₁ e₂, inl_mul_eq_mul_inl_addNuclearConjHom hnuc e₂ _]
        _ = (e₁ * e₂) * c := (hc.2.2 e₁ e₂).symm
    exact congrArg Multiplicative.toAdd (hnuc.1.injective (Quasigroup.mul_left_cancel (x := e₁ * e₂)
      ((inl_mul_eq_mul_inl_addNuclearConjHom hnuc (e₁ * e₂) z).symm.trans hmul)))

/-- The canonical, section-independent right action `Q → (Z ≃+ Z)` induced by conjugation in an
abelian nuclear loop extension `1 → Multiplicative Z → L → Q → 1`. -/
noncomputable def addNuclearAction : Q → (Z ≃+ Z) :=
  (isRightLoopAction_addNuclearActionHom hnuc).toAddEquiv

/-- Characterizing conjugation identity of `Loop.addNuclearAction`: for every `e : L` and `z : Z`,
`i (ofAdd z) * e = e * i (ofAdd (addNuclearAction hnuc (p e) z))`. -/
theorem inl_mul_eq_mul_inl_addNuclearAction (e : L) (z : Z) :
    i (Multiplicative.ofAdd z) * e =
      e * i (Multiplicative.ofAdd (addNuclearAction hnuc (p e) z)) := by
  have heq : addNuclearAction hnuc (p e) z = addNuclearConjHom hnuc e z := by
    change addNuclearActionHom hnuc (p e) z = addNuclearConjHom hnuc e z
    rw [addNuclearActionHom, addNuclearConjHom_eq_of_proj_eq hnuc
      (hnuc.1.surjective (p e)).choose_spec]
  rw [heq]; exact inl_mul_eq_mul_inl_addNuclearConjHom hnuc e z

/-- The nuclear quotient action `Loop.addNuclearAction hnuc` is a right loop action of `Q`
on `Z`. -/
theorem isRightLoopAction_addNuclearAction :
    IsRightLoopAction (fun q ↦ (addNuclearAction hnuc q).toAddMonoidHom) := by
  simpa only [addNuclearAction, IsRightLoopAction.toAddEquiv_toAddMonoidHom] using
    isRightLoopAction_addNuclearActionHom hnuc

/-- Uniqueness of `Loop.addNuclearAction`: any family `θ : Q → (Z ≃+ Z)` satisfying the
conjugation identity coincides with `addNuclearAction hnuc`. -/
theorem addNuclearAction_eq_of_conj_eq {θ : Q → Z ≃+ Z}
    (hθ : ∀ (e : L) (z : Z),
      i (Multiplicative.ofAdd z) * e = e * i (Multiplicative.ofAdd (θ (p e) z))) :
    addNuclearAction hnuc = θ := by
  funext q; ext z; obtain ⟨e, rfl⟩ := hnuc.1.surjective q
  exact congrArg Multiplicative.toAdd (hnuc.1.injective (Quasigroup.mul_left_cancel (x := e)
    ((inl_mul_eq_mul_inl_addNuclearAction hnuc e z).symm.trans (hθ e z))))

/-- In a commutative abelian nuclear extension, the induced nuclear quotient action is trivial. -/
theorem addNuclearAction_eq_trivial_of_isCommutative (hcomm : IsCommutative L) :
    addNuclearAction hnuc = trivialRightAction Q Z :=
  addNuclearAction_eq_of_conj_eq hnuc fun e z ↦ hcomm (i (Multiplicative.ofAdd z)) e

/-- Nuclear coset multiplication formula relative to a normalized section `s` of an abelian
nuclear loop extension. -/
theorem nuclear_section_mul_inl_mul {s : Q → L} (hs : IsNormalizedSection p s)
    (x y : Q) (a b : Z) :
    (s x * i (Multiplicative.ofAdd a)) * (s y * i (Multiplicative.ofAdd b)) =
      s (x * y) * i (Multiplicative.ofAdd
        (addSectionFactorSet hnuc.1 hs (x, y) + addNuclearAction hnuc y a + b)) := by
  have hTa : conjInnerPerm (s y) (i (Multiplicative.ofAdd a)) =
      i (Multiplicative.ofAdd (addNuclearAction hnuc y a)) := by
    have h := inl_mul_eq_mul_inl_addNuclearAction hnuc (s y) a
    rw [hs.1 y] at h; exact conjInnerPerm_eq_iff.mpr h.symm
  have h1 := mul_mul_eq_mul_conjInnerPerm_of_mem_nucleus (x := s x) (y := s y)
    (hnuc.inl_mem_nucleus (Multiplicative.ofAdd a))
    (hnuc.inl_mem_nucleus (Multiplicative.ofAdd b))
    (by rw [hTa]; exact hnuc.inl_mem_nucleus _)
  rw [hTa, addSectionFactorSet_spec hnuc.1 hs x y] at h1
  have hr := (mem_nucleus_iff.mp (hnuc.inl_mem_nucleus
    (Multiplicative.ofAdd (addNuclearAction hnuc y a) * Multiplicative.ofAdd b))).2.2
  rw [h1, ← map_mul, hr, ← map_mul, ofAdd_add, ofAdd_add, mul_assoc]
end NuclearAction

/-- Equivalent abelian nuclear extensions induce the exact same quotient action on `Z`. -/
theorem addNuclearAction_eq_of_areEquivalentExtensions {Z L₁ L₂ Q : Type*} [AddCommGroup Z]
    [Loop L₁] [Loop L₂] [Loop Q] {i₁ : Multiplicative Z →* L₁} {p₁ : L₁ →* Q}
    {i₂ : Multiplicative Z →* L₂} {p₂ : L₂ →* Q} (hnuc₁ : IsNuclearExtension i₁ p₁)
    (hnuc₂ : IsNuclearExtension i₂ p₂) (heq : AreEquivalentExtensions i₁ p₁ i₂ p₂) :
    addNuclearAction hnuc₁ = addNuclearAction hnuc₂ := by
  obtain ⟨φ, hφi, hφp⟩ := heq
  refine addNuclearAction_eq_of_conj_eq hnuc₁ fun e z ↦ φ.injective ?_
  rw [map_mul, map_mul, hφi, hφi, ← hφp e]
  exact inl_mul_eq_mul_inl_addNuclearAction hnuc₂ (φ e) z

/-! ### Cartesian Factor-Set Extensions (`Loop.CartesianExt`) -/
/-- A factor set `f : Q × Q → Z` is normalized if `f (1, x) = 0` and `f (x, 1) = 0` for all
`x : Q`. -/
def IsNormalizedFactorSet {Q Z : Type*} [One Q] [Zero Z] (f : Q × Q → Z) : Prop :=
  ∀ x : Q, f (1, x) = 0 ∧ f (x, 1) = 0

@[simp, grind =] theorem isNormalizedFactorSet_iff {Q Z : Type*} [One Q] [Zero Z]
    {f : Q × Q → Z} : IsNormalizedFactorSet f ↔ ∀ x : Q, f (1, x) = 0 ∧ f (x, 1) = 0 := Iff.rfl

theorem isNormalizedFactorSet_addSectionFactorSet {Z L Q : Type*} [AddCommGroup Z] [Loop L]
    [Loop Q] {i : Multiplicative Z →* L} {p : L →* Q} (hext : IsExtension i p)
    {s : Q → L} (hs : IsNormalizedSection p s) :
    IsNormalizedFactorSet (addSectionFactorSet hext hs) :=
  fun x ↦ ⟨addSectionFactorSet_one_left hext hs x, addSectionFactorSet_one_right hext hs x⟩

/-- Underlying carrier `Q ×_{θ, f} Z` of the Cartesian factor-set loop extension associated with
an action `θ : Q → (Z ≃+ Z)` and a factor set `f : Q × Q → Z`. -/
@[ext]
structure CartesianExt {Q Z : Type*} [Add Z] (θ : Q → Z ≃+ Z) (f : Q × Q → Z) where
  /-- Quotient coordinate in `Q`. -/
  fst : Q
  /-- Nuclear fiber coordinate in `Z`. -/
  snd : Z

namespace CartesianExt
section Carrier
variable {Q Z : Type*} [Add Z] {θ : Q → Z ≃+ Z} {f : Q × Q → Z}
/-- Canonical normalized section `q ↦ (q, 0)` into `Loop.CartesianExt θ f`. -/
def sec [Zero Z] (q : Q) : CartesianExt θ f := ⟨q, 0⟩

@[simp, grind =] theorem sec_fst [Zero Z] (q : Q) : (sec (θ := θ) (f := f) q).fst = q := rfl

@[simp, grind =] theorem sec_snd [Zero Z] (q : Q) : (sec (θ := θ) (f := f) q).snd = 0 := rfl

/-- `CartesianExt θ f` is nontrivial whenever `Q` is nontrivial and `Z` is nonempty. -/
instance instNontrivialOfLeft [Nontrivial Q] [Nonempty Z] : Nontrivial (CartesianExt θ f) := by
  obtain ⟨q₁, q₂, hq⟩ := exists_pair_ne Q; obtain ⟨z⟩ := ‹Nonempty Z›
  exact ⟨⟨⟨q₁, z⟩, ⟨q₂, z⟩, fun h ↦ hq (congrArg CartesianExt.fst h)⟩⟩

/-- `CartesianExt θ f` is nontrivial whenever `Q` is nonempty and `Z` is nontrivial. -/
instance instNontrivialOfRight [Nonempty Q] [Nontrivial Z] : Nontrivial (CartesianExt θ f) := by
  obtain ⟨q⟩ := ‹Nonempty Q›; obtain ⟨z₁, z₂, hz⟩ := exists_pair_ne Z
  exact ⟨⟨⟨q, z₁⟩, ⟨q, z₂⟩, fun h ↦ hz (congrArg CartesianExt.snd h)⟩⟩
end Carrier

section LoopStructure
variable {Q Z : Type*} [Loop Q] [AddCommGroup Z] {θ : Q → Z ≃+ Z} {f : Q × Q → Z}
  (hθ : IsRightLoopAction (fun q ↦ (θ q).toAddMonoidHom)) (hf : IsNormalizedFactorSet f)

/-- Explicit loop structure on `Loop.CartesianExt θ f` for any right loop action `θ` and normalized
factor set `f`, with `(a, w) * (b, z) = (a * b, f (a, b) + θ b w + z)` and `1 = (1, 0)`. -/
@[instance_reducible]
def loopOfAction : Loop (CartesianExt θ f) where
  one := ⟨1, 0⟩
  mul x y := ⟨x.fst * y.fst, f (x.fst, y.fst) + θ y.fst x.snd + y.snd⟩
  ldiv x y := let b := Quasigroup.ldiv x.fst y.fst; ⟨b, y.snd - f (x.fst, b) - θ b x.snd⟩
  rdiv x y :=
    let a := Quasigroup.rdiv x.fst y.fst
    ⟨a, (θ y.fst).symm (x.snd - f (a, y.fst) - y.snd)⟩
  one_mul x := CartesianExt.ext (one_mul x.fst) <| by
    change f (1, x.fst) + θ x.fst 0 + x.snd = x.snd
    rw [(hf x.fst).1, map_zero, zero_add, zero_add]
  mul_one x := CartesianExt.ext (mul_one x.fst) <| by
    change f (x.fst, 1) + θ 1 x.snd + 0 = x.snd
    rw [(hf x.fst).2, show θ 1 x.snd = x.snd from hθ.apply_one x.snd, zero_add, add_zero]
  mul_ldiv_cancel x y := CartesianExt.ext (Quasigroup.mul_ldiv_cancel x.fst y.fst) <| by
    change f (x.fst, Quasigroup.ldiv x.fst y.fst) + θ (Quasigroup.ldiv x.fst y.fst) x.snd +
      (y.snd - f (x.fst, Quasigroup.ldiv x.fst y.fst) - θ (Quasigroup.ldiv x.fst y.fst) x.snd) =
      y.snd; abel
  ldiv_mul_cancel x y := CartesianExt.ext (Quasigroup.ldiv_mul_cancel x.fst y.fst) <| by
    change (f (x.fst, y.fst) + θ y.fst x.snd + y.snd) -
      f (x.fst, Quasigroup.ldiv x.fst (x.fst * y.fst)) -
      θ (Quasigroup.ldiv x.fst (x.fst * y.fst)) x.snd = y.snd
    rw [Quasigroup.ldiv_mul_cancel]; abel
  rdiv_mul_cancel x y := CartesianExt.ext (Quasigroup.rdiv_mul_cancel x.fst y.fst) <| by
    change f (Quasigroup.rdiv x.fst y.fst, y.fst) +
      θ y.fst ((θ y.fst).symm (x.snd - f (Quasigroup.rdiv x.fst y.fst, y.fst) - y.snd)) +
      y.snd = x.snd
    rw [AddEquiv.apply_symm_apply]; abel
  mul_rdiv_cancel x y := CartesianExt.ext (Quasigroup.mul_rdiv_cancel x.fst y.fst) <| by
    change (θ y.fst).symm ((f (x.fst, y.fst) + θ y.fst x.snd + y.snd) -
      f (Quasigroup.rdiv (x.fst * y.fst) y.fst, y.fst) - y.snd) = x.snd
    rw [Quasigroup.mul_rdiv_cancel, show f (x.fst, y.fst) + θ y.fst x.snd + y.snd -
      f (x.fst, y.fst) - y.snd = θ y.fst x.snd by abel, AddEquiv.symm_apply_apply]

theorem one_fst : (@One.one _ (loopOfAction hθ hf).toOne).fst = 1 := rfl

theorem one_snd : (@One.one _ (loopOfAction hθ hf).toOne).snd = 0 := rfl

theorem mul_fst (x y : CartesianExt θ f) :
    (@HMul.hMul _ _ _ (@instHMul _ (loopOfAction hθ hf).toMul) x y).fst = x.fst * y.fst := rfl

theorem mul_snd (x y : CartesianExt θ f) :
    (@HMul.hMul _ _ _ (@instHMul _ (loopOfAction hθ hf).toMul) x y).snd =
      f (x.fst, y.fst) + θ y.fst x.snd + y.snd := rfl

/-- Canonical nuclear inclusion `Multiplicative Z →* CartesianExt θ f`. -/
def inl : @MonoidHom (Multiplicative Z) (CartesianExt θ f) _ (loopOfAction hθ hf).toMulOne :=
  let _ : Loop (CartesianExt θ f) := loopOfAction hθ hf
  { toFun := fun k ↦ ⟨1, Multiplicative.toAdd k⟩
    map_one' := rfl
    map_mul' := fun k₁ k₂ ↦ CartesianExt.ext (one_mul (1 : Q)).symm <| by
      change Multiplicative.toAdd (k₁ * k₂) =
        f (1, 1) + θ 1 (Multiplicative.toAdd k₁) + Multiplicative.toAdd k₂
      rw [(hf 1).1, show θ 1 (Multiplicative.toAdd k₁) = Multiplicative.toAdd k₁ from
        hθ.apply_one _, zero_add]; rfl }

/-- Canonical quotient projection `CartesianExt θ f →* Q`. -/
def proj : @MonoidHom (CartesianExt θ f) Q (loopOfAction hθ hf).toMulOne _ :=
  let _ : Loop (CartesianExt θ f) := loopOfAction hθ hf
  { toFun := CartesianExt.fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem inl_apply (k : Multiplicative Z) :
    inl hθ hf k = ⟨1, Multiplicative.toAdd k⟩ := rfl

@[simp, grind =] theorem proj_apply (x : CartesianExt θ f) : proj hθ hf x = x.fst := rfl

/-- `(CartesianExt.inl, CartesianExt.proj)` is a nuclear loop extension. -/
theorem isNuclearExtension :
    @IsNuclearExtension _ _ _ _ (loopOfAction hθ hf) _ (inl hθ hf) (proj hθ hf) := by
  let _ : Loop (CartesianExt θ f) := loopOfAction hθ hf
  have h1 : ∀ z : Z, θ 1 z = z := fun z ↦ hθ.apply_one z
  refine ⟨⟨fun _ _ hk ↦ Multiplicative.toAdd.injective (congrArg CartesianExt.snd hk),
    fun q ↦ ⟨⟨q, 0⟩, rfl⟩, Set.ext fun x ↦ ?_⟩, ?_⟩
  · change x ∈ Set.range (inl hθ hf) ↔ x.fst = 1
    exact ⟨by rintro ⟨k, rfl⟩; rfl, fun hx ↦ ⟨Multiplicative.ofAdd x.snd,
      CartesianExt.ext hx.symm rfl⟩⟩
  · rintro _ ⟨k, rfl⟩; rw [mem_nucleus_iff]
    refine ⟨fun x y ↦ CartesianExt.ext (by simp [mul_fst]) ?_,
      fun x y ↦ CartesianExt.ext (by simp [mul_fst]) ?_,
      fun x y ↦ CartesianExt.ext (by simp [mul_fst]) ?_⟩
    · simp only [mul_fst, mul_snd, inl_apply, one_mul, (hf _).1, zero_add, map_add]
      rw [show θ (x.fst * y.fst) (Multiplicative.toAdd k) =
        θ y.fst (θ x.fst (Multiplicative.toAdd k)) from hθ.apply_mul x.fst y.fst _]; abel
    · simp only [mul_fst, mul_snd, inl_apply, mul_one, one_mul, (hf _).1, (hf _).2, h1, zero_add,
        map_add]; abel
    · simp only [mul_fst, mul_snd, inl_apply, mul_one, (hf _).2, h1, zero_add]; abel

/-- Conjugation identity on `CartesianExt θ f`:
`inl (ofAdd z) * e = e * inl (ofAdd (θ e.fst z))`. -/
theorem inl_mul_eq_mul_inl (e : CartesianExt θ f) (z : Z) :
    @HMul.hMul _ _ _ (@instHMul _ (loopOfAction hθ hf).toMul)
      (inl hθ hf (Multiplicative.ofAdd z)) e =
    @HMul.hMul _ _ _ (@instHMul _ (loopOfAction hθ hf).toMul)
      e (inl hθ hf (Multiplicative.ofAdd (θ (proj hθ hf e) z))) := by
  let _ : Loop (CartesianExt θ f) := loopOfAction hθ hf
  apply CartesianExt.ext
  · change 1 * e.fst = e.fst * 1; rw [one_mul, mul_one]
  · change f (1, e.fst) + θ e.fst z + e.snd = f (e.fst, 1) + θ 1 e.snd + θ e.fst z
    rw [(hf e.fst).1, (hf e.fst).2, show θ 1 e.snd = e.snd from hθ.apply_one e.snd,
      zero_add, zero_add, add_comm]

/-- The nuclear quotient action of `CartesianExt θ f` recovers the prescribed action `θ`. -/
theorem addNuclearAction_eq :
    @addNuclearAction _ _ _ _ (loopOfAction hθ hf) _ _ _ (isNuclearExtension hθ hf) = θ := by
  let _ : Loop (CartesianExt θ f) := loopOfAction hθ hf
  exact addNuclearAction_eq_of_conj_eq (isNuclearExtension hθ hf) (inl_mul_eq_mul_inl hθ hf)

/-- `CartesianExt.sec` is a normalized section of `CartesianExt.proj`. -/
theorem isNormalizedSection_sec :
    @IsNormalizedSection _ _ (loopOfAction hθ hf) _ (proj hθ hf) (sec (θ := θ) (f := f)) :=
  ⟨fun _ ↦ rfl, rfl⟩

/-- The factor set extracted from the canonical section `CartesianExt.sec` recovers `f`. -/
theorem addSectionFactorSet_sec :
    @addSectionFactorSet _ _ _ _ (loopOfAction hθ hf) _ _ _ (isNuclearExtension hθ hf).1 _
      (isNormalizedSection_sec hθ hf) = f := by
  let _ : Loop (CartesianExt θ f) := loopOfAction hθ hf
  funext ⟨x, y⟩; rw [addSectionFactorSet_eq_iff]
  apply CartesianExt.ext
  · change x * y = (x * y) * 1; rw [mul_one]
  · change f (x, y) + θ y 0 + 0 = f (x * y, 1) + θ 1 0 + f (x, y)
    rw [map_zero, map_zero, (hf (x * y)).2, add_zero, add_zero, zero_add, zero_add]

private theorem leftInv_eq (x : CartesianExt θ f) :
    @leftInv _ (loopOfAction hθ hf) x =
      ⟨leftInv x.fst, -θ (leftInv x.fst) (f (leftInv x.fst, x.fst)) -
        θ (leftInv x.fst) x.snd⟩ := by
  let _ : Loop (CartesianExt θ f) := loopOfAction hθ hf
  apply CartesianExt.ext
  · rfl
  · have hsymm : ∀ z : Z, (θ x.fst).symm z = θ (leftInv x.fst) z := fun z ↦
      (θ x.fst).injective <| by
        rw [AddEquiv.apply_symm_apply]
        exact ((hθ.apply_mul (leftInv x.fst) x.fst z).symm.trans
          (by rw [leftInv_mul, hθ.apply_one])).symm
    change (θ x.fst).symm (0 - f (leftInv x.fst, x.fst) - x.snd) =
      -θ (leftInv x.fst) (f (leftInv x.fst, x.fst)) - θ (leftInv x.fst) x.snd
    rw [hsymm, zero_sub, map_sub, map_neg]

private theorem rightInv_eq (x : CartesianExt θ f) :
    @rightInv _ (loopOfAction hθ hf) x =
      ⟨rightInv x.fst, -f (x.fst, rightInv x.fst) - θ (rightInv x.fst) x.snd⟩ := by
  let _ : Loop (CartesianExt θ f) := loopOfAction hθ hf
  apply CartesianExt.ext
  · rfl
  · change 0 - f (x.fst, rightInv x.fst) - θ (rightInv x.fst) x.snd =
      -f (x.fst, rightInv x.fst) - θ (rightInv x.fst) x.snd; rw [zero_sub]

/-- For a commutative quotient `Q` and trivial action `θ`, `CartesianExt θ f` is commutative if
and only if `f` is symmetric. -/
theorem isCommutative_iff (hQ : IsCommutative Q) (hθ_triv : ∀ q z, θ q z = z) :
    @IsCommutative (CartesianExt θ f) (loopOfAction hθ hf) ↔ ∀ x y : Q, f (x, y) = f (y, x) := by
  let _ : Loop (CartesianExt θ f) := loopOfAction hθ hf
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ CartesianExt.ext (hQ x.fst y.fst)
    (by simp only [mul_snd, hθ_triv, h x.fst y.fst]; abel)⟩
  have hxy := congrArg CartesianExt.snd (h ⟨x, 0⟩ ⟨y, 0⟩)
  simp only [mul_snd, hθ_triv, add_zero] at hxy; exact hxy

/-- For a quotient `Q` with two-sided inverses, `CartesianExt θ f` has two-sided inverses if and
only if `f (x, leftInv x) = θ (leftInv x) (f (leftInv x, x))` for all `x : Q`. -/
theorem hasTwoSidedInverses_iff (hQ : HasTwoSidedInverses Q) :
    @HasTwoSidedInverses (CartesianExt θ f) (loopOfAction hθ hf) ↔
      ∀ x : Q, f (x, leftInv x) = θ (leftInv x) (f (leftInv x, x)) := by
  let _ : Loop (CartesianExt θ f) := loopOfAction hθ hf
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := congrArg CartesianExt.snd (h ⟨x, 0⟩)
    rw [leftInv_eq hθ hf, rightInv_eq hθ hf] at hx
    simp only [map_zero, sub_zero, ← hQ x] at hx; exact (neg_inj.mp hx).symm
  · rw [leftInv_eq hθ hf, rightInv_eq hθ hf]
    exact CartesianExt.ext (hQ x.fst) (by rw [← hQ x.fst, h x.fst])

/-- For a quotient `Q` with the left inverse property, `CartesianExt θ f` has the left inverse
property if and only if `f (leftInv x, x * y) + f (x, y) = θ y (f (leftInv x, x))` for all
`x, y : Q`. -/
theorem hasLeftInverseProperty_iff (hQ : HasLeftInverseProperty Q) :
    @HasLeftInverseProperty (CartesianExt θ f) (loopOfAction hθ hf) ↔
      ∀ x y : Q, f (leftInv x, x * y) + f (x, y) = θ y (f (leftInv x, x)) := by
  let _ : Loop (CartesianExt θ f) := loopOfAction hθ hf
  have hθc : ∀ x y : Q, ∀ z : Z, θ (x * y) (θ (leftInv x) z) = θ y z := fun x y z ↦ by
    have hmul : θ (leftInv x * (x * y)) z = θ (x * y) (θ (leftInv x) z) :=
      hθ.apply_mul (leftInv x) (x * y) z
    rw [← hmul, hQ x y]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy := congrArg CartesianExt.snd (h ⟨x, 0⟩ ⟨y, 0⟩)
    rw [leftInv_eq hθ hf] at hxy
    simp only [mul_fst, mul_snd, map_zero, sub_zero, map_neg, hθc, add_zero] at hxy
    exact eq_of_sub_eq_zero (by rw [← hxy]; abel)
  · rw [leftInv_eq hθ hf]; apply CartesianExt.ext (hQ x.fst y.fst)
    simp only [mul_fst, mul_snd, map_sub, map_neg, hθc]
    have hxy := h x.fst y.fst
    calc _ = f (leftInv x.fst, x.fst * y.fst) + f (x.fst, y.fst) -
            θ y.fst (f (leftInv x.fst, x.fst)) + y.snd := by abel
      _ = y.snd := by rw [hxy, sub_self, zero_add]

/-- For a quotient `Q` with the right inverse property, `CartesianExt θ f` has the right inverse
property if and only if `f (y * x, rightInv x) + θ (rightInv x) (f (y, x)) = f (x, rightInv x)`
for all `x, y : Q`. -/
theorem hasRightInverseProperty_iff (hQ : HasRightInverseProperty Q) :
    @HasRightInverseProperty (CartesianExt θ f) (loopOfAction hθ hf) ↔
      ∀ x y : Q, f (y * x, rightInv x) + θ (rightInv x) (f (y, x)) = f (x, rightInv x) := by
  let _ : Loop (CartesianExt θ f) := loopOfAction hθ hf
  have hθc : ∀ x : Q, ∀ z : Z, θ (rightInv x) (θ x z) = z := fun x z ↦ by
    have hmul : θ (x * rightInv x) z = θ (rightInv x) (θ x z) := hθ.apply_mul x (rightInv x) z
    rw [← hmul, mul_rightInv]; exact hθ.apply_one z
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy := congrArg CartesianExt.snd (h ⟨x, 0⟩ ⟨y, 0⟩)
    rw [rightInv_eq hθ hf] at hxy
    simp only [mul_fst, mul_snd, map_zero, sub_zero, add_zero] at hxy
    exact eq_of_sub_eq_zero (by rw [← hxy]; abel)
  · rw [rightInv_eq hθ hf]; apply CartesianExt.ext (hQ x.fst y.fst)
    simp only [mul_fst, mul_snd, map_add, hθc]
    have hxy := h x.fst y.fst
    calc _ = f (y.fst * x.fst, rightInv x.fst) + θ (rightInv x.fst) (f (y.fst, x.fst)) -
            f (x.fst, rightInv x.fst) + y.snd := by abel
      _ = y.snd := by rw [hxy, sub_self, zero_add]

/-- For a quotient `Q` with the inverse property, `CartesianExt θ f` has the inverse property if
and only if `f` satisfies both the left and right inverse factor-set identities. -/
theorem hasInverseProperty_iff (hQ : HasInverseProperty Q) :
    @HasInverseProperty (CartesianExt θ f) (loopOfAction hθ hf) ↔
      (∀ x y : Q, f (leftInv x, x * y) + f (x, y) = θ y (f (leftInv x, x))) ∧
      (∀ x y : Q, f (y * x, rightInv x) + θ (rightInv x) (f (y, x)) = f (x, rightInv x)) := by
  let _ : Loop (CartesianExt θ f) := loopOfAction hθ hf
  rw [Loop.hasInverseProperty_iff, hasLeftInverseProperty_iff hθ hf hQ.1,
    hasRightInverseProperty_iff hθ hf hQ.2]
end LoopStructure
end CartesianExt

/-- Abstract-to-Cartesian equivalence: any abelian nuclear loop extension `L` equipped with a
normalized section `s` is equivalent to `Loop.CartesianExt (addNuclearAction hnuc)
(addSectionFactorSet hnuc.1 hs)` via `(q, z) ↦ s q * i (Multiplicative.ofAdd z)`. -/
theorem areEquivalentExtensions_cartesianExt_of_section {Z L Q : Type*} [AddCommGroup Z]
    [Loop L] [Loop Q] {i : Multiplicative Z →* L} {p : L →* Q}
    (hnuc : IsNuclearExtension i p) {s : Q → L} (hs : IsNormalizedSection p s) :
    @AreEquivalentExtensions _ _ _ _ _ _
      (CartesianExt.loopOfAction (isRightLoopAction_addNuclearAction hnuc)
        (isNormalizedFactorSet_addSectionFactorSet hnuc.1 hs)) _
      i p
      (CartesianExt.inl (isRightLoopAction_addNuclearAction hnuc)
        (isNormalizedFactorSet_addSectionFactorSet hnuc.1 hs))
      (CartesianExt.proj (isRightLoopAction_addNuclearAction hnuc)
        (isNormalizedFactorSet_addSectionFactorSet hnuc.1 hs)) := by
  let hθ := isRightLoopAction_addNuclearAction hnuc
  let hf := isNormalizedFactorSet_addSectionFactorSet hnuc.1 hs
  let _ : Loop (CartesianExt (addNuclearAction hnuc) (addSectionFactorSet hnuc.1 hs)) :=
    CartesianExt.loopOfAction hθ hf
  let φ : CartesianExt (addNuclearAction hnuc) (addSectionFactorSet hnuc.1 hs) →* L :=
    { toFun := fun x ↦ s x.fst * i (Multiplicative.ofAdd x.snd)
      map_one' := by
        change s 1 * i (Multiplicative.ofAdd (0 : Z)) = 1; rw [hs.2, one_mul]; exact map_one i
      map_mul' := fun x y ↦ (nuclear_section_mul_inl_mul hnuc hs x.fst y.fst x.snd y.snd).symm }
  exact (areEquivalentExtensions_of_hom (CartesianExt.isNuclearExtension hθ hf).1 hnuc.1 φ
    (fun k ↦ by change s 1 * i k = i k; rw [hs.2, one_mul])
    (fun x ↦ by
      change p (s x.fst * i (Multiplicative.ofAdd x.snd)) = x.fst
      rw [map_mul, hs.1, hnuc.1.proj_inl, mul_one])).symm

/-! ### Bundled Nuclear Extensions and Equivalence Classes -/
/-- A bundled abelian nuclear loop extension `1 → Multiplicative Z → Carrier → Q → 1` with
prescribed nuclear quotient action `θ : Q → (Z ≃+ Z)`. -/
structure NuclearExtension (Q : Type u) (Z : Type v) [Loop Q] [AddCommGroup Z]
    (θ : Q → Z ≃+ Z) : Type (max u v + 1) where
  /-- Underlying loop carrier of the extension. -/
  Carrier : Type (max u v)
  /-- Loop structure on `Carrier`. -/
  [instLoop : Loop Carrier]
  /-- Canonical nuclear inclusion `Multiplicative Z →* Carrier`. -/
  inl : Multiplicative Z →* Carrier
  /-- Canonical quotient projection `Carrier →* Q`. -/
  proj : Carrier →* Q
  /-- Proof that `(inl, proj)` is a nuclear loop extension. -/
  isNuclear : IsNuclearExtension inl proj
  /-- Compatibility of conjugation in `Carrier` with the prescribed action `θ`. -/
  conj_eq : ∀ (e : Carrier) (z : Z),
    inl (Multiplicative.ofAdd z) * e = e * inl (Multiplicative.ofAdd (θ (proj e) z))

namespace NuclearExtension
attribute [instance] NuclearExtension.instLoop

/-- Equivalence setoid on `Loop.NuclearExtension Q Z θ` induced by `AreEquivalentExtensions`. -/
def equivSetoid (Q : Type u) (Z : Type v) [Loop Q] [AddCommGroup Z] (θ : Q → Z ≃+ Z) :
    Setoid (NuclearExtension Q Z θ) where
  r E₁ E₂ := AreEquivalentExtensions E₁.inl E₁.proj E₂.inl E₂.proj
  iseqv :=
    { refl := fun E ↦ AreEquivalentExtensions.refl E.inl E.proj
      symm := fun h ↦ h.symm
      trans := fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃ }

section Basic
variable {Q : Type u} {Z : Type v} [Loop Q] [AddCommGroup Z] {θ : Q → Z ≃+ Z}
/-- The induced nuclear action of a bundled `NuclearExtension` coincides with `θ`. -/
theorem addNuclearAction_eq (E : NuclearExtension Q Z θ) : addNuclearAction E.isNuclear = θ :=
  addNuclearAction_eq_of_conj_eq E.isNuclear E.conj_eq

/-- Existence of a bundled `NuclearExtension Q Z θ` forces `θ` to be a right loop action. -/
theorem isRightLoopAction (E : NuclearExtension Q Z θ) :
    IsRightLoopAction (fun q ↦ (θ q).toAddMonoidHom) := by
  rw [← E.addNuclearAction_eq]; exact isRightLoopAction_addNuclearAction E.isNuclear

/-- Construct a bundled `Loop.NuclearExtension Q Z θ` from a right loop action `θ` and a
normalized factor set `f : Q × Q → Z`. -/
def ofCartesianExt {f : Q × Q → Z} (hθ : IsRightLoopAction (fun q ↦ (θ q).toAddMonoidHom))
    (hf : IsNormalizedFactorSet f) : NuclearExtension Q Z θ where
  Carrier := CartesianExt θ f
  instLoop := CartesianExt.loopOfAction hθ hf
  inl := CartesianExt.inl hθ hf
  proj := CartesianExt.proj hθ hf
  isNuclear := CartesianExt.isNuclearExtension hθ hf
  conj_eq := CartesianExt.inl_mul_eq_mul_inl hθ hf
end Basic
end NuclearExtension

/-- Equivalence classes of abelian nuclear loop extensions of `Q` by `Z` with action `θ`. -/
def NuclearExtClass (Q : Type u) (Z : Type v) [Loop Q] [AddCommGroup Z]
    (θ : Q → Z ≃+ Z) : Type (max u v + 1) :=
  _root_.Quotient (NuclearExtension.equivSetoid Q Z θ)

namespace NuclearExtClass
variable {Q : Type u} {Z : Type v} [Loop Q] [AddCommGroup Z] {θ : Q → Z ≃+ Z}
/-- Canonical quotient map `NuclearExtension Q Z θ → NuclearExtClass Q Z θ`. -/
def mk (E : NuclearExtension Q Z θ) : NuclearExtClass Q Z θ :=
  _root_.Quotient.mk (NuclearExtension.equivSetoid Q Z θ) E

/-- Equality in `Loop.NuclearExtClass` characterizes equivalence of nuclear extensions. -/
theorem mk_eq_mk_iff {E₁ E₂ : NuclearExtension Q Z θ} :
    mk E₁ = mk E₂ ↔ AreEquivalentExtensions E₁.inl E₁.proj E₂.inl E₂.proj := _root_.Quotient.eq

/-- Induction principle for `Loop.NuclearExtClass`. -/
theorem ind {P : NuclearExtClass Q Z θ → Prop} (h : ∀ E, P (mk E)) (c : NuclearExtClass Q Z θ) :
    P c := _root_.Quotient.ind h c

/-- Every nuclear extension class in `Loop.NuclearExtClass Q Z θ` is represented by a Cartesian
factor-set extension `NuclearExtension.ofCartesianExt`. -/
theorem exists_ofCartesianExt (E : NuclearExtension Q Z θ) :
    ∃ (f : Q × Q → Z) (hf : IsNormalizedFactorSet f),
      mk E = mk (NuclearExtension.ofCartesianExt E.isRightLoopAction hf) := by
  obtain ⟨s, hs⟩ := exists_normalizedSection E.isNuclear.1.surjective
  let f := addSectionFactorSet E.isNuclear.1 hs
  have hf : IsNormalizedFactorSet f := isNormalizedFactorSet_addSectionFactorSet E.isNuclear.1 hs
  refine ⟨f, hf, mk_eq_mk_iff.mpr ?_⟩
  let _ : Loop (CartesianExt θ f) := CartesianExt.loopOfAction E.isRightLoopAction hf
  let φ : CartesianExt θ f →* E.Carrier :=
    { toFun := fun x ↦ s x.fst * E.inl (Multiplicative.ofAdd x.snd)
      map_one' := by
        change s 1 * E.inl (Multiplicative.ofAdd (0 : Z)) = 1
        rw [hs.2, one_mul]; exact map_one E.inl
      map_mul' := fun x y ↦ by
        have hmul := nuclear_section_mul_inl_mul E.isNuclear hs x.fst y.fst x.snd y.snd
        rw [E.addNuclearAction_eq] at hmul; exact hmul.symm }
  exact (areEquivalentExtensions_of_hom
    (NuclearExtension.ofCartesianExt E.isRightLoopAction hf).isNuclear.1 E.isNuclear.1 φ
    (fun k ↦ by change s 1 * E.inl k = E.inl k; rw [hs.2, one_mul])
    (fun x ↦ by
      change E.proj (s x.fst * E.inl (Multiplicative.ofAdd x.snd)) = x.fst
      rw [map_mul, hs.1, E.isNuclear.1.proj_inl, mul_one])).symm
end NuclearExtClass

/-! ### `[Nontrivial]` Positive and Negative Witnesses -/
section Witnesses
/-- Normalized non-associative left Bol factor set on `Multiplicative (ZMod 2 × ZMod 2)` with
values in `ZMod 2`, given by `f ((a, b), (d, e)) = a * b * d`. -/
def bolFactorSet :
    Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) → ZMod 2 :=
  fun xy ↦ (Multiplicative.toAdd xy.1).1 * (Multiplicative.toAdd xy.1).2 *
    (Multiplicative.toAdd xy.2).1

/-- `Loop.bolFactorSet` is normalized. -/
theorem isNormalizedFactorSet_bolFactorSet : IsNormalizedFactorSet bolFactorSet := fun x ↦
  ⟨by change (0 : ZMod 2) * 0 * (Multiplicative.toAdd x).1 = 0; simp,
   by change (Multiplicative.toAdd x).1 * (Multiplicative.toAdd x).2 * (0 : ZMod 2) = 0; simp⟩

/-- Bundled 8-element non-associative central left Bol nuclear extension of
`Multiplicative (ZMod 2 × ZMod 2)` by `ZMod 2`. -/
def bolNuclearExtension :
    NuclearExtension (Multiplicative (ZMod 2 × ZMod 2)) (ZMod 2)
      (trivialRightAction (Multiplicative (ZMod 2 × ZMod 2)) (ZMod 2)) :=
  NuclearExtension.ofCartesianExt
    (isRightLoopAction_trivialRightAction (Multiplicative (ZMod 2 × ZMod 2)) (ZMod 2))
    isNormalizedFactorSet_bolFactorSet

private theorem zmod2_bol_snd : ∀ a b c d e f g i : ZMod 2,
    a * b * (d + (a + g)) + c + (d * e * (a + g) + f + (a * b * g + c + i)) =
      (a + (d + a)) * (b + (e + b)) * g + (a * b * (d + a) + c + (d * e * a + f + c)) + i := by
  decide

/-- The carrier of `Loop.bolNuclearExtension` is a left Bol loop. -/
theorem bolCartesianExt_isLeftBol : IsLeftBol bolNuclearExtension.Carrier := by
  rintro ⟨x, c⟩ ⟨y, f⟩ ⟨z, i⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨⟨d, e⟩, rfl⟩ := Multiplicative.ofAdd.surjective y
  obtain ⟨⟨g, h⟩, rfl⟩ := Multiplicative.ofAdd.surjective z
  apply CartesianExt.ext
  · change Multiplicative.ofAdd (a + (d + (a + g)), b + (e + (b + h))) =
      Multiplicative.ofAdd (a + (d + a) + g, b + (e + b) + h)
    congr 1; apply Prod.ext <;> ring
  · change a * b * (d + (a + g)) + c + (d * e * (a + g) + f + (a * b * g + c + i)) =
      (a + (d + a)) * (b + (e + b)) * g + (a * b * (d + a) + c + (d * e * a + f + c)) + i
    exact zmod2_bol_snd a b c d e f g i

/-- The carrier of `Loop.bolNuclearExtension` is non-associative. -/
theorem bolCartesianExt_not_mul_assoc :
    ¬ ∀ x y z : bolNuclearExtension.Carrier, (x * y) * z = x * (y * z) := by
  intro h
  have h1 := congrArg CartesianExt.snd
    (h ⟨Multiplicative.ofAdd (1, 0), 0⟩ ⟨Multiplicative.ofAdd (0, 1), 0⟩
      ⟨Multiplicative.ofAdd (1, 0), 0⟩)
  change (1 : ZMod 2) = 0 at h1; exact one_ne_zero h1

/-- The carrier of `Loop.bolNuclearExtension` is nontrivial. -/
theorem bolNuclearExtension_nontrivial : Nontrivial bolNuclearExtension.Carrier :=
  CartesianExt.instNontrivialOfRight

/-- Negative witness: there exists a `[Nontrivial]` exact loop extension that is not nuclear,
constructed from the direct product `CommLoop6 × Multiplicative (ZMod 2)`. -/
theorem exists_nonNuclear_extension :
    ∃ (K L Q : Type) (_ : Loop K) (_ : Loop L) (_ : Loop Q) (i : K →* L) (p : L →* Q),
      Nontrivial K ∧ Nontrivial Q ∧ IsExtension i p ∧ ¬ IsNuclearExtension i p := by
  let i : CommLoop6 →* CommLoop6 × Multiplicative (ZMod 2) :=
    { toFun := fun k ↦ (k, 1)
      map_one' := rfl
      map_mul' := fun _ _ ↦ Prod.ext rfl (mul_one (1 : Multiplicative (ZMod 2))).symm }
  let p : CommLoop6 × Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) :=
    { toFun := Prod.snd, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  refine ⟨CommLoop6, CommLoop6 × Multiplicative (ZMod 2), Multiplicative (ZMod 2),
    inferInstance, inferInstance, inferInstance, i, p, inferInstance,
    ⟨⟨1, Multiplicative.ofAdd 1, fun h ↦ one_ne_zero (congrArg Multiplicative.toAdd h).symm⟩⟩,
    ?_, ?_⟩
  · refine ⟨fun _ _ h ↦ congrArg Prod.fst h, fun q ↦ ⟨(1, q), rfl⟩, Set.ext fun x ↦ ?_⟩
    exact ⟨by rintro ⟨k, rfl⟩; rfl, fun hx ↦ ⟨x.1, Prod.ext rfl hx.symm⟩⟩
  · intro hnuc; apply CommLoop6.not_mul_assoc; intro a b c
    exact congrArg Prod.fst ((mem_nucleus_iff.mp (hnuc.inl_mem_nucleus a)).1 (b, 1) (c, 1))
end Witnesses

end Loop
