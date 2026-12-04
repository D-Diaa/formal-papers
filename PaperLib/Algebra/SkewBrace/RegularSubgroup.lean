module

public import PaperLib.Algebra.SkewBrace.Basic
public import PaperLib.GroupTheory.Holomorph.ByottTranslation
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Fin

/-!
# Regular Subgroups, Skew Left Braces on a Fixed Group, and Orbit--Stabilizer Counting

This module develops the Byott--Vendramin correspondence between skew left brace structures on a
fixed ambient multiplicative group $\Gamma$ and regular subgroups of $\mathrm{Sym}(\Gamma)$
normalized by left translations of $\Gamma$, together with the natural action of
$\mathrm{Aut}(\Gamma)$ and the Koch--Truman / Nejabati-Zenouz orbit--stabilizer enumeration formula
filtered by additive isomorphism type:

- The automorphism group instance on `SkewLeftBraceEquiv A A` (`SkewLeftBraceEquiv.instGroup`),
  transport of automorphism groups along brace isomorphisms (`SkewLeftBraceEquiv.congr`), and
  finiteness of `SkewLeftBraceEquiv A B` when `A` is finite (`SkewLeftBraceEquiv.instFinite`).
- **Normalized regular subgroups** (`NormalizedRegularSubgroup Γ`) in `Equiv.Perm Γ`: equivalence
  of pointed regularity at $1$ with full two-point regularity, equivalence of left-translation
  normalization with `Holomorph.leftRegSubgroup Γ ≤ Subgroup.normalizer N`, unique point-evaluation
  elements `NormalizedRegularSubgroup.uniqueElem`, `Nat.card N.subgroup = Nat.card Γ`, and
  finiteness for `[Finite Γ]`.
- **Skew left brace structures on $\Gamma$** (`SkewLeftBraceOnMul Γ`), their type-wrapped carrier
  `SkewLeftBraceOnMul.Brace`, canonical multiplicative isomorphism `SkewLeftBraceOnMul.mulEquiv`,
  finiteness for `[Finite Γ]`, and realization completeness (`SkewLeftBraceOnMul.ofMulEquiv`,
  `SkewLeftBraceOnMul.braceEquivOfMulEquiv`) transporting skew left braces along
  $A \simeq_* \Gamma$.
- The **Byott--Vendramin bijection**
  `normalizedRegularSubgroupEquivSkewLeftBraceOnMul :`
  `NormalizedRegularSubgroup Γ ≃ SkewLeftBraceOnMul Γ`
  and additive-type preservation `Multiplicative B.Brace ≃* N.subgroup`
  (`NormalizedRegularSubgroup.multiplicativeBraceMulEquiv`,
  `SkewLeftBraceOnMul.multiplicativeBraceMulEquiv`).
- The **$\mathrm{Aut}(\Gamma)$-action and orbit--stabilizer counting formula**:
  `SkewLeftBraceOnMul.instMulActionMulAut`, orbit characterization by brace isomorphism
  (`SkewLeftBraceOnMul.mem_orbit_mulAut_iff`), stabilizer identification with brace automorphisms
  (`SkewLeftBraceOnMul.stabilizerMulAutEquiv`), single-orbit cardinality
  `SkewLeftBraceOnMul.card_orbit_mulAut`, and the type-filtered enumeration theorem
  `NormalizedRegularSubgroup.card_subtype_mulEquiv`.
- Canonical trivial (`SkewLeftBraceOnMul.trivial`, `NormalizedRegularSubgroup.leftRegular`) and
  opposite-trivial (`SkewLeftBraceOnMul.oppositeTrivial`, `NormalizedRegularSubgroup.rightRegular`)
  constructions, instantiated as distinct non-isomorphic `[Nontrivial]` witnesses on
  `Equiv.Perm (Fin 3)`.

## Main declarations

- `SkewLeftBraceEquiv.instGroup`, `SkewLeftBraceEquiv.congr`, `SkewLeftBraceEquiv.instFinite`:
  automorphism group structure, conjugation transport, and finiteness for skew left brace
  isomorphisms.
- `NormalizedRegularSubgroup`, `NormalizedRegularSubgroup.forall_existsUnique_apply_one_iff`,
  `NormalizedRegularSubgroup.forall_mulLeft_conj_mem_iff`,
  `NormalizedRegularSubgroup.existsUnique_apply`, `NormalizedRegularSubgroup.uniqueElem`,
  `NormalizedRegularSubgroup.equivGroup`, `NormalizedRegularSubgroup.card_subgroup`,
  `NormalizedRegularSubgroup.instFinite`: normalized regular subgroups of `Equiv.Perm Γ`.
- `SkewLeftBraceOnMul`, `SkewLeftBraceOnMul.ext`, `SkewLeftBraceOnMul.instFinite`,
  `SkewLeftBraceOnMul.Brace`, `SkewLeftBraceOnMul.mulEquiv`, `SkewLeftBraceOnMul.ofMulEquiv`,
  `SkewLeftBraceOnMul.braceEquivOfMulEquiv`: skew left brace structures on an ambient group $\Gamma$
  and realization completeness.
- `NormalizedRegularSubgroup.toSkewLeftBraceOnMul`, `SkewLeftBraceOnMul.addLeftPerm`,
  `SkewLeftBraceOnMul.addLeftPermHom`, `SkewLeftBraceOnMul.toNormalizedRegularSubgroup`,
  `normalizedRegularSubgroupEquivSkewLeftBraceOnMul`,
  `NormalizedRegularSubgroup.multiplicativeBraceMulEquiv`,
  `SkewLeftBraceOnMul.multiplicativeBraceMulEquiv`: the Byott--Vendramin bijection and additive-type
  isomorphism.
- `SkewLeftBraceOnMul.instMulActionMulAut`, `SkewLeftBraceOnMul.smulBraceEquiv`,
  `SkewLeftBraceOnMul.multiplicativeSmulBraceMulEquiv`, `SkewLeftBraceOnMul.mulAutOfBraceEquiv`,
  `SkewLeftBraceOnMul.mem_orbit_mulAut_iff`, `SkewLeftBraceOnMul.stabilizerMulAutEquiv`,
  `SkewLeftBraceOnMul.card_aut_dvd_card_mulAut`, `SkewLeftBraceOnMul.card_orbit_mulAut`,
  `SkewLeftBraceOnMul.card_subtype_mulEquiv`,
  `NormalizedRegularSubgroup.card_subtype_mulEquiv`: $\mathrm{Aut}(\Gamma)$-orbits, stabilizers,
  and the type-filtered enumeration formula.
- `SkewLeftBraceOnMul.trivial`, `SkewLeftBraceOnMul.oppositeTrivial`,
  `NormalizedRegularSubgroup.leftRegular`, `NormalizedRegularSubgroup.rightRegular`,
  `NormalizedRegularSubgroup.leftRegularMulEquiv`,
  `NormalizedRegularSubgroup.rightRegularMulEquiv`,
  `NormalizedRegularSubgroup.instNontrivialPermFin3`, `SkewLeftBraceOnMul.instNontrivialPermFin3`,
  `NormalizedRegularSubgroup.leftRegular_ne_rightRegular_perm_fin3`,
  `SkewLeftBraceOnMul.isEmpty_skewLeftBraceEquiv_trivial_oppositeTrivial_perm_fin3`,
  `SkewLeftBraceOnMul.perm_fin3_regular_subgroup_separation_witness`: canonical left and right
  regular subgroups and nontrivial separation witnesses on `Equiv.Perm (Fin 3)`.
-/

@[expose] public section

open scoped BigOperators
open PaperLib (SkewLeftBraceEquiv)

section SkewLeftBraceAut

namespace SkewLeftBraceEquiv

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- Automorphism group structure on `SkewLeftBraceEquiv A A` under function composition
`(e₁ * e₂) a = e₁ (e₂ a)`, with identity `SkewLeftBraceEquiv.refl A` and inverse
`SkewLeftBraceEquiv.symm`. -/
instance instGroup : Group (SkewLeftBraceEquiv A A) where
  one := PaperLib.SkewLeftBraceEquiv.refl A
  mul e₁ e₂ := e₂.trans e₁
  inv := PaperLib.SkewLeftBraceEquiv.symm
  mul_assoc _ _ _ := PaperLib.SkewLeftBraceEquiv.ext fun _ ↦ rfl
  one_mul _ := PaperLib.SkewLeftBraceEquiv.ext fun _ ↦ rfl
  mul_one _ := PaperLib.SkewLeftBraceEquiv.ext fun _ ↦ rfl
  inv_mul_cancel e := PaperLib.SkewLeftBraceEquiv.ext e.symm_apply_apply

@[simp, grind =]
theorem one_apply (a : A) : (1 : SkewLeftBraceEquiv A A) a = a := rfl

@[simp, grind =]
theorem mul_apply (e₁ e₂ : SkewLeftBraceEquiv A A) (a : A) : (e₁ * e₂) a = e₁ (e₂ a) := rfl

@[simp, grind =]
theorem inv_apply (e : SkewLeftBraceEquiv A A) (a : A) : e⁻¹ a = e.symm a := rfl

/-- Conjugation by a skew left brace isomorphism `e : SkewLeftBraceEquiv A B` induces a group
isomorphism between the brace automorphism groups of `A` and `B`. -/
def congr (e : SkewLeftBraceEquiv A B) : SkewLeftBraceEquiv A A ≃* SkewLeftBraceEquiv B B where
  toFun α := e.symm.trans (α.trans e)
  invFun β := e.trans (β.trans e.symm)
  left_inv α := PaperLib.SkewLeftBraceEquiv.ext fun a ↦ by simp
  right_inv β := PaperLib.SkewLeftBraceEquiv.ext fun b ↦ by simp
  map_mul' α₁ α₂ := PaperLib.SkewLeftBraceEquiv.ext fun b ↦ by simp

/-- Definitional unfolding of `SkewLeftBraceEquiv.congr`. -/
theorem congr_def (e : SkewLeftBraceEquiv A B) (α : SkewLeftBraceEquiv A A) :
    congr e α = e.symm.trans (α.trans e) := rfl

@[simp, grind =]
theorem congr_apply (e : SkewLeftBraceEquiv A B) (α : SkewLeftBraceEquiv A A) (b : B) :
    congr e α b = e (α (e.symm b)) := rfl

@[simp, grind =]
theorem congr_symm_apply (e : SkewLeftBraceEquiv A B) (β : SkewLeftBraceEquiv B B) (a : A) :
    (congr e).symm β a = e.symm (β (e a)) := rfl

/-- When `A` is finite, the type of skew left brace isomorphisms `SkewLeftBraceEquiv A B` is
finite. -/
instance instFinite [Finite A] : Finite (SkewLeftBraceEquiv A B) := by
  by_cases h : Nonempty (SkewLeftBraceEquiv A B)
  · rcases h with ⟨e₀⟩
    have : Finite B := Finite.of_equiv A e₀.toAddEquiv.toEquiv
    exact Finite.of_injective (fun e : SkewLeftBraceEquiv A B ↦ (e : A → B)) DFunLike.coe_injective
  · have : IsEmpty (SkewLeftBraceEquiv A B) := not_nonempty_iff.mp h
    infer_instance

end SkewLeftBraceEquiv

end SkewLeftBraceAut

section NormalizedRegularSubgroup

/-- A **normalized regular subgroup** on an ambient multiplicative group $\Gamma$ is a subgroup
$N \le \mathrm{Sym}(\Gamma)$ that acts regularly on $\Gamma$ (uniquely determined at $1 \in \Gamma$)
and is normalized in $\mathrm{Sym}(\Gamma)$ by left multiplications `Equiv.mulLeft g` ($g \in
\Gamma$). -/
structure NormalizedRegularSubgroup (Γ : Type*) [Group Γ] where
  /-- Underlying subgroup of `Equiv.Perm Γ`. -/
  subgroup : Subgroup (Equiv.Perm Γ)
  /-- Pointed regularity at $1 \in \Gamma$: for every $y \in \Gamma$ there exists a unique
  $\eta \in N$ satisfying $\eta(1) = y$. -/
  existsUnique_apply_one : ∀ y : Γ, ∃! η : subgroup, (η : Equiv.Perm Γ) 1 = y
  /-- Normalization by left translations of $\Gamma$ in `Equiv.Perm Γ`. -/
  mulLeft_conj_mem : ∀ (g : Γ) {η : Equiv.Perm Γ},
    η ∈ subgroup → Equiv.mulLeft g * η * (Equiv.mulLeft g)⁻¹ ∈ subgroup

namespace NormalizedRegularSubgroup

variable {Γ : Type*} [Group Γ]

/-- For any subgroup $H \le \mathrm{Sym}(\Gamma)$, pointed regularity at $1 \in \Gamma$ is
equivalent to full two-point regularity $\forall x, y \in \Gamma,\; \exists! \eta \in H,\;
\eta(x) = y$. -/
theorem forall_existsUnique_apply_one_iff (H : Subgroup (Equiv.Perm Γ)) :
    (∀ y : Γ, ∃! η : H, (η : Equiv.Perm Γ) 1 = y) ↔
      ∀ x y : Γ, ∃! η : H, (η : Equiv.Perm Γ) x = y := by
  refine ⟨fun h1 x y ↦ ?_, fun h y ↦ h 1 y⟩
  rcases h1 x with ⟨ηx, hηx, hηx_uniq⟩
  rcases h1 y with ⟨ηy, hηy, hηy_uniq⟩
  refine ⟨ηy * ηx⁻¹, ?_, ?_⟩
  · have hinv : ((ηx⁻¹ : H) : Equiv.Perm Γ) x = 1 := by
      simpa [Equiv.Perm.inv_def] using congrArg (ηx : Equiv.Perm Γ).symm hηx.symm
    change (ηy : Equiv.Perm Γ) (((ηx⁻¹ : H) : Equiv.Perm Γ) x) = y
    rw [hinv, hηy]
  · intro τ hτ
    have hτx : ((τ * ηx : H) : Equiv.Perm Γ) 1 = y := by
      change (τ : Equiv.Perm Γ) ((ηx : Equiv.Perm Γ) 1) = y
      rw [hηx, hτ]
    have heq : τ * ηx = ηy := hηy_uniq (τ * ηx) hτx
    exact eq_mul_inv_of_mul_eq heq

/-- For any subgroup $H \le \mathrm{Sym}(\Gamma)$, closure under conjugation by left translations
`Equiv.mulLeft g` ($g \in \Gamma$) is equivalent to `Holomorph.leftRegSubgroup Γ` being contained in
the normalizer of $H$ in `Equiv.Perm Γ`. -/
theorem forall_mulLeft_conj_mem_iff (H : Subgroup (Equiv.Perm Γ)) :
    (∀ (g : Γ) {η : Equiv.Perm Γ},
      η ∈ H → Equiv.mulLeft g * η * (Equiv.mulLeft g)⁻¹ ∈ H) ↔
      Holomorph.leftRegSubgroup Γ ≤ Subgroup.normalizer (H : Set (Equiv.Perm Γ)) := by
  constructor
  · intro h π hπ
    rcases (Holomorph.mem_leftRegSubgroup_iff π).mp hπ with ⟨g, rfl⟩
    rw [Subgroup.mem_normalizer_iff]
    intro η
    refine ⟨fun hη ↦ h g hη, fun hconj ↦ ?_⟩
    have hback := h g⁻¹ hconj
    have hcancel :
        Equiv.mulLeft g⁻¹ * (Equiv.mulLeft g * η * (Equiv.mulLeft g)⁻¹) *
          (Equiv.mulLeft g⁻¹)⁻¹ = η := by
      ext x
      simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    rwa [hcancel] at hback
  · intro hle g η hη
    have hmem : Equiv.mulLeft g ∈ Subgroup.normalizer (H : Set (Equiv.Perm Γ)) :=
      hle ((Holomorph.mem_leftRegSubgroup_iff _).mpr ⟨g, rfl⟩)
    exact (Subgroup.mem_normalizer_iff.mp hmem η).mp hη

/-- `SetLike` instance viewing a `NormalizedRegularSubgroup Γ` as a subset of `Equiv.Perm Γ`. -/
instance instSetLike : SetLike (NormalizedRegularSubgroup Γ) (Equiv.Perm Γ) where
  coe N := N.subgroup
  coe_injective N₁ N₂ h := by
    cases N₁
    cases N₂
    congr
    exact SetLike.coe_injective h

/-- `SubgroupClass` instance on `NormalizedRegularSubgroup Γ`. -/
instance instSubgroupClass : SubgroupClass (NormalizedRegularSubgroup Γ) (Equiv.Perm Γ) where
  mul_mem {N} := N.subgroup.mul_mem
  one_mem N := N.subgroup.one_mem
  inv_mem {N} := N.subgroup.inv_mem

/-- Two normalized regular subgroups are equal if and only if they contain the same permutations. -/
@[ext]
theorem ext {N₁ N₂ : NormalizedRegularSubgroup Γ}
    (h : ∀ η : Equiv.Perm Γ, η ∈ N₁ ↔ η ∈ N₂) : N₁ = N₂ :=
  SetLike.ext h

@[simp]
theorem mem_subgroup (N : NormalizedRegularSubgroup Γ) {η : Equiv.Perm Γ} :
    η ∈ N.subgroup ↔ η ∈ N := Iff.rfl

@[simp]
theorem coe_subgroup (N : NormalizedRegularSubgroup Γ) :
    (N.subgroup : Set (Equiv.Perm Γ)) = (N : Set (Equiv.Perm Γ)) := rfl

/-- The projection `NormalizedRegularSubgroup.subgroup` is injective. -/
theorem subgroup_injective :
    Function.Injective (subgroup : NormalizedRegularSubgroup Γ → Subgroup (Equiv.Perm Γ)) :=
  fun _ _ h ↦ ext fun η ↦ SetLike.ext_iff.mp h η

/-- Full two-point regularity of any `NormalizedRegularSubgroup Γ`. -/
theorem existsUnique_apply (N : NormalizedRegularSubgroup Γ) (x y : Γ) :
    ∃! η : N.subgroup, (η : Equiv.Perm Γ) x = y :=
  (forall_existsUnique_apply_one_iff N.subgroup).mp N.existsUnique_apply_one x y

/-- Every normalized regular subgroup contains `Holomorph.leftRegSubgroup Γ` in its normalizer. -/
theorem leftRegSubgroup_le_normalizer (N : NormalizedRegularSubgroup Γ) :
    Holomorph.leftRegSubgroup Γ ≤ Subgroup.normalizer (N.subgroup : Set (Equiv.Perm Γ)) :=
  (forall_mulLeft_conj_mem_iff N.subgroup).mp N.mulLeft_conj_mem

/-- Every `NormalizedRegularSubgroup Γ` satisfies `Holomorph.IsRegularPermSubgroup`. -/
theorem isRegularPermSubgroup (N : NormalizedRegularSubgroup Γ) :
    Holomorph.IsRegularPermSubgroup N.subgroup := by
  rw [Holomorph.isRegularPermSubgroup_def]
  exact (forall_existsUnique_apply_one_iff N.subgroup).mp N.existsUnique_apply_one

/-- Characterization of membership in `Holomorph.hopfGaloisSubgroups Γ M` via
`NormalizedRegularSubgroup Γ`. -/
theorem mem_hopfGaloisSubgroups_iff {M : Type*} [Group M]
    (H : Subgroup (Equiv.Perm Γ)) :
    H ∈ Holomorph.hopfGaloisSubgroups Γ M ↔
      ∃ N : NormalizedRegularSubgroup Γ, N.subgroup = H ∧ Nonempty (M ≃* N.subgroup) := by
  rw [Holomorph.mem_hopfGaloisSubgroups_iff, Holomorph.isRegularPermSubgroup_def]
  refine ⟨fun ⟨hreg, hnorm, hiso⟩ ↦
    ⟨⟨H, (forall_existsUnique_apply_one_iff H).mpr hreg,
      (forall_mulLeft_conj_mem_iff H).mpr hnorm⟩, rfl, hiso⟩, ?_⟩
  rintro ⟨N, rfl, hiso⟩
  exact ⟨(Holomorph.isRegularPermSubgroup_def N.subgroup).mp N.isRegularPermSubgroup,
    N.leftRegSubgroup_le_normalizer, hiso⟩

/-- The unique element $\eta \in N.\mathrm{subgroup}$ sending $1 \in \Gamma$ to $a \in \Gamma$. -/
noncomputable def uniqueElem (N : NormalizedRegularSubgroup Γ) (a : Γ) : N.subgroup :=
  (N.existsUnique_apply_one a).choose

/-- Definitional unfolding of `NormalizedRegularSubgroup.uniqueElem`. -/
theorem uniqueElem_def (N : NormalizedRegularSubgroup Γ) (a : Γ) :
    N.uniqueElem a = (N.existsUnique_apply_one a).choose := rfl

@[simp, grind =]
theorem uniqueElem_apply_one (N : NormalizedRegularSubgroup Γ) (a : Γ) :
    (N.uniqueElem a : Equiv.Perm Γ) 1 = a :=
  (N.existsUnique_apply_one a).choose_spec.1

@[simp]
theorem uniqueElem_eq_iff {N : NormalizedRegularSubgroup Γ} {a : Γ} {η : N.subgroup} :
    N.uniqueElem a = η ↔ (η : Equiv.Perm Γ) 1 = a := by
  constructor
  · rintro rfl
    exact N.uniqueElem_apply_one a
  · intro h
    exact ((N.existsUnique_apply_one a).choose_spec.2 η h).symm

@[simp, grind =]
theorem uniqueElem_coe_apply_one (N : NormalizedRegularSubgroup Γ) (η : N.subgroup) :
    N.uniqueElem ((η : Equiv.Perm Γ) 1) = η :=
  uniqueElem_eq_iff.mpr rfl

@[simp, grind =]
theorem uniqueElem_one (N : NormalizedRegularSubgroup Γ) : N.uniqueElem 1 = 1 :=
  uniqueElem_eq_iff.mpr rfl

/-- Composition law for `uniqueElem`: the product `N.uniqueElem a * N.uniqueElem b` is
`N.uniqueElem ((N.uniqueElem a) b)`. -/
theorem uniqueElem_mul_eq (N : NormalizedRegularSubgroup Γ) (a b : Γ) :
    N.uniqueElem a * N.uniqueElem b = N.uniqueElem ((N.uniqueElem a : Equiv.Perm Γ) b) := by
  symm
  rw [uniqueElem_eq_iff]
  change (N.uniqueElem a : Equiv.Perm Γ) ((N.uniqueElem b : Equiv.Perm Γ) 1) = _
  rw [uniqueElem_apply_one]

/-- Pointed evaluation at $1 \in \Gamma$ gives a bijection between `N.subgroup` and $\Gamma$ with
inverse `N.uniqueElem`. -/
noncomputable def equivGroup (N : NormalizedRegularSubgroup Γ) : N.subgroup ≃ Γ where
  toFun η := (η : Equiv.Perm Γ) 1
  invFun := N.uniqueElem
  left_inv := N.uniqueElem_coe_apply_one
  right_inv := N.uniqueElem_apply_one

/-- Definitional unfolding of `NormalizedRegularSubgroup.equivGroup`. -/
theorem equivGroup_def (N : NormalizedRegularSubgroup Γ) :
    N.equivGroup =
      { toFun := fun η ↦ (η : Equiv.Perm Γ) 1
        invFun := N.uniqueElem
        left_inv := N.uniqueElem_coe_apply_one
        right_inv := N.uniqueElem_apply_one } := rfl

@[simp, grind =]
theorem equivGroup_apply (N : NormalizedRegularSubgroup Γ) (η : N.subgroup) :
    N.equivGroup η = (η : Equiv.Perm Γ) 1 := rfl

@[simp, grind =]
theorem equivGroup_symm_apply (N : NormalizedRegularSubgroup Γ) (a : Γ) :
    N.equivGroup.symm a = N.uniqueElem a := rfl

/-- Natural cardinality of the carrier subtype `↥N` of a normalized regular subgroup equals
`Nat.card Γ`. -/
@[simp, grind =]
theorem card_coe (N : NormalizedRegularSubgroup Γ) :
    Nat.card N = Nat.card Γ :=
  Nat.card_congr N.equivGroup

/-- Natural cardinality of `N.subgroup` equals `Nat.card Γ`. -/
@[grind =]
theorem card_subgroup (N : NormalizedRegularSubgroup Γ) :
    Nat.card N.subgroup = Nat.card Γ :=
  Nat.card_congr N.equivGroup

/-- When $\Gamma$ is finite, `NormalizedRegularSubgroup Γ` is finite. -/
instance instFinite [Finite Γ] : Finite (NormalizedRegularSubgroup Γ) :=
  Finite.of_injective (fun N : NormalizedRegularSubgroup Γ ↦ (N : Set (Equiv.Perm Γ)))
    SetLike.coe_injective

end NormalizedRegularSubgroup

end NormalizedRegularSubgroup

section SkewLeftBraceOnMul

/-- A **skew left brace structure on an ambient multiplicative group** $\Gamma$ packages an additive
group operation `add` (with additive identity $1 \in \Gamma$ and additive inverse `neg`) satisfying
the skew left distributivity law $a \cdot (b + c) = (a \cdot b - a) + a \cdot c$ with respect to the
given multiplication of $\Gamma$. -/
structure SkewLeftBraceOnMul (Γ : Type*) [Group Γ] where
  /-- Additive binary operation on $\Gamma$. -/
  add : Γ → Γ → Γ
  /-- Additive inverse map on $\Gamma$ with respect to `add` and neutral element $1 \in \Gamma$. -/
  neg : Γ → Γ
  /-- Associativity of `add`. -/
  add_assoc : ∀ a b c : Γ, add (add a b) c = add a (add b c)
  /-- Left additive identity law at $1 \in \Gamma$. -/
  one_add : ∀ a : Γ, add 1 a = a
  /-- Right additive identity law at $1 \in \Gamma$. -/
  add_one : ∀ a : Γ, add a 1 = a
  /-- Left additive inverse law `add (neg a) a = 1`. -/
  neg_add_cancel : ∀ a : Γ, add (neg a) a = 1
  /-- Skew left distributivity of the ambient multiplication over `add`. -/
  mul_add : ∀ a b c : Γ, a * add b c = add (add (a * b) (neg a)) (a * c)

namespace SkewLeftBraceOnMul

variable {Γ : Type*} [Group Γ]

/-- Right additive inverse law `B.add a (B.neg a) = 1`. -/
@[simp, grind =]
theorem add_neg_cancel (B : SkewLeftBraceOnMul Γ) (a : Γ) : B.add a (B.neg a) = 1 := by
  calc
    B.add a (B.neg a)
      = B.add 1 (B.add a (B.neg a)) := (B.one_add _).symm
    _ = B.add (B.add (B.neg (B.neg a)) (B.neg a)) (B.add a (B.neg a)) := by
          rw [B.neg_add_cancel (B.neg a)]
    _ = B.add (B.neg (B.neg a)) (B.add (B.add (B.neg a) a) (B.neg a)) := by
          rw [B.add_assoc, ← B.add_assoc (B.neg a) a (B.neg a)]
    _ = B.add (B.neg (B.neg a)) (B.neg a) := by rw [B.neg_add_cancel a, B.one_add]
    _ = 1 := B.neg_add_cancel (B.neg a)

/-- Two `SkewLeftBraceOnMul Γ` structures coincide as soon as their `add` operations agree
pointwise;
the additive inverse `neg` is uniquely determined by `add`. -/
@[ext]
theorem ext {B₁ B₂ : SkewLeftBraceOnMul Γ} (h : ∀ x y : Γ, B₁.add x y = B₂.add x y) :
    B₁ = B₂ := by
  have hadd : B₁.add = B₂.add := funext fun x ↦ funext fun y ↦ h x y
  have hneg : B₁.neg = B₂.neg := funext fun a ↦ by
    calc
      B₁.neg a = B₁.add (B₁.neg a) 1 := (B₁.add_one _).symm
      _ = B₁.add (B₁.neg a) (B₂.add a (B₂.neg a)) := by rw [B₂.add_neg_cancel a]
      _ = B₁.add (B₁.neg a) (B₁.add a (B₂.neg a)) := by rw [h a (B₂.neg a)]
      _ = B₁.add (B₁.add (B₁.neg a) a) (B₂.neg a) := (B₁.add_assoc _ _ _).symm
      _ = B₂.neg a := by rw [B₁.neg_add_cancel a, B₁.one_add]
  cases B₁
  cases B₂
  congr

/-- Extracting the `add` operation from `SkewLeftBraceOnMul Γ` is injective. -/
theorem add_injective : Function.Injective (SkewLeftBraceOnMul.add (Γ := Γ)) :=
  fun _ _ h ↦ ext fun x y ↦ congr_fun (congr_fun h x) y

/-- When $\Gamma$ is finite, `SkewLeftBraceOnMul Γ` is finite. -/
instance instFinite [Finite Γ] : Finite (SkewLeftBraceOnMul Γ) :=
  Finite.of_injective (SkewLeftBraceOnMul.add (Γ := Γ)) add_injective

/-- Type wrapper equipping $\Gamma$ with the `SkewLeftBrace` instance determined by
`B : SkewLeftBraceOnMul Γ`, keeping the ambient group multiplication of $\Gamma$ and using
`B.add` for
addition. -/
@[ext]
structure Brace (B : SkewLeftBraceOnMul Γ) where
  /-- Wrap an element of $\Gamma$ into `B.Brace`. -/
  ofMul ::
  /-- Extract the underlying element of $\Gamma$ from `B.Brace`. -/
  toMul : Γ

namespace Brace

/-- Additive zero `ofMul 1` on `B.Brace`. -/
instance instZero (B : SkewLeftBraceOnMul Γ) : Zero B.Brace := ⟨ofMul 1⟩

/-- Addition `ofMul (B.add x.toMul y.toMul)` on `B.Brace`. -/
instance instAdd (B : SkewLeftBraceOnMul Γ) : Add B.Brace :=
  ⟨fun x y ↦ ofMul (B.add x.toMul y.toMul)⟩

/-- Additive negation `ofMul (B.neg x.toMul)` on `B.Brace`. -/
instance instNeg (B : SkewLeftBraceOnMul Γ) : Neg B.Brace :=
  ⟨fun x ↦ ofMul (B.neg x.toMul)⟩

/-- Additive group instance on `B.Brace` given by `B.add`, `B.neg`, and zero `ofMul 1`. -/
instance instAddGroup (B : SkewLeftBraceOnMul Γ) : AddGroup B.Brace where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := Brace.ext (B.add_assoc x.toMul y.toMul z.toMul)
  zero_add x := Brace.ext (B.one_add x.toMul)
  add_zero x := Brace.ext (B.add_one x.toMul)
  neg_add_cancel x := Brace.ext (B.neg_add_cancel x.toMul)

/-- Multiplicative group instance on `B.Brace` inherited directly from $\Gamma$. -/
instance instGroup (B : SkewLeftBraceOnMul Γ) : Group B.Brace where
  one := ofMul 1
  mul x y := ofMul (x.toMul * y.toMul)
  inv x := ofMul x.toMul⁻¹
  mul_assoc x y z := Brace.ext (mul_assoc x.toMul y.toMul z.toMul)
  one_mul x := Brace.ext (one_mul x.toMul)
  mul_one x := Brace.ext (mul_one x.toMul)
  inv_mul_cancel x := Brace.ext (inv_mul_cancel x.toMul)

@[simp, grind =]
theorem toMul_zero (B : SkewLeftBraceOnMul Γ) : (0 : B.Brace).toMul = 1 := rfl

@[grind =]
theorem toMul_one (B : SkewLeftBraceOnMul Γ) : (1 : B.Brace).toMul = 1 := rfl

@[simp, grind =]
theorem toMul_add {B : SkewLeftBraceOnMul Γ} (x y : B.Brace) :
    (x + y).toMul = B.add x.toMul y.toMul := rfl

@[simp, grind =]
theorem toMul_neg {B : SkewLeftBraceOnMul Γ} (x : B.Brace) :
    (-x).toMul = B.neg x.toMul := rfl

@[simp, grind =]
theorem toMul_sub {B : SkewLeftBraceOnMul Γ} (x y : B.Brace) :
    (x - y).toMul = B.add x.toMul (B.neg y.toMul) := rfl

@[simp, grind =]
theorem toMul_mul {B : SkewLeftBraceOnMul Γ} (x y : B.Brace) :
    (x * y).toMul = x.toMul * y.toMul := rfl

@[simp, grind =]
theorem toMul_inv {B : SkewLeftBraceOnMul Γ} (x : B.Brace) :
    x⁻¹.toMul = x.toMul⁻¹ := rfl

@[simp, grind =]
theorem ofMul_toMul {B : SkewLeftBraceOnMul Γ} (x : B.Brace) : ofMul x.toMul = x := rfl

/-- Canonical `SkewLeftBrace` instance on `B.Brace`. -/
instance instSkewLeftBrace (B : SkewLeftBraceOnMul Γ) : SkewLeftBrace B.Brace where
  mul_add x y z := Brace.ext (B.mul_add x.toMul y.toMul z.toMul)

/-- `B.Brace` is finite whenever $\Gamma$ is finite. -/
instance instFinite (B : SkewLeftBraceOnMul Γ) [Finite Γ] : Finite B.Brace :=
  Finite.of_equiv Γ ⟨ofMul, toMul, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `B.Brace` carries a `Fintype` structure whenever $\Gamma$ does. -/
instance instFintype (B : SkewLeftBraceOnMul Γ) [Fintype Γ] : Fintype B.Brace :=
  Fintype.ofEquiv Γ ⟨ofMul, toMul, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `B.Brace` is nontrivial whenever $\Gamma$ is nontrivial. -/
instance instNontrivial (B : SkewLeftBraceOnMul Γ) [Nontrivial Γ] : Nontrivial B.Brace :=
  Function.Injective.nontrivial (f := (ofMul : Γ → B.Brace)) fun _ _ h ↦ congrArg toMul h

end Brace

/-- Canonical multiplicative group isomorphism `B.Brace ≃* Γ` given by `Brace.toMul`. -/
def mulEquiv (B : SkewLeftBraceOnMul Γ) : B.Brace ≃* Γ where
  toFun := Brace.toMul
  invFun := Brace.ofMul
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `SkewLeftBraceOnMul.mulEquiv`. -/
theorem mulEquiv_def (B : SkewLeftBraceOnMul Γ) :
    B.mulEquiv =
      { toFun := Brace.toMul
        invFun := Brace.ofMul
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem mulEquiv_apply (B : SkewLeftBraceOnMul Γ) (x : B.Brace) : B.mulEquiv x = x.toMul := rfl

@[simp, grind =]
theorem mulEquiv_symm_apply (B : SkewLeftBraceOnMul Γ) (g : Γ) :
    B.mulEquiv.symm g = Brace.ofMul g := rfl

/-- **Realization completeness**: transport any skew left brace $A$ along a multiplicative group
isomorphism $e : A \simeq_* \Gamma$ to a `SkewLeftBraceOnMul Γ` structure. -/
def ofMulEquiv {A : Type*} [SkewLeftBrace A] (e : A ≃* Γ) : SkewLeftBraceOnMul Γ where
  add x y := e (e.symm x + e.symm y)
  neg x := e (-e.symm x)
  add_assoc x y z := by simp [_root_.add_assoc]
  one_add x := by simp [map_one, SkewLeftBrace.one_eq_zero]
  add_one x := by simp [map_one, SkewLeftBrace.one_eq_zero]
  neg_add_cancel x := by
    rw [e.symm_apply_apply, _root_.neg_add_cancel, ← SkewLeftBrace.one_eq_zero, map_one]
  mul_add a b c := by
    calc
      a * e (e.symm b + e.symm c)
        = e (e.symm a) * e (e.symm b + e.symm c) := by rw [e.apply_symm_apply]
      _ = e (e.symm a * (e.symm b + e.symm c)) := (map_mul e _ _).symm
      _ = e (e.symm a * e.symm b - e.symm a + e.symm a * e.symm c) := by
            rw [SkewLeftBrace.mul_add]
      _ = e (e.symm (e (e.symm (a * b) + e.symm (e (-e.symm a)))) + e.symm (a * c)) := by
            simp [sub_eq_add_neg, map_mul]

/-- Definitional unfolding of `SkewLeftBraceOnMul.ofMulEquiv`. -/
theorem ofMulEquiv_def {A : Type*} [SkewLeftBrace A] (e : A ≃* Γ) :
    (ofMulEquiv e).add = fun x y ↦ e (e.symm x + e.symm y) := rfl

@[simp, grind =]
theorem ofMulEquiv_add {A : Type*} [SkewLeftBrace A] (e : A ≃* Γ) (x y : Γ) :
    (ofMulEquiv e).add x y = e (e.symm x + e.symm y) := rfl

@[simp, grind =]
theorem ofMulEquiv_neg {A : Type*} [SkewLeftBrace A] (e : A ≃* Γ) (x : Γ) :
    (ofMulEquiv e).neg x = e (-e.symm x) := rfl

/-- Canonical skew left brace isomorphism between any skew left brace $A$ and the brace carrier
`(SkewLeftBraceOnMul.ofMulEquiv e).Brace` induced by $e : A \simeq_* \Gamma$. -/
def braceEquivOfMulEquiv {A : Type*} [SkewLeftBrace A] (e : A ≃* Γ) :
    SkewLeftBraceEquiv A (ofMulEquiv e).Brace where
  toFun a := Brace.ofMul (e a)
  invFun b := e.symm b.toMul
  left_inv a := e.symm_apply_apply a
  right_inv b := Brace.ext (e.apply_symm_apply b.toMul)
  map_add' a₁ a₂ := Brace.ext (by simp)
  map_mul' a₁ a₂ := Brace.ext (map_mul e a₁ a₂)

/-- Definitional unfolding of `SkewLeftBraceOnMul.braceEquivOfMulEquiv`. -/
theorem braceEquivOfMulEquiv_def {A : Type*} [SkewLeftBrace A] (e : A ≃* Γ) (a : A) :
    braceEquivOfMulEquiv e a = Brace.ofMul (e a) := rfl

@[simp, grind =]
theorem braceEquivOfMulEquiv_apply {A : Type*} [SkewLeftBrace A] (e : A ≃* Γ) (a : A) :
    (braceEquivOfMulEquiv e a).toMul = e a := rfl

@[simp, grind =]
theorem braceEquivOfMulEquiv_symm_apply {A : Type*} [SkewLeftBrace A] (e : A ≃* Γ)
    (b : (ofMulEquiv e).Brace) :
    (braceEquivOfMulEquiv e).symm b = e.symm b.toMul := rfl

end SkewLeftBraceOnMul

end SkewLeftBraceOnMul

section ByottVendraminBijection

namespace NormalizedRegularSubgroup

variable {Γ : Type*} [Group Γ]

/-- Construct the `SkewLeftBraceOnMul Γ` structure associated to a `NormalizedRegularSubgroup Γ` via
`add a b := (N.uniqueElem a) b` and `neg a := (N.uniqueElem a)⁻¹ 1`. -/
noncomputable def toSkewLeftBraceOnMul (N : NormalizedRegularSubgroup Γ) :
    SkewLeftBraceOnMul Γ where
  add a b := (N.uniqueElem a : Equiv.Perm Γ) b
  neg a := (((N.uniqueElem a)⁻¹ : N.subgroup) : Equiv.Perm Γ) 1
  add_assoc a b c := by
    rw [← N.uniqueElem_mul_eq a b]
    rfl
  one_add a := by
    rw [N.uniqueElem_one]
    rfl
  add_one a := N.uniqueElem_apply_one a
  neg_add_cancel a := by
    have hinv : N.uniqueElem ((((N.uniqueElem a)⁻¹ : N.subgroup) : Equiv.Perm Γ) 1) =
        (N.uniqueElem a)⁻¹ := N.uniqueElem_coe_apply_one _
    rw [hinv]
    change (N.uniqueElem a : Equiv.Perm Γ).symm a = 1
    exact (Equiv.symm_apply_eq (N.uniqueElem a : Equiv.Perm Γ)).mpr
      (N.uniqueElem_apply_one a).symm
  mul_add g a b := by
    let τp : Equiv.Perm Γ := Equiv.mulLeft g * (N.uniqueElem a : Equiv.Perm Γ) * (Equiv.mulLeft g)⁻¹
    have hτ_mem : τp ∈ N.subgroup := N.mulLeft_conj_mem g (N.uniqueElem a).2
    let τ : N.subgroup := ⟨τp, hτ_mem⟩
    have hτ_eq : N.uniqueElem (τp 1) = τ := N.uniqueElem_coe_apply_one τ
    have hτ_eval : ∀ x : Γ, (N.uniqueElem (τp 1) : Equiv.Perm Γ) x =
        g * (N.uniqueElem a : Equiv.Perm Γ) (g⁻¹ * x) := fun x ↦ by
      rw [hτ_eq]
      change τp x = _
      simp [τp, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    have hg : (N.uniqueElem (τp 1) : Equiv.Perm Γ) g = g * a := by
      rw [hτ_eval g, inv_mul_cancel, N.uniqueElem_apply_one]
    have hc : (N.uniqueElem (g * a) : Equiv.Perm Γ)
        ((((N.uniqueElem g)⁻¹ : N.subgroup) : Equiv.Perm Γ) 1) = τp 1 := by
      rw [← hg, ← N.uniqueElem_mul_eq (τp 1) g]
      have hcancel : (((N.uniqueElem g) : Equiv.Perm Γ)
          ((((N.uniqueElem g)⁻¹ : N.subgroup) : Equiv.Perm Γ) 1)) = 1 := by
        change ((N.uniqueElem g * (N.uniqueElem g)⁻¹ : N.subgroup) : Equiv.Perm Γ) 1 = 1
        rw [mul_inv_cancel]
        rfl
      change (N.uniqueElem (τp 1) : Equiv.Perm Γ)
        ((N.uniqueElem g : Equiv.Perm Γ)
          ((((N.uniqueElem g)⁻¹ : N.subgroup) : Equiv.Perm Γ) 1)) = τp 1
      rw [hcancel, N.uniqueElem_apply_one]
    have hgb := hτ_eval (g * b)
    rw [inv_mul_cancel_left] at hgb
    rw [← hgb, ← hc]

/-- Definitional unfolding of `NormalizedRegularSubgroup.toSkewLeftBraceOnMul`. -/
theorem toSkewLeftBraceOnMul_def (N : NormalizedRegularSubgroup Γ) (a b : Γ) :
    N.toSkewLeftBraceOnMul.add a b = (N.uniqueElem a : Equiv.Perm Γ) b := rfl

@[simp, grind =]
theorem toSkewLeftBraceOnMul_add (N : NormalizedRegularSubgroup Γ) (a b : Γ) :
    N.toSkewLeftBraceOnMul.add a b = (N.uniqueElem a : Equiv.Perm Γ) b := rfl

@[simp, grind =]
theorem toSkewLeftBraceOnMul_neg (N : NormalizedRegularSubgroup Γ) (a : Γ) :
    N.toSkewLeftBraceOnMul.neg a = (((N.uniqueElem a)⁻¹ : N.subgroup) : Equiv.Perm Γ) 1 := rfl

end NormalizedRegularSubgroup

namespace SkewLeftBraceOnMul

variable {Γ : Type*} [Group Γ]

/-- Additive left translation `x ↦ B.add a x` as a permutation in `Equiv.Perm Γ`. -/
def addLeftPerm (B : SkewLeftBraceOnMul Γ) (a : Γ) : Equiv.Perm Γ where
  toFun x := B.add a x
  invFun x := B.add (B.neg a) x
  left_inv x := by dsimp only; rw [← B.add_assoc, B.neg_add_cancel, B.one_add]
  right_inv x := by dsimp only; rw [← B.add_assoc, B.add_neg_cancel, B.one_add]

/-- Definitional unfolding of `SkewLeftBraceOnMul.addLeftPerm`. -/
theorem addLeftPerm_def (B : SkewLeftBraceOnMul Γ) (a : Γ) :
    (B.addLeftPerm a : Γ → Γ) = B.add a := rfl

@[simp, grind =]
theorem addLeftPerm_apply (B : SkewLeftBraceOnMul Γ) (a x : Γ) :
    B.addLeftPerm a x = B.add a x := rfl

@[simp, grind =]
theorem addLeftPerm_symm_apply (B : SkewLeftBraceOnMul Γ) (a x : Γ) :
    (B.addLeftPerm a).symm x = B.add (B.neg a) x := rfl

/-- Injective group homomorphism `Multiplicative B.Brace →* Equiv.Perm Γ` sending each element to
its additive left translation on $\Gamma$. -/
def addLeftPermHom (B : SkewLeftBraceOnMul Γ) : Multiplicative B.Brace →* Equiv.Perm Γ where
  toFun u := B.addLeftPerm u.toAdd.toMul
  map_one' := by
    ext x
    exact B.one_add x
  map_mul' u v := by
    ext x
    exact B.add_assoc u.toAdd.toMul v.toAdd.toMul x

/-- Definitional unfolding of `SkewLeftBraceOnMul.addLeftPermHom`. -/
theorem addLeftPermHom_def (B : SkewLeftBraceOnMul Γ) (u : Multiplicative B.Brace) :
    B.addLeftPermHom u = B.addLeftPerm u.toAdd.toMul := rfl

@[simp, grind =]
theorem addLeftPermHom_apply (B : SkewLeftBraceOnMul Γ) (u : Multiplicative B.Brace) (x : Γ) :
    B.addLeftPermHom u x = B.add u.toAdd.toMul x := rfl

/-- `SkewLeftBraceOnMul.addLeftPermHom` is injective. -/
theorem addLeftPermHom_injective (B : SkewLeftBraceOnMul Γ) :
    Function.Injective B.addLeftPermHom := by
  intro u v huv
  have h1 : B.add u.toAdd.toMul 1 = B.add v.toAdd.toMul 1 :=
    Equiv.Perm.ext_iff.mp huv 1
  rw [B.add_one, B.add_one] at h1
  exact Multiplicative.toAdd.injective (Brace.ext h1)

/-- The `NormalizedRegularSubgroup Γ` of additive left translations `x ↦ B.add a x` associated to
`B : SkewLeftBraceOnMul Γ`. -/
def toNormalizedRegularSubgroup (B : SkewLeftBraceOnMul Γ) : NormalizedRegularSubgroup Γ where
  subgroup := B.addLeftPermHom.range
  existsUnique_apply_one y := by
    refine ⟨⟨B.addLeftPerm y, ⟨Multiplicative.ofAdd (Brace.ofMul y), rfl⟩⟩, B.add_one y, ?_⟩
    rintro ⟨_, ⟨u, rfl⟩⟩ hu
    apply Subtype.ext
    change B.add u.toAdd.toMul 1 = y at hu
    rw [B.add_one] at hu
    rw [← hu]
    rfl
  mulLeft_conj_mem g := by
    rintro _ ⟨u, rfl⟩
    refine ⟨Multiplicative.ofAdd (Brace.ofMul (B.add (g * u.toAdd.toMul) (B.neg g))), ?_⟩
    ext x
    simp only [addLeftPermHom_apply, toAdd_ofAdd, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.coe_mulLeft, Equiv.mulLeft_symm_apply]
    rw [B.mul_add g u.toAdd.toMul (g⁻¹ * x), mul_inv_cancel_left]

/-- Definitional unfolding of `SkewLeftBraceOnMul.toNormalizedRegularSubgroup`. -/
theorem toNormalizedRegularSubgroup_def (B : SkewLeftBraceOnMul Γ) :
    B.toNormalizedRegularSubgroup.subgroup = B.addLeftPermHom.range := rfl

@[simp, grind =]
theorem mem_toNormalizedRegularSubgroup_iff (B : SkewLeftBraceOnMul Γ) (η : Equiv.Perm Γ) :
    η ∈ B.toNormalizedRegularSubgroup ↔ ∃ a : Γ, B.addLeftPerm a = η := by
  change η ∈ B.addLeftPermHom.range ↔ _
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.toAdd.toMul, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨Multiplicative.ofAdd (Brace.ofMul a), rfl⟩

@[simp, grind =]
theorem coe_uniqueElem_toNormalizedRegularSubgroup (B : SkewLeftBraceOnMul Γ) (a : Γ) :
    (B.toNormalizedRegularSubgroup.uniqueElem a : Equiv.Perm Γ) = B.addLeftPerm a := by
  have hmem : B.addLeftPerm a ∈ B.toNormalizedRegularSubgroup.subgroup :=
    ⟨Multiplicative.ofAdd (Brace.ofMul a), rfl⟩
  have heq : B.toNormalizedRegularSubgroup.uniqueElem a = ⟨B.addLeftPerm a, hmem⟩ :=
    NormalizedRegularSubgroup.uniqueElem_eq_iff.mpr (B.add_one a)
  exact congrArg Subtype.val heq

end SkewLeftBraceOnMul

/-- **Byott--Vendramin bijection**: explicit mutually inverse equivalence between normalized regular
subgroups of `Equiv.Perm Γ` and skew left brace structures on the ambient multiplicative group
$\Gamma$. -/
noncomputable def normalizedRegularSubgroupEquivSkewLeftBraceOnMul (Γ : Type*) [Group Γ] :
    NormalizedRegularSubgroup Γ ≃ SkewLeftBraceOnMul Γ where
  toFun := NormalizedRegularSubgroup.toSkewLeftBraceOnMul
  invFun := SkewLeftBraceOnMul.toNormalizedRegularSubgroup
  left_inv N := by
    ext η
    rw [SkewLeftBraceOnMul.mem_toNormalizedRegularSubgroup_iff]
    constructor
    · rintro ⟨a, rfl⟩
      have heq : N.toSkewLeftBraceOnMul.addLeftPerm a = (N.uniqueElem a : Equiv.Perm Γ) := by
        ext x
        rfl
      rw [heq]
      exact (N.uniqueElem a).2
    · intro hη
      refine ⟨η 1, ?_⟩
      have hsub : N.uniqueElem (η 1) = ⟨η, hη⟩ := N.uniqueElem_coe_apply_one ⟨η, hη⟩
      ext x
      change (N.uniqueElem (η 1) : Equiv.Perm Γ) x = η x
      rw [hsub]
  right_inv B := by
    ext a b
    change (B.toNormalizedRegularSubgroup.uniqueElem a : Equiv.Perm Γ) b = B.add a b
    rw [B.coe_uniqueElem_toNormalizedRegularSubgroup, B.addLeftPerm_apply]

/-- Definitional unfolding of `normalizedRegularSubgroupEquivSkewLeftBraceOnMul`. -/
theorem normalizedRegularSubgroupEquivSkewLeftBraceOnMul_def (Γ : Type*) [Group Γ] :
    normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ =
      { toFun := NormalizedRegularSubgroup.toSkewLeftBraceOnMul
        invFun := SkewLeftBraceOnMul.toNormalizedRegularSubgroup
        left_inv := (normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ).left_inv
        right_inv := (normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ).right_inv } := rfl

@[simp, grind =]
theorem normalizedRegularSubgroupEquivSkewLeftBraceOnMul_apply {Γ : Type*} [Group Γ]
    (N : NormalizedRegularSubgroup Γ) :
    normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ N = N.toSkewLeftBraceOnMul := rfl

@[simp, grind =]
theorem normalizedRegularSubgroupEquivSkewLeftBraceOnMul_symm_apply {Γ : Type*} [Group Γ]
    (B : SkewLeftBraceOnMul Γ) :
    (normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ).symm B =
      B.toNormalizedRegularSubgroup := rfl

namespace NormalizedRegularSubgroup

variable {Γ : Type*} [Group Γ]

/-- **Additive-type preservation (Byott--Vendramin)**: for every `N : NormalizedRegularSubgroup Γ`,
the additive group `Multiplicative B.Brace` of
`B = normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ N` is canonically isomorphic to
`N.subgroup`. -/
noncomputable def multiplicativeBraceMulEquiv (N : NormalizedRegularSubgroup Γ) :
    Multiplicative (normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ N).Brace ≃* N.subgroup where
  toFun u := N.uniqueElem u.toAdd.toMul
  invFun η := Multiplicative.ofAdd (SkewLeftBraceOnMul.Brace.ofMul ((η : Equiv.Perm Γ) 1))
  left_inv u := by
    apply Multiplicative.toAdd.injective
    apply SkewLeftBraceOnMul.Brace.ext
    exact N.uniqueElem_apply_one u.toAdd.toMul
  right_inv η := N.uniqueElem_coe_apply_one η
  map_mul' u v := (N.uniqueElem_mul_eq u.toAdd.toMul v.toAdd.toMul).symm

/-- Definitional unfolding of `NormalizedRegularSubgroup.multiplicativeBraceMulEquiv`. -/
theorem multiplicativeBraceMulEquiv_def (N : NormalizedRegularSubgroup Γ)
    (u : Multiplicative (normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ N).Brace) :
    N.multiplicativeBraceMulEquiv u = N.uniqueElem u.toAdd.toMul := rfl

/-- Forward evaluation of `NormalizedRegularSubgroup.multiplicativeBraceMulEquiv`. -/
@[grind =]
theorem multiplicativeBraceMulEquiv_apply (N : NormalizedRegularSubgroup Γ)
    (u : Multiplicative (normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ N).Brace) :
    N.multiplicativeBraceMulEquiv u = N.uniqueElem u.toAdd.toMul := rfl

/-- Inverse evaluation of `NormalizedRegularSubgroup.multiplicativeBraceMulEquiv`. -/
@[grind =]
theorem multiplicativeBraceMulEquiv_symm_apply (N : NormalizedRegularSubgroup Γ)
    (η : N.subgroup) :
    (N.multiplicativeBraceMulEquiv.symm η).toAdd.toMul = (η : Equiv.Perm Γ) 1 := rfl

end NormalizedRegularSubgroup

namespace SkewLeftBraceOnMul

variable {Γ : Type*} [Group Γ]

/-- **Additive-type preservation (inverse direction)**: for every `B : SkewLeftBraceOnMul Γ`, the
additive group `Multiplicative B.Brace` is canonically isomorphic to the subgroup of additive left
translations `((normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ).symm B).subgroup`. -/
def multiplicativeBraceMulEquiv (B : SkewLeftBraceOnMul Γ) :
    Multiplicative B.Brace ≃*
      ((normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ).symm B).subgroup where
  toFun u := ⟨B.addLeftPermHom u, ⟨u, rfl⟩⟩
  invFun η := Multiplicative.ofAdd (Brace.ofMul ((η : Equiv.Perm Γ) 1))
  left_inv u := by
    apply Multiplicative.toAdd.injective
    apply Brace.ext
    exact B.add_one u.toAdd.toMul
  right_inv := by
    rintro ⟨_, ⟨u, rfl⟩⟩
    apply Subtype.ext
    change B.addLeftPerm (B.add u.toAdd.toMul 1) = B.addLeftPerm u.toAdd.toMul
    rw [B.add_one]
  map_mul' u v := Subtype.ext (map_mul B.addLeftPermHom u v)

/-- Definitional unfolding of `SkewLeftBraceOnMul.multiplicativeBraceMulEquiv`. -/
theorem multiplicativeBraceMulEquiv_def (B : SkewLeftBraceOnMul Γ) (u : Multiplicative B.Brace) :
    (B.multiplicativeBraceMulEquiv u : Equiv.Perm Γ) = B.addLeftPerm u.toAdd.toMul := rfl

/-- Forward evaluation of `SkewLeftBraceOnMul.multiplicativeBraceMulEquiv`. -/
@[grind =]
theorem multiplicativeBraceMulEquiv_apply (B : SkewLeftBraceOnMul Γ) (u : Multiplicative B.Brace) :
    (B.multiplicativeBraceMulEquiv u : Equiv.Perm Γ) = B.addLeftPerm u.toAdd.toMul := rfl

/-- Inverse evaluation of `SkewLeftBraceOnMul.multiplicativeBraceMulEquiv`. -/
@[grind =]
theorem multiplicativeBraceMulEquiv_symm_apply (B : SkewLeftBraceOnMul Γ)
    (η : ((normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ).symm B).subgroup) :
    (B.multiplicativeBraceMulEquiv.symm η).toAdd.toMul = (η : Equiv.Perm Γ) 1 := rfl

end SkewLeftBraceOnMul

end ByottVendraminBijection

section MulAutActionAndCounting

namespace SkewLeftBraceOnMul

section Action

variable {Γ : Type*} [Group Γ]

/-- Transport action of `MulAut Γ` on `SkewLeftBraceOnMul Γ` defined by
`(φ • B).add x y = φ (B.add (φ.symm x) (φ.symm y))`. -/
instance instMulActionMulAut : MulAction (MulAut Γ) (SkewLeftBraceOnMul Γ) where
  smul φ B := ofMulEquiv (B.mulEquiv.trans φ)
  one_smul _ := ext fun _ _ ↦ rfl
  mul_smul _ _ _ := ext fun _ _ ↦ rfl

@[simp, grind =]
theorem smul_add (φ : MulAut Γ) (B : SkewLeftBraceOnMul Γ) (x y : Γ) :
    (φ • B).add x y = φ (B.add (φ.symm x) (φ.symm y)) := rfl

@[simp, grind =]
theorem smul_neg (φ : MulAut Γ) (B : SkewLeftBraceOnMul Γ) (x : Γ) :
    (φ • B).neg x = φ (B.neg (φ.symm x)) := rfl

/-- Every `φ : MulAut Γ` induces a skew left brace isomorphism `B.Brace ≃ (φ • B).Brace`. -/
def smulBraceEquiv (φ : MulAut Γ) (B : SkewLeftBraceOnMul Γ) :
    SkewLeftBraceEquiv B.Brace (φ • B).Brace :=
  braceEquivOfMulEquiv (B.mulEquiv.trans φ)

/-- Definitional unfolding of `SkewLeftBraceOnMul.smulBraceEquiv`. -/
theorem smulBraceEquiv_def (φ : MulAut Γ) (B : SkewLeftBraceOnMul Γ) :
    smulBraceEquiv φ B = braceEquivOfMulEquiv (B.mulEquiv.trans φ) := rfl

@[simp, grind =]
theorem smulBraceEquiv_apply (φ : MulAut Γ) (B : SkewLeftBraceOnMul Γ) (x : B.Brace) :
    (smulBraceEquiv φ B x).toMul = φ x.toMul := rfl

@[simp, grind =]
theorem smulBraceEquiv_symm_apply (φ : MulAut Γ) (B : SkewLeftBraceOnMul Γ) (y : (φ • B).Brace) :
    ((smulBraceEquiv φ B).symm y).toMul = φ.symm y.toMul := rfl

/-- The action of `MulAut Γ` preserves the additive group isomorphism type:
`Multiplicative (φ • B).Brace ≃* Multiplicative B.Brace`. -/
def multiplicativeSmulBraceMulEquiv (φ : MulAut Γ) (B : SkewLeftBraceOnMul Γ) :
    Multiplicative (φ • B).Brace ≃* Multiplicative B.Brace :=
  (smulBraceEquiv φ B).symm.toAddEquiv.toMultiplicative

/-- Definitional unfolding of `SkewLeftBraceOnMul.multiplicativeSmulBraceMulEquiv`. -/
theorem multiplicativeSmulBraceMulEquiv_def (φ : MulAut Γ) (B : SkewLeftBraceOnMul Γ) :
    multiplicativeSmulBraceMulEquiv φ B =
      (smulBraceEquiv φ B).symm.toAddEquiv.toMultiplicative := rfl

@[simp, grind =]
theorem multiplicativeSmulBraceMulEquiv_apply (φ : MulAut Γ) (B : SkewLeftBraceOnMul Γ)
    (y : Multiplicative (φ • B).Brace) :
    (multiplicativeSmulBraceMulEquiv φ B y).toAdd.toMul = φ.symm y.toAdd.toMul := rfl

@[simp, grind =]
theorem multiplicativeSmulBraceMulEquiv_symm_apply (φ : MulAut Γ) (B : SkewLeftBraceOnMul Γ)
    (x : Multiplicative B.Brace) :
    ((multiplicativeSmulBraceMulEquiv φ B).symm x).toAdd.toMul = φ x.toAdd.toMul := rfl

/-- Underlying group automorphism of $\Gamma$ induced by a skew left brace isomorphism
`e : SkewLeftBraceEquiv B₁.Brace B₂.Brace`. -/
def mulAutOfBraceEquiv {B₁ B₂ : SkewLeftBraceOnMul Γ}
    (e : SkewLeftBraceEquiv B₁.Brace B₂.Brace) : MulAut Γ :=
  B₁.mulEquiv.symm.trans (e.toMulEquiv.trans B₂.mulEquiv)

/-- Definitional unfolding of `SkewLeftBraceOnMul.mulAutOfBraceEquiv`. -/
theorem mulAutOfBraceEquiv_def {B₁ B₂ : SkewLeftBraceOnMul Γ}
    (e : SkewLeftBraceEquiv B₁.Brace B₂.Brace) :
    mulAutOfBraceEquiv e = B₁.mulEquiv.symm.trans (e.toMulEquiv.trans B₂.mulEquiv) := rfl

/-- Acting by `mulAutOfBraceEquiv e` transports `B₁` to `B₂`. -/
theorem mulAutOfBraceEquiv_smul {B₁ B₂ : SkewLeftBraceOnMul Γ}
    (e : SkewLeftBraceEquiv B₁.Brace B₂.Brace) :
    mulAutOfBraceEquiv e • B₁ = B₂ := by
  ext x y
  change (e (Brace.ofMul (B₁.add (e.symm (Brace.ofMul x)).toMul
    (e.symm (Brace.ofMul y)).toMul))).toMul = B₂.add x y
  have hsum : Brace.ofMul (B₁.add (e.symm (Brace.ofMul x)).toMul
      (e.symm (Brace.ofMul y)).toMul) =
      e.symm (Brace.ofMul x) + e.symm (Brace.ofMul y) := rfl
  rw [hsum, e.map_add, e.apply_symm_apply, e.apply_symm_apply]
  rfl

/-- **Orbit characterization**: two skew left brace structures `B₁, B₂ : SkewLeftBraceOnMul Γ`
lie in
the same `MulAut Γ`-orbit if and only if their skew left braces `B₁.Brace` and `B₂.Brace` are
isomorphic. -/
theorem mem_orbit_mulAut_iff {B₁ B₂ : SkewLeftBraceOnMul Γ} :
    B₂ ∈ MulAction.orbit (MulAut Γ) B₁ ↔ Nonempty (SkewLeftBraceEquiv B₁.Brace B₂.Brace) := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨smulBraceEquiv φ B₁⟩
  · rintro ⟨e⟩
    exact ⟨mulAutOfBraceEquiv e, mulAutOfBraceEquiv_smul e⟩

/-- **Stabilizer isomorphism**: the stabilizer of `B : SkewLeftBraceOnMul Γ` in `MulAut Γ` is
canonically isomorphic to the skew left brace automorphism group `SkewLeftBraceEquiv B.Brace
B.Brace`. -/
def stabilizerMulAutEquiv (B : SkewLeftBraceOnMul Γ) :
    MulAction.stabilizer (MulAut Γ) B ≃* SkewLeftBraceEquiv B.Brace B.Brace where
  toFun φ :=
    { toFun := fun x ↦ Brace.ofMul ((φ : MulAut Γ) x.toMul)
      invFun := fun x ↦ Brace.ofMul ((φ : MulAut Γ).symm x.toMul)
      left_inv := fun x ↦ Brace.ext ((φ : MulAut Γ).symm_apply_apply x.toMul)
      right_inv := fun x ↦ Brace.ext ((φ : MulAut Γ).apply_symm_apply x.toMul)
      map_add' := fun x y ↦ Brace.ext (by
        have hfix : (φ : MulAut Γ) • B = B := φ.2
        have hadd := congr_fun (congr_fun (congrArg SkewLeftBraceOnMul.add hfix)
          ((φ : MulAut Γ) x.toMul)) ((φ : MulAut Γ) y.toMul)
        change (φ : MulAut Γ) (B.add x.toMul y.toMul) =
          B.add ((φ : MulAut Γ) x.toMul) ((φ : MulAut Γ) y.toMul)
        rw [← hadd]
        simp)
      map_mul' := fun x y ↦ Brace.ext (map_mul (φ : MulAut Γ) x.toMul y.toMul) }
  invFun e := ⟨mulAutOfBraceEquiv e, mulAutOfBraceEquiv_smul e⟩
  left_inv φ := Subtype.ext (MulEquiv.ext fun _ ↦ rfl)
  right_inv e := PaperLib.SkewLeftBraceEquiv.ext fun _ ↦ Brace.ext rfl
  map_mul' _ _ := PaperLib.SkewLeftBraceEquiv.ext fun _ ↦ Brace.ext rfl

/-- Definitional unfolding of `SkewLeftBraceOnMul.stabilizerMulAutEquiv`. -/
theorem stabilizerMulAutEquiv_def (B : SkewLeftBraceOnMul Γ)
    (φ : MulAction.stabilizer (MulAut Γ) B) (x : B.Brace) :
    (B.stabilizerMulAutEquiv φ x).toMul = (φ : MulAut Γ) x.toMul := rfl

@[simp, grind =]
theorem stabilizerMulAutEquiv_apply (B : SkewLeftBraceOnMul Γ)
    (φ : MulAction.stabilizer (MulAut Γ) B) (x : B.Brace) :
    (B.stabilizerMulAutEquiv φ x).toMul = (φ : MulAut Γ) x.toMul := rfl

@[simp, grind =]
theorem stabilizerMulAutEquiv_symm_apply (B : SkewLeftBraceOnMul Γ)
    (e : SkewLeftBraceEquiv B.Brace B.Brace) (g : Γ) :
    ((B.stabilizerMulAutEquiv.symm e : MulAction.stabilizer (MulAut Γ) B) : MulAut Γ) g =
      (e (Brace.ofMul g)).toMul := rfl

/-- Product form of the orbit--stabilizer identity for `MulAut Γ` acting on `SkewLeftBraceOnMul Γ`:
$|\mathrm{Orb}(B)| \cdot |\mathrm{Aut}_{\mathrm{Br}}(B)| = |\mathrm{Aut}(B, \cdot)|$. -/
theorem card_orbit_mul_card_aut_eq (B : SkewLeftBraceOnMul Γ) :
    Nat.card (MulAction.orbit (MulAut Γ) B) *
        Nat.card (SkewLeftBraceEquiv B.Brace B.Brace) =
      Nat.card (MulAut B.Brace) := by
  rw [← Nat.card_congr B.stabilizerMulAutEquiv.toEquiv, ← Nat.card_prod,
    Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (MulAut Γ) B),
    Nat.card_congr (MulAut.congr B.mulEquiv).symm.toEquiv]

/-- The `Nat.card` of the skew left brace automorphism group of `B.Brace` divides the `Nat.card`
of the multiplicative automorphism group `MulAut B.Brace`. -/
theorem card_aut_dvd_card_mulAut (B : SkewLeftBraceOnMul Γ) :
    Nat.card (SkewLeftBraceEquiv B.Brace B.Brace) ∣ Nat.card (MulAut B.Brace) :=
  ⟨Nat.card (MulAction.orbit (MulAut Γ) B),
    (card_orbit_mul_card_aut_eq B).symm.trans (mul_comm _ _)⟩

/-- **Single-orbit Koch--Truman / Nejabati-Zenouz formula**: for finite $\Gamma$ and
`B : SkewLeftBraceOnMul Γ`, the size of the `MulAut Γ`-orbit of `B` equals
$|\mathrm{Aut}(B, \cdot)| / |\mathrm{Aut}_{\mathrm{Br}}(B)|$. -/
theorem card_orbit_mulAut [Finite Γ] (B : SkewLeftBraceOnMul Γ) :
    Nat.card (MulAction.orbit (MulAut Γ) B) =
      Nat.card (MulAut B.Brace) / Nat.card (SkewLeftBraceEquiv B.Brace B.Brace) := by
  have hpos : 0 < Nat.card (SkewLeftBraceEquiv B.Brace B.Brace) := Nat.card_pos
  rw [← card_orbit_mul_card_aut_eq B, Nat.mul_div_cancel _ hpos]

end Action

section Enumeration

universe u v w r

/-- **Type-filtered enumeration of `SkewLeftBraceOnMul Γ` structures**: given a finite index
type `ι`
and pairwise non-isomorphic skew left braces `R i` representing all skew left braces (in the
universe of $\Gamma$) with multiplicative group $\Gamma$ and additive group $M$, the number of
`SkewLeftBraceOnMul Γ` structures with additive group isomorphic to $M$ equals
$\sum_{i : \iota} |\mathrm{Aut}(R_i, \cdot)| / |\mathrm{Aut}_{\mathrm{Br}}(R_i)|$. -/
theorem card_subtype_mulEquiv {Γ : Type u} [Group Γ] [Finite Γ] (M : Type v) [Group M]
    {ι : Type w} [Fintype ι] (R : ι → Type r) [∀ i, SkewLeftBrace (R i)]
    (hmul : ∀ i : ι, Nonempty (R i ≃* Γ))
    (hadd : ∀ i : ι, Nonempty (Multiplicative (R i) ≃* M))
    (hpair : Pairwise fun i j ↦ IsEmpty (SkewLeftBraceEquiv (R i) (R j)))
    (hcomp : ∀ (A : Type u) [SkewLeftBrace A],
      Nonempty (A ≃* Γ) → Nonempty (Multiplicative A ≃* M) →
        ∃ i : ι, Nonempty (SkewLeftBraceEquiv A (R i))) :
    Nat.card { B : SkewLeftBraceOnMul Γ // Nonempty (Multiplicative B.Brace ≃* M) } =
      ∑ i : ι, Nat.card (MulAut (R i)) / Nat.card (SkewLeftBraceEquiv (R i) (R i)) := by
  classical
  let eMul : ∀ i : ι, R i ≃* Γ := fun i ↦ (hmul i).some
  let rep : ι → SkewLeftBraceOnMul Γ := fun i ↦ ofMulEquiv (eMul i)
  let θ : ∀ i : ι, SkewLeftBraceEquiv (R i) (rep i).Brace := fun i ↦
    braceEquivOfMulEquiv (eMul i)
  have horbit_iff : ∀ (i : ι) (B : SkewLeftBraceOnMul Γ),
      B ∈ MulAction.orbit (MulAut Γ) (rep i) ↔ Nonempty (SkewLeftBraceEquiv (R i) B.Brace) := by
    intro i B
    rw [mem_orbit_mulAut_iff]
    exact ⟨fun ⟨e⟩ ↦ ⟨(θ i).trans e⟩, fun ⟨e⟩ ↦ ⟨(θ i).symm.trans e⟩⟩
  let toTarget : (Σ i : ι, MulAction.orbit (MulAut Γ) (rep i)) →
      { B : SkewLeftBraceOnMul Γ // Nonempty (Multiplicative B.Brace ≃* M) } := fun ⟨i, ⟨B, hB⟩⟩ ↦
    ⟨B, by
      rcases (horbit_iff i B).mp hB with ⟨e⟩
      rcases hadd i with ⟨eM⟩
      exact ⟨e.symm.toAddEquiv.toMultiplicative.trans eM⟩⟩
  have hbij : Function.Bijective toTarget := by
    constructor
    · rintro ⟨i, ⟨B₁, hB₁⟩⟩ ⟨j, ⟨B₂, hB₂⟩⟩ heq
      have hB : B₁ = B₂ := congrArg Subtype.val heq
      subst hB
      have hij : i = j := by
        by_contra hne
        rcases (horbit_iff i B₁).mp hB₁ with ⟨e₁⟩
        rcases (horbit_iff j B₁).mp hB₂ with ⟨e₂⟩
        exact (hpair hne).false (e₁.trans e₂.symm)
      subst hij
      rfl
    · rintro ⟨B, hBM⟩
      rcases hcomp B.Brace ⟨B.mulEquiv⟩ hBM with ⟨i, ⟨e⟩⟩
      exact ⟨⟨i, ⟨B, (horbit_iff i B).mpr ⟨e.symm⟩⟩⟩, rfl⟩
  let _ : ∀ i : ι, Fintype (MulAction.orbit (MulAut Γ) (rep i)) := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype { B : SkewLeftBraceOnMul Γ // Nonempty (Multiplicative B.Brace ≃* M) } :=
    Fintype.ofFinite _
  have hcard_sigma :
      Nat.card { B : SkewLeftBraceOnMul Γ // Nonempty (Multiplicative B.Brace ≃* M) } =
        ∑ i : ι, Nat.card (MulAction.orbit (MulAut Γ) (rep i)) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.ofBijective toTarget hbij),
      Fintype.card_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Nat.card_eq_fintype_card]
  rw [hcard_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [card_orbit_mulAut (rep i),
    Nat.card_congr (MulAut.congr (θ i).toMulEquiv).symm.toEquiv,
    Nat.card_congr (SkewLeftBraceEquiv.congr (θ i)).symm.toEquiv]

end Enumeration

end SkewLeftBraceOnMul

namespace NormalizedRegularSubgroup

universe u v w r

/-- **Koch--Truman / Nejabati-Zenouz type-filtered regular subgroup enumeration formula**: for a
finite group $\Gamma$, any group $M$, and a finite family `R : ι → Type*` of pairwise
non-isomorphic skew left braces representing all skew left braces (in the universe of $\Gamma$)
whose multiplicative group is isomorphic to $\Gamma$ and whose additive group is isomorphic to $M$,
the number of normalized regular subgroups $N \le \mathrm{Sym}(\Gamma)$ with $N \cong M$ equals
$\sum_{i : \iota} |\mathrm{Aut}(R_i, \cdot)| / |\mathrm{Aut}_{\mathrm{Br}}(R_i)|$. -/
theorem card_subtype_mulEquiv {Γ : Type u} [Group Γ] [Finite Γ] (M : Type v) [Group M]
    {ι : Type w} [Fintype ι] (R : ι → Type r) [∀ i, SkewLeftBrace (R i)]
    (hmul : ∀ i : ι, Nonempty (R i ≃* Γ))
    (hadd : ∀ i : ι, Nonempty (Multiplicative (R i) ≃* M))
    (hpair : Pairwise fun i j ↦ IsEmpty (SkewLeftBraceEquiv (R i) (R j)))
    (hcomp : ∀ (A : Type u) [SkewLeftBrace A],
      Nonempty (A ≃* Γ) → Nonempty (Multiplicative A ≃* M) →
        ∃ i : ι, Nonempty (SkewLeftBraceEquiv A (R i))) :
    Nat.card { N : NormalizedRegularSubgroup Γ // Nonempty (N.subgroup ≃* M) } =
      ∑ i : ι, Nat.card (MulAut (R i)) / Nat.card (SkewLeftBraceEquiv (R i) (R i)) := by
  let eSub : { N : NormalizedRegularSubgroup Γ // Nonempty (N.subgroup ≃* M) } ≃
      { B : SkewLeftBraceOnMul Γ // Nonempty (Multiplicative B.Brace ≃* M) } :=
    Equiv.subtypeEquiv (normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ) fun N ↦
      ⟨fun ⟨f⟩ ↦ ⟨N.multiplicativeBraceMulEquiv.trans f⟩,
        fun ⟨g⟩ ↦ ⟨N.multiplicativeBraceMulEquiv.symm.trans g⟩⟩
  rw [Nat.card_congr eSub]
  exact SkewLeftBraceOnMul.card_subtype_mulEquiv M R hmul hadd hpair hcomp

end NormalizedRegularSubgroup

end MulAutActionAndCounting

section CanonicalAndWitnesses

namespace SkewLeftBraceOnMul

/-- The **trivial skew left brace structure** on $\Gamma$, where addition coincides with the
ambient group multiplication (`add a b = a * b`). -/
def trivial (Γ : Type*) [Group Γ] : SkewLeftBraceOnMul Γ where
  add a b := a * b
  neg a := a⁻¹
  add_assoc := mul_assoc
  one_add := one_mul
  add_one := mul_one
  neg_add_cancel := inv_mul_cancel
  mul_add a b c := by simp [mul_assoc]

/-- Definitional unfolding of `SkewLeftBraceOnMul.trivial`. -/
theorem trivial_def (Γ : Type*) [Group Γ] (a b : Γ) : (trivial Γ).add a b = a * b := rfl

@[simp, grind =]
theorem trivial_add {Γ : Type*} [Group Γ] (a b : Γ) : (trivial Γ).add a b = a * b := rfl

@[simp, grind =]
theorem trivial_neg {Γ : Type*} [Group Γ] (a : Γ) : (trivial Γ).neg a = a⁻¹ := rfl

@[simp, grind =]
theorem trivial_addLeftPerm {Γ : Type*} [Group Γ] (g : Γ) :
    (trivial Γ).addLeftPerm g = Equiv.mulLeft g :=
  Equiv.ext fun _ ↦ rfl

/-- `(SkewLeftBraceOnMul.trivial Γ).Brace` satisfies `SkewLeftBrace.IsTrivial`. -/
theorem isTrivial_brace_trivial (Γ : Type*) [Group Γ] :
    SkewLeftBrace.IsTrivial (trivial Γ).Brace :=
  fun _ _ ↦ Brace.ext rfl

/-- Canonical skew left brace isomorphism between `TrivialSkewLeftBrace (Additive Γ)` and
`(SkewLeftBraceOnMul.trivial Γ).Brace`. -/
def trivialSkewLeftBraceEquiv (Γ : Type*) [Group Γ] :
    SkewLeftBraceEquiv (TrivialSkewLeftBrace (Additive Γ)) (trivial Γ).Brace where
  toFun x := Brace.ofMul (Additive.toMul x.toAdd)
  invFun y := TrivialSkewLeftBrace.ofAdd (Additive.ofMul y.toMul)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The **opposite-trivial skew left brace structure** on $\Gamma$, where addition is the opposite
multiplication `add a b = b * a` and `neg a = a⁻¹`. -/
def oppositeTrivial (Γ : Type*) [Group Γ] : SkewLeftBraceOnMul Γ where
  add a b := b * a
  neg a := a⁻¹
  add_assoc a b c := (mul_assoc c b a).symm
  one_add := mul_one
  add_one := one_mul
  neg_add_cancel := mul_inv_cancel
  mul_add a b c := by simp [mul_assoc]

/-- Definitional unfolding of `SkewLeftBraceOnMul.oppositeTrivial`. -/
theorem oppositeTrivial_def (Γ : Type*) [Group Γ] (a b : Γ) :
    (oppositeTrivial Γ).add a b = b * a := rfl

@[simp, grind =]
theorem oppositeTrivial_add {Γ : Type*} [Group Γ] (a b : Γ) :
    (oppositeTrivial Γ).add a b = b * a := rfl

@[simp, grind =]
theorem oppositeTrivial_neg {Γ : Type*} [Group Γ] (a : Γ) :
    (oppositeTrivial Γ).neg a = a⁻¹ := rfl

@[simp, grind =]
theorem oppositeTrivial_addLeftPerm {Γ : Type*} [Group Γ] (g : Γ) :
    (oppositeTrivial Γ).addLeftPerm g = Equiv.mulRight g :=
  Equiv.ext fun _ ↦ rfl

/-- `(SkewLeftBraceOnMul.oppositeTrivial Γ).Brace` is trivial as a skew left brace if and only if
$\Gamma$ is abelian. -/
theorem isTrivial_brace_oppositeTrivial_iff (Γ : Type*) [Group Γ] :
    SkewLeftBrace.IsTrivial (oppositeTrivial Γ).Brace ↔ ∀ a b : Γ, a * b = b * a := by
  rw [SkewLeftBrace.isTrivial_iff]
  exact ⟨fun h a b ↦ congrArg Brace.toMul (h (Brace.ofMul a) (Brace.ofMul b)),
    fun h x y ↦ Brace.ext (h x.toMul y.toMul)⟩

end SkewLeftBraceOnMul

namespace NormalizedRegularSubgroup

/-- The **left regular subgroup** `{Equiv.mulLeft g | g ∈ Γ}` as a `NormalizedRegularSubgroup Γ`,
associated via Byott--Vendramin to `SkewLeftBraceOnMul.trivial Γ`. -/
def leftRegular (Γ : Type*) [Group Γ] : NormalizedRegularSubgroup Γ :=
  (SkewLeftBraceOnMul.trivial Γ).toNormalizedRegularSubgroup

/-- Definitional unfolding of `NormalizedRegularSubgroup.leftRegular`. -/
theorem leftRegular_def (Γ : Type*) [Group Γ] :
    leftRegular Γ = (SkewLeftBraceOnMul.trivial Γ).toNormalizedRegularSubgroup := rfl

@[simp, grind =]
theorem mem_leftRegular_iff {Γ : Type*} [Group Γ] (η : Equiv.Perm Γ) :
    η ∈ leftRegular Γ ↔ ∃ g : Γ, Equiv.mulLeft g = η := by
  rw [leftRegular_def, SkewLeftBraceOnMul.mem_toNormalizedRegularSubgroup_iff]
  simp only [SkewLeftBraceOnMul.trivial_addLeftPerm]

/-- The underlying subgroup of `leftRegular Γ` coincides with `Holomorph.leftRegSubgroup Γ`. -/
theorem leftRegular_subgroup_eq (Γ : Type*) [Group Γ] :
    (leftRegular Γ).subgroup = Holomorph.leftRegSubgroup Γ := by
  ext η
  rw [mem_subgroup, mem_leftRegular_iff, Holomorph.mem_leftRegSubgroup_iff]

/-- Under the Byott--Vendramin bijection, `leftRegular Γ` corresponds to
`SkewLeftBraceOnMul.trivial Γ`. -/
@[grind =]
theorem normalizedRegularSubgroupEquiv_leftRegular (Γ : Type*) [Group Γ] :
    normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ (leftRegular Γ) =
      SkewLeftBraceOnMul.trivial Γ :=
  (normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ).apply_symm_apply
    (SkewLeftBraceOnMul.trivial Γ)

/-- The **right regular subgroup** `{Equiv.mulRight g | g ∈ Γ}` as a `NormalizedRegularSubgroup Γ`,
associated via Byott--Vendramin to `SkewLeftBraceOnMul.oppositeTrivial Γ`. -/
def rightRegular (Γ : Type*) [Group Γ] : NormalizedRegularSubgroup Γ :=
  (SkewLeftBraceOnMul.oppositeTrivial Γ).toNormalizedRegularSubgroup

/-- Definitional unfolding of `NormalizedRegularSubgroup.rightRegular`. -/
theorem rightRegular_def (Γ : Type*) [Group Γ] :
    rightRegular Γ = (SkewLeftBraceOnMul.oppositeTrivial Γ).toNormalizedRegularSubgroup := rfl

@[simp, grind =]
theorem mem_rightRegular_iff {Γ : Type*} [Group Γ] (η : Equiv.Perm Γ) :
    η ∈ rightRegular Γ ↔ ∃ g : Γ, Equiv.mulRight g = η := by
  rw [rightRegular_def, SkewLeftBraceOnMul.mem_toNormalizedRegularSubgroup_iff]
  simp only [SkewLeftBraceOnMul.oppositeTrivial_addLeftPerm]

/-- Under the Byott--Vendramin bijection, `rightRegular Γ` corresponds to
`SkewLeftBraceOnMul.oppositeTrivial Γ`. -/
@[grind =]
theorem normalizedRegularSubgroupEquiv_rightRegular (Γ : Type*) [Group Γ] :
    normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ (rightRegular Γ) =
      SkewLeftBraceOnMul.oppositeTrivial Γ :=
  (normalizedRegularSubgroupEquivSkewLeftBraceOnMul Γ).apply_symm_apply
    (SkewLeftBraceOnMul.oppositeTrivial Γ)

/-- Canonical group isomorphism `(leftRegular Γ).subgroup ≃* Γ`. -/
def leftRegularMulEquiv (Γ : Type*) [Group Γ] : (leftRegular Γ).subgroup ≃* Γ where
  toFun η := (η : Equiv.Perm Γ) 1
  invFun g := ⟨Equiv.mulLeft g, (mem_leftRegular_iff _).mpr ⟨g, rfl⟩⟩
  left_inv η := by
    rcases (mem_leftRegular_iff _).mp η.2 with ⟨g, hg⟩
    apply Subtype.ext
    dsimp only
    have h1 : (η : Equiv.Perm Γ) 1 = g := by rw [← hg]; simp
    rw [h1, hg]
  right_inv g := mul_one g
  map_mul' η₁ η₂ := by
    rcases (mem_leftRegular_iff _).mp η₁.2 with ⟨g₁, hg₁⟩
    change (η₁ : Equiv.Perm Γ) ((η₂ : Equiv.Perm Γ) 1) =
      (η₁ : Equiv.Perm Γ) 1 * (η₂ : Equiv.Perm Γ) 1
    rw [← hg₁]
    simp

/-- Canonical group isomorphism `(rightRegular Γ).subgroup ≃* Γ` sending `Equiv.mulRight g` to
`g⁻¹`. -/
def rightRegularMulEquiv (Γ : Type*) [Group Γ] : (rightRegular Γ).subgroup ≃* Γ where
  toFun η := ((η : Equiv.Perm Γ) 1)⁻¹
  invFun g := ⟨Equiv.mulRight g⁻¹, (mem_rightRegular_iff _).mpr ⟨g⁻¹, rfl⟩⟩
  left_inv η := by
    rcases (mem_rightRegular_iff _).mp η.2 with ⟨g, hg⟩
    apply Subtype.ext
    dsimp only
    have h1 : (η : Equiv.Perm Γ) 1 = g := by rw [← hg]; simp
    rw [h1, inv_inv, hg]
  right_inv g := by simp
  map_mul' η₁ η₂ := by
    rcases (mem_rightRegular_iff _).mp η₁.2 with ⟨g₁, hg₁⟩
    rcases (mem_rightRegular_iff _).mp η₂.2 with ⟨g₂, hg₂⟩
    change ((η₁ : Equiv.Perm Γ) ((η₂ : Equiv.Perm Γ) 1))⁻¹ =
      ((η₁ : Equiv.Perm Γ) 1)⁻¹ * ((η₂ : Equiv.Perm Γ) 1)⁻¹
    rw [← hg₁, ← hg₂]
    simp [mul_inv_rev]

private lemma perm_fin3_noncomm :
    ∃ σ τ : Equiv.Perm (Fin 3), σ * τ ≠ τ * σ := by
  let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨s1, s2, ?_⟩
  intro h
  have h0 : (s1 * s2) 0 = (s2 * s1) 0 := congrArg (fun π : Equiv.Perm (Fin 3) ↦ π 0) h
  revert h0
  decide

/-- On the non-abelian symmetric group `Equiv.Perm (Fin 3)`, the left regular subgroup and the
right regular subgroup in `Equiv.Perm (Equiv.Perm (Fin 3))` are distinct normalized regular
subgroups. -/
theorem leftRegular_ne_rightRegular_perm_fin3 :
    leftRegular (Equiv.Perm (Fin 3)) ≠ rightRegular (Equiv.Perm (Fin 3)) := by
  intro heq
  have hB := congrArg (normalizedRegularSubgroupEquivSkewLeftBraceOnMul (Equiv.Perm (Fin 3))) heq
  rw [normalizedRegularSubgroupEquiv_leftRegular,
    normalizedRegularSubgroupEquiv_rightRegular] at hB
  rcases perm_fin3_noncomm with ⟨σ, τ, hne⟩
  exact hne (congr_fun (congr_fun (congrArg SkewLeftBraceOnMul.add hB) σ) τ)

/-- `NormalizedRegularSubgroup (Equiv.Perm (Fin 3))` is nontrivial, witnessed by its left and right
regular subgroups. -/
instance instNontrivialPermFin3 : Nontrivial (NormalizedRegularSubgroup (Equiv.Perm (Fin 3))) :=
  ⟨⟨leftRegular (Equiv.Perm (Fin 3)), rightRegular (Equiv.Perm (Fin 3)),
    leftRegular_ne_rightRegular_perm_fin3⟩⟩

end NormalizedRegularSubgroup

namespace SkewLeftBraceOnMul

/-- `SkewLeftBraceOnMul (Equiv.Perm (Fin 3))` is nontrivial, witnessed by `trivial` and
`oppositeTrivial`. -/
instance instNontrivialPermFin3 : Nontrivial (SkewLeftBraceOnMul (Equiv.Perm (Fin 3))) :=
  (normalizedRegularSubgroupEquivSkewLeftBraceOnMul (Equiv.Perm (Fin 3))).injective.nontrivial

/-- On `Equiv.Perm (Fin 3)`, the skew left braces `(trivial (Equiv.Perm (Fin 3))).Brace` and
`(oppositeTrivial (Equiv.Perm (Fin 3))).Brace` are non-isomorphic (hence lie in distinct
`MulAut (Equiv.Perm (Fin 3))`-orbits), because the former is a trivial brace while the latter is
not. -/
theorem isEmpty_skewLeftBraceEquiv_trivial_oppositeTrivial_perm_fin3 :
    IsEmpty (SkewLeftBraceEquiv (trivial (Equiv.Perm (Fin 3))).Brace
      (oppositeTrivial (Equiv.Perm (Fin 3))).Brace) := by
  refine ⟨fun e ↦ ?_⟩
  have hnot : ¬ SkewLeftBrace.IsTrivial (oppositeTrivial (Equiv.Perm (Fin 3))).Brace := by
    rw [isTrivial_brace_oppositeTrivial_iff]
    intro hcomm
    let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have h0 : (s1 * s2) 0 = (s2 * s1) 0 :=
      congrArg (fun π : Equiv.Perm (Fin 3) ↦ π 0) (hcomm s1 s2)
    revert h0
    decide
  apply hnot
  rw [SkewLeftBrace.isTrivial_iff]
  intro x y
  calc
    x * y = e (e.symm x * e.symm y) := by rw [e.map_mul, e.apply_symm_apply, e.apply_symm_apply]
    _ = e (e.symm x + e.symm y) := by rw [isTrivial_brace_trivial _ (e.symm x) (e.symm y)]
    _ = x + y := by rw [e.map_add, e.apply_symm_apply, e.apply_symm_apply]

/-- Combined domain-authentic separation witness on `Equiv.Perm (Fin 3)`: `leftRegular` and
`rightRegular` are distinct normalized regular subgroups of `Equiv.Perm (Equiv.Perm (Fin 3))` both
isomorphic as groups to `Equiv.Perm (Fin 3)`, whose associated skew left braces lie in distinct
`MulAut (Equiv.Perm (Fin 3))`-orbits. -/
theorem perm_fin3_regular_subgroup_separation_witness :
    NormalizedRegularSubgroup.leftRegular (Equiv.Perm (Fin 3)) ≠
      NormalizedRegularSubgroup.rightRegular (Equiv.Perm (Fin 3)) ∧
    Nonempty ((NormalizedRegularSubgroup.leftRegular (Equiv.Perm (Fin 3))).subgroup ≃*
      Equiv.Perm (Fin 3)) ∧
    Nonempty ((NormalizedRegularSubgroup.rightRegular (Equiv.Perm (Fin 3))).subgroup ≃*
      Equiv.Perm (Fin 3)) ∧
    oppositeTrivial (Equiv.Perm (Fin 3)) ∉
      MulAction.orbit (MulAut (Equiv.Perm (Fin 3))) (trivial (Equiv.Perm (Fin 3))) := by
  refine ⟨NormalizedRegularSubgroup.leftRegular_ne_rightRegular_perm_fin3,
    ⟨NormalizedRegularSubgroup.leftRegularMulEquiv (Equiv.Perm (Fin 3))⟩,
    ⟨NormalizedRegularSubgroup.rightRegularMulEquiv (Equiv.Perm (Fin 3))⟩, ?_⟩
  rw [mem_orbit_mulAut_iff]
  exact not_nonempty_iff.mpr isEmpty_skewLeftBraceEquiv_trivial_oppositeTrivial_perm_fin3

end SkewLeftBraceOnMul

end CanonicalAndWitnesses
