/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.FreeRing
public import PaperLib.RingTheory.OreLocalization.IdealExtension

import Mathlib.Tactic.FinCases

/-!
# Universal Ring Localization, Localizable Submonoids, and Bavula's Two-Sided Ore Theorem

This module develops the universal localization $R\langle S^{-1}\rangle$ of an associative unital
ring $R$ at an arbitrary subset $S \subseteq R$, localizable multiplicative submonoids, and
Bavula's Two-Sided Ore Localization Theorem:

1. **Universal Unital Ring Localization (`Ring.UniversalLocalization`)**:
   Constructs $R\langle S^{-1}\rangle$ as the quotient `RingQuot` of `FreeRing (R ⊕ S)` by the ring
   relations of $R$ together with two-sided inverse relations for $S$, establishing the universal
   mapping property (`lift`, `lift_mkHom`), uniqueness of ring homomorphisms (`ringHom_ext`), the
   associated kernel ideal `assIdeal R S = TwoSidedIdeal.ker (mkHom R S)`, and `Ring.IsLocalizable`.
2. **Comparison with Left Denominator Sets**:
   For any left denominator set $S \in \mathrm{Den}_l(R)$,
   `OreLocalization.IsLeftDenominatorSet.universalLocalizationEquiv` gives a canonical $R$-ring
   isomorphism $R\langle S^{-1}\rangle \simeq+* R[S^{-1}]$, identifying
   `assIdeal R S = leftAssocIdeal hS.satisfiesLeftOre` and proving `Ring.IsLocalizable S`.
3. **Bavula's Two-Sided Ore Localization Theorem**:
   For any two-sided Ore set $S \in \mathrm{Ore}(R)$, the two-sided $S$-torsion set
   $\mathfrak{a} := \{r \in R \mid \exists s, t \in S,\; s r t = 0\}$ forms a proper two-sided ideal
   `OreLocalization.twoSidedAssocIdeal hS ≠ ⊤` disjoint from $S$, the image $\bar{S}$ of $S$ in
   $\bar{R} := R / \mathfrak{a}$ is a regular two-sided denominator set, $S$ is localizable with
   $\mathrm{ass}_R(S) = \mathfrak{a}$, and `IsTwoSidedOreSet.universalLocalizationEquiv` gives a
   canonical $R$-ring isomorphism $R\langle S^{-1}\rangle \simeq+* \bar{R}[\bar{S}^{-1}]$.
4. **Concrete Witnesses**:
   Non-localizable multiplicative submonoid witness in $M_2(\mathbb{Z})$ (`Submonoid.powers E₀₀`)
   excludes $0$ yet satisfies `¬ Ring.IsLocalizable`, alongside a positive two-sided Ore witness
   with nonzero torsion ideal in $\mathbb{Z}/6\mathbb{Z}$.

## Main definitions

- `Ring.UniversalLocalizationRel`, `Ring.UniversalLocalization`: generating congruence on
  `FreeRing (R ⊕ S)` and universal unital ring localization $R\langle S^{-1}\rangle$.
- `Ring.UniversalLocalization.mkHom`, `Ring.UniversalLocalization.inv`,
  `Ring.UniversalLocalization.unit`, `Ring.UniversalLocalization.lift`,
  `Ring.UniversalLocalization.assIdeal`: canonical map $R \to+* R\langle S^{-1}\rangle$, formal
  inverses, bundled units, universal lift, and kernel ideal $\mathrm{ass}_R(S)$.
- `Ring.IsLocalizable`: localizability predicate $1 \neq 0$ on $R\langle S^{-1}\rangle$.
- `OreLocalization.IsLeftDenominatorSet.universalLocalizationEquiv`: canonical isomorphism
  $R\langle S^{-1}\rangle \simeq+* R[S^{-1}]$ for a left denominator set $S$.
- `OreLocalization.twoSidedAssocIdeal`: two-sided $S$-torsion ideal of a two-sided Ore set.
- `OreLocalization.IsTwoSidedOreSet.universalLocalizationEquiv`: Bavula's canonical isomorphism
  $R\langle S^{-1}\rangle \simeq+* (R / \mathfrak{a})[\bar{S}^{-1}]$ for a two-sided Ore set.

## Main results

- `Ring.UniversalLocalization.isUnit_mkHom`, `Ring.UniversalLocalization.lift_mkHom`,
  `Ring.UniversalLocalization.ringHom_ext`: universal mapping property and epimorphism uniqueness.
- `PaperLib.Ring.UniversalLocalization.val_unit`,
  `PaperLib.Ring.UniversalLocalization.val_inv_unit`,
  `PaperLib.Ring.UniversalLocalization.lift_comp_mkHom`,
  `PaperLib.Ring.UniversalLocalization.lift_unique`,
  `PaperLib.Ring.UniversalLocalization.lift_inv`: coercion, composition, uniqueness, and formal
  inverse evaluation rules for `Ring.UniversalLocalization.unit` and
  `Ring.UniversalLocalization.lift`.
- `Ring.isLocalizable_iff_assIdeal_ne_top`: localizability iff $\mathrm{ass}_R(S) \neq \top$.
- `OreLocalization.IsLeftDenominatorSet.universalLocalizationEquiv_mkHom`,
  `PaperLib.OreLocalization.IsLeftDenominatorSet.universalLocalizationEquiv_symm_numeratorRingHom`,
  `OreLocalization.IsLeftDenominatorSet.assIdeal_eq_leftAssocIdeal`,
  `OreLocalization.IsLeftDenominatorSet.isLocalizable`: comparison with left Ore localization.
- `OreLocalization.disjoint_twoSidedAssocIdeal`, `OreLocalization.twoSidedAssocIdeal_ne_top`,
  `OreLocalization.IsTwoSidedOreSet.map_quotient_isRegularSubmonoid`,
  `OreLocalization.IsTwoSidedOreSet.map_quotient_isDenominatorSet`,
  `OreLocalization.IsTwoSidedOreSet.universalLocalizationEquiv_mkHom`,
  `PaperLib.OreLocalization.IsTwoSidedOreSet.universalLocalizationEquiv_symm_numeratorRingHom`,
  `OreLocalization.IsTwoSidedOreSet.assIdeal_eq_twoSidedAssocIdeal`,
  `OreLocalization.IsTwoSidedOreSet.isLocalizable`: Bavula's Two-Sided Ore Localization Theorem.
- `Ring.not_isLocalizable_powers_matrix_e00`,
  `Ring.exists_not_isLocalizable_of_isMultiplicativeSet`,
  `OreLocalization.isLocalizable_powers_two_zmod6`: negative and positive concrete witnesses.

## References

- P. M. Cohn, *Free Rings and Their Relations*, 2nd ed., London Mathematical Society Monographs
  **19**, Academic Press, London, 1985, ISBN 0-12-179152-1.
- P. M. Cohn, *Skew Fields: Theory of General Division Rings*, Encyclopedia of Mathematics and its
  Applications **57**, Cambridge University Press, Cambridge, 1995,
  `doi:10.1017/cbo9781139087193`.
- V. V. Bavula, *Left localizations of left Artinian rings*, J. Algebra Appl. **15** (2016),
  no. 9, 1650165, `doi:10.1142/s0219498816501656`.

## Tags

universal localization, Cohn localization, Ore localization, two-sided Ore set, denominator set,
associated ideal, Bavula theorem
-/

public section

open scoped nonZeroDivisors

namespace Ring

noncomputable section UniversalLocalization

/-- Defining congruence generators on `FreeRing (R ⊕ S)` for the universal unital ring localization
$R\langle S^{-1}\rangle$ of an associative ring $R$ at a subset $S \subseteq R$. -/
inductive UniversalLocalizationRel (R : Type*) [Ring R] (S : Set R) :
    FreeRing (R ⊕ S) → FreeRing (R ⊕ S) → Prop
  | zero : UniversalLocalizationRel R S (FreeRing.of (Sum.inl (0 : R))) 0
  | one : UniversalLocalizationRel R S (FreeRing.of (Sum.inl (1 : R))) 1
  | add (a b : R) : UniversalLocalizationRel R S
      (FreeRing.of (Sum.inl (a + b)))
      (FreeRing.of (Sum.inl a) + FreeRing.of (Sum.inl b))
  | mul (a b : R) : UniversalLocalizationRel R S
      (FreeRing.of (Sum.inl (a * b)))
      (FreeRing.of (Sum.inl a) * FreeRing.of (Sum.inl b))
  | mul_inv (s : S) : UniversalLocalizationRel R S
      (FreeRing.of (Sum.inl s.1) * FreeRing.of (Sum.inr s)) 1
  | inv_mul (s : S) : UniversalLocalizationRel R S
      (FreeRing.of (Sum.inr s) * FreeRing.of (Sum.inl s.1)) 1

/-- Universal noncommutative unital ring localization $R\langle S^{-1}\rangle$ of a ring `R` at a
subset `S : Set R`. -/
@[expose]
def UniversalLocalization (R : Type*) [Ring R] (S : Set R) : Type _ :=
  RingQuot (UniversalLocalizationRel R S)

namespace UniversalLocalization

variable (R : Type*) [Ring R] (S : Set R)

instance instRing : Ring (UniversalLocalization R S) :=
  inferInstanceAs (Ring (RingQuot (UniversalLocalizationRel R S)))

instance instInhabited : Inhabited (UniversalLocalization R S) :=
  inferInstanceAs (Inhabited (RingQuot (UniversalLocalizationRel R S)))

/-- Canonical ring homomorphism $R \to+* R\langle S^{-1}\rangle$. -/
def mkHom : R →+* UniversalLocalization R S where
  toFun r := RingQuot.mkRingHom (UniversalLocalizationRel R S) (FreeRing.of (Sum.inl r))
  map_one' :=
    (RingQuot.mkRingHom_rel (UniversalLocalizationRel.one (R := R) (S := S))).trans (map_one _)
  map_mul' a b :=
    (RingQuot.mkRingHom_rel (UniversalLocalizationRel.mul (S := S) a b)).trans (map_mul _ _ _)
  map_zero' :=
    (RingQuot.mkRingHom_rel (UniversalLocalizationRel.zero (R := R) (S := S))).trans (map_zero _)
  map_add' a b :=
    (RingQuot.mkRingHom_rel (UniversalLocalizationRel.add (S := S) a b)).trans (map_add _ _ _)

/-- Definitional expansion of `Ring.UniversalLocalization.mkHom`. -/
theorem mkHom_apply (r : R) :
    mkHom R S r = RingQuot.mkRingHom (UniversalLocalizationRel R S) (FreeRing.of (Sum.inl r)) := by
  unfold mkHom; rfl

/-- Canonical two-sided inverse in `UniversalLocalization R S` of `s : S`. -/
def inv (s : S) : UniversalLocalization R S :=
  RingQuot.mkRingHom (UniversalLocalizationRel R S) (FreeRing.of (Sum.inr s))

/-- Definitional expansion of `Ring.UniversalLocalization.inv`. -/
theorem inv_def (s : S) :
    inv R S s = RingQuot.mkRingHom (UniversalLocalizationRel R S) (FreeRing.of (Sum.inr s)) := by
  unfold inv; rfl

/-- Right-inverse relation `mkHom R S s * inv R S s = 1`. -/
@[simp]
theorem mul_inv (s : S) : mkHom R S s.1 * inv R S s = 1 := by
  let mk := RingQuot.mkRingHom (UniversalLocalizationRel R S)
  change mk (FreeRing.of (Sum.inl s.1)) * mk (FreeRing.of (Sum.inr s)) = 1
  rw [← map_mul mk, ← map_one mk]
  exact RingQuot.mkRingHom_rel (UniversalLocalizationRel.mul_inv s)

/-- Left-inverse relation `inv R S s * mkHom R S s = 1`. -/
@[simp]
theorem inv_mul (s : S) : inv R S s * mkHom R S s.1 = 1 := by
  let mk := RingQuot.mkRingHom (UniversalLocalizationRel R S)
  change mk (FreeRing.of (Sum.inr s)) * mk (FreeRing.of (Sum.inl s.1)) = 1
  rw [← map_mul mk, ← map_one mk]
  exact RingQuot.mkRingHom_rel (UniversalLocalizationRel.inv_mul s)

/-- Bundled unit in `(UniversalLocalization R S)ˣ` corresponding to `s : S`. -/
def unit (s : S) : (UniversalLocalization R S)ˣ where
  val := mkHom R S s.1
  inv := inv R S s
  val_inv := mul_inv R S s
  inv_val := inv_mul R S s

/-- Every `s : S` maps to a unit under `mkHom R S`. -/
theorem isUnit_mkHom (s : S) : IsUnit (mkHom R S s.1) :=
  ⟨unit R S s, rfl⟩

variable {R}

/-- Universal mapping property of $R\langle S^{-1}\rangle$: any ring homomorphism `f : R →+* B`
mapping every element of `S` to a unit factors uniquely through `mkHom R S`. -/
noncomputable def lift {B : Type*} [Ring B] (f : R →+* B) (hf : ∀ s : S, IsUnit (f s.1)) :
    UniversalLocalization R S →+* B :=
  RingQuot.lift
    ⟨FreeRing.lift (Sum.elim f fun s ↦ (↑(hf s).unit⁻¹ : B)), by
      rintro _ _ (_ | _ | _ | _ | _ | _) <;> simp⟩

/-- Factorization identity `lift S f hf (mkHom R S r) = f r`. -/
@[simp, grind =]
theorem lift_mkHom {B : Type*} [Ring B] (f : R →+* B) (hf : ∀ s : S, IsUnit (f s.1)) (r : R) :
    lift S f hf (mkHom R S r) = f r := by
  rw [mkHom_apply]
  exact (RingQuot.lift_mkRingHom_apply _ _ _).trans (by simp)

/-- Uniqueness / extensionality for ring homomorphisms out of `UniversalLocalization R S`. -/
@[ext]
theorem ringHom_ext {B : Type*} [Ring B] {S : Set R}
    {f g : UniversalLocalization R S →+* B}
    (h : ∀ r : R, f (mkHom R S r) = g (mkHom R S r)) : f = g := by
  apply RingQuot.ringQuot_ext
  apply FreeRing.hom_ext
  rintro (r | s)
  · exact h r
  · change f (inv R S s) = g (inv R S s)
    have hinv₁ : f (inv R S s) * f (mkHom R S s.1) = 1 := by
      rw [← map_mul, inv_mul, map_one]
    have hinv₂ : g (mkHom R S s.1) * g (inv R S s) = 1 := by
      rw [← map_mul, mul_inv, map_one]
    calc f (inv R S s)
        = f (inv R S s) * (g (mkHom R S s.1) * g (inv R S s)) := by rw [hinv₂, mul_one]
      _ = (f (inv R S s) * f (mkHom R S s.1)) * g (inv R S s) := by rw [← h s.1, mul_assoc]
      _ = g (inv R S s) := by rw [hinv₁, one_mul]

variable (R)

/-- Kernel ideal $\mathrm{ass}_R(S) := \ker(R \to R\langle S^{-1}\rangle)$ of the universal
localization map. -/
def assIdeal : TwoSidedIdeal R :=
  TwoSidedIdeal.ker (mkHom R S)

/-- Definitional unfolding of `Ring.UniversalLocalization.assIdeal`. -/
theorem assIdeal_def : assIdeal R S = TwoSidedIdeal.ker (mkHom R S) := by
  unfold assIdeal; rfl

/-- Membership characterization of `Ring.UniversalLocalization.assIdeal`. -/
@[simp, grind =]
theorem mem_assIdeal_iff {r : R} : r ∈ assIdeal R S ↔ mkHom R S r = 0 := by
  unfold assIdeal; exact TwoSidedIdeal.mem_ker (f := mkHom R S)

end UniversalLocalization

/-- A multiplicative submonoid $S \subseteq R$ is *localizable* if its universal ring localization
$R\langle S^{-1}\rangle$ is a nontrivial ring ($R\langle S^{-1}\rangle \neq 0$). -/
def IsLocalizable {R : Type*} [Ring R] (S : Submonoid R) : Prop :=
  Nontrivial (UniversalLocalization R (S : Set R))

/-- Definitional unfolding of `Ring.IsLocalizable`. -/
lemma isLocalizable_def {R : Type*} [Ring R] (S : Submonoid R) :
    IsLocalizable S = Nontrivial (UniversalLocalization R (S : Set R)) := by
  unfold IsLocalizable; rfl

/-- Characterization of `Ring.IsLocalizable`. -/
@[grind =]
lemma isLocalizable_iff {R : Type*} [Ring R] {S : Submonoid R} :
    IsLocalizable S ↔ Nontrivial (UniversalLocalization R (S : Set R)) := by
  unfold IsLocalizable; rfl

/-- A submonoid $S \subseteq R$ is localizable if and only if $\mathrm{ass}_R(S) \neq \top$. -/
theorem isLocalizable_iff_assIdeal_ne_top {R : Type*} [Ring R] {S : Submonoid R} :
    IsLocalizable S ↔ UniversalLocalization.assIdeal R (S : Set R) ≠ ⊤ := by
  rw [isLocalizable_iff]
  refine ⟨fun hnt htop ↦ ?_, fun hne ↦ ⟨⟨1, 0, fun h10 ↦ hne ?_⟩⟩⟩
  · have h10 : (1 : UniversalLocalization R (S : Set R)) = 0 := by
      rw [← map_one (UniversalLocalization.mkHom R (S : Set R))]
      exact (UniversalLocalization.mem_assIdeal_iff R (S : Set R)).mp
        (htop ▸ TwoSidedIdeal.mem_top R)
    exact one_ne_zero h10
  · refine eq_top_iff.mpr fun r _ ↦ (UniversalLocalization.mem_assIdeal_iff R (S : Set R)).mpr ?_
    rw [← mul_one r, map_mul, map_one, h10, mul_zero]

end UniversalLocalization

end Ring

namespace OreLocalization

section LeftDenominatorUniversalComparison

variable {R : Type*} [Ring R]

private noncomputable def oreLiftOfUnitsU {A B : Type*} [Ring A] [Ring B] {S : Submonoid A}
    [OreSet S] (f : A →+* B) (hf : ∀ s : S, IsUnit (f s.1)) : A[S⁻¹] →+* B :=
  universalHom f
    { toFun := fun s ↦ (hf s).unit
      map_one' := Units.ext (by rw [Units.val_one, (hf 1).unit_spec, OneMemClass.coe_one, map_one])
      map_mul' := fun s₁ s₂ ↦ Units.ext (by
        rw [Units.val_mul, (hf (s₁ * s₂)).unit_spec, (hf s₁).unit_spec, (hf s₂).unit_spec,
          Submonoid.coe_mul, map_mul]) }
    fun s ↦ (hf s).unit_spec.symm

private lemma oreLiftOfUnitsU_numeratorRingHom {A B : Type*} [Ring A] [Ring B] {S : Submonoid A}
    [OreSet S] (f : A →+* B) (hf : ∀ s : S, IsUnit (f s.1)) (a : A) :
    oreLiftOfUnitsU f hf (numeratorRingHom (S := S) a) = f a :=
  universalHom_commutes _ _ _

private lemma oreRingHom_extU {A B : Type*} [Ring A] [Ring B] {S : Submonoid A} [OreSet S]
    {φ ψ : A[S⁻¹] →+* B}
    (h : ∀ a : A, φ (numeratorRingHom (S := S) a) = ψ (numeratorRingHom (S := S) a)) : φ = ψ := by
  ext x
  refine OreLocalization.ind (fun r s ↦ ?_) x
  have hu : IsUnit (φ (numeratorRingHom (S := S) (s : A))) := (numeratorUnit s).isUnit.map φ
  refine hu.mul_left_cancel ?_
  have hcancel : (numeratorRingHom (S := S) (s : A)) * (r /ₒ s) = numeratorRingHom (S := S) r := by
    rw [numeratorRingHom_apply, numeratorRingHom_apply, OreLocalization.mul_cancel]
  calc φ (numeratorRingHom (S := S) (s : A)) * φ (r /ₒ s)
      = φ (numeratorRingHom (S := S) r) := by rw [← map_mul, hcancel]
    _ = ψ (numeratorRingHom (S := S) r) := h r
    _ = ψ (numeratorRingHom (S := S) (s : A)) * ψ (r /ₒ s) := by rw [← map_mul, hcancel]
    _ = φ (numeratorRingHom (S := S) (s : A)) * ψ (r /ₒ s) := by rw [h s]

/-- For any left denominator set $S \subseteq R$, the universal ring localization
$R\langle S^{-1}\rangle$ is canonically ring-isomorphic to the left Ore localization $R[S^{-1}]$. -/
noncomputable def IsLeftDenominatorSet.universalLocalizationEquiv {S : Submonoid R}
    (hS : IsLeftDenominatorSet S) :
    Ring.UniversalLocalization R (S : Set R) ≃+* @OreLocalization R _ S hS.oreSet R _ :=
  let _ : OreSet S := hS.oreSet
  have hunitS : ∀ s : (S : Set R), IsUnit (numeratorRingHom (S := S) s.1) :=
    fun s ↦ ⟨numeratorUnit (S := S) ⟨s.1, s.2⟩, rfl⟩
  let toFun : Ring.UniversalLocalization R (S : Set R) →+* R[S⁻¹] :=
    Ring.UniversalLocalization.lift (S : Set R) (numeratorRingHom (S := S)) hunitS
  let invFun : R[S⁻¹] →+* Ring.UniversalLocalization R (S : Set R) :=
    oreLiftOfUnitsU (Ring.UniversalLocalization.mkHom R (S : Set R))
      fun s ↦ Ring.UniversalLocalization.isUnit_mkHom R (S : Set R) ⟨s.1, s.2⟩
  { toFun := toFun
    invFun := invFun
    left_inv := DFunLike.congr_fun <| Ring.UniversalLocalization.ringHom_ext
      (f := invFun.comp toFun) (g := RingHom.id _) fun r ↦ by
        dsimp only [RingHom.comp_apply, RingHom.id_apply, toFun, invFun]
        rw [Ring.UniversalLocalization.lift_mkHom, oreLiftOfUnitsU_numeratorRingHom]
    right_inv := DFunLike.congr_fun <| oreRingHom_extU
      (φ := toFun.comp invFun) (ψ := RingHom.id _) fun r ↦ by
        dsimp only [RingHom.comp_apply, RingHom.id_apply, toFun, invFun]
        rw [oreLiftOfUnitsU_numeratorRingHom, Ring.UniversalLocalization.lift_mkHom]
    map_mul' := toFun.map_mul
    map_add' := toFun.map_add }

/-- `IsLeftDenominatorSet.universalLocalizationEquiv` intertwines `mkHom` and
`numeratorRingHom`. -/
@[simp, grind =]
theorem IsLeftDenominatorSet.universalLocalizationEquiv_mkHom {S : Submonoid R}
    (hS : IsLeftDenominatorSet S) (r : R) :
    hS.universalLocalizationEquiv (Ring.UniversalLocalization.mkHom R (S : Set R) r) =
      @OreLocalization.numeratorRingHom R _ S hS.oreSet r := by
  unfold IsLeftDenominatorSet.universalLocalizationEquiv
  dsimp only [RingEquiv.coe_mk, Equiv.coe_fn_mk]
  exact Ring.UniversalLocalization.lift_mkHom (S : Set R) _ _ r

/-- For any left denominator set $S \subseteq R$, $\mathrm{ass}_R(S) = \mathrm{ass}_l(S)$. -/
theorem IsLeftDenominatorSet.assIdeal_eq_leftAssocIdeal {S : Submonoid R}
    (hS : IsLeftDenominatorSet S) :
    Ring.UniversalLocalization.assIdeal R (S : Set R) = leftAssocIdeal hS.satisfiesLeftOre := by
  let _ : OreSet S := hS.oreSet
  ext r
  rw [Ring.UniversalLocalization.mem_assIdeal_iff, mem_leftAssocIdeal_iff,
    ← numeratorRingHom_eq_zero_iff (S := S), ← hS.universalLocalizationEquiv_mkHom r]
  exact ⟨fun h0 ↦ by rw [h0, map_zero], fun h0 ↦
    hS.universalLocalizationEquiv.injective (h0.trans (map_zero _).symm)⟩

/-- Every left denominator set is localizable. -/
theorem IsLeftDenominatorSet.isLocalizable {S : Submonoid R} (hS : IsLeftDenominatorSet S) :
    Ring.IsLocalizable S := by
  rw [Ring.isLocalizable_iff_assIdeal_ne_top, hS.assIdeal_eq_leftAssocIdeal]
  exact leftAssocIdeal_ne_top hS.isLeftOreSet

end LeftDenominatorUniversalComparison

section BavulaTwoSidedOreLocalization

variable {R : Type*} [Ring R]

/-- The two-sided associated $S$-torsion ideal
$\mathfrak{a} = \{r \in R \mid \exists s, t \in S,\; s r t = 0\}$ of a two-sided Ore set
$S \subseteq R$. -/
def twoSidedAssocIdeal {S : Submonoid R} (hS : IsTwoSidedOreSet S) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {r : R | ∃ s ∈ S, ∃ t ∈ S, s * r * t = 0}
    ⟨1, S.one_mem, 1, S.one_mem, by simp⟩
    (fun {x y} ⟨s₁, hs₁, t₁, ht₁, hx⟩ ⟨s₂, hs₂, t₂, ht₂, hy⟩ ↦ by
      obtain ⟨r', s', hs'_eq⟩ :=
        (satisfiesLeftOre_iff.mp hS.isLeftOreSet.satisfiesLeftOre) s₁ ⟨s₂, hs₂⟩
      obtain ⟨q', t', ht'_eq⟩ :=
        (satisfiesRightOre_iff.mp hS.isRightOreSet.satisfiesRightOre) t₁ ⟨t₂, ht₂⟩
      refine ⟨(s' : R) * s₁, S.mul_mem s'.2 hs₁, t₁ * (t' : R), S.mul_mem ht₁ t'.2, ?_⟩
      have hx' : ((s' : R) * s₁) * x * (t₁ * (t' : R)) = 0 := by
        calc ((s' : R) * s₁) * x * (t₁ * (t' : R))
            = (s' : R) * (s₁ * x * t₁) * (t' : R) := by simp only [mul_assoc]
          _ = 0 := by rw [hx, mul_zero, zero_mul]
      have hy' : ((s' : R) * s₁) * y * (t₁ * (t' : R)) = 0 := by
        calc ((s' : R) * s₁) * y * (t₁ * (t' : R))
            = (r' * s₂) * y * (t₂ * q') := by rw [hs'_eq, ht'_eq]
          _ = r' * (s₂ * y * t₂) * q' := by simp only [mul_assoc]
          _ = 0 := by rw [hy, mul_zero, zero_mul]
      rw [mul_add, add_mul, hx', hy', add_zero])
    (fun ⟨s, hs, t, ht, hx⟩ ↦ ⟨s, hs, t, ht, by rw [mul_neg, neg_mul, hx, neg_zero]⟩)
    (fun {a x} ⟨s, hs, t, ht, hx⟩ ↦ by
      obtain ⟨a', s', heq⟩ :=
        (satisfiesLeftOre_iff.mp hS.isLeftOreSet.satisfiesLeftOre) a ⟨s, hs⟩
      refine ⟨s'.1, s'.2, t, ht, ?_⟩
      calc s'.1 * (a * x) * t
          = (s'.1 * a) * x * t := by simp only [mul_assoc]
        _ = a' * (s * x * t) := by rw [heq]; simp only [mul_assoc]
        _ = 0 := by rw [hx, mul_zero])
    (fun {x b} ⟨s, hs, t, ht, hx⟩ ↦ by
      obtain ⟨b', t', heq⟩ :=
        (satisfiesRightOre_iff.mp hS.isRightOreSet.satisfiesRightOre) b ⟨t, ht⟩
      refine ⟨s, hs, t'.1, t'.2, ?_⟩
      calc s * (x * b) * t'.1
          = s * x * (b * t'.1) := by simp only [mul_assoc]
        _ = (s * x * t) * b' := by rw [heq]; simp only [mul_assoc]
        _ = 0 := by rw [hx, zero_mul])

/-- Membership characterization for `OreLocalization.twoSidedAssocIdeal`. -/
theorem mem_twoSidedAssocIdeal_iff {S : Submonoid R} (hS : IsTwoSidedOreSet S) {r : R} :
    r ∈ twoSidedAssocIdeal hS ↔ ∃ s ∈ S, ∃ t ∈ S, s * r * t = 0 :=
  TwoSidedIdeal.mem_mk' ..

/-- For any two-sided Ore set $S \subseteq R$, `twoSidedAssocIdeal hS` is disjoint from $S$. -/
theorem disjoint_twoSidedAssocIdeal {S : Submonoid R} (hS : IsTwoSidedOreSet S) :
    Disjoint (twoSidedAssocIdeal hS : Set R) (S : Set R) := by
  refine Set.disjoint_left.mpr fun r hrI hrS ↦ ?_
  rcases (mem_twoSidedAssocIdeal_iff hS).mp hrI with ⟨s, hs, t, ht, hsrt⟩
  have hmem : s * r * t ∈ S := S.mul_mem (S.mul_mem hs hrS) ht
  rw [hsrt] at hmem
  exact hS.isLeftOreSet.zero_notMem hmem

/-- For any two-sided Ore set $S \subseteq R$, `twoSidedAssocIdeal hS` is a proper ideal. -/
theorem twoSidedAssocIdeal_ne_top {S : Submonoid R} (hS : IsTwoSidedOreSet S) :
    twoSidedAssocIdeal hS ≠ ⊤ := fun htop ↦
  Set.disjoint_left.mp (disjoint_twoSidedAssocIdeal hS)
    (htop ▸ TwoSidedIdeal.mem_top R) S.one_mem

/-- **Bavula's Two-Sided Ore Theorem (Regularity in Quotient).** For any two-sided Ore set
$S \subseteq R$, the image $\bar{S}$ of $S$ in $R / \mathrm{twoSidedAssocIdeal}(hS)$ is a regular
submonoid. -/
theorem IsTwoSidedOreSet.map_quotient_isRegularSubmonoid {S : Submonoid R}
    (hS : IsTwoSidedOreSet S) :
    IsRegularSubmonoid (S.map (TwoSidedIdeal.Quotient.mkRingHom (twoSidedAssocIdeal hS))) := by
  let a := twoSidedAssocIdeal hS
  rw [isRegularSubmonoid_iff]
  intro x hx
  rcases Submonoid.mem_map.mp hx with ⟨s, hs, rfl⟩
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun q hsq ↦ ?_, fun q hqs ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective a q
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_twoSidedAssocIdeal_iff] at hsq
    rcases hsq with ⟨u, hu, v, hv, husrv⟩
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_twoSidedAssocIdeal_iff]
    exact ⟨u * s, S.mul_mem hu hs, v, hv, by rwa [mul_assoc u s r]⟩
  · obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective a q
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_twoSidedAssocIdeal_iff] at hqs
    rcases hqs with ⟨u, hu, v, hv, hursv⟩
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_twoSidedAssocIdeal_iff]
    exact ⟨u, hu, s * v, S.mul_mem hs hv, by simpa only [mul_assoc] using hursv⟩

/-- **Bavula's Two-Sided Ore Theorem (Two-Sided Denominator Set in Quotient).** For any two-sided
Ore set $S \subseteq R$, its image $\bar{S}$ in $R / \mathrm{twoSidedAssocIdeal}(hS)$ is a
two-sided denominator set (`IsDenominatorSet`). -/
theorem IsTwoSidedOreSet.map_quotient_isDenominatorSet {S : Submonoid R}
    (hS : IsTwoSidedOreSet S) :
    IsDenominatorSet (S.map (TwoSidedIdeal.Quotient.mkRingHom (twoSidedAssocIdeal hS))) := by
  let a := twoSidedAssocIdeal hS
  let π := TwoSidedIdeal.Quotient.mkRingHom a
  have hOreL : IsLeftOreSet (S.map π) :=
    hS.isLeftOreSet.map_quotient (disjoint_twoSidedAssocIdeal hS)
  let _ : Nontrivial (R ⧸ a) := hOreL.nontrivial
  have hreg := hS.map_quotient_isRegularSubmonoid
  have hDenL : IsLeftDenominatorSet (S.map π) :=
    isLeftDenominatorSet_of_isRegularSubmonoid_and_satisfiesLeftOre hreg hOreL.satisfiesLeftOre
  have hOreR : SatisfiesRightOre (S.map π) := by
    rw [satisfiesRightOre_iff]
    intro q sbar
    rcases Submonoid.mem_map.mp sbar.2 with ⟨s, hs, hseq⟩
    obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective a q
    obtain ⟨r', s', heq⟩ := (satisfiesRightOre_iff.mp hS.isRightOreSet.satisfiesRightOre) r ⟨s, hs⟩
    refine ⟨TwoSidedIdeal.Quotient.mk a r', ⟨π s'.1, Submonoid.mem_map_of_mem π s'.2⟩, ?_⟩
    change TwoSidedIdeal.Quotient.mk a r * π s'.1 = sbar.1 * TwoSidedIdeal.Quotient.mk a r'
    rw [← hseq, TwoSidedIdeal.Quotient.coe_mkRingHom, ← map_mul, ← map_mul, heq]
  have hDenR : IsRightDenominatorSet (S.map π) := by
    refine ⟨hDenL.isMultiplicativeSet, hOreR, fun q ⟨t, htq⟩ ↦ ⟨1, ?_⟩⟩
    rw [OneMemClass.coe_one, mul_one]
    exact (mem_nonZeroDivisors_iff.mp (hreg t.2)).1 q htq
  exact ⟨hDenL, hDenR⟩

/-- **Bavula's Two-Sided Ore Localization Theorem (Isomorphism).** For any two-sided Ore set
$S \subseteq R$ with $\mathfrak{a} = \mathrm{twoSidedAssocIdeal}(hS)$ and
$\bar{R} = R / \mathfrak{a}$, the universal ring localization $R\langle S^{-1}\rangle$ is
canonically ring-isomorphic to $\bar{R}[\bar{S}^{-1}]$. -/
noncomputable def IsTwoSidedOreSet.universalLocalizationEquiv {S : Submonoid R}
    (hS : IsTwoSidedOreSet S) :
    Ring.UniversalLocalization R (S : Set R) ≃+*
      @OreLocalization (R ⧸ twoSidedAssocIdeal hS) _
        (S.map (TwoSidedIdeal.Quotient.mkRingHom (twoSidedAssocIdeal hS)))
        hS.map_quotient_isDenominatorSet.isLeftDenominatorSet.oreSet
        (R ⧸ twoSidedAssocIdeal hS) _ :=
  let a := twoSidedAssocIdeal hS
  let π := TwoSidedIdeal.Quotient.mkRingHom a
  let Sbar := S.map π
  let _ : OreSet Sbar := hS.map_quotient_isDenominatorSet.isLeftDenominatorSet.oreSet
  let ρ : R →+* (R ⧸ a)[Sbar⁻¹] := (numeratorRingHom (S := Sbar)).comp π
  have hunitρ : ∀ s : (S : Set R), IsUnit (ρ s.1) := fun s ↦ by
    dsimp only [ρ]
    rw [RingHom.comp_apply]
    exact (numeratorUnit (S := Sbar) ⟨π s.1, Submonoid.mem_map_of_mem π s.2⟩).isUnit
  let toFun : Ring.UniversalLocalization R (S : Set R) →+* (R ⧸ a)[Sbar⁻¹] :=
    Ring.UniversalLocalization.lift (S : Set R) ρ hunitρ
  let mkU := Ring.UniversalLocalization.mkHom R (S : Set R)
  have hmkU_ker : ∀ r ∈ a, mkU r = 0 := fun r hr ↦ by
    rcases (mem_twoSidedAssocIdeal_iff hS).mp hr with ⟨s, hs, t, ht, hsrt⟩
    have hu_s := Ring.UniversalLocalization.isUnit_mkHom R (S : Set R) ⟨s, hs⟩
    have hu_t := Ring.UniversalLocalization.isUnit_mkHom R (S : Set R) ⟨t, ht⟩
    have hzero : mkU s * mkU r * mkU t = 0 := by rw [← map_mul, ← map_mul, hsrt, map_zero]
    exact hu_s.mul_right_eq_zero.mp (hu_t.mul_left_eq_zero.mp hzero)
  let ψL := TwoSidedIdeal.Quotient.lift a mkU.toNonUnitalRingHom hmkU_ker
  let ψ₀ : R ⧸ a →+* Ring.UniversalLocalization R (S : Set R) :=
    { toFun := ψL
      map_one' := by
        rw [← TwoSidedIdeal.Quotient.mk_one a]
        exact (TwoSidedIdeal.Quotient.lift_mk a mkU.toNonUnitalRingHom hmkU_ker 1).trans
          mkU.map_one
      map_mul' := ψL.map_mul
      map_zero' := ψL.map_zero
      map_add' := ψL.map_add }
  have hunitSbar : ∀ sbar : Sbar, IsUnit (ψ₀ sbar.1) := fun sbar ↦ by
    rcases Submonoid.mem_map.mp sbar.2 with ⟨s, hs, hseq⟩
    rw [← hseq]
    change IsUnit (ψL (π s))
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom,
      TwoSidedIdeal.Quotient.lift_mk a mkU.toNonUnitalRingHom hmkU_ker s]
    exact Ring.UniversalLocalization.isUnit_mkHom R (S : Set R) ⟨s, hs⟩
  let invFun : (R ⧸ a)[Sbar⁻¹] →+* Ring.UniversalLocalization R (S : Set R) :=
    oreLiftOfUnitsU ψ₀ hunitSbar
  { toFun := toFun
    invFun := invFun
    left_inv := DFunLike.congr_fun <| Ring.UniversalLocalization.ringHom_ext
      (f := invFun.comp toFun) (g := RingHom.id _) fun r ↦ by
        dsimp only [RingHom.comp_apply, RingHom.id_apply, toFun, invFun, ρ]
        rw [Ring.UniversalLocalization.lift_mkHom, RingHom.comp_apply,
          oreLiftOfUnitsU_numeratorRingHom]
        change ψL (π r) = mkU r
        rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
        exact TwoSidedIdeal.Quotient.lift_mk a mkU.toNonUnitalRingHom hmkU_ker r
    right_inv := DFunLike.congr_fun <| oreRingHom_extU
      (φ := toFun.comp invFun) (ψ := RingHom.id _) fun q ↦ by
        obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective a q
        rw [← TwoSidedIdeal.Quotient.coe_mkRingHom a]
        change toFun (invFun (numeratorRingHom (S := Sbar) (π r))) =
          numeratorRingHom (S := Sbar) (π r)
        dsimp only [invFun, toFun]
        rw [oreLiftOfUnitsU_numeratorRingHom]
        change toFun (ψL (π r)) = numeratorRingHom (S := Sbar) (π r)
        rw [TwoSidedIdeal.Quotient.coe_mkRingHom,
          TwoSidedIdeal.Quotient.lift_mk a mkU.toNonUnitalRingHom hmkU_ker r]
        change Ring.UniversalLocalization.lift (S : Set R) ρ hunitρ (mkU r) = _
        rw [Ring.UniversalLocalization.lift_mkHom]
        dsimp only [ρ, π]
        rw [RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom]
    map_mul' := toFun.map_mul
    map_add' := toFun.map_add }

/-- `IsTwoSidedOreSet.universalLocalizationEquiv` intertwines `mkHom` with
`numeratorRingHom ∘ Quotient.mk`. -/
@[simp, grind =]
theorem IsTwoSidedOreSet.universalLocalizationEquiv_mkHom {S : Submonoid R}
    (hS : IsTwoSidedOreSet S) (r : R) :
    hS.universalLocalizationEquiv (Ring.UniversalLocalization.mkHom R (S : Set R) r) =
      @OreLocalization.numeratorRingHom (R ⧸ twoSidedAssocIdeal hS) _
        (S.map (TwoSidedIdeal.Quotient.mkRingHom (twoSidedAssocIdeal hS)))
        hS.map_quotient_isDenominatorSet.isLeftDenominatorSet.oreSet
        (TwoSidedIdeal.Quotient.mk (twoSidedAssocIdeal hS) r) := by
  unfold IsTwoSidedOreSet.universalLocalizationEquiv
  dsimp only [RingEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [Ring.UniversalLocalization.lift_mkHom, RingHom.comp_apply,
    TwoSidedIdeal.Quotient.coe_mkRingHom]

/-- **Bavula's Two-Sided Ore Theorem (Kernel Identification).** For any two-sided Ore set
$S \subseteq R$, $\mathrm{ass}_R(S) = \mathrm{twoSidedAssocIdeal}(hS)$. -/
theorem IsTwoSidedOreSet.assIdeal_eq_twoSidedAssocIdeal {S : Submonoid R}
    (hS : IsTwoSidedOreSet S) :
    Ring.UniversalLocalization.assIdeal R (S : Set R) = twoSidedAssocIdeal hS := by
  let a := twoSidedAssocIdeal hS
  let Sbar := S.map (TwoSidedIdeal.Quotient.mkRingHom a)
  let _ : OreSet Sbar := hS.map_quotient_isDenominatorSet.isLeftDenominatorSet.oreSet
  ext r
  rw [Ring.UniversalLocalization.mem_assIdeal_iff]
  have heq : (Ring.UniversalLocalization.mkHom R (S : Set R) r = 0) ↔
      numeratorRingHom (S := Sbar) (TwoSidedIdeal.Quotient.mk a r) = 0 := by
    rw [← hS.universalLocalizationEquiv_mkHom r]
    exact ⟨fun h0 ↦ by rw [h0, map_zero], fun h0 ↦
      hS.universalLocalizationEquiv.injective (h0.trans (map_zero _).symm)⟩
  rw [heq, numeratorRingHom_eq_zero_iff]
  refine ⟨fun ⟨sbar, hsbar⟩ ↦ ?_, fun hr ↦ ⟨1, by
    rw [OneMemClass.coe_one, one_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem]; exact hr⟩⟩
  have hzero := (mem_nonZeroDivisors_iff.mp (hS.map_quotient_isRegularSubmonoid sbar.2)).1
    (TwoSidedIdeal.Quotient.mk a r) hsbar
  exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp hzero

/-- **Bavula's Two-Sided Ore Theorem (Localizability).** Every two-sided Ore set is localizable. -/
theorem IsTwoSidedOreSet.isLocalizable {S : Submonoid R} (hS : IsTwoSidedOreSet S) :
    Ring.IsLocalizable S := by
  rw [Ring.isLocalizable_iff_assIdeal_ne_top, hS.assIdeal_eq_twoSidedAssocIdeal]
  exact twoSidedAssocIdeal_ne_top hS

/-- Positive witness: in $\mathbb{Z}/6\mathbb{Z}$, the submonoid of powers of $2$ is localizable
with nonzero universal kernel ideal `(3)`. -/
theorem isLocalizable_powers_two_zmod6 :
    Ring.IsLocalizable (Submonoid.powers (2 : ZMod 6)) ∧
      Ring.UniversalLocalization.assIdeal (ZMod 6)
        (Submonoid.powers (2 : ZMod 6) : Set (ZMod 6)) =
        TwoSidedIdeal.span {(3 : ZMod 6)} := by
  have hden := isDenominatorSet_powers_two_zmod6.isLeftDenominatorSet
  exact ⟨hden.isLocalizable,
    hden.assIdeal_eq_leftAssocIdeal.trans leftAssocIdeal_powers_two_zmod6_eq_span_three⟩

end BavulaTwoSidedOreLocalization

end OreLocalization

namespace Ring

section NonLocalizableWitness

/-- Negative witness: in $M_2(\mathbb{Z})$, the nontrivial multiplicative submonoid generated by
$E_{00}$ excludes $0$, yet its universal ring localization collapses to the zero ring
(`¬ Ring.IsLocalizable`). -/
theorem not_isLocalizable_powers_matrix_e00 :
    let e00 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    Nontrivial ↥(Submonoid.powers e00) ∧
      OreLocalization.IsMultiplicativeSet (Submonoid.powers e00) ∧
      ¬ IsLocalizable (Submonoid.powers e00) := by
  intro e00
  let e01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let e11 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  obtain ⟨hnt, hmul, _⟩ := OreLocalization.not_isLeftDenominatorSet_powers_matrix
  refine ⟨hnt, hmul, fun hloc ↦ ?_⟩
  let S := Submonoid.powers e00
  let φ := UniversalLocalization.mkHom (Matrix (Fin 2) (Fin 2) ℤ) (S : Set _)
  let _ : Nontrivial (UniversalLocalization (Matrix (Fin 2) (Fin 2) ℤ) (S : Set _)) := hloc
  have he_idem : e00 * e00 = e00 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e00, Matrix.mul_apply]
  have he_sum : e00 + e11 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e11]
  have he01_e11 : e01 * e11 = e01 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e01, e11, Matrix.mul_apply]
  have he01_e10 : e01 * e10 = e00 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e01, e10, e00, Matrix.mul_apply]
  have hu : IsUnit (φ e00) :=
    UniversalLocalization.isUnit_mkHom _ (S : Set _) ⟨e00, Submonoid.mem_powers e00⟩
  have hφe00 : φ e00 = 1 := hu.mul_left_cancel (by rw [← map_mul, he_idem, mul_one])
  have hφe11 : φ e11 = 0 := by
    have h1 : φ e00 + φ e11 = 1 := by rw [← map_add, he_sum, map_one]
    rw [hφe00] at h1
    exact add_left_cancel (h1.trans (add_zero 1).symm)
  have hφe01 : φ e01 = 0 := by
    rw [← he01_e11, map_mul, hφe11, mul_zero]
  have h10 : (1 : UniversalLocalization (Matrix (Fin 2) (Fin 2) ℤ) (S : Set _)) = 0 := by
    rw [← hφe00, ← he01_e10, map_mul, hφe01, zero_mul]
  exact one_ne_zero h10

/-- Existential negative witness: there exists a nontrivial multiplicative submonoid excluding $0$
over a nontrivial ring that is not localizable. -/
theorem exists_not_isLocalizable_of_isMultiplicativeSet :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (S : Submonoid R) (_ : Nontrivial S),
      OreLocalization.IsMultiplicativeSet S ∧ ¬ IsLocalizable S := by
  obtain ⟨hnt, hmul, hnot⟩ := not_isLocalizable_powers_matrix_e00
  exact ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance, _, hnt, hmul, hnot⟩

end NonLocalizableWitness

end Ring

namespace PaperLib.Ring.UniversalLocalization

open _root_.Ring.UniversalLocalization

section

variable {R : Type*} [Ring R] {S : Set R}

/-- Coercing `Ring.UniversalLocalization.unit R S s` yields `mkHom R S s.1`. -/
@[simp, grind =]
theorem val_unit (s : S) :
    ((unit R S s : (_root_.Ring.UniversalLocalization R S)ˣ) :
      _root_.Ring.UniversalLocalization R S) = mkHom R S s.1 := by
  unfold unit; rfl

/-- Coercing the inverse of `Ring.UniversalLocalization.unit R S s` yields `inv R S s`. -/
@[simp, grind =]
theorem val_inv_unit (s : S) :
    ((↑(unit R S s)⁻¹ : _root_.Ring.UniversalLocalization R S) :
      _root_.Ring.UniversalLocalization R S) = inv R S s := by
  unfold unit; rfl

/-- Universal factorization equation `(lift S f hf).comp (mkHom R S) = f`. -/
@[simp]
theorem lift_comp_mkHom {B : Type*} [Ring B] (f : R →+* B) (hf : ∀ s : S, IsUnit (f s.1)) :
    (lift S f hf).comp (mkHom R S) = f := by
  ext r
  simp

/-- Uniqueness of the factorization through `Ring.UniversalLocalization.mkHom`. -/
theorem lift_unique {B : Type*} [Ring B] {f : R →+* B} (hf : ∀ s : S, IsUnit (f s.1))
    {g : _root_.Ring.UniversalLocalization R S →+* B} (hg : g.comp (mkHom R S) = f) :
    g = lift S f hf := by
  ext r
  rw [lift_mkHom]
  exact DFunLike.congr_fun hg r

/-- Evaluation of `lift S f hf` on the formal inverse `inv R S s`. -/
@[simp, grind =]
theorem lift_inv {B : Type*} [Ring B] (f : R →+* B) (hf : ∀ s : S, IsUnit (f s.1)) (s : S) :
    lift S f hf (inv R S s) = ↑(hf s).unit⁻¹ := by
  rw [inv_def, lift]
  exact (RingQuot.lift_mkRingHom_apply _ _ _).trans (by simp)

end

end PaperLib.Ring.UniversalLocalization

namespace PaperLib.OreLocalization

open _root_.OreLocalization

section

variable {R : Type*} [Ring R]

/-- The inverse of `IsLeftDenominatorSet.universalLocalizationEquiv` sends `numeratorRingHom r` to
`Ring.UniversalLocalization.mkHom R S r`. -/
@[grind =]
theorem IsLeftDenominatorSet.universalLocalizationEquiv_symm_numeratorRingHom {S : Submonoid R}
    (hS : IsLeftDenominatorSet S) (r : R) :
    hS.universalLocalizationEquiv.symm (@numeratorRingHom R _ S hS.oreSet r) =
      _root_.Ring.UniversalLocalization.mkHom R (S : Set R) r :=
  (RingEquiv.symm_apply_eq hS.universalLocalizationEquiv).2
    (hS.universalLocalizationEquiv_mkHom r).symm

/-- The inverse of `IsTwoSidedOreSet.universalLocalizationEquiv` sends
`numeratorRingHom (Quotient.mk _ r)` to `Ring.UniversalLocalization.mkHom R S r`. -/
@[grind =]
theorem IsTwoSidedOreSet.universalLocalizationEquiv_symm_numeratorRingHom {S : Submonoid R}
    (hS : IsTwoSidedOreSet S) (r : R) :
    hS.universalLocalizationEquiv.symm
        (@numeratorRingHom (R ⧸ twoSidedAssocIdeal hS) _
          (S.map (TwoSidedIdeal.Quotient.mkRingHom (twoSidedAssocIdeal hS)))
          hS.map_quotient_isDenominatorSet.isLeftDenominatorSet.oreSet
          (TwoSidedIdeal.Quotient.mk (twoSidedAssocIdeal hS) r)) =
      _root_.Ring.UniversalLocalization.mkHom R (S : Set R) r :=
  (RingEquiv.symm_apply_eq hS.universalLocalizationEquiv).2
    (hS.universalLocalizationEquiv_mkHom r).symm

end

end PaperLib.OreLocalization

