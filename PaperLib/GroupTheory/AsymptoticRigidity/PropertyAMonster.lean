module

public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import PaperLib.Meta.Megatheorem
public import TauCeti.GroupTheory.HaagerupProperty.Basic
public import TauCeti.GroupTheory.PropertyT.Basic
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.AsymptoticRigidity.GromovGrowth
import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroupProof
import PaperLib.GroupTheory.AsymptoticRigidity.WallspaceHaagerup
import TauCeti.GroupTheory.Amenable.DiscreteFoelner
import TauCeti.GroupTheory.Amenable.Int

/-!
# Yu's Property A, Dynamical Exactness, and Non-Property-A Rigidity Monsters

Coarse-geometric weak amenability (`Group.HasGroupPropertyA`) and translated $\ell^1$-profile
dynamical exactness (`Group.IsExactDiscreteGroup`) for discrete groups, permanence of Property
$\mathrm{A}$ under cross-universe group isomorphisms, finite groups, arbitrary subgroups, and
finite-index overgroups, the Day–Reiter–Følner amenability bridge from `TauCeti.HasFoelnerSets`,
`TauCeti.Amenable`, and `Group.IsVirtuallyNilpotent`, (under standard Lean axioms) base-case
witnesses and
hypothesis-sharpness obstructions, and the canonical Arzhantseva–Osajda Haagerup
non-Property-$\mathrm{A}$ `megatheorem` (`Group.arzhantsevaOsajda_haagerup_nonPropertyA`) together
with its unconditional universe-polymorphic `@[megatheorem_corollary]` consequences.

## Main declarations

* `Group.IsPropertyAWitness`, `Group.HasGroupPropertyA`, `Group.IsExactDiscreteWitness`,
  `Group.IsExactDiscreteGroup`, `Group.hasGroupPropertyA_iff_isExactDiscreteGroup`.
* `MulEquiv.hasGroupPropertyA_iff`, `MulEquiv.isExactDiscreteGroup_iff`,
  `Group.hasGroupPropertyA_of_finite`, `Group.HasGroupPropertyA.subgroup`,
  `Group.HasGroupPropertyA.of_injective`, `Group.HasGroupPropertyA.of_finiteIndex_subgroup`,
  `Group.hasGroupPropertyA_iff_of_finiteIndex`.
* `Group.hasGroupPropertyA_of_reiter`, `TauCeti.HasFoelnerSets.hasGroupPropertyA`,
  `TauCeti.Amenable.hasGroupPropertyA`, `Group.IsVirtuallyNilpotent.hasGroupPropertyA`,
  `Group.hasGroupPropertyA_multiplicative_int`, `Group.isExactDiscreteGroup_multiplicative_int`,
  `Group.intTwoPointDensity`, `Group.intDiracDensity`,
  `Group.isPropertyAWitness_intTwoPointDensity`, `Group.not_isPropertyAWitness_intDiracDensity`,
  `Group.isExactDiscreteWitness_intTwoPointDensity`,
  `Group.not_isExactDiscreteWitness_intDiracDensity`.
* `Group.infinite_of_not_hasGroupPropertyA`, `Group.not_hasFoelnerSets_of_not_hasGroupPropertyA`,
  `Group.not_amenable_of_not_hasGroupPropertyA`,
  `Group.not_isVirtuallyNilpotent_of_not_hasGroupPropertyA`,
  `Group.not_hasGroupPropertyA_finiteIndex_subgroup`,
  `Group.not_isExactDiscreteGroup_finiteIndex_subgroup`,
  `Group.not_hasFoelnerSets_finiteIndex_subgroup`,
  `Group.hasSuperpolynomialGrowthSet_of_not_hasGroupPropertyA`.
* `Group.GromovRandomNonPropertyAMonster`, `Group.ArzhantsevaOsajdaHaagerupNonPropertyA`,
  `Group.arzhantsevaOsajdaHaagerupNonPropertyA_iff_exists_fg`,
  `Group.ArzhantsevaOsajdaHaagerupNonPropertyA.gromovRandomNonPropertyAMonster`,
  `Group.gromovRandomNonPropertyAMonster_iff_univ`,
  `Group.arzhantsevaOsajdaHaagerupNonPropertyA_iff_univ`,
  `Group.ArzhantsevaOsajdaHaagerupNonPropertyA.exists_rigidity_monster`,
  `Group.ArzhantsevaOsajdaHaagerupNonPropertyA.exists_superpolynomial_rigidity_monster`.
* `Group.hasGroupPropertyA_heisenbergGroup_int`,
  `Group.isExactDiscreteGroup_heisenbergGroup_int`,
  `Group.not_exists_finite_not_hasGroupPropertyA`,
  `Group.not_exists_virtuallyNilpotent_not_hasGroupPropertyA`,
  `Group.not_exists_haagerup_infinite_propertyT`: proved under standard Lean axioms, nonabelian
  nilpotent base-case witnesses
  and hypothesis-sharpness counterexamples.
* `Group.arzhantsevaOsajda_haagerup_nonPropertyA`,
  `Group.arzhantsevaOsajdaHaagerupNonPropertyA`, `Group.gromovRandomNonPropertyAMonster`,
  `Group.hasSuperpolynomialGrowthSet_of_not_propertyA`,
  `Group.exists_haagerup_nonPropertyA_rigidity_monster`,
  `Group.exists_haagerup_nonPropertyA_superpolynomial_monster`: canonical Arzhantseva–Osajda
  `megatheorem` and unconditional `@[megatheorem_corollary]` consequences.
-/

@[expose] public section

open Set
namespace Group

/-! ### Yu's Property A, Dynamical Exactness, and Density Translation Equivalence -/

section PropertyAAndExactness

/-- `(S, η)` is a `(K, ε)`-witness for Yu's Property $\mathrm{A}$ on `Γ` if each `η x` is a
nonnegative probability density supported inside `x • S` with $\ell^1$-variation `< ε` over `K`. -/
def IsPropertyAWitness {Γ : Type*} [Group Γ] (K : Finset Γ) (ε : ℝ) (S : Finset Γ)
    (η : Γ → Γ → ℝ) : Prop :=
  (∀ x z : Γ, 0 ≤ η x z) ∧
    (∀ x : Γ, Function.support (η x) ⊆ (fun s ↦ x * s) '' (S : Set Γ)) ∧
    (∀ x : Γ, ∑ᶠ z : Γ, η x z = 1) ∧
    ∀ (x : Γ) {k : Γ}, k ∈ K → ∑ᶠ z : Γ, |η (x * k) z - η x z| < ε

/-- Definitional unfolding of `Group.IsPropertyAWitness`. -/
theorem isPropertyAWitness_def {Γ : Type*} [Group Γ] (K : Finset Γ) (ε : ℝ) (S : Finset Γ)
    (η : Γ → Γ → ℝ) :
    IsPropertyAWitness K ε S η = ((∀ x z : Γ, 0 ≤ η x z) ∧
      (∀ x : Γ, Function.support (η x) ⊆ (fun s ↦ x * s) '' (S : Set Γ)) ∧
      (∀ x : Γ, ∑ᶠ z : Γ, η x z = 1) ∧
      ∀ (x : Γ) {k : Γ}, k ∈ K → ∑ᶠ z : Γ, |η (x * k) z - η x z| < ε) := rfl

/-- Unfolding characterization of `Group.IsPropertyAWitness`. -/
@[simp, grind =] theorem isPropertyAWitness_iff {Γ : Type*} [Group Γ] {K : Finset Γ} {ε : ℝ}
    {S : Finset Γ}
    {η : Γ → Γ → ℝ} : IsPropertyAWitness K ε S η ↔
      (∀ x z : Γ, 0 ≤ η x z) ∧
        (∀ x : Γ, Function.support (η x) ⊆ (fun s ↦ x * s) '' (S : Set Γ)) ∧
        (∀ x : Γ, ∑ᶠ z : Γ, η x z = 1) ∧
        ∀ (x : Γ) {k : Γ}, k ∈ K → ∑ᶠ z : Γ, |η (x * k) z - η x z| < ε := Iff.rfl

/-- Monotonicity of `Group.IsPropertyAWitness` when shrinking `K` and enlarging `ε`. -/
theorem IsPropertyAWitness.mono {Γ : Type*} [Group Γ] {K K' : Finset Γ} {ε ε' : ℝ}
    {S : Finset Γ} {η : Γ → Γ → ℝ}
    (hK : K' ⊆ K) (hε : ε ≤ ε') (h : IsPropertyAWitness K ε S η) :
    IsPropertyAWitness K' ε' S η :=
  ⟨h.1, h.2.1, h.2.2.1, fun x {_} hk ↦ (h.2.2.2 x (hK hk)).trans_le hε⟩

/-- **Yu's Property $\mathrm{A}$** for a discrete group `Γ`: for every finite `K ⊆ Γ` and `ε > 0`,
there exist a finite `S ⊆ Γ` and probability densities `η x : Γ → ℝ` supported in `(x * ·) '' S`
satisfying `∑ᶠ z, |η (x * k) z - η x z| < ε` for all `x : Γ` and `k ∈ K`. -/
def HasGroupPropertyA (Γ : Type*) [Group Γ] : Prop :=
  ∀ (K : Finset Γ) {ε : ℝ}, 0 < ε → ∃ (S : Finset Γ) (η : Γ → Γ → ℝ),
    (∀ x z : Γ, 0 ≤ η x z) ∧
      (∀ x : Γ, Function.support (η x) ⊆ (fun s ↦ x * s) '' (S : Set Γ)) ∧
      (∀ x : Γ, ∑ᶠ z : Γ, η x z = 1) ∧
      ∀ (x : Γ) {k : Γ}, k ∈ K → ∑ᶠ z : Γ, |η (x * k) z - η x z| < ε

/-- Definitional unfolding of `Group.HasGroupPropertyA`. -/
theorem hasGroupPropertyA_def (Γ : Type*) [Group Γ] :
    HasGroupPropertyA Γ = (∀ (K : Finset Γ) {ε : ℝ}, 0 < ε → ∃ (S : Finset Γ) (η : Γ → Γ → ℝ),
      (∀ x z : Γ, 0 ≤ η x z) ∧
        (∀ x : Γ, Function.support (η x) ⊆ (fun s ↦ x * s) '' (S : Set Γ)) ∧
        (∀ x : Γ, ∑ᶠ z : Γ, η x z = 1) ∧
        ∀ (x : Γ) {k : Γ}, k ∈ K → ∑ᶠ z : Γ, |η (x * k) z - η x z| < ε) := rfl

/-- Unfolding characterization of `Group.HasGroupPropertyA`. -/
@[simp, grind =] theorem hasGroupPropertyA_iff {Γ : Type*} [Group Γ] :
    HasGroupPropertyA Γ ↔ ∀ (K : Finset Γ) {ε : ℝ}, 0 < ε → ∃ (S : Finset Γ) (η : Γ → Γ → ℝ),
      (∀ x z : Γ, 0 ≤ η x z) ∧
        (∀ x : Γ, Function.support (η x) ⊆ (fun s ↦ x * s) '' (S : Set Γ)) ∧
        (∀ x : Γ, ∑ᶠ z : Γ, η x z = 1) ∧
        ∀ (x : Γ) {k : Γ}, k ∈ K → ∑ᶠ z : Γ, |η (x * k) z - η x z| < ε := Iff.rfl

/-- Characterization of `Group.HasGroupPropertyA` via `Group.IsPropertyAWitness`. -/
theorem hasGroupPropertyA_iff_exists_isPropertyAWitness {Γ : Type*} [Group Γ] :
    HasGroupPropertyA Γ ↔ ∀ (K : Finset Γ) {ε : ℝ}, 0 < ε →
      ∃ (S : Finset Γ) (η : Γ → Γ → ℝ), IsPropertyAWitness K ε S η := Iff.rfl

/-- `(S, μ)` is a `(K, ε)`-witness for dynamical exactness on `Γ` if each `μ x` is a nonnegative
probability density supported inside `S` with `∑ᶠ w, |μ (x * k) (k⁻¹ * w) - μ x w| < ε`. -/
def IsExactDiscreteWitness {Γ : Type*} [Group Γ] (K : Finset Γ) (ε : ℝ) (S : Finset Γ)
    (μ : Γ → Γ → ℝ) : Prop :=
  (∀ x w : Γ, 0 ≤ μ x w) ∧ (∀ x : Γ, Function.support (μ x) ⊆ (S : Set Γ)) ∧
    (∀ x : Γ, ∑ᶠ w : Γ, μ x w = 1) ∧
    ∀ (x : Γ) {k : Γ}, k ∈ K → ∑ᶠ w : Γ, |μ (x * k) (k⁻¹ * w) - μ x w| < ε

/-- Definitional unfolding of `Group.IsExactDiscreteWitness`. -/
theorem isExactDiscreteWitness_def {Γ : Type*} [Group Γ] (K : Finset Γ) (ε : ℝ) (S : Finset Γ)
    (μ : Γ → Γ → ℝ) :
    IsExactDiscreteWitness K ε S μ = ((∀ x w : Γ, 0 ≤ μ x w) ∧
      (∀ x : Γ, Function.support (μ x) ⊆ (S : Set Γ)) ∧ (∀ x : Γ, ∑ᶠ w : Γ, μ x w = 1) ∧
      ∀ (x : Γ) {k : Γ}, k ∈ K → ∑ᶠ w : Γ, |μ (x * k) (k⁻¹ * w) - μ x w| < ε) := rfl

/-- Unfolding characterization of `Group.IsExactDiscreteWitness`. -/
@[simp, grind =] theorem isExactDiscreteWitness_iff {Γ : Type*} [Group Γ] {K : Finset Γ} {ε : ℝ}
    {S : Finset Γ}
    {μ : Γ → Γ → ℝ} : IsExactDiscreteWitness K ε S μ ↔
      (∀ x w : Γ, 0 ≤ μ x w) ∧ (∀ x : Γ, Function.support (μ x) ⊆ (S : Set Γ)) ∧
        (∀ x : Γ, ∑ᶠ w : Γ, μ x w = 1) ∧
        ∀ (x : Γ) {k : Γ}, k ∈ K → ∑ᶠ w : Γ, |μ (x * k) (k⁻¹ * w) - μ x w| < ε := Iff.rfl

/-- **Dynamical exactness** (in translated $\ell^1$-density form) for a discrete group `Γ`: for
every finite `K ⊆ Γ` and `ε > 0`, there exist a finite `S ⊆ Γ` and probability densities
`μ x : Γ → ℝ` supported in `S` with `∑ᶠ w, |μ (x * k) (k⁻¹ * w) - μ x w| < ε` for all `k ∈ K`. -/
def IsExactDiscreteGroup (Γ : Type*) [Group Γ] : Prop :=
  ∀ (K : Finset Γ) {ε : ℝ}, 0 < ε → ∃ (S : Finset Γ) (μ : Γ → Γ → ℝ),
    (∀ x w : Γ, 0 ≤ μ x w) ∧ (∀ x : Γ, Function.support (μ x) ⊆ (S : Set Γ)) ∧
      (∀ x : Γ, ∑ᶠ w : Γ, μ x w = 1) ∧
      ∀ (x : Γ) {k : Γ}, k ∈ K → ∑ᶠ w : Γ, |μ (x * k) (k⁻¹ * w) - μ x w| < ε

/-- Definitional unfolding of `Group.IsExactDiscreteGroup`. -/
theorem isExactDiscreteGroup_def (Γ : Type*) [Group Γ] :
    IsExactDiscreteGroup Γ = (∀ (K : Finset Γ) {ε : ℝ}, 0 < ε → ∃ (S : Finset Γ) (μ : Γ → Γ → ℝ),
      (∀ x w : Γ, 0 ≤ μ x w) ∧ (∀ x : Γ, Function.support (μ x) ⊆ (S : Set Γ)) ∧
        (∀ x : Γ, ∑ᶠ w : Γ, μ x w = 1) ∧
        ∀ (x : Γ) {k : Γ}, k ∈ K → ∑ᶠ w : Γ, |μ (x * k) (k⁻¹ * w) - μ x w| < ε) := rfl

/-- Unfolding characterization of `Group.IsExactDiscreteGroup`. -/
@[simp, grind =] theorem isExactDiscreteGroup_iff {Γ : Type*} [Group Γ] :
    IsExactDiscreteGroup Γ ↔ ∀ (K : Finset Γ) {ε : ℝ}, 0 < ε → ∃ (S : Finset Γ) (μ : Γ → Γ → ℝ),
      (∀ x w : Γ, 0 ≤ μ x w) ∧ (∀ x : Γ, Function.support (μ x) ⊆ (S : Set Γ)) ∧
        (∀ x : Γ, ∑ᶠ w : Γ, μ x w = 1) ∧
        ∀ (x : Γ) {k : Γ}, k ∈ K → ∑ᶠ w : Γ, |μ (x * k) (k⁻¹ * w) - μ x w| < ε := Iff.rfl

/-- Characterization of `Group.IsExactDiscreteGroup` via `Group.IsExactDiscreteWitness`. -/
theorem isExactDiscreteGroup_iff_exists_isExactDiscreteWitness {Γ : Type*} [Group Γ] :
    IsExactDiscreteGroup Γ ↔ ∀ (K : Finset Γ) {ε : ℝ}, 0 < ε →
      ∃ (S : Finset Γ) (μ : Γ → Γ → ℝ), IsExactDiscreteWitness K ε S μ := Iff.rfl

/-- Pulling back a Property $\mathrm{A}$ witness `η` via `μ x w = η x (x * w)` produces a dynamical
exactness witness over the same finite support `S`. -/
theorem IsPropertyAWitness.toIsExactDiscreteWitness {Γ : Type*} [Group Γ] {K : Finset Γ} {ε : ℝ}
    {S : Finset Γ}
    {η : Γ → Γ → ℝ} (hη : IsPropertyAWitness K ε S η) :
    IsExactDiscreteWitness K ε S (fun x w ↦ η x (x * w)) := by
  refine ⟨fun x w ↦ hη.1 x (x * w), fun x w hw ↦ ?_,
    fun x ↦ (finsum_comp_equiv (Equiv.mulLeft x) (f := η x)).trans (hη.2.2.1 x), fun x {k} hk ↦ ?_⟩
  · obtain ⟨s, hs, hxs⟩ := hη.2.1 x hw
    exact mul_left_cancel hxs ▸ hs
  · have hmul (w : Γ) : (x * k) * (k⁻¹ * w) = x * w := by rw [mul_assoc, mul_inv_cancel_left]
    simp_rw [hmul]
    exact (finsum_comp_equiv (Equiv.mulLeft x)
      (f := fun z ↦ |η (x * k) z - η x z|)).trans_lt (hη.2.2.2 x hk)

/-- Translating a dynamical exactness witness `μ` via `η x z = μ x (x⁻¹ * z)` produces a Property
$\mathrm{A}$ witness over the same finite support `S`. -/
theorem IsExactDiscreteWitness.toIsPropertyAWitness {Γ : Type*} [Group Γ] {K : Finset Γ} {ε : ℝ}
    {S : Finset Γ}
    {μ : Γ → Γ → ℝ} (hμ : IsExactDiscreteWitness K ε S μ) :
    IsPropertyAWitness K ε S (fun x z ↦ μ x (x⁻¹ * z)) := by
  refine ⟨fun x z ↦ hμ.1 x (x⁻¹ * z), fun x z hz ↦ ⟨x⁻¹ * z, hμ.2.1 x hz, mul_inv_cancel_left x z⟩,
    fun x ↦ (finsum_comp_equiv (Equiv.mulLeft x⁻¹) (f := μ x)).trans (hμ.2.2.1 x),
    fun x {k} hk ↦ ?_⟩
  rw [← finsum_comp_equiv (Equiv.mulLeft x)
    (f := fun z ↦ |μ (x * k) ((x * k)⁻¹ * z) - μ x (x⁻¹ * z)|)]
  have hsimp (w : Γ) :
      |μ (x * k) ((x * k)⁻¹ * (Equiv.mulLeft x w)) - μ x (x⁻¹ * (Equiv.mulLeft x w))| =
        |μ (x * k) (k⁻¹ * w) - μ x w| := by
    change |μ (x * k) ((x * k)⁻¹ * (x * w)) - μ x (x⁻¹ * (x * w))| = _
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  simp_rw [hsimp]
  exact hμ.2.2.2 x hk

/-- Exact equivalence between `IsPropertyAWitness` and `IsExactDiscreteWitness` under left
translation `μ x w = η x (x * w)`. -/
theorem isPropertyAWitness_iff_isExactDiscreteWitness {Γ : Type*} [Group Γ] {K : Finset Γ}
    {ε : ℝ} {S : Finset Γ}
    {η : Γ → Γ → ℝ} :
    IsPropertyAWitness K ε S η ↔ IsExactDiscreteWitness K ε S (fun x w ↦ η x (x * w)) :=
  ⟨IsPropertyAWitness.toIsExactDiscreteWitness, fun h ↦ by
    simpa only [mul_inv_cancel_left] using h.toIsPropertyAWitness⟩

/-- Every group with Yu's Property $\mathrm{A}$ is dynamically exact. -/
theorem HasGroupPropertyA.isExactDiscreteGroup {Γ : Type*} [Group Γ] (h : HasGroupPropertyA Γ) :
    IsExactDiscreteGroup Γ := fun K {_} hε ↦
  let ⟨S, η, hη⟩ := h K hε
  ⟨S, fun x w ↦ η x (x * w), IsPropertyAWitness.toIsExactDiscreteWitness hη⟩

/-- Every dynamically exact discrete group has Yu's Property $\mathrm{A}$. -/
theorem IsExactDiscreteGroup.hasGroupPropertyA {Γ : Type*} [Group Γ] (h : IsExactDiscreteGroup Γ) :
    HasGroupPropertyA Γ := fun K {_} hε ↦
  let ⟨S, μ, hμ⟩ := h K hε
  ⟨S, fun x z ↦ μ x (x⁻¹ * z), IsExactDiscreteWitness.toIsPropertyAWitness hμ⟩

/-- **Ozawa's Dynamical Exactness Equivalence (translated $\ell^1$-density form)**: a discrete group
`Γ` has Yu's Property $\mathrm{A}$ if and only if `Γ` is dynamically exact. -/
theorem hasGroupPropertyA_iff_isExactDiscreteGroup (Γ : Type*) [Group Γ] :
    HasGroupPropertyA Γ ↔ IsExactDiscreteGroup Γ :=
  ⟨HasGroupPropertyA.isExactDiscreteGroup, IsExactDiscreteGroup.hasGroupPropertyA⟩

/-- Any discrete group failing Yu's Property $\mathrm{A}$ also fails dynamical exactness. -/
theorem not_isExactDiscreteGroup_of_not_hasGroupPropertyA {Γ : Type*} [Group Γ]
    (h : ¬ HasGroupPropertyA Γ) :
    ¬ IsExactDiscreteGroup Γ := fun hex ↦ h hex.hasGroupPropertyA

end PropertyAAndExactness

/-! ### Permanence Properties of Yu's Property A -/

section Permanence

/-- Transport of `Group.HasGroupPropertyA` across a cross-universe isomorphism `e : Γ₁ ≃* Γ₂`. -/
theorem HasGroupPropertyA.of_mulEquiv {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂] (e : Γ₁ ≃* Γ₂)
    (h₁ : HasGroupPropertyA Γ₁) : HasGroupPropertyA Γ₂ := fun K₂ {_} hε ↦ by
  let eEq : Γ₁ ≃ Γ₂ := ⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply⟩
  obtain ⟨S₁, η₁, hnn, hsupp, hsum, hvar⟩ := h₁ (K₂.map eEq.symm.toEmbedding) hε
  refine ⟨S₁.map eEq.toEmbedding, fun x z ↦ η₁ (e.symm x) (e.symm z),
    fun x z ↦ hnn (e.symm x) (e.symm z), fun x z hz ↦ ?_,
    fun x ↦ (finsum_comp_equiv eEq.symm (f := η₁ (e.symm x))).trans (hsum (e.symm x)),
    fun x {k} hk ↦ ?_⟩
  · obtain ⟨s₁, hs₁, heq⟩ := hsupp (e.symm x) hz
    change e.symm x * s₁ = e.symm z at heq
    refine ⟨e s₁, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨s₁, Finset.mem_coe.mp hs₁, rfl⟩), ?_⟩
    calc x * e s₁ = e (e.symm x) * e s₁ := by rw [e.apply_symm_apply]
      _ = e (e.symm x * s₁) := (map_mul e (e.symm x) s₁).symm
      _ = z := by rw [heq, e.apply_symm_apply]
  · have hk₁ : e.symm k ∈ K₂.map eEq.symm.toEmbedding := Finset.mem_map.mpr ⟨k, hk, rfl⟩
    simp_rw [map_mul]
    exact (finsum_comp_equiv eEq.symm
      (f := fun z₁ ↦ |η₁ (e.symm x * e.symm k) z₁ - η₁ (e.symm x) z₁|)).trans_lt
      (hvar (e.symm x) hk₁)

end Permanence
end Group
/-- Cross-universe group-isomorphism invariance of `Group.HasGroupPropertyA`. -/
theorem MulEquiv.hasGroupPropertyA_iff {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂] (e : Γ₁ ≃* Γ₂) :
    Group.HasGroupPropertyA Γ₁ ↔ Group.HasGroupPropertyA Γ₂ :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Cross-universe group-isomorphism invariance of `Group.IsExactDiscreteGroup`. -/
theorem MulEquiv.isExactDiscreteGroup_iff {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂] (e : Γ₁ ≃* Γ₂) :
    Group.IsExactDiscreteGroup Γ₁ ↔ Group.IsExactDiscreteGroup Γ₂ := by
  rw [← Group.hasGroupPropertyA_iff_isExactDiscreteGroup,
    ← Group.hasGroupPropertyA_iff_isExactDiscreteGroup, e.hasGroupPropertyA_iff]

namespace Group

section SubgroupAndFiniteIndex

/-- Every finite group satisfies Yu's Property $\mathrm{A}$, witnessed by the constant uniform
probability density `(Nat.card Γ : ℝ)⁻¹` supported on `Finset.univ` with zero variation. -/
theorem hasGroupPropertyA_of_finite (Γ : Type*) [Group Γ] [Finite Γ] : HasGroupPropertyA Γ := by
  have := Fintype.ofFinite Γ
  intro _ _ hε
  refine ⟨Finset.univ, fun _ _ ↦ (Fintype.card Γ : ℝ)⁻¹,
    fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _),
    fun x z _ ↦ ⟨x⁻¹ * z, Finset.mem_coe.mpr (Finset.mem_univ _), mul_inv_cancel_left x z⟩,
    fun _ ↦ ?_, fun _ {_} _ ↦ by simpa only [sub_self, abs_zero, finsum_zero] using hε⟩
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Every finite group is dynamically exact (`Group.IsExactDiscreteGroup`). -/
theorem isExactDiscreteGroup_of_finite (Γ : Type*) [Group Γ] [Finite Γ] :
    IsExactDiscreteGroup Γ := (hasGroupPropertyA_of_finite Γ).isExactDiscreteGroup

private def rightCosetQuot {Γ : Type*} [Group Γ] (H : Subgroup Γ) (z : Γ) : Γ ⧸ H :=
  ((z⁻¹ : Γ) : Γ ⧸ H)

private lemma rightCosetQuot_mul_left {Γ : Type*} [Group Γ] (H : Subgroup Γ) (h : H) (z : Γ) :
    rightCosetQuot H ((h : Γ) * z) = rightCosetQuot H z := by
  dsimp only [rightCosetQuot]
  rw [QuotientGroup.eq, inv_inv, mul_inv_cancel_right]
  exact h.2

private lemma mem_of_mul_out_rightCosetQuot {Γ : Type*} [Group Γ] (H : Subgroup Γ) (z : Γ) :
    z * Quot.out (rightCosetQuot H z) ∈ H := by
  have hout : ((Quot.out (rightCosetQuot H z) : Γ) : Γ ⧸ H) = ((z⁻¹ : Γ) : Γ ⧸ H) :=
    Quot.out_eq (rightCosetQuot H z)
  have hmem := QuotientGroup.eq.mp hout.symm
  rwa [inv_inv] at hmem

private noncomputable def rightCosetProj {Γ : Type*} [Group Γ] (H : Subgroup Γ) (z : Γ) : H :=
  ⟨z * Quot.out (rightCosetQuot H z), mem_of_mul_out_rightCosetQuot H z⟩

private noncomputable def rightCosetRep {Γ : Type*} [Group Γ] (H : Subgroup Γ) (z : Γ) : Γ :=
  (Quot.out (rightCosetQuot H z))⁻¹

private lemma coe_rightCosetProj_mul_rightCosetRep {Γ : Type*} [Group Γ] (H : Subgroup Γ) (z : Γ) :
    (rightCosetProj H z : Γ) * rightCosetRep H z = z :=
  mul_inv_cancel_right z (Quot.out (rightCosetQuot H z))

private lemma rightCosetProj_mul_left {Γ : Type*} [Group Γ] (H : Subgroup Γ) (h : H) (z : Γ) :
    rightCosetProj H ((h : Γ) * z) = h * rightCosetProj H z := by
  apply Subtype.ext
  change ((h : Γ) * z) * Quot.out (rightCosetQuot H ((h : Γ) * z)) =
    (h : Γ) * (z * Quot.out (rightCosetQuot H z))
  rw [rightCosetQuot_mul_left, mul_assoc]

private noncomputable def rightCosetEquiv {Γ : Type*} [Group Γ] (H : Subgroup Γ) :
    Γ ≃ H × (Γ ⧸ H) where
  toFun z := (rightCosetProj H z, rightCosetQuot H z)
  invFun p := (p.1 : Γ) * (Quot.out p.2)⁻¹
  left_inv z := coe_rightCosetProj_mul_rightCosetRep H z
  right_inv := fun ⟨h, q⟩ ↦ by
    have hq : rightCosetQuot H ((h : Γ) * (Quot.out q)⁻¹) = q := by
      rw [rightCosetQuot_mul_left]
      dsimp only [rightCosetQuot]
      rw [inv_inv]
      exact Quot.out_eq q
    refine Prod.ext (Subtype.ext ?_) hq
    change ((h : Γ) * (Quot.out q)⁻¹) * Quot.out (rightCosetQuot H ((h : Γ) * (Quot.out q)⁻¹)) =
      (h : Γ)
    rw [hq, inv_mul_cancel_right]

/-- **Subgroup permanence of Yu's Property $\mathrm{A}$**: every subgroup `H ≤ Γ` of a group `Γ`
with Property $\mathrm{A}$ also has Property $\mathrm{A}$, proved by pushing forward densities along
the left-`H`-equivariant right-coset projection `π_H : Γ → H`. -/
theorem HasGroupPropertyA.subgroup {Γ : Type*} [Group Γ] (hΓ : HasGroupPropertyA Γ)
    (H : Subgroup Γ) : HasGroupPropertyA H := by
  classical
  let ιH : H ↪ Γ := Function.Embedding.subtype (· ∈ H)
  intro K_H ε hε
  obtain ⟨S, η, hnn, hsupp, hsum, hvar⟩ := hΓ (K_H.map ιH) hε
  let e := rightCosetEquiv H
  let S_H : Finset H := S.image (rightCosetProj H)
  let Q_S : Finset (Γ ⧸ H) := S.image (rightCosetQuot H)
  let η_H : H → H → ℝ := fun h u ↦ ∑ q ∈ Q_S, η (h : Γ) (e.symm (u, q))
  have hmem_prod (h : H) {z : Γ} (hz : z ∈ Function.support (η (h : Γ))) :
      e z ∈ S_H.image (h * ·) ×ˢ Q_S := by
    obtain ⟨s, hs, rfl⟩ := hsupp (h : Γ) hz
    have hs' : s ∈ S := Finset.mem_coe.mp hs
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · change rightCosetProj H ((h : Γ) * s) ∈ S_H.image (h * ·)
      rw [rightCosetProj_mul_left]
      exact Finset.mem_image_of_mem (h * ·) (Finset.mem_image_of_mem (rightCosetProj H) hs')
    · change rightCosetQuot H ((h : Γ) * s) ∈ Q_S
      rw [rightCosetQuot_mul_left]
      exact Finset.mem_image_of_mem (rightCosetQuot H) hs'
  have hsupp_H (h : H) : Function.support (η_H h) ⊆ (S_H.image (h * ·) : Set H) := fun u hu ↦ by
    obtain ⟨q, _, hq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.mp hu)
    have hp := hmem_prod h (Function.mem_support.mpr hq_ne)
    rw [e.apply_symm_apply] at hp
    exact Finset.mem_coe.mpr (Finset.mem_product.mp hp).1
  refine ⟨S_H, η_H, fun h u ↦ Finset.sum_nonneg fun _ _ ↦ hnn _ _, fun h u hu ↦ ?_,
    fun h ↦ ?_, fun h {k} hk ↦ ?_⟩
  · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hsupp_H h hu))
    exact ⟨u', Finset.mem_coe.mpr hu', rfl⟩
  · let U_h : Finset H := S_H.image (h * ·)
    let Z_h : Finset Γ := (U_h ×ˢ Q_S).map e.symm.toEmbedding
    have hZ_supp : Function.support (η (h : Γ)) ⊆ (Z_h : Set Γ) := fun z hz ↦
      Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e z, hmem_prod h hz, e.symm_apply_apply z⟩)
    rw [finsum_eq_sum_of_support_subset (η_H h) (hsupp_H h), ← Finset.sum_product']
    calc ∑ p ∈ U_h ×ˢ Q_S, η (h : Γ) (e.symm p)
        = ∑ z ∈ Z_h, η (h : Γ) z :=
          (Finset.sum_map (U_h ×ˢ Q_S) e.symm.toEmbedding (η (h : Γ))).symm
      _ = ∑ᶠ z : Γ, η (h : Γ) z := (finsum_eq_sum_of_support_subset (η (h : Γ)) hZ_supp).symm
      _ = 1 := hsum (h : Γ)
  · let U : Finset H := S_H.image ((h * k) * ·) ∪ S_H.image (h * ·)
    let Z : Finset Γ := (U ×ˢ Q_S).map e.symm.toEmbedding
    have hU_supp : Function.support (fun u ↦ |η_H (h * k) u - η_H h u|) ⊆ (U : Set H) := by
      intro u hu
      have hne : η_H (h * k) u ≠ 0 ∨ η_H h u ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact Function.mem_support.mp hu (by rw [hboth.1, hboth.2, sub_self, abs_zero])
      exact Finset.mem_coe.mpr (hne.elim
        (fun h1 ↦ Finset.mem_union_left _ (Finset.mem_coe.mp (hsupp_H (h * k) h1)))
        (fun h2 ↦ Finset.mem_union_right _ (Finset.mem_coe.mp (hsupp_H h h2))))
    have hZ_supp :
        Function.support (fun z ↦ |η ((h : Γ) * (k : Γ)) z - η (h : Γ) z|) ⊆ (Z : Set Γ) := by
      intro z hz
      have hne : η ((h * k : H) : Γ) z ≠ 0 ∨ η (h : Γ) z ≠ 0 := by
        by_contra hboth; push Not at hboth
        rw [Subgroup.coe_mul] at hboth
        exact Function.mem_support.mp hz (by rw [hboth.1, hboth.2, sub_self, abs_zero])
      refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e z, ?_, e.symm_apply_apply z⟩)
      exact hne.elim
        (fun h1 ↦ Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_product.mp
          (hmem_prod (h * k) h1)).1, (Finset.mem_product.mp (hmem_prod (h * k) h1)).2⟩)
        (fun h2 ↦ Finset.mem_product.mpr ⟨Finset.mem_union_right _ (Finset.mem_product.mp
          (hmem_prod h h2)).1, (Finset.mem_product.mp (hmem_prod h h2)).2⟩)
    have hk_mem : (k : Γ) ∈ K_H.map ιH := Finset.mem_map.mpr ⟨k, hk, rfl⟩
    rw [finsum_eq_sum_of_support_subset _ hU_supp]
    calc ∑ u ∈ U, |η_H (h * k) u - η_H h u|
        = ∑ u ∈ U, |∑ q ∈ Q_S, (η ((h : Γ) * (k : Γ)) (e.symm (u, q)) -
            η (h : Γ) (e.symm (u, q)))| := Finset.sum_congr rfl fun u _ ↦ by
          dsimp only [η_H]; rw [Subgroup.coe_mul, Finset.sum_sub_distrib]
      _ ≤ ∑ u ∈ U, ∑ q ∈ Q_S,
            |η ((h : Γ) * (k : Γ)) (e.symm (u, q)) - η (h : Γ) (e.symm (u, q))| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z ∈ Z, |η ((h : Γ) * (k : Γ)) z - η (h : Γ) z| := by
          rw [← Finset.sum_product', Finset.sum_map]; rfl
      _ = ∑ᶠ z : Γ, |η ((h : Γ) * (k : Γ)) z - η (h : Γ) z| :=
          (finsum_eq_sum_of_support_subset _ hZ_supp).symm
      _ < ε := hvar (h : Γ) hk_mem

/-- Yu's Property $\mathrm{A}$ pulls back along any injective group homomorphism `f : H →* Γ`. -/
theorem HasGroupPropertyA.of_injective {Γ H : Type*} [Group Γ] [Group H]
    (hΓ : HasGroupPropertyA Γ) (f : H →* Γ) (hf : Function.Injective f) : HasGroupPropertyA H :=
  (MonoidHom.ofInjective hf).hasGroupPropertyA_iff.mpr (hΓ.subgroup f.range)

/-- Dynamical exactness passes to arbitrary subgroups `H ≤ Γ`. -/
theorem IsExactDiscreteGroup.subgroup {Γ : Type*} [Group Γ] (hΓ : IsExactDiscreteGroup Γ)
    (H : Subgroup Γ) : IsExactDiscreteGroup H :=
  (hΓ.hasGroupPropertyA.subgroup H).isExactDiscreteGroup

private lemma finsum_dite_mem_subgroup {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    [DecidablePred (· ∈ H)] {U : Finset H} (f : H → ℝ) (hsupp : Function.support f ⊆ (U : Set H)) :
    (∑ᶠ z : Γ, if hz : z ∈ H then f ⟨z, hz⟩ else 0) = ∑ᶠ u : H, f u := by
  let ιH : H ↪ Γ := Function.Embedding.subtype (· ∈ H)
  let F : Γ → ℝ := fun z ↦ if hz : z ∈ H then f ⟨z, hz⟩ else 0
  let V : Finset Γ := U.map ιH
  have hF_supp : Function.support F ⊆ (V : Set Γ) := fun z hzF ↦ by
    by_cases hz : z ∈ H
    · have hfu : f ⟨z, hz⟩ ≠ 0 := by
        simpa only [F, hz, ↓reduceDIte] using Function.mem_support.mp hzF
      exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨z, hz⟩, Finset.mem_coe.mp (hsupp hfu), rfl⟩)
    · exact False.elim (Function.mem_support.mp hzF (by simp [F, hz]))
  calc (∑ᶠ z : Γ, F z) = ∑ z ∈ V, F z := finsum_eq_sum_of_support_subset F hF_supp
    _ = ∑ u ∈ U, F (u : Γ) := Finset.sum_map U ιH F
    _ = ∑ u ∈ U, f u := Finset.sum_congr rfl fun u _ ↦ by simp [F, u.2]
    _ = ∑ᶠ u : H, f u := (finsum_eq_sum_of_support_subset f hsupp).symm

/-- **Finite-index upward induction for Yu's Property $\mathrm{A}$**: if `H ≤ Γ` has finite index
and `HasGroupPropertyA H`, then `HasGroupPropertyA Γ`. -/
theorem HasGroupPropertyA.of_finiteIndex_subgroup {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    [H.FiniteIndex] (hH : HasGroupPropertyA H) : HasGroupPropertyA Γ := by
  classical
  have : Finite (Γ ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (Γ ⧸ H)
  intro K ε hε
  let R : Finset Γ := (Finset.univ : Finset (Γ ⧸ H)).image (fun q ↦ (Quot.out q)⁻¹)
  let K_H : Finset H := (R ×ˢ K).image (fun p ↦ rightCosetProj H (p.1 * p.2))
  obtain ⟨S_H, η_H, hnn_H, hsupp_H, hsum_H, hvar_H⟩ := hH K_H hε
  let S : Finset Γ := (R ×ˢ S_H).image (fun p ↦ p.1⁻¹ * (p.2 : Γ))
  let η : Γ → Γ → ℝ := fun x z ↦ if hz : z ∈ H then η_H (rightCosetProj H x) ⟨z, hz⟩ else 0
  have hτ_mem (x : Γ) : rightCosetRep H x ∈ R :=
    Finset.mem_image_of_mem _ (Finset.mem_univ (rightCosetQuot H x))
  have hsupp_finset (h : H) : Function.support (η_H h) ⊆ (S_H.image (h * ·) : Set H) := by
    intro u hu
    obtain ⟨s, hs, rfl⟩ := hsupp_H h hu
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem (h * ·) (Finset.mem_coe.mp hs))
  refine ⟨S, η, fun x z ↦ by dsimp only [η]; split_ifs <;> [exact hnn_H _ _; exact le_rfl],
    fun x z hz_supp ↦ ?_,
    fun x ↦ (finsum_dite_mem_subgroup H (η_H (rightCosetProj H x))
      (hsupp_finset (rightCosetProj H x))).trans (hsum_H (rightCosetProj H x)),
    fun x {k} hk ↦ ?_⟩
  · by_cases hz : z ∈ H
    · have hne : η_H (rightCosetProj H x) ⟨z, hz⟩ ≠ 0 := by
        simpa only [η, hz, ↓reduceDIte] using Function.mem_support.mp hz_supp
      obtain ⟨s_H, hs_H, heq_H⟩ := hsupp_H (rightCosetProj H x) hne
      have hs_mem : (rightCosetRep H x)⁻¹ * (s_H : Γ) ∈ S := Finset.mem_image.mpr
        ⟨(rightCosetRep H x, s_H), Finset.mem_product.mpr ⟨hτ_mem x, Finset.mem_coe.mp hs_H⟩, rfl⟩
      refine ⟨(rightCosetRep H x)⁻¹ * (s_H : Γ), Finset.mem_coe.mpr hs_mem, ?_⟩
      have hproj_eq : (rightCosetProj H x : Γ) = x * (rightCosetRep H x)⁻¹ :=
        eq_mul_inv_of_mul_eq (coe_rightCosetProj_mul_rightCosetRep H x)
      have hz_eq : (rightCosetProj H x : Γ) * (s_H : Γ) = z := congrArg Subtype.val heq_H
      change x * ((rightCosetRep H x)⁻¹ * (s_H : Γ)) = z
      rw [← mul_assoc, ← hproj_eq, hz_eq]
    · exact False.elim (Function.mem_support.mp hz_supp (by simp [η, hz]))
  · have hproj_mul :
        rightCosetProj H (x * k) =
          rightCosetProj H x * rightCosetProj H (rightCosetRep H x * k) := by
      conv_lhs => rw [← coe_rightCosetProj_mul_rightCosetRep H x, mul_assoc]
      exact rightCosetProj_mul_left H (rightCosetProj H x) (rightCosetRep H x * k)
    have hq_mem : rightCosetProj H (rightCosetRep H x * k) ∈ K_H :=
      Finset.mem_image.mpr ⟨(rightCosetRep H x, k), Finset.mem_product.mpr ⟨hτ_mem x, hk⟩, rfl⟩
    let U : Finset H :=
      S_H.image (rightCosetProj H (x * k) * ·) ∪ S_H.image (rightCosetProj H x * ·)
    have hdiff_supp :
        Function.support
          (fun u : H ↦ |η_H (rightCosetProj H (x * k)) u - η_H (rightCosetProj H x) u|) ⊆
          (U : Set H) := fun u hu ↦ by
      have hne : η_H (rightCosetProj H (x * k)) u ≠ 0 ∨ η_H (rightCosetProj H x) u ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact Function.mem_support.mp hu (by rw [hboth.1, hboth.2, sub_self, abs_zero])
      exact Finset.mem_coe.mpr (hne.elim
        (fun h1 ↦ Finset.mem_union_left _
          (Finset.mem_coe.mp (hsupp_finset (rightCosetProj H (x * k)) h1)))
        (fun h2 ↦ Finset.mem_union_right _
          (Finset.mem_coe.mp (hsupp_finset (rightCosetProj H x) h2))))
    have hpt (z : Γ) :
        |η (x * k) z - η x z| =
          if hz : z ∈ H then
            |η_H (rightCosetProj H (x * k)) ⟨z, hz⟩ - η_H (rightCosetProj H x) ⟨z, hz⟩|
          else 0 := by
      dsimp only [η]; split_ifs <;> simp
    simp_rw [hpt]
    rw [finsum_dite_mem_subgroup H _ hdiff_supp, hproj_mul]
    exact hvar_H (rightCosetProj H x) hq_mem

/-- For any finite-index subgroup `H ≤ Γ`, `HasGroupPropertyA Γ ↔ HasGroupPropertyA H`. -/
theorem hasGroupPropertyA_iff_of_finiteIndex {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    [H.FiniteIndex] : HasGroupPropertyA Γ ↔ HasGroupPropertyA H :=
  ⟨fun hΓ ↦ hΓ.subgroup H, HasGroupPropertyA.of_finiteIndex_subgroup H⟩

/-- Upward finite-index induction for `Group.IsExactDiscreteGroup`. -/
theorem IsExactDiscreteGroup.of_finiteIndex_subgroup {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    [H.FiniteIndex] (hH : IsExactDiscreteGroup H) : IsExactDiscreteGroup Γ :=
  (HasGroupPropertyA.of_finiteIndex_subgroup H hH.hasGroupPropertyA).isExactDiscreteGroup

/-- Finite-index subgroup equivalence for `Group.IsExactDiscreteGroup`. -/
theorem isExactDiscreteGroup_iff_of_finiteIndex {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    [H.FiniteIndex] : IsExactDiscreteGroup Γ ↔ IsExactDiscreteGroup H := by
  rw [← hasGroupPropertyA_iff_isExactDiscreteGroup, ← hasGroupPropertyA_iff_isExactDiscreteGroup,
    hasGroupPropertyA_iff_of_finiteIndex H]

end SubgroupAndFiniteIndex

/-! ### Day–Reiter–Følner Bridge to Property A, Witnesses, and Obstructions -/

section DayReiterBridge

/-- **Reiter $\ell^1$-Criterion to Yu's Property $\mathrm{A}$**: any group `Γ` admitting
almost-left-invariant finitely supported probability densities `p : Γ → ℝ` satisfies
`Group.HasGroupPropertyA` via left-translated profiles `η x z = p (x⁻¹ * z)`. -/
theorem hasGroupPropertyA_of_reiter {Γ : Type*} [Group Γ]
    (h : ∀ (K : Finset Γ) {ε : ℝ}, 0 < ε → ∃ p : Γ → ℝ,
      (∀ w : Γ, 0 ≤ p w) ∧ p.HasFiniteSupport ∧ (∑ᶠ w : Γ, p w = 1) ∧
        ∀ k ∈ K, ∑ᶠ w : Γ, |p (k⁻¹ * w) - p w| < ε) :
    HasGroupPropertyA Γ := by
  classical
  refine (isExactDiscreteGroup_iff_exists_isExactDiscreteWitness.mpr ?_).hasGroupPropertyA
  intro K ε hε
  obtain ⟨p, hp0, hpfin, hp1, hpvar⟩ := h K hε
  exact ⟨hpfin.toFinset, fun _ w ↦ p w, fun _ w ↦ hp0 w,
    fun _ w hw ↦ Finset.mem_coe.mpr (hpfin.mem_toFinset.mpr hw),
    fun _ ↦ hp1, fun _ {k} hk ↦ hpvar k hk⟩

end DayReiterBridge
end Group
/-- **Day–Reiter–Følner Bridge**: every group admitting counting-measure Følner sets
(`TauCeti.HasFoelnerSets`) satisfies Yu's Property $\mathrm{A}$ (`Group.HasGroupPropertyA`). -/
theorem TauCeti.HasFoelnerSets.hasGroupPropertyA {Γ : Type*} [Group Γ]
    (h : TauCeti.HasFoelnerSets Γ) : Group.HasGroupPropertyA Γ := by
  classical
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := discreteTopology_bot Γ
  have hAm : TauCeti.Amenable Γ := TauCeti.amenable_iff_hasFoelnerSets.mpr h
  refine Group.hasGroupPropertyA_of_reiter fun K {ε} hε ↦ ?_
  obtain ⟨p, hp0, hpfin, hp1, hpvar⟩ :=
    (TauCeti.amenable_iff_exists_sum_tsum_abs_sub_lt.mp hAm) K ε hε
  let S : Finset Γ := hpfin.toFinset
  have hzero_out : ∀ w : Γ, w ∉ S → p w = 0 := fun w hw ↦ by
    by_contra hne; exact hw (hpfin.mem_toFinset.mpr hne)
  have hsupp_S : Function.support p ⊆ (S : Set Γ) :=
    fun w hw ↦ Finset.mem_coe.mpr (hpfin.mem_toFinset.mpr hw)
  have htsum_p : (∑' w : Γ, p w) = ∑ w ∈ S, p w := tsum_eq_sum hzero_out
  refine ⟨p, fun w ↦ hp0 w, hpfin, ?_, fun k hk ↦ ?_⟩
  · rw [finsum_eq_sum_of_support_subset p hsupp_S, ← htsum_p, hp1]
  · let S_k : Finset Γ := S ∪ S.image (k * ·)
    have hzero_k : ∀ w : Γ, w ∉ S_k → |p (k⁻¹ * w) - p w| = 0 := fun w hw ↦ by
      have hw1 : k⁻¹ * w ∉ S := fun hm ↦ hw (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k⁻¹ * w, hm, mul_inv_cancel_left k w⟩))
      have hw2 : w ∉ S := fun hm ↦ hw (Finset.mem_union_left _ hm)
      rw [hzero_out _ hw1, hzero_out _ hw2, sub_self, abs_zero]
    have hsupp_k : Function.support (fun w ↦ |p (k⁻¹ * w) - p w|) ⊆ (S_k : Set Γ) := fun w hw ↦ by
      rw [Finset.mem_coe]; by_contra hnot; exact hw (hzero_k w hnot)
    have htsum_k : (∑' w : Γ, |p (k⁻¹ * w) - p w|) = ∑ w ∈ S_k, |p (k⁻¹ * w) - p w| :=
      tsum_eq_sum hzero_k
    rw [finsum_eq_sum_of_support_subset _ hsupp_k, ← htsum_k]
    exact (Finset.single_le_sum (fun g _ ↦ tsum_nonneg fun w ↦ abs_nonneg _) hk).trans_lt hpvar

/-- Every group admitting counting-measure Følner sets is dynamically exact. -/
theorem TauCeti.HasFoelnerSets.isExactDiscreteGroup {Γ : Type*} [Group Γ]
    (h : TauCeti.HasFoelnerSets Γ) : Group.IsExactDiscreteGroup Γ :=
  h.hasGroupPropertyA.isExactDiscreteGroup

/-- Every amenable discrete topological group (`TauCeti.Amenable`) satisfies Yu's Property
$\mathrm{A}$. -/
theorem TauCeti.Amenable.hasGroupPropertyA {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [DiscreteTopology Γ] (h : TauCeti.Amenable Γ) :
    Group.HasGroupPropertyA Γ :=
  (TauCeti.amenable_iff_hasFoelnerSets.mp h).hasGroupPropertyA

/-- Every amenable discrete topological group (`TauCeti.Amenable`) is dynamically exact. -/
theorem TauCeti.Amenable.isExactDiscreteGroup {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [DiscreteTopology Γ] (h : TauCeti.Amenable Γ) :
    Group.IsExactDiscreteGroup Γ :=
  h.hasGroupPropertyA.isExactDiscreteGroup

namespace Group
/-- Every virtually nilpotent group (`Group.IsVirtuallyNilpotent`) satisfies Yu's Property
$\mathrm{A}$. -/
theorem IsVirtuallyNilpotent.hasGroupPropertyA {Γ : Type*} [Group Γ]
    (h : IsVirtuallyNilpotent Γ) : HasGroupPropertyA Γ :=
  (TauCeti.HasFoelnerSets.of_isVirtuallyNilpotent h).hasGroupPropertyA

/-- Every virtually nilpotent group (`Group.IsVirtuallyNilpotent`) is dynamically exact. -/
theorem IsVirtuallyNilpotent.isExactDiscreteGroup {Γ : Type*} [Group Γ]
    (h : IsVirtuallyNilpotent Γ) : IsExactDiscreteGroup Γ :=
  h.hasGroupPropertyA.isExactDiscreteGroup

section ConcreteWitnesses

/-- `[Nontrivial]` infinite positive witness: `Multiplicative ℤ` satisfies Yu's Property
$\mathrm{A}$. -/
theorem hasGroupPropertyA_multiplicative_int : HasGroupPropertyA (Multiplicative ℤ) :=
  TauCeti.hasFoelnerSets_multiplicative_int.hasGroupPropertyA

/-- `[Nontrivial]` infinite positive witness: `Multiplicative ℤ` is dynamically exact. -/
theorem isExactDiscreteGroup_multiplicative_int : IsExactDiscreteGroup (Multiplicative ℤ) :=
  hasGroupPropertyA_multiplicative_int.isExactDiscreteGroup

/-- Two-point translated uniform probability kernel on `Multiplicative ℤ` assigning mass `1 / 2` to
`x` and `x * Multiplicative.ofAdd 1`. -/
noncomputable def intTwoPointDensity (x z : Multiplicative ℤ) : ℝ :=
  if z = x ∨ z = x * Multiplicative.ofAdd 1 then 1 / 2 else 0

/-- Evaluation of `Group.intTwoPointDensity`. -/
@[simp, grind =] theorem intTwoPointDensity_apply (x z : Multiplicative ℤ) :
    intTwoPointDensity x z = if z = x ∨ z = x * Multiplicative.ofAdd 1 then 1 / 2 else 0 := rfl

/-- Dirac delta probability kernel on `Multiplicative ℤ` assigning mass `1` to `z = x`. -/
noncomputable def intDiracDensity (x z : Multiplicative ℤ) : ℝ :=
  if z = x then 1 else 0

/-- Evaluation of `Group.intDiracDensity`. -/
@[simp, grind =] theorem intDiracDensity_apply (x z : Multiplicative ℤ) :
    intDiracDensity x z = if z = x then 1 else 0 := rfl

private lemma ofAdd_one_ne_one : Multiplicative.ofAdd (1 : ℤ) ≠ (1 : Multiplicative ℤ) := by
  decide

/-- `[Nontrivial]` positive witness for `Group.IsPropertyAWitness` on `Multiplicative ℤ`. -/
theorem isPropertyAWitness_intTwoPointDensity :
    IsPropertyAWitness {Multiplicative.ofAdd (1 : ℤ)} (3 / 2)
      {1, Multiplicative.ofAdd (1 : ℤ)} intTwoPointDensity := by
  refine ⟨fun x z ↦ by dsimp [intTwoPointDensity]; split_ifs <;> positivity,
    fun x z hz ↦ ?_, fun x ↦ ?_, fun x {k} hk ↦ ?_⟩
  · have hmem : z = x ∨ z = x * Multiplicative.ofAdd 1 := by
      by_contra hnot; exact Function.mem_support.mp hz (by simp [hnot])
    rcases hmem with rfl | rfl
    · exact ⟨1, by simp, mul_one z⟩
    · exact ⟨Multiplicative.ofAdd 1, by simp, rfl⟩
  · let F : Finset (Multiplicative ℤ) := {x, x * Multiplicative.ofAdd 1}
    have hne : x ≠ x * Multiplicative.ofAdd 1 := fun h ↦
      ofAdd_one_ne_one (mul_left_cancel (h.symm.trans (mul_one x).symm))
    have hsupp : Function.support (intTwoPointDensity x) ⊆ (F : Set (Multiplicative ℤ)) := by
      intro z hz
      have hmem : z = x ∨ z = x * Multiplicative.ofAdd 1 := by
        by_contra hnot; exact Function.mem_support.mp hz (by simp [hnot])
      simpa [F] using hmem
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair hne]
    simp only [intTwoPointDensity_apply, true_or, or_true, ↓reduceIte]; norm_num
  · rw [Finset.mem_singleton.mp hk]
    have hbc : (x * Multiplicative.ofAdd 1) * Multiplicative.ofAdd 1 =
        x * Multiplicative.ofAdd 2 := by rw [mul_assoc, ← ofAdd_add]; norm_num
    have hab : x ≠ x * Multiplicative.ofAdd 1 := fun h ↦
      ofAdd_one_ne_one (mul_left_cancel (h.symm.trans (mul_one x).symm))
    have hac : x ≠ x * Multiplicative.ofAdd 2 := fun h ↦ by
      have h0 : Multiplicative.toAdd x = Multiplicative.toAdd x + 2 :=
        congrArg Multiplicative.toAdd h
      omega
    have hbc_ne : x * Multiplicative.ofAdd 1 ≠ x * Multiplicative.ofAdd 2 := fun h ↦ by
      have h0 : Multiplicative.toAdd x + 1 = Multiplicative.toAdd x + 2 :=
        congrArg Multiplicative.toAdd h
      omega
    let F : Finset (Multiplicative ℤ) := {x, x * Multiplicative.ofAdd 2}
    have hval_a : |intTwoPointDensity (x * Multiplicative.ofAdd 1) x - intTwoPointDensity x x| =
        1 / 2 := by
      rw [intTwoPointDensity_apply, intTwoPointDensity_apply, hbc,
        ite_eq_right (not_or.mpr ⟨hab, hac⟩), ite_eq_left (Or.inl rfl)]
      norm_num
    have hval_c :
        |intTwoPointDensity (x * Multiplicative.ofAdd 1) (x * Multiplicative.ofAdd 2) -
          intTwoPointDensity x (x * Multiplicative.ofAdd 2)| = 1 / 2 := by
      rw [intTwoPointDensity_apply, intTwoPointDensity_apply, hbc,
        ite_eq_left (Or.inr rfl), ite_eq_right (not_or.mpr ⟨hac.symm, hbc_ne.symm⟩)]
      norm_num
    have hsupp :
        Function.support
          (fun z ↦ |intTwoPointDensity (x * Multiplicative.ofAdd 1) z - intTwoPointDensity x z|) ⊆
          (F : Set (Multiplicative ℤ)) := fun z hz ↦ by
      by_contra hnot
      simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hnot
      have hzero :
          |intTwoPointDensity (x * Multiplicative.ofAdd 1) z - intTwoPointDensity x z| = 0 := by
        by_cases hzb : z = x * Multiplicative.ofAdd 1
        · rw [hzb, intTwoPointDensity_apply, intTwoPointDensity_apply,
            ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl), sub_self, abs_zero]
        · rw [intTwoPointDensity_apply, intTwoPointDensity_apply, hbc,
            ite_eq_right (not_or.mpr ⟨hzb, hnot.2⟩), ite_eq_right (not_or.mpr ⟨hnot.1, hzb⟩),
            sub_self, abs_zero]
      exact Function.mem_support.mp hz hzero
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair hac, hval_a, hval_c]
    norm_num

/-- `[Nontrivial]` negative witness for `Group.IsPropertyAWitness` on `Multiplicative ℤ`: the Dirac
delta kernel fails tolerance `< 3 / 2` at `Multiplicative.ofAdd 1` (variation equals `2`). -/
theorem not_isPropertyAWitness_intDiracDensity :
    ¬ IsPropertyAWitness {Multiplicative.ofAdd (1 : ℤ)} (3 / 2) {1} intDiracDensity := by
  intro h
  have hlt := h.2.2.2 1 (Finset.mem_singleton_self (Multiplicative.ofAdd (1 : ℤ)))
  rw [one_mul] at hlt
  let F : Finset (Multiplicative ℤ) := {1, Multiplicative.ofAdd 1}
  have hsupp :
      Function.support
        (fun z ↦ |intDiracDensity (Multiplicative.ofAdd 1) z - intDiracDensity 1 z|) ⊆
        (F : Set (Multiplicative ℤ)) := fun z hz ↦ by
    by_contra hnot
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hnot
    exact Function.mem_support.mp hz (by simp [intDiracDensity_apply, hnot.1, hnot.2])
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair ofAdd_one_ne_one.symm] at hlt
  simp only [intDiracDensity_apply, ofAdd_one_ne_one.symm, ofAdd_one_ne_one, ↓reduceIte] at hlt
  norm_num at hlt

/-- `[Nontrivial]` positive witness for `Group.IsExactDiscreteWitness` on `Multiplicative ℤ`. -/
theorem isExactDiscreteWitness_intTwoPointDensity :
    IsExactDiscreteWitness {Multiplicative.ofAdd (1 : ℤ)} (3 / 2)
      {1, Multiplicative.ofAdd (1 : ℤ)} (fun x w ↦ intTwoPointDensity x (x * w)) :=
  isPropertyAWitness_intTwoPointDensity.toIsExactDiscreteWitness

/-- `[Nontrivial]` negative witness for `Group.IsExactDiscreteWitness` on `Multiplicative ℤ`: the
translated Dirac delta kernel fails tolerance `< 3 / 2` at `Multiplicative.ofAdd 1`. -/
theorem not_isExactDiscreteWitness_intDiracDensity :
    ¬ IsExactDiscreteWitness {Multiplicative.ofAdd (1 : ℤ)} (3 / 2) {1}
      (fun x w ↦ intDiracDensity x (x * w)) :=
  mt isPropertyAWitness_iff_isExactDiscreteWitness.mpr not_isPropertyAWitness_intDiracDensity

end ConcreteWitnesses

section Obstructions

/-- Every group failing Yu's Property $\mathrm{A}$ (`¬ Group.HasGroupPropertyA`) is infinite. -/
theorem infinite_of_not_hasGroupPropertyA {Γ : Type*} [Group Γ] (h : ¬ HasGroupPropertyA Γ) :
    Infinite Γ := not_finite_iff_infinite.mp fun _ ↦ h (hasGroupPropertyA_of_finite Γ)

/-- Every group failing Yu's Property $\mathrm{A}$ admits no counting-measure Følner sets. -/
theorem not_hasFoelnerSets_of_not_hasGroupPropertyA {Γ : Type*} [Group Γ]
    (h : ¬ HasGroupPropertyA Γ) : ¬ TauCeti.HasFoelnerSets Γ := fun hF ↦ h hF.hasGroupPropertyA

/-- Every discrete group failing Yu's Property $\mathrm{A}$ is non-amenable
(`¬ TauCeti.Amenable`). -/
theorem not_amenable_of_not_hasGroupPropertyA {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [DiscreteTopology Γ] (h : ¬ HasGroupPropertyA Γ) :
    ¬ TauCeti.Amenable Γ := fun ham ↦ h ham.hasGroupPropertyA

/-- Every group failing Yu's Property $\mathrm{A}$ is not virtually nilpotent. -/
theorem not_isVirtuallyNilpotent_of_not_hasGroupPropertyA {Γ : Type*} [Group Γ]
    (h : ¬ HasGroupPropertyA Γ) : ¬ IsVirtuallyNilpotent Γ := fun hvn ↦ h hvn.hasGroupPropertyA

/-- If `Γ` fails Yu's Property $\mathrm{A}$, no finite-index subgroup `H ≤ Γ` has Property
$\mathrm{A}$. -/
theorem not_hasGroupPropertyA_finiteIndex_subgroup {Γ : Type*} [Group Γ]
    (h : ¬ HasGroupPropertyA Γ) (H : Subgroup Γ) [H.FiniteIndex] : ¬ HasGroupPropertyA H :=
  fun hH ↦ h (.of_finiteIndex_subgroup H hH)

/-- If `Γ` fails Yu's Property $\mathrm{A}$, no finite-index subgroup `H ≤ Γ` is dynamically
exact. -/
theorem not_isExactDiscreteGroup_finiteIndex_subgroup {Γ : Type*} [Group Γ]
    (h : ¬ HasGroupPropertyA Γ) (H : Subgroup Γ) [H.FiniteIndex] : ¬ IsExactDiscreteGroup H :=
  fun hH ↦ not_hasGroupPropertyA_finiteIndex_subgroup h H hH.hasGroupPropertyA

/-- If `Γ` fails Yu's Property $\mathrm{A}$, no finite-index subgroup `H ≤ Γ` admits Følner sets. -/
theorem not_hasFoelnerSets_finiteIndex_subgroup {Γ : Type*} [Group Γ]
    (h : ¬ HasGroupPropertyA Γ) (H : Subgroup Γ) [H.FiniteIndex] : ¬ TauCeti.HasFoelnerSets H :=
  fun hH ↦ not_hasGroupPropertyA_finiteIndex_subgroup h H hH.hasGroupPropertyA

/-- Under Gromov's polynomial growth characterization in `Type u`, any group `Γ : Type u` failing
Yu's Property $\mathrm{A}$ has superpolynomial growth for every `Group.IsFiniteSymmGenSet S`. -/
theorem hasSuperpolynomialGrowthSet_of_not_hasGroupPropertyA.{u} {Γ : Type u} [Group Γ]
    (h : ¬ HasGroupPropertyA Γ)
    (hGromov : ∀ (G : Type u) [Group G] (S : Set G),
      IsFiniteSymmGenSet S → (IsVirtuallyNilpotent G ↔ HasWeaklyPolynomialGrowthSet S))
    {S : Set Γ} (hS : IsFiniteSymmGenSet S) : HasSuperpolynomialGrowthSet S :=
  hasSuperpolynomialGrowthSet_iff_not_hasWeaklyPolynomialGrowthSet.mpr fun hweak ↦
    not_isVirtuallyNilpotent_of_not_hasGroupPropertyA h ((hGromov Γ S hS).mpr hweak)

end Obstructions

/-! ### Gromov and Arzhantseva–Osajda Non-Property-A Monster Properties and Rigidity -/

section MonsterProperties

private theorem exists_mulEquiv_univ_of_fg.{u, v} {Γ : Type u} [Group Γ] (hfg : Group.FG Γ) :
    ∃ (Γ' : Type v) (_ : Group Γ'), Nonempty (Γ' ≃* Γ) := by
  classical
  obtain ⟨S, hS⟩ := Group.fg_iff.mp hfg
  let F : Finset Γ := hS.2.toFinset
  let n : ℕ := Fintype.card ↥F
  let eFin : ↥F ≃ Fin n := Fintype.equivFin ↥F
  let π : FreeGroup (Fin n) →* Γ := FreeGroup.lift fun i ↦ (eFin.symm i : Γ)
  have hsurj : Function.Surjective π := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hS.1, Subgroup.closure_le]
    exact fun x hx ↦ ⟨FreeGroup.of (eFin ⟨x, hS.2.mem_toFinset.mpr hx⟩), by simp [π]⟩
  let Q₀ : Type := FreeGroup (Fin n) ⧸ π.ker
  exact ⟨ULift.{v} Q₀, inferInstance,
    ⟨MulEquiv.ulift.trans (QuotientGroup.quotientKerEquivOfSurjective π hsurj)⟩⟩

/-- **Gromov's Random Non-Property-$\mathrm{A}$ Monster Property (2003)** in universe `u`:
existence of a finitely generated infinite group `Γ : Type u` failing Yu's Property $\mathrm{A}$. -/
def GromovRandomNonPropertyAMonster.{u} : Prop :=
  ∃ (Γ : Type u) (_ : Group Γ), Group.FG Γ ∧ Infinite Γ ∧ ¬ HasGroupPropertyA Γ

/-- Definitional unfolding of `Group.GromovRandomNonPropertyAMonster`. -/
theorem gromovRandomNonPropertyAMonster_def.{u} :
    GromovRandomNonPropertyAMonster.{u} =
      ∃ (Γ : Type u) (_ : Group Γ), Group.FG Γ ∧ Infinite Γ ∧ ¬ HasGroupPropertyA Γ := rfl

/-- Unfolding characterization of `Group.GromovRandomNonPropertyAMonster`. -/
@[simp, grind =] theorem gromovRandomNonPropertyAMonster_iff.{u} :
    GromovRandomNonPropertyAMonster.{u} ↔
      ∃ (Γ : Type u) (_ : Group Γ), Group.FG Γ ∧ Infinite Γ ∧ ¬ HasGroupPropertyA Γ := Iff.rfl

/-- **Arzhantseva–Osajda Haagerup Non-Property-$\mathrm{A}$ Property (2014)** in universe `u`:
existence of a finitely generated infinite group `Γ : Type u` satisfying
`TauCeti.HasHaagerupProperty` and failing Yu's Property $\mathrm{A}$. -/
def ArzhantsevaOsajdaHaagerupNonPropertyA.{u} : Prop :=
  ∃ (Γ : Type u) (_ : Group Γ),
    Group.FG Γ ∧ Infinite Γ ∧ TauCeti.HasHaagerupProperty Γ ∧ ¬ HasGroupPropertyA Γ

/-- Definitional unfolding of `Group.ArzhantsevaOsajdaHaagerupNonPropertyA`. -/
theorem arzhantsevaOsajdaHaagerupNonPropertyA_def.{u} :
    ArzhantsevaOsajdaHaagerupNonPropertyA.{u} =
      ∃ (Γ : Type u) (_ : Group Γ),
        Group.FG Γ ∧ Infinite Γ ∧ TauCeti.HasHaagerupProperty Γ ∧ ¬ HasGroupPropertyA Γ := rfl

/-- Unfolding characterization of `Group.ArzhantsevaOsajdaHaagerupNonPropertyA`. -/
@[simp, grind =] theorem arzhantsevaOsajdaHaagerupNonPropertyA_iff.{u} :
    ArzhantsevaOsajdaHaagerupNonPropertyA.{u} ↔
      ∃ (Γ : Type u) (_ : Group Γ),
        Group.FG Γ ∧ Infinite Γ ∧ TauCeti.HasHaagerupProperty Γ ∧ ¬ HasGroupPropertyA Γ := Iff.rfl

/-- Equivalence omitting `Infinite Γ`, since every group failing `Group.HasGroupPropertyA` is
automatically infinite (`Group.infinite_of_not_hasGroupPropertyA`). -/
theorem arzhantsevaOsajdaHaagerupNonPropertyA_iff_exists_fg.{u} :
    ArzhantsevaOsajdaHaagerupNonPropertyA.{u} ↔
      ∃ (Γ : Type u) (_ : Group Γ),
        Group.FG Γ ∧ TauCeti.HasHaagerupProperty Γ ∧ ¬ HasGroupPropertyA Γ :=
  ⟨fun ⟨Γ, hG, hfg, _, haT, hnA⟩ ↦ ⟨Γ, hG, hfg, haT, hnA⟩,
    fun ⟨Γ, hG, hfg, haT, hnA⟩ ↦
      ⟨Γ, hG, hfg, @infinite_of_not_hasGroupPropertyA Γ hG hnA, haT, hnA⟩⟩

/-- `Group.ArzhantsevaOsajdaHaagerupNonPropertyA` unconditionally implies
`Group.GromovRandomNonPropertyAMonster`. -/
theorem ArzhantsevaOsajdaHaagerupNonPropertyA.gromovRandomNonPropertyAMonster.{u}
    (hAO : ArzhantsevaOsajdaHaagerupNonPropertyA.{u}) : GromovRandomNonPropertyAMonster.{u} :=
  let ⟨Γ, hG, hfg, hinf, _, hnA⟩ := hAO
  ⟨Γ, hG, hfg, hinf, hnA⟩

private theorem gromovRandomNonPropertyAMonster_univ_imp.{u, v}
    (h : GromovRandomNonPropertyAMonster.{u}) : GromovRandomNonPropertyAMonster.{v} := by
  rcases h with ⟨Γ, _, hfg, _, hnA⟩
  obtain ⟨Γ', _, ⟨e⟩⟩ := exists_mulEquiv_univ_of_fg.{u, v} hfg
  have hnA' : ¬ HasGroupPropertyA Γ' := fun hA' ↦ hnA (e.hasGroupPropertyA_iff.mp hA')
  exact ⟨Γ', inferInstance, Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective,
    infinite_of_not_hasGroupPropertyA hnA', hnA'⟩

/-- Cross-universe equivalence of `Group.GromovRandomNonPropertyAMonster` across `u` and `v`. -/
theorem gromovRandomNonPropertyAMonster_iff_univ.{u, v} :
    GromovRandomNonPropertyAMonster.{u} ↔ GromovRandomNonPropertyAMonster.{v} :=
  ⟨gromovRandomNonPropertyAMonster_univ_imp, gromovRandomNonPropertyAMonster_univ_imp⟩

private theorem arzhantsevaOsajdaHaagerupNonPropertyA_univ_imp.{u, v}
    (h : ArzhantsevaOsajdaHaagerupNonPropertyA.{u}) :
    ArzhantsevaOsajdaHaagerupNonPropertyA.{v} := by
  rcases h with ⟨Γ, _, hfg, _, haT, hnA⟩
  obtain ⟨Γ', _, ⟨e⟩⟩ := exists_mulEquiv_univ_of_fg.{u, v} hfg
  have hnA' : ¬ HasGroupPropertyA Γ' := fun hA' ↦ hnA (e.hasGroupPropertyA_iff.mp hA')
  exact ⟨Γ', inferInstance, Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective,
    infinite_of_not_hasGroupPropertyA hnA', e.hasHaagerupProperty_iff.mpr haT, hnA'⟩

/-- Cross-universe equivalence of `Group.ArzhantsevaOsajdaHaagerupNonPropertyA` across `u` and
`v`. -/
theorem arzhantsevaOsajdaHaagerupNonPropertyA_iff_univ.{u, v} :
    ArzhantsevaOsajdaHaagerupNonPropertyA.{u} ↔ ArzhantsevaOsajdaHaagerupNonPropertyA.{v} :=
  ⟨arzhantsevaOsajdaHaagerupNonPropertyA_univ_imp, arzhantsevaOsajdaHaagerupNonPropertyA_univ_imp⟩

/-- **Full Rigidity Elimination of `Group.ArzhantsevaOsajdaHaagerupNonPropertyA`**: yields a
finitely generated infinite group `Γ : Type u` with `TauCeti.HasHaagerupProperty` that fails Yu's
Property $\mathrm{A}$, dynamical exactness, Følner amenability, and virtual nilpotency, admits no
finite-index subgroup with Property $\mathrm{A}$, dynamical exactness, or Følner sets, and contains
no infinite subgroup with Kazhdan's Property $(\mathrm{T})$. -/
theorem ArzhantsevaOsajdaHaagerupNonPropertyA.exists_rigidity_monster.{u}
    (hAO : ArzhantsevaOsajdaHaagerupNonPropertyA.{u}) :
    ∃ (Γ : Type u) (_ : Group Γ),
      Group.FG Γ ∧ Infinite Γ ∧
      TauCeti.HasHaagerupProperty Γ ∧
      ¬ HasGroupPropertyA Γ ∧
      ¬ IsExactDiscreteGroup Γ ∧
      ¬ TauCeti.HasFoelnerSets Γ ∧
      ¬ IsVirtuallyNilpotent Γ ∧
      (∀ H : Subgroup Γ, H.FiniteIndex →
        ¬ HasGroupPropertyA H ∧
        ¬ IsExactDiscreteGroup H ∧
        ¬ TauCeti.HasFoelnerSets H) ∧
      (∀ H : Subgroup Γ, Infinite H → ¬ (⊤ : Subgroup H).RelativePropertyT.{u}) := by
  rcases hAO with ⟨Γ, hG, hfg, hinf, haT, hnA⟩
  let _ := hG
  refine ⟨Γ, hG, hfg, hinf, haT, hnA,
    not_isExactDiscreteGroup_of_not_hasGroupPropertyA hnA,
    not_hasFoelnerSets_of_not_hasGroupPropertyA hnA,
    not_isVirtuallyNilpotent_of_not_hasGroupPropertyA hnA,
    fun H hfi ↦ ?_,
    fun H hH_inf ↦
      @not_relativePropertyT_top_of_infinite_subgroup_of_hasHaagerupProperty Γ hG haT H hH_inf⟩
  have : H.FiniteIndex := hfi
  exact ⟨not_hasGroupPropertyA_finiteIndex_subgroup hnA H,
    not_isExactDiscreteGroup_finiteIndex_subgroup hnA H,
    not_hasFoelnerSets_finiteIndex_subgroup hnA H⟩

/-- **Superpolynomial Rigidity Corollary under Gromov's Polynomial Growth Characterization**:
combining `Group.ArzhantsevaOsajdaHaagerupNonPropertyA` with Gromov's characterization of weakly
polynomial growth yields a finitely generated infinite Haagerup monster `Γ : Type u` satisfying all
subgroup rigidity exclusions and having superpolynomial growth (`Group.HasSuperpolynomialGrowthSet`)
for every finite unital symmetric generating set `S ⊆ Γ`. -/
theorem ArzhantsevaOsajdaHaagerupNonPropertyA.exists_superpolynomial_rigidity_monster.{u}
    (hAO : ArzhantsevaOsajdaHaagerupNonPropertyA.{u})
    (hGromov : ∀ (G : Type u) [Group G] (S : Set G),
      IsFiniteSymmGenSet S → (IsVirtuallyNilpotent G ↔ HasWeaklyPolynomialGrowthSet S)) :
    ∃ (Γ : Type u) (_ : Group Γ),
      Group.FG Γ ∧ Infinite Γ ∧
      TauCeti.HasHaagerupProperty Γ ∧
      ¬ HasGroupPropertyA Γ ∧
      ¬ IsExactDiscreteGroup Γ ∧
      ¬ TauCeti.HasFoelnerSets Γ ∧
      ¬ IsVirtuallyNilpotent Γ ∧
      (∀ H : Subgroup Γ, H.FiniteIndex →
        ¬ HasGroupPropertyA H ∧
        ¬ IsExactDiscreteGroup H ∧
        ¬ TauCeti.HasFoelnerSets H) ∧
      (∀ H : Subgroup Γ, Infinite H → ¬ (⊤ : Subgroup H).RelativePropertyT.{u}) ∧
      (∃ S : Set Γ, IsFiniteSymmGenSet S) ∧
      (∀ S : Set Γ, IsFiniteSymmGenSet S → HasSuperpolynomialGrowthSet S) := by
  obtain ⟨Γ, hG, hfg, hinf, haT, hnA, hnEx, hnF, hnVN, hFI, hT⟩ := hAO.exists_rigidity_monster
  let _ := hG
  exact ⟨Γ, hG, hfg, hinf, haT, hnA, hnEx, hnF, hnVN, hFI, hT,
    @exists_isFiniteSymmGenSet Γ hG hfg,
    fun S hS ↦ hasSuperpolynomialGrowthSet_of_not_hasGroupPropertyA hnA hGromov hS⟩

end MonsterProperties

/-! ### Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- Under standard Lean axioms, nonabelian step-2 nilpotent infinite base case: the integer
Heisenberg group
`TauCeti.HeisenbergGroup ℤ` satisfies Yu's Property $\mathrm{A}$. -/
theorem hasGroupPropertyA_heisenbergGroup_int : HasGroupPropertyA (TauCeti.HeisenbergGroup ℤ) :=
  gromov_baseCase_heisenberg_int.1.hasGroupPropertyA

/-- Under standard Lean axioms, nonabelian step-2 nilpotent infinite base case: the integer
Heisenberg group
`TauCeti.HeisenbergGroup ℤ` is dynamically exact (`Group.IsExactDiscreteGroup`). -/
theorem isExactDiscreteGroup_heisenbergGroup_int :
    IsExactDiscreteGroup (TauCeti.HeisenbergGroup ℤ) :=
  hasGroupPropertyA_heisenbergGroup_int.isExactDiscreteGroup

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (dropping `Infinite Γ`): no
finite group can fail
Yu's Property $\mathrm{A}$. -/
theorem not_exists_finite_not_hasGroupPropertyA.{u} :
    ¬ ∃ (Γ : Type u) (_ : Group Γ), Finite Γ ∧ ¬ HasGroupPropertyA Γ := by
  rintro ⟨Γ, hG, hfin, hnA⟩
  exact hnA (@hasGroupPropertyA_of_finite Γ hG hfin)

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (strengthening to virtually
nilpotent): no
virtually nilpotent group can fail Yu's Property $\mathrm{A}$. -/
theorem not_exists_virtuallyNilpotent_not_hasGroupPropertyA.{u} :
    ¬ ∃ (Γ : Type u) (_ : Group Γ), IsVirtuallyNilpotent Γ ∧ ¬ HasGroupPropertyA Γ := by
  rintro ⟨Γ, _, hvn, hnA⟩
  exact hnA hvn.hasGroupPropertyA

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (replacing
non-Property-$\mathrm{A}$ with
Kazhdan's Property $(\mathrm{T})$): no infinite group can simultaneously satisfy
`TauCeti.HasHaagerupProperty` and Kazhdan's Property $(\mathrm{T})$. -/
theorem not_exists_haagerup_infinite_propertyT.{u} :
    ¬ ∃ (Γ : Type u) (_ : Group Γ),
      Infinite Γ ∧ TauCeti.HasHaagerupProperty Γ ∧ (⊤ : Subgroup Γ).RelativePropertyT.{u} := by
  rintro ⟨Γ, hG, hinf, hH, hT⟩
  have hmap_top : (⊤ : Subgroup Γ).map Subgroup.topEquiv.symm.toMonoidHom = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ ⟨x.1, Subgroup.mem_top x.1, Subtype.ext rfl⟩
  have hT_top : (⊤ : Subgroup (⊤ : Subgroup Γ)).RelativePropertyT.{u} :=
    hmap_top ▸ hT.map Subgroup.topEquiv.symm.toMonoidHom
  have hfin_top : Finite (⊤ : Subgroup Γ) :=
    @finite_subgroup_of_hasHaagerupProperty_of_relativePropertyT_top.{u} Γ hG hH ⊤ hT_top
  have hfin : Finite Γ := Finite.of_equiv (⊤ : Subgroup Γ) Subgroup.topEquiv.toEquiv
  exact @not_finite Γ hinf hfin

end BaseCasesAndSharpness

/-! ### Canonical Arzhantseva–Osajda Megatheorem and Unconditional Corollaries -/

section CanonicalMegatheorem

/-- **Arzhantseva–Osajda Haagerup Non-Property-$\mathrm{A}$ Theorem** (Arzhantseva–Osajda
2014/2015, *Graphical small cancellation groups with the Haagerup property*; Osajda 2020,
*Geom. Topol.* 24, 2433–2467 & *Acta Math.* 225, 159–191; strengthening Gromov 2003,
*GAFA* 13, 73–146): there exists a finitely generated infinite group $\Gamma$ satisfying
`TauCeti.HasHaagerupProperty` and failing Yu's Property $\mathrm{A}$
(`¬ Group.HasGroupPropertyA`). -/
theorem arzhantsevaOsajda_haagerup_nonPropertyA :
    ∃ (Γ : Type) (_ : Group Γ),
      Group.FG Γ ∧ Infinite Γ ∧ TauCeti.HasHaagerupProperty Γ ∧ ¬ HasGroupPropertyA Γ := by
  have hnotA : ¬ HasGroupPropertyA OsajdaGroup := fun hA ↦
    osajdaGroup_not_propertyA_witness (hA osajdaGeneratorSet (by norm_num))
  exact ⟨OsajdaGroup, inferInstance, osajdaGroup_fg,
    infinite_of_not_hasGroupPropertyA hnotA, osajdaGroup_hasHaagerupProperty, hnotA⟩

/-- Universe-polymorphic Arzhantseva–Osajda Haagerup non-Property-$\mathrm{A}$ property
(`Group.ArzhantsevaOsajdaHaagerupNonPropertyA`) in every universe `u`. -/
theorem arzhantsevaOsajdaHaagerupNonPropertyA.{u} : ArzhantsevaOsajdaHaagerupNonPropertyA.{u} :=
  arzhantsevaOsajdaHaagerupNonPropertyA_iff_univ.{0, u}.mp arzhantsevaOsajda_haagerup_nonPropertyA

/-- Universe-polymorphic Gromov non-Property-$\mathrm{A}$ monster property
(`Group.GromovRandomNonPropertyAMonster`) in every universe `u`. -/
theorem gromovRandomNonPropertyAMonster.{u} : GromovRandomNonPropertyAMonster.{u} :=
  arzhantsevaOsajdaHaagerupNonPropertyA.gromovRandomNonPropertyAMonster

/-- **Unconditional Superpolynomial Growth of Non-Property-$\mathrm{A}$ Groups** (in Lean with
standard axioms): every
group `Γ : Type u` failing Yu's Property $\mathrm{A}$ has superpolynomial growth
(`Group.HasSuperpolynomialGrowthSet`) with respect to every finite symmetric generating set
containing `1`. -/
theorem hasSuperpolynomialGrowthSet_of_not_propertyA.{u} {Γ : Type u} [Group Γ]
    (h : ¬ HasGroupPropertyA Γ) {S : Set Γ} (hS : IsFiniteSymmGenSet S) :
    HasSuperpolynomialGrowthSet S :=
  hasSuperpolynomialGrowthSet_of_not_hasGroupPropertyA h
    (fun _ _ _ hS' ↦ isVirtuallyNilpotent_iff_hasWeaklyPolynomialGrowthSet hS') hS

/-- **Unconditional Haagerup Non-Property-$\mathrm{A}$ Rigidity Monster**: in every universe `u`,
there exists a finitely generated infinite group `Γ : Type u` with `TauCeti.HasHaagerupProperty`
that fails Yu's Property $\mathrm{A}$, dynamical exactness, Følner amenability, and virtual
nilpotency, admits no finite-index subgroup with Property $\mathrm{A}$, dynamical exactness, or
Følner sets, and contains no infinite subgroup with Kazhdan's Property $(\mathrm{T})$. -/
theorem exists_haagerup_nonPropertyA_rigidity_monster.{u} :
    ∃ (Γ : Type u) (_ : Group Γ),
      Group.FG Γ ∧ Infinite Γ ∧
      TauCeti.HasHaagerupProperty Γ ∧
      ¬ HasGroupPropertyA Γ ∧
      ¬ IsExactDiscreteGroup Γ ∧
      ¬ TauCeti.HasFoelnerSets Γ ∧
      ¬ IsVirtuallyNilpotent Γ ∧
      (∀ H : Subgroup Γ, H.FiniteIndex →
        ¬ HasGroupPropertyA H ∧
        ¬ IsExactDiscreteGroup H ∧
        ¬ TauCeti.HasFoelnerSets H) ∧
      (∀ H : Subgroup Γ, Infinite H → ¬ (⊤ : Subgroup H).RelativePropertyT.{u}) :=
  arzhantsevaOsajdaHaagerupNonPropertyA.exists_rigidity_monster

/-- **Unconditional Superpolynomial Haagerup Non-Property-$\mathrm{A}$ Monster**: in every
universe `u`, there exists a finitely generated infinite group `Γ : Type u` with
`TauCeti.HasHaagerupProperty` satisfying all subgroup rigidity exclusions and having
superpolynomial growth (`Group.HasSuperpolynomialGrowthSet`) with respect to every finite symmetric
generating set containing `1`. -/
@[megatheorem_corollary]
theorem exists_haagerup_nonPropertyA_superpolynomial_monster.{u} :
    ∃ (Γ : Type u) (_ : Group Γ),
      Group.FG Γ ∧ Infinite Γ ∧
      TauCeti.HasHaagerupProperty Γ ∧
      ¬ HasGroupPropertyA Γ ∧
      ¬ IsExactDiscreteGroup Γ ∧
      ¬ TauCeti.HasFoelnerSets Γ ∧
      ¬ IsVirtuallyNilpotent Γ ∧
      (∀ H : Subgroup Γ, H.FiniteIndex →
        ¬ HasGroupPropertyA H ∧
        ¬ IsExactDiscreteGroup H ∧
        ¬ TauCeti.HasFoelnerSets H) ∧
      (∀ H : Subgroup Γ, Infinite H → ¬ (⊤ : Subgroup H).RelativePropertyT.{u}) ∧
      (∃ S : Set Γ, IsFiniteSymmGenSet S) ∧
      (∀ S : Set Γ, IsFiniteSymmGenSet S → HasSuperpolynomialGrowthSet S) :=
  arzhantsevaOsajdaHaagerupNonPropertyA.exists_superpolynomial_rigidity_monster
    (fun _ _ _ hS' ↦ isVirtuallyNilpotent_iff_hasWeaklyPolynomialGrowthSet hS')

end CanonicalMegatheorem

end Group

