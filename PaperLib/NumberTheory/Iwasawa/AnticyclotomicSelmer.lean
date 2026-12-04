module

public import PaperLib.NumberTheory.Iwasawa.Anticyclotomic
public import PaperLib.NumberTheory.Iwasawa.Nakayama
public import PaperLib.NumberTheory.Iwasawa.PoitouTate
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Comparison
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant

import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Imprimitive Selmer Structures and Iwasawa Invariant Comparisons

This module formalizes $S$-imprimitive Selmer structures obtained by relaxing local conditions at a
set $S$ of places, exact kernel sequences relating primitive and $S$-imprimitive Selmer groups,
and $\mu$- and $\lambda$-invariant comparison lemmas for finitely generated torsion modules over
power series Iwasawa algebras $\mathcal{O}\llbracket X \rrbracket$:

1. **Imprimitive Selmer structures (`Iwasawa.imprimitiveSelmerStructure`,
   `Iwasawa.imprimitiveSelmerGroup`)**: relaxing `SelmerStructure.localCondition` to `⊤` on `S`,
   with `@[simp]`/`_def`/`_iff` unfolding, empty-set identity, subset monotonicity, and the exact
   localization kernel theorem `Iwasawa.mem_ker_imprimitiveQuotientMap_iff`.
2. **Vanishing $\mu$-invariant and $\lambda$-invariant additivity
   (`Iwasawa.HasVanishingMuInvariant`,
   `Iwasawa.lambdaInvariant_eq_add_of_exact_of_hasVanishingMuInvariant`)**: exact-sequence
   heredity and additivity of $(\mu = 0, \lambda)$, generic rank identity over
   $\mathrm{Frac}(\mathcal{O})$, and characterization via finiteness over $\mathcal{O}$.
3. **Concrete standard-axiom positive and negative witnesses**:
   `Iwasawa.hasVanishingMuInvariant_witnesses` and `Iwasawa.imprimitiveSelmerGroup_empty_witness`.
-/

@[expose] public section

open scoped Pointwise PowerSeries TensorProduct

namespace Iwasawa

/-! ### 1. Imprimitive Selmer Structures and Exact Kernel Sequences -/

section ImprimitiveSelmer

open TauCeti.ContCohomology

variable {G : Type*} [Monoid G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {ι : Type*} {H : ι → Type*} [∀ i, Monoid (H i)] [∀ i, TopologicalSpace (H i)]
  {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, TopologicalSpace (N i)]
  [∀ i, IsTopologicalAddGroup (N i)] [∀ i, DistribMulAction (H i) (N i)]
  [∀ i, ContinuousSMul (H i) (N i)]
  (𝓕 : SelmerStructure G M H N)

/-- The **$S$-imprimitive Selmer structure** obtained from `𝓕` by relaxing the local condition at
every place `i ∈ S` to `⊤`. -/
noncomputable def imprimitiveSelmerStructure (S : Set ι) : SelmerStructure G M H N where
  groupHom := 𝓕.groupHom
  coeffHom := 𝓕.coeffHom
  continuous_coeffHom := 𝓕.continuous_coeffHom
  coeffHom_smul := 𝓕.coeffHom_smul
  localCondition i := by
    classical
    exact if i ∈ S then ⊤ else 𝓕.localCondition i

omit [IsTopologicalAddGroup M] [ContinuousSMul G M] in
/-- Definitional unfolding of `Iwasawa.imprimitiveSelmerStructure`. -/
theorem imprimitiveSelmerStructure_def (S : Set ι) (i : ι) :
    (imprimitiveSelmerStructure 𝓕 S).localCondition i =
      @ite _ (i ∈ S) (Classical.propDecidable _) ⊤ (𝓕.localCondition i) :=
  rfl

omit [IsTopologicalAddGroup M] [ContinuousSMul G M] in
/-- At a place `i ∈ S`, the `S`-imprimitive local condition is `⊤`. -/
@[simp, grind =]
theorem imprimitiveSelmerStructure_localCondition_of_mem {S : Set ι} {i : ι} (hi : i ∈ S) :
    (imprimitiveSelmerStructure 𝓕 S).localCondition i = ⊤ :=
  (@ite_eq_left_iff _ (i ∈ S) (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hi h

omit [IsTopologicalAddGroup M] [ContinuousSMul G M] in
/-- At a place `i ∉ S`, the `S`-imprimitive local condition coincides with `𝓕.localCondition i`. -/
@[simp, grind =]
theorem imprimitiveSelmerStructure_localCondition_of_notMem {S : Set ι} {i : ι} (hi : i ∉ S) :
    (imprimitiveSelmerStructure 𝓕 S).localCondition i = 𝓕.localCondition i :=
  (@ite_eq_right_iff _ (i ∈ S) (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hi

omit [IsTopologicalAddGroup M] [ContinuousSMul G M] in
/-- The `∅`-imprimitive Selmer structure equals the primitive Selmer structure `𝓕`. -/
@[simp]
theorem imprimitiveSelmerStructure_empty : imprimitiveSelmerStructure 𝓕 ∅ = 𝓕 := by
  cases 𝓕
  simp [imprimitiveSelmerStructure]

/-- Localization along `imprimitiveSelmerStructure 𝓕 S` agrees with `𝓕.localization`. -/
@[simp]
theorem imprimitiveSelmerStructure_localization (S : Set ι) (i : ι) :
    (imprimitiveSelmerStructure 𝓕 S).localization i = 𝓕.localization i := by
  rw [SelmerStructure.localization_eq_explicitMap1, SelmerStructure.localization_eq_explicitMap1]
  rfl

/-- The **$S$-imprimitive Selmer group** associated to `𝓕` and `S : Set ι`. -/
noncomputable def imprimitiveSelmerGroup (S : Set ι) : AddSubgroup (H1 G M) :=
  (imprimitiveSelmerStructure 𝓕 S).selmerGroup

/-- Definitional unfolding of `Iwasawa.imprimitiveSelmerGroup`. -/
theorem imprimitiveSelmerGroup_def (S : Set ι) :
    imprimitiveSelmerGroup 𝓕 S = (imprimitiveSelmerStructure 𝓕 S).selmerGroup :=
  rfl

/-- Membership characterization for `Iwasawa.imprimitiveSelmerGroup`: `c` lies in the
`S`-imprimitive Selmer group iff `𝓕.localization i c ∈ 𝓕.localCondition i` for all `i ∉ S`. -/
@[simp, grind =]
theorem mem_imprimitiveSelmerGroup_iff (S : Set ι) {c : H1 G M} :
    c ∈ imprimitiveSelmerGroup 𝓕 S ↔ ∀ i : ι, i ∉ S → 𝓕.localization i c ∈ 𝓕.localCondition i := by
  rw [imprimitiveSelmerGroup_def, SelmerStructure.mem_selmerGroup_iff]
  simp only [imprimitiveSelmerStructure_localization]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · have hi' := h i
    rwa [imprimitiveSelmerStructure_localCondition_of_notMem 𝓕 hi] at hi'
  · by_cases hi : i ∈ S
    · rw [imprimitiveSelmerStructure_localCondition_of_mem 𝓕 hi]
      exact trivial
    · rw [imprimitiveSelmerStructure_localCondition_of_notMem 𝓕 hi]
      exact h i hi

/-- The `∅`-imprimitive Selmer group equals the primitive Selmer group `𝓕.selmerGroup`. -/
@[simp]
theorem imprimitiveSelmerGroup_empty : imprimitiveSelmerGroup 𝓕 ∅ = 𝓕.selmerGroup := by
  rw [imprimitiveSelmerGroup_def, imprimitiveSelmerStructure_empty]

/-- Monotonicity of `imprimitiveSelmerGroup` with respect to inclusion of sets of places `S₁ ⊆ S₂`.
-/
theorem imprimitiveSelmerGroup_mono {S₁ S₂ : Set ι} (hS : S₁ ⊆ S₂) :
    imprimitiveSelmerGroup 𝓕 S₁ ≤ imprimitiveSelmerGroup 𝓕 S₂ := by
  intro c hc
  rw [mem_imprimitiveSelmerGroup_iff] at hc ⊢
  exact fun i hi₂ ↦ hc i fun hi₁ ↦ hi₂ (hS hi₁)

/-- The primitive Selmer group is contained in every `S`-imprimitive Selmer group. -/
theorem selmerGroup_le_imprimitiveSelmerGroup (S : Set ι) :
    𝓕.selmerGroup ≤ imprimitiveSelmerGroup 𝓕 S := by
  rw [← imprimitiveSelmerGroup_empty 𝓕]
  exact imprimitiveSelmerGroup_mono 𝓕 (Set.empty_subset S)

/-- The localization quotient map from the `S`-imprimitive Selmer group to
`∀ i : S, H1 (H i) (N i) ⧸ 𝓕.localCondition i`. -/
noncomputable def imprimitiveQuotientMap (S : Set ι) :
    imprimitiveSelmerGroup 𝓕 S →+ ∀ i : S, H1 (H i.1) (N i.1) ⧸ 𝓕.localCondition i.1 where
  toFun c i := QuotientAddGroup.mk' (𝓕.localCondition i.1) (𝓕.localization i.1 c.1)
  map_zero' := by
    ext i
    simp
  map_add' c₁ c₂ := by
    ext i
    simp

/-- Definitional evaluation of `Iwasawa.imprimitiveQuotientMap`. -/
theorem imprimitiveQuotientMap_apply (S : Set ι)
    (c : imprimitiveSelmerGroup 𝓕 S) (i : S) :
    imprimitiveQuotientMap 𝓕 S c i =
      QuotientAddGroup.mk' (𝓕.localCondition i.1) (𝓕.localization i.1 c.1) :=
  rfl

/-- **Exact kernel sequence between primitive and `S`-imprimitive Selmer groups**: an element
`c ∈ imprimitiveSelmerGroup 𝓕 S` lies in the kernel of `imprimitiveQuotientMap 𝓕 S` if and only if
its underlying cohomology class belongs to the primitive Selmer group `𝓕.selmerGroup`. -/
@[grind =]
theorem mem_ker_imprimitiveQuotientMap_iff (S : Set ι) (c : imprimitiveSelmerGroup 𝓕 S) :
    c ∈ (imprimitiveQuotientMap 𝓕 S).ker ↔ (c : H1 G M) ∈ 𝓕.selmerGroup := by
  rw [AddMonoidHom.mem_ker, funext_iff, SelmerStructure.mem_selmerGroup_iff]
  simp only [imprimitiveQuotientMap_apply, Pi.zero_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ h i.1⟩
  by_cases hi : i ∈ S
  · exact h ⟨i, hi⟩
  · exact (mem_imprimitiveSelmerGroup_iff 𝓕 S).mp c.2 i hi

end ImprimitiveSelmer

/-! ### 2. Vanishing $\mu$-Invariant and $\lambda$-Invariant Additivity -/

section IwasawaInvariants

/-- A module `M` over the power series algebra `O⟦X⟧` has **torsion with vanishing $\mu$-invariant**
if `Module.IsTorsion O⟦X⟧ M` and `TauCeti.Iwasawa.muInvariant O M = 0`. -/
def HasVanishingMuInvariant (O M : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O⟦X⟧ M] : Prop :=
  Module.IsTorsion O⟦X⟧ M ∧ TauCeti.Iwasawa.muInvariant O M = 0

/-- Definitional unfolding of `Iwasawa.HasVanishingMuInvariant`. -/
theorem hasVanishingMuInvariant_def (O M : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O⟦X⟧ M] :
    HasVanishingMuInvariant O M =
      (Module.IsTorsion O⟦X⟧ M ∧ TauCeti.Iwasawa.muInvariant O M = 0) :=
  rfl

/-- Equivalence characterization of `Iwasawa.HasVanishingMuInvariant`. -/
@[simp, grind =]
theorem hasVanishingMuInvariant_iff (O M : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O⟦X⟧ M] :
    HasVanishingMuInvariant O M ↔
      Module.IsTorsion O⟦X⟧ M ∧ TauCeti.Iwasawa.muInvariant O M = 0 :=
  Iff.rfl

/-- Every subsingleton `O⟦X⟧`-module satisfies `HasVanishingMuInvariant`. -/
theorem hasVanishingMuInvariant_of_subsingleton (O M : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O⟦X⟧ M] [Subsingleton M] :
    HasVanishingMuInvariant O M :=
  ⟨fun _ ↦ ⟨⟨1, Submonoid.one_mem _⟩, Subsingleton.elim _ _⟩,
    TauCeti.Iwasawa.muInvariant_eq_zero_of_isTorsionFree (O := O) (M := M)⟩

/-- For a finitely generated `O⟦X⟧`-module `M`, `HasVanishingMuInvariant O M` is equivalent to
finiteness over the base ring `O`. -/
theorem hasVanishingMuInvariant_iff_module_finite (O M : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [Finite (IsLocalRing.ResidueField O)]
    [AddCommGroup M] [Module O M] [Module O⟦X⟧ M]
    [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M] :
    HasVanishingMuInvariant O M ↔ Module.Finite O M :=
  (module_finite_iff_isTorsion_and_muInvariant_eq_zero (O := O) (M := M)).symm

/-- **Exact-sequence additivity of $(\mu = 0, \lambda)$**: if
`0 → M₁ →[f] M₂ →[g] M₃ → 0` is a short exact sequence of finitely generated `O⟦X⟧`-modules and
`M₂` is `O⟦X⟧`-torsion with `μ(M₂) = 0`, then `M₁` and `M₃` are also `O⟦X⟧`-torsion with
`μ(M₁) = μ(M₃) = 0`, and `λ(M₂) = λ(M₁) + λ(M₃)`. -/
theorem lambdaInvariant_eq_add_of_exact_of_hasVanishingMuInvariant
    {O M₁ M₂ M₃ : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [AddCommGroup M₁] [Module O⟦X⟧ M₁]
    [AddCommGroup M₂] [Module O⟦X⟧ M₂] [Module.Finite O⟦X⟧ M₂]
    [AddCommGroup M₃] [Module O⟦X⟧ M₃]
    {f : M₁ →ₗ[O⟦X⟧] M₂} {g : M₂ →ₗ[O⟦X⟧] M₃}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hM₂ : HasVanishingMuInvariant O M₂) :
    HasVanishingMuInvariant O M₁ ∧ HasVanishingMuInvariant O M₃ ∧
      TauCeti.Iwasawa.lambdaInvariant O M₂ =
        TauCeti.Iwasawa.lambdaInvariant O M₁ + TauCeti.Iwasawa.lambdaInvariant O M₃ := by
  have hmu_eq := TauCeti.Iwasawa.muInvariant_eq_add_of_exact (O := O) hM₂.1 hfg hf hg
  rw [hM₂.2] at hmu_eq
  have hmu₁ : TauCeti.Iwasawa.muInvariant O M₁ = 0 := by omega
  have hmu₃ : TauCeti.Iwasawa.muInvariant O M₃ = 0 := by omega
  have htors₁ : Module.IsTorsion O⟦X⟧ M₁ :=
    hM₂.1.of_injective hf
  have htors₃ : Module.IsTorsion O⟦X⟧ M₃ :=
    hM₂.1.of_surjective hg
  have hlam_eq := TauCeti.Iwasawa.lambdaInvariant_eq_add_of_exact (O := O) hM₂.1 hfg hf hg
  exact ⟨⟨htors₁, hmu₁⟩, ⟨htors₃, hmu₃⟩, hlam_eq⟩

/-- When `M` has `HasVanishingMuInvariant O M`, its Iwasawa $\lambda$-invariant equals the
generic vector-space dimension `Module.finrank (FractionRing O) (FractionRing O ⊗[O] M)`. -/
theorem finrank_fractionRing_eq_lambdaInvariant_of_hasVanishingMuInvariant
    {O M : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [Finite (IsLocalRing.ResidueField O)]
    [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M]
    (hM : HasVanishingMuInvariant O M) :
    Module.finrank (FractionRing O) (FractionRing O ⊗[O] M) =
      TauCeti.Iwasawa.lambdaInvariant O M :=
  finrank_tensorProduct_fractionRing_eq_lambdaInvariant hM.1 hM.2

end IwasawaInvariants

/-! ### 3. Concrete Positive and Negative Witnesses (under standard Lean axioms) -/

section Witnesses

/-- **Positive and negative witnesses for `HasVanishingMuInvariant`**: for every prime `p`,
`ℤ_[p]⟦X⟧ ⧸ (X - p)` is nontrivial, satisfies `HasVanishingMuInvariant ℤ_[p]`, and has
`λ = 1`, whereas `ℤ_[p]⟦X⟧ ⧸ (p)` is torsion with `μ = 1 ≠ 0` (`¬ HasVanishingMuInvariant`). -/
theorem hasVanishingMuInvariant_witnesses (p : ℕ) [Fact p.Prime] :
    let M₀ := ℤ_[p]⟦X⟧ ⧸
      Ideal.span {((Polynomial.X - Polynomial.C (p : ℤ_[p]) : Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧)}
    let M₁ := ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p])}
    Nontrivial M₀ ∧ HasVanishingMuInvariant ℤ_[p] M₀ ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M₀ = 1 ∧
      Nontrivial M₁ ∧ ¬ HasVanishingMuInvariant ℤ_[p] M₁ := by
  obtain ⟨hnt₀, _, _, htors₀, hmu₀, hlam₀⟩ := padicInt_quotient_X_sub_p_mu_zero_witness p
  obtain ⟨hnt₁, htors₁, hmu₁, _⟩ := padicInt_quotient_C_p_mu_one_witness p
  refine ⟨hnt₀, ⟨htors₀, hmu₀⟩, hlam₀.1, hnt₁, fun h ↦ ?_⟩
  have h10 := hmu₁.symm.trans h.2
  exact Nat.one_ne_zero h10

/-- **Positive witness for `imprimitiveSelmerGroup` and `mem_ker_imprimitiveQuotientMap_iff`**:
on the trivial Selmer structure over `Unit` with `Unit` coefficients and empty set `∅`,
`imprimitiveSelmerGroup 𝓕 ∅` equals `𝓕.selmerGroup` and every element of
`imprimitiveSelmerGroup 𝓕 ∅` lies in `(imprimitiveQuotientMap 𝓕 ∅).ker`. -/
theorem imprimitiveSelmerGroup_empty_witness :
    let _ : ContinuousAdd Unit := ⟨continuous_const⟩
    let _ : ContinuousNeg Unit := ⟨continuous_const⟩
    let _ : IsTopologicalAddGroup Unit := ⟨⟩
    let _ : ContinuousSMul Unit Unit := ⟨continuous_const⟩
    let 𝓕 : TauCeti.ContCohomology.SelmerStructure Unit Unit
        (fun _ : Unit ↦ Unit) (fun _ : Unit ↦ Unit) :=
      { groupHom := fun _ ↦ ContinuousMonoidHom.id Unit
        coeffHom := fun _ ↦ AddMonoidHom.id Unit
        continuous_coeffHom := fun _ ↦ continuous_id
        coeffHom_smul := fun _ _ _ ↦ rfl
        localCondition := fun _ ↦ ⊥ }
    imprimitiveSelmerGroup 𝓕 ∅ = 𝓕.selmerGroup ∧
      ∀ c : imprimitiveSelmerGroup 𝓕 ∅, c ∈ (imprimitiveQuotientMap 𝓕 ∅).ker := by
  intro _ _ _ _ 𝓕
  refine ⟨imprimitiveSelmerGroup_empty 𝓕, fun c ↦ ?_⟩
  rw [mem_ker_imprimitiveQuotientMap_iff]
  simpa [imprimitiveSelmerGroup_empty] using c.2

end Witnesses

end Iwasawa

end
