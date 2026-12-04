module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Compactum
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.ForcingPoset
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Ordinal
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Support-Separated Forcing under Martin's Axiom and the Independence Dichotomy

This module completes the forcing side of the consistency and independence phenomenon for
uncountable biorthogonal systems in Banach spaces and synthesizes all five sections of the chapter
into a single unified dichotomy theorem:

1. **Support-separated `MA(ℵ₁)` biorthogonal extraction**:
   combining `Order.SupportDisjointPoset.hasCountableChainCondition` with
   `Order.exists_aleph_one_subset_biUnion_pfilter_of_martinsAxiom` extracts, under `MA(ℵ₁)`, an
   `ℵ₁`-sized pairwise footprint-disjoint biorthogonal subfamily from any diagonally normalized
   candidate family `(x, f)` governed by finite coordinate footprints `S, F : ι → Set Γ` with
   point-countable diagonal overlap and uncountably many disjoint-support one-point extensions.
2. **Explicit `ℓ^∞(ℕ ⊕ ω₁, ℝ)` candidate model**:
   decomposing each countable ordinal `α < ω₁` as `α = ω * (α / ω) + n(α)` (`n(α) ∈ ℕ`), we define
   footprints `S(α) = {inl n(α), inr α}` and `F(α) = {inl (n(α) + 1), inr α}` together with
   unit-norm vectors `x_α = e_{inl n(α)} + e_{inr α}` and norm-`2` continuous functionals
   `f_α = ev_{inl (n(α) + 1)} + ev_{inr α}` in `ℓ^∞(ℕ ⊕ ω₁, ℝ)`. We prove in ZFC that this model
   satisfies every forcing hypothesis (a)–(d) while failing biorthogonality across all `ℵ₁`
   countable limit ordinals `λ < ω₁` (`f_λ(x_{λ + 1}) = 1`).
3. **Unified consistency and independence dichotomy**:
   `NormedSpace.banach_biorthogonal_consistency_dichotomy` packages the ZFC baseline, the `CH`
   versus `MA(ℵ₁)` cardinal dichotomy, Kunen's finite-power dual spread obstruction, and `MA(ℵ₁)`
   forcing extraction into a single theorem, alongside `[Nontrivial]` positive and negative `ccc`
   witnesses for `NormedSpace.BiorthogonalPoset`.

## Main declarations

- `Module.exists_mk_eq_aleph_one_isBiorthogonal_of_supportDisjoint_of_martinsAxiom`,
  `NormedSpace.exists_mk_eq_aleph_one_isBiorthogonal_of_supportDisjoint_of_martinsAxiom`
- `NormedSpace.omegaOneNatPart`, `NormedSpace.omegaOneLimitPart`,
  `NormedSpace.omegaOneLimitPart_add_omegaOneNatPart`,
  `NormedSpace.omegaOnePrimalFootprint`, `NormedSpace.omegaOneDualFootprint`,
  `NormedSpace.lpInftyEvalCLM`, `NormedSpace.omegaOneSupportVec`,
  `NormedSpace.omegaOneSupportDual`, `NormedSpace.omegaOneSupportModel_spec`
- `NormedSpace.banach_biorthogonal_consistency_dichotomy`,
  `NormedSpace.exists_nontrivial_biorthogonalPoset_knaster_and_not_ccc`
-/

public section

open Filter Set

universe u v w z

/-! ### Support-separated `MA(ℵ₁)` biorthogonal extraction -/

namespace Module

/-- **Support-separated algebraic biorthogonal extraction under `MA(ℵ₁)`**: if `(x, f)` is
diagonally normalized (`f i (x i) = 1`), off-diagonal footprint disjointness `Disjoint (F i) (S j)`
forces `f i (x j) = 0`, all footprints `S i, F i : Set Γ` are finite with point-countable diagonal
overlap `{i | γ ∈ F i ∩ S i}`, and every condition `s : Order.SupportDisjointPoset S F` admits
uncountably many disjoint-support one-point extensions, then under `MA(ℵ₁)` there exists a subset
`J : Set ι` of exact cardinality `ℵ₁` on which `(x, f)` is biorthogonal and pairwise
footprint-disjoint. -/
theorem exists_mk_eq_aleph_one_isBiorthogonal_of_supportDisjoint_of_martinsAxiom
    {R : Type v} {M : Type w} {ι : Type u} {Γ : Type z}
    [Semiring R] [AddCommMonoid M] [Module R M]
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {x : ι → M} {f : ι → Module.Dual R M} {S F : ι → Set Γ}
    (hS : ∀ i, (S i).Finite) (hF : ∀ i, (F i).Finite)
    (hdiag : ∀ i, f i (x i) = 1)
    (hoff : ∀ {i j : ι}, i ≠ j → Disjoint (F i) (S j) → f i (x j) = 0)
    (hoverlap : ∀ γ : Γ, {i : ι | γ ∈ F i ∩ S i}.Countable)
    (hext : ∀ s : Order.SupportDisjointPoset S F,
      ¬ {i : ι | (insert i (s : Set ι)).Pairwise fun a b ↦ Disjoint (F a) (S b)}.Countable) :
    ∃ J : Set ι, Cardinal.mk J = Cardinal.aleph 1 ∧ ¬ J.Countable ∧
      (J.Pairwise fun i j ↦ Disjoint (F i) (S j)) ∧
      Module.IsBiorthogonal (fun i : J ↦ x i.1) (fun i : J ↦ f i.1) := by
  have : Order.HasCountableChainCondition (Order.SupportDisjointPoset S F) :=
    Order.SupportDisjointPoset.hasCountableChainCondition hS hF hoverlap
  have hext' : ∀ s : Order.SupportDisjointPoset S F,
      ¬ {i : ι | ∃ t : Order.SupportDisjointPoset S F, t ≤ s ∧ i ∈ (t : Set ι)}.Countable := by
    intro s hcnt
    refine hext s (hcnt.mono fun i hpw ↦ ?_)
    let t : Order.SupportDisjointPoset S F := ⟨insert i (s : Set ι), s.finite_carrier.insert i, hpw⟩
    exact ⟨t, Order.SupportDisjointPoset.le_iff.mpr (Set.subset_insert i (s : Set ι)),
      Set.mem_insert i (s : Set ι)⟩
  obtain ⟨G, J, hJ_sub, hJ_mk, hJ_unc⟩ :=
    Order.exists_aleph_one_subset_biUnion_pfilter_of_martinsAxiom hma
      (fun s : Order.SupportDisjointPoset S F ↦ (s : Set ι)) (fun s ↦ s.finite_carrier) hext'
  have hpwJ : J.Pairwise fun i j ↦ Disjoint (F i) (S j) :=
    (Order.SupportDisjointPoset.pfilterUnion_def G ▸
      Order.SupportDisjointPoset.pairwise_disjoint_pfilterUnion G).mono hJ_sub
  refine ⟨J, hJ_mk, hJ_unc, hpwJ,
    Module.isBiorthogonal_iff.mpr ⟨fun i ↦ hdiag i.1, fun i j hij ↦ ?_⟩⟩
  exact hoff (Subtype.coe_ne_coe.mpr hij) (hpwJ i.2 j.2 (Subtype.coe_ne_coe.mpr hij))

end Module

namespace NormedSpace

/-- **Support-separated continuous biorthogonal extraction under `MA(ℵ₁)`**: under `MA(ℵ₁)`, any
diagonally normalized continuous candidate family `(x, f)` governed by finite coordinate footprints
`S, F : ι → Set Γ` with point-countable diagonal overlap and uncountably many disjoint-support
extensions over every finite condition admits an `ℵ₁`-sized continuous biorthogonal subfamily with
pairwise disjoint off-diagonal footprints. -/
theorem exists_mk_eq_aleph_one_isBiorthogonal_of_supportDisjoint_of_martinsAxiom
    {𝕜 : Type v} {E : Type w} {ι : Type u} {Γ : Type z}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {x : ι → E} {f : ι → StrongDual 𝕜 E} {S F : ι → Set Γ}
    (hS : ∀ i, (S i).Finite) (hF : ∀ i, (F i).Finite)
    (hdiag : ∀ i, f i (x i) = 1)
    (hoff : ∀ {i j : ι}, i ≠ j → Disjoint (F i) (S j) → f i (x j) = 0)
    (hoverlap : ∀ γ : Γ, {i : ι | γ ∈ F i ∩ S i}.Countable)
    (hext : ∀ s : Order.SupportDisjointPoset S F,
      ¬ {i : ι | (insert i (s : Set ι)).Pairwise fun a b ↦ Disjoint (F a) (S b)}.Countable) :
    ∃ J : Set ι, Cardinal.mk J = Cardinal.aleph 1 ∧ ¬ J.Countable ∧
      (J.Pairwise fun i j ↦ Disjoint (F i) (S j)) ∧
      NormedSpace.IsBiorthogonal (fun i : J ↦ x i.1) (fun i : J ↦ f i.1) := by
  obtain ⟨J, hJ_mk, hJ_unc, hpwJ, hbi⟩ :=
    Module.exists_mk_eq_aleph_one_isBiorthogonal_of_supportDisjoint_of_martinsAxiom hma hS hF
      (f := fun i ↦ (f i : E →ₗ[𝕜] 𝕜)) hdiag hoff hoverlap hext
  exact ⟨J, hJ_mk, hJ_unc, hpwJ,
    NormedSpace.isBiorthogonal_iff.mpr (Module.isBiorthogonal_iff.mp hbi)⟩

/-! ### Explicit `ℓ^∞(ℕ ⊕ ω₁, ℝ)` candidate model -/

section OmegaOneSupportModel

private lemma not_countable_Iio_omega_one_zero :
    ¬ Countable (Set.Iio (Ordinal.omega 1 : Ordinal.{0})) := by
  intro hcnt
  have huniv : (Set.univ : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{0}))).Countable :=
    Set.countable_univ_iff.mpr hcnt
  obtain ⟨β, hβ, hall⟩ :=
    huniv.exists_lt_omega_one_forall_lt (r := Subtype.val) fun x _ ↦ x.2
  exact lt_irrefl β (hall ⟨β, hβ⟩ (Set.mem_univ _))

/-- The unique natural-number remainder `n(α) ∈ ℕ` in the Euclidean decomposition
`α = ω * (α / ω) + n(α)` of a countable ordinal `α < ω₁`. -/
noncomputable def omegaOneNatPart (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) : ℕ :=
  (Ordinal.lt_omega0.mp (Ordinal.mod_lt α.1 Ordinal.omega0_ne_zero)).choose

theorem omegaOneNatPart_def (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    omegaOneNatPart α =
      (Ordinal.lt_omega0.mp (Ordinal.mod_lt α.1 Ordinal.omega0_ne_zero)).choose := by
  rfl

@[simp, grind =]
theorem natCast_omegaOneNatPart (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    (omegaOneNatPart α : Ordinal.{0}) = α.1 % Ordinal.omega0 :=
  (Ordinal.lt_omega0.mp (Ordinal.mod_lt α.1 Ordinal.omega0_ne_zero)).choose_spec.symm

/-- The prelimit part `λ_α = ω * (α / ω)` in the decomposition `α = λ_α + n(α)` of a countable
ordinal `α < ω₁`. -/
noncomputable def omegaOneLimitPart (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) : Ordinal.{0} :=
  Ordinal.omega0 * (α.1 / Ordinal.omega0)

theorem omegaOneLimitPart_def (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    omegaOneLimitPart α = Ordinal.omega0 * (α.1 / Ordinal.omega0) := by
  rfl

/-- Every countable ordinal `α < ω₁` decomposes as `omegaOneLimitPart α + omegaOneNatPart α = α.1`
with `Order.IsSuccPrelimit (omegaOneLimitPart α)`. -/
theorem omegaOneLimitPart_add_omegaOneNatPart (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    omegaOneLimitPart α + omegaOneNatPart α = α.1 ∧
      Order.IsSuccPrelimit (omegaOneLimitPart α) :=
  ⟨by rw [omegaOneLimitPart_def, natCast_omegaOneNatPart, Ordinal.div_add_mod],
    Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr ⟨α.1 / Ordinal.omega0, rfl⟩⟩

/-- Primal `2`-point coordinate footprint `S(α) = {inl n(α), inr α}` in `ℕ ⊕ Set.Iio ω₁`. -/
noncomputable def omegaOnePrimalFootprint (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    Set (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :=
  {Sum.inl (omegaOneNatPart α), Sum.inr α}

theorem omegaOnePrimalFootprint_def (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    omegaOnePrimalFootprint α = {Sum.inl (omegaOneNatPart α), Sum.inr α} := by
  rfl

@[simp, grind =]
theorem mem_omegaOnePrimalFootprint_iff {α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})}
    {γ : ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0})} :
    γ ∈ omegaOnePrimalFootprint α ↔ γ = Sum.inl (omegaOneNatPart α) ∨ γ = Sum.inr α := by
  simp [omegaOnePrimalFootprint_def]

/-- Dual `2`-point coordinate footprint `F(α) = {inl (n(α) + 1), inr α}` in `ℕ ⊕ Set.Iio ω₁`. -/
noncomputable def omegaOneDualFootprint (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    Set (ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :=
  {Sum.inl (omegaOneNatPart α + 1), Sum.inr α}

theorem omegaOneDualFootprint_def (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    omegaOneDualFootprint α = {Sum.inl (omegaOneNatPart α + 1), Sum.inr α} := by
  rfl

@[simp, grind =]
theorem mem_omegaOneDualFootprint_iff {α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})}
    {γ : ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0})} :
    γ ∈ omegaOneDualFootprint α ↔ γ = Sum.inl (omegaOneNatPart α + 1) ∨ γ = Sum.inr α := by
  simp [omegaOneDualFootprint_def]

/-- Continuous coordinate evaluation functional `v ↦ v γ` on `ℓ^∞(Γ, ℝ)` with operator norm bounded
by `1`. -/
noncomputable def lpInftyEvalCLM {Γ : Type*} (γ : Γ) : StrongDual ℝ (lp (fun _ : Γ ↦ ℝ) ⊤) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v γ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun v ↦ by
      rw [one_mul]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero v γ

theorem lpInftyEvalCLM_def {Γ : Type*} (γ : Γ) :
    lpInftyEvalCLM γ =
      LinearMap.mkContinuous
        { toFun := fun v ↦ v γ
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 (fun v ↦ by rw [one_mul]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero v γ) := by
  rfl

@[simp, grind =]
theorem lpInftyEvalCLM_apply {Γ : Type*} (γ : Γ) (v : lp (fun _ : Γ ↦ ℝ) ⊤) :
    lpInftyEvalCLM γ v = v γ := by
  rfl

private noncomputable def lpInftyIndicator {Γ : Type*} (γ : Γ) : lp (fun _ : Γ ↦ ℝ) ⊤ :=
  @lp.single Γ (fun _ ↦ ℝ) _ (Classical.typeDecidableEq Γ) ⊤ γ (1 : ℝ)

private lemma lpInftyIndicator_apply_self {Γ : Type*} (γ : Γ) :
    lpInftyIndicator γ γ = 1 :=
  @lp.single_apply_self Γ (fun _ ↦ ℝ) _ (Classical.typeDecidableEq Γ) ⊤ γ (1 : ℝ)

private lemma lpInftyIndicator_apply_ne {Γ : Type*} {γ δ : Γ} (h : δ ≠ γ) :
    lpInftyIndicator γ δ = 0 :=
  @lp.single_apply_ne Γ (fun _ ↦ ℝ) _ (Classical.typeDecidableEq Γ) ⊤ γ (1 : ℝ) δ h

/-- Primal candidate vector `x_α = e_{inl n(α)} + e_{inr α}` in
`ℓ^∞(ℕ ⊕ Set.Iio ω₁, ℝ)`. -/
noncomputable def omegaOneSupportVec (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    lp (fun _ : ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}) ↦ ℝ) ⊤ :=
  lpInftyIndicator (Sum.inl (omegaOneNatPart α)) + lpInftyIndicator (Sum.inr α)

theorem omegaOneSupportVec_def (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    omegaOneSupportVec α =
      @lp.single _ (fun _ ↦ ℝ) _ (Classical.typeDecidableEq _) ⊤
        (Sum.inl (omegaOneNatPart α)) (1 : ℝ) +
      @lp.single _ (fun _ ↦ ℝ) _ (Classical.typeDecidableEq _) ⊤
        (Sum.inr α) (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem omegaOneSupportVec_apply_inl_natPart (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    omegaOneSupportVec α (Sum.inl (omegaOneNatPart α)) = 1 := by
  rw [omegaOneSupportVec, lp.coeFn_add, Pi.add_apply, lpInftyIndicator_apply_self,
    lpInftyIndicator_apply_ne Sum.inl_ne_inr, add_zero]

@[simp, grind =]
theorem omegaOneSupportVec_apply_inr (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    omegaOneSupportVec α (Sum.inr α) = 1 := by
  rw [omegaOneSupportVec, lp.coeFn_add, Pi.add_apply,
    lpInftyIndicator_apply_ne Sum.inr_ne_inl, lpInftyIndicator_apply_self, zero_add]

/-- Off-footprint coordinates of `omegaOneSupportVec α` vanish. -/
theorem omegaOneSupportVec_apply_eq_zero_of_notMem
    {α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})}
    {γ : ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0})}
    (hγ : γ ∉ omegaOnePrimalFootprint α) : omegaOneSupportVec α γ = 0 := by
  have h₁ : γ ≠ Sum.inl (omegaOneNatPart α) := fun h ↦
    hγ (mem_omegaOnePrimalFootprint_iff.mpr (Or.inl h))
  have h₂ : γ ≠ Sum.inr α := fun h ↦
    hγ (mem_omegaOnePrimalFootprint_iff.mpr (Or.inr h))
  rw [omegaOneSupportVec, lp.coeFn_add, Pi.add_apply,
    lpInftyIndicator_apply_ne h₁, lpInftyIndicator_apply_ne h₂, add_zero]

/-- Dual candidate functional `f_α = ev_{inl (n(α) + 1)} + ev_{inr α}` in the strong dual of
`ℓ^∞(ℕ ⊕ Set.Iio ω₁, ℝ)`. -/
noncomputable def omegaOneSupportDual (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    StrongDual ℝ (lp (fun _ : ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}) ↦ ℝ) ⊤) :=
  lpInftyEvalCLM (Sum.inl (omegaOneNatPart α + 1)) + lpInftyEvalCLM (Sum.inr α)

theorem omegaOneSupportDual_def (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :
    omegaOneSupportDual α =
      lpInftyEvalCLM (Sum.inl (omegaOneNatPart α + 1)) + lpInftyEvalCLM (Sum.inr α) := by
  rfl

@[simp, grind =]
theorem omegaOneSupportDual_apply (α : Set.Iio (Ordinal.omega 1 : Ordinal.{0}))
    (v : lp (fun _ : ℕ ⊕ Set.Iio (Ordinal.omega 1 : Ordinal.{0}) ↦ ℝ) ⊤) :
    omegaOneSupportDual α v = v (Sum.inl (omegaOneNatPart α + 1)) + v (Sum.inr α) := by
  rfl

private lemma norm_add_lpInftyIndicator_eq_one {Γ : Type*} {γ₁ γ₂ : Γ} (hne : γ₁ ≠ γ₂) :
    ‖lpInftyIndicator γ₁ + lpInftyIndicator γ₂‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_le zero_le_one fun δ ↦ ?_
    rw [lp.coeFn_add, Pi.add_apply]
    by_cases h₁ : δ = γ₁
    · subst h₁
      rw [lpInftyIndicator_apply_self, lpInftyIndicator_apply_ne hne, add_zero, norm_one]
    · by_cases h₂ : δ = γ₂
      · subst h₂
        rw [lpInftyIndicator_apply_ne h₁, lpInftyIndicator_apply_self, zero_add, norm_one]
      · rw [lpInftyIndicator_apply_ne h₁, lpInftyIndicator_apply_ne h₂, add_zero, norm_zero]
        exact zero_le_one
  · have hval : (lpInftyIndicator γ₁ + lpInftyIndicator γ₂) γ₁ = 1 := by
      rw [lp.coeFn_add, Pi.add_apply, lpInftyIndicator_apply_self,
        lpInftyIndicator_apply_ne hne, add_zero]
    calc
      (1 : ℝ) = ‖((lpInftyIndicator γ₁ + lpInftyIndicator γ₂) γ₁ : ℝ)‖ := by rw [hval, norm_one]
      _ ≤ ‖lpInftyIndicator γ₁ + lpInftyIndicator γ₂‖ :=
        lp.norm_apply_le_norm ENNReal.top_ne_zero _ γ₁

/-- **Explicit `ℓ^∞(ℕ ⊕ ω₁, ℝ)` witness for support-separated forcing**: the family
`(omegaOneSupportVec, omegaOneSupportDual)` with footprints
`(omegaOnePrimalFootprint, omegaOneDualFootprint)` satisfies every hypothesis (a)–(d) of
`exists_mk_eq_aleph_one_isBiorthogonal_of_supportDisjoint_of_martinsAxiom` with
`‖omegaOneSupportVec α‖ = 1` and `‖omegaOneSupportDual α‖ = 2`, yet fails biorthogonality on all
`ℵ₁` countable limit ordinals `λ < ω₁` via `f_λ(x_{λ + 1}) = 1`. -/
theorem omegaOneSupportModel_spec :
    let Ω₀ := Set.Iio (Ordinal.omega 1 : Ordinal.{0})
    (∀ α : Ω₀, (omegaOnePrimalFootprint α).Finite) ∧
    (∀ α : Ω₀, (omegaOneDualFootprint α).Finite) ∧
    (∀ α : Ω₀, omegaOneSupportDual α (omegaOneSupportVec α) = 1) ∧
    (∀ {α β : Ω₀}, α ≠ β →
      Disjoint (omegaOneDualFootprint α) (omegaOnePrimalFootprint β) →
      omegaOneSupportDual α (omegaOneSupportVec β) = 0) ∧
    (∀ γ : ℕ ⊕ Ω₀,
      {α : Ω₀ | γ ∈ omegaOneDualFootprint α ∩ omegaOnePrimalFootprint α}.Countable) ∧
    (∀ s : Order.SupportDisjointPoset omegaOnePrimalFootprint omegaOneDualFootprint,
      ¬ {α : Ω₀ | (insert α (s : Set Ω₀)).Pairwise
        fun a b ↦ Disjoint (omegaOneDualFootprint a) (omegaOnePrimalFootprint b)}.Countable) ∧
    (∀ α : Ω₀, ‖omegaOneSupportVec α‖ = 1 ∧ ‖omegaOneSupportDual α‖ = 2) ∧
    Cardinal.mk {α : Ω₀ | Order.IsSuccLimit α.1} = Cardinal.aleph 1 ∧
    (∀ α : Ω₀, Order.IsSuccLimit α.1 →
      ∃ β : Ω₀, β.1 = α.1 + 1 ∧ α ≠ β ∧ omegaOneSupportDual α (omegaOneSupportVec β) = 1) ∧
    ¬ NormedSpace.IsBiorthogonal omegaOneSupportVec omegaOneSupportDual := by
  intro Ω₀
  have hS_fin : ∀ α : Ω₀, (omegaOnePrimalFootprint α).Finite := fun α ↦
    (Set.finite_singleton _).insert _
  have hF_fin : ∀ α : Ω₀, (omegaOneDualFootprint α).Finite := fun α ↦
    (Set.finite_singleton _).insert _
  have hdiag : ∀ α : Ω₀, omegaOneSupportDual α (omegaOneSupportVec α) = 1 := by
    intro α
    rw [omegaOneSupportDual_apply, omegaOneSupportVec, lp.coeFn_add, Pi.add_apply, Pi.add_apply]
    have hne_nat : (Sum.inl (omegaOneNatPart α + 1) : ℕ ⊕ Ω₀) ≠ Sum.inl (omegaOneNatPart α) :=
      fun h ↦ Nat.succ_ne_self _ (Sum.inl.inj h)
    rw [lpInftyIndicator_apply_ne hne_nat, lpInftyIndicator_apply_ne Sum.inl_ne_inr,
      lpInftyIndicator_apply_ne Sum.inr_ne_inl, lpInftyIndicator_apply_self]
    ring
  have hoff : ∀ {α β : Ω₀}, α ≠ β →
      Disjoint (omegaOneDualFootprint α) (omegaOnePrimalFootprint β) →
      omegaOneSupportDual α (omegaOneSupportVec β) = 0 := by
    intro α β hαβ hdisj
    have hne_nat : omegaOneNatPart α + 1 ≠ omegaOneNatPart β := fun heq ↦
      Set.disjoint_left.mp hdisj (mem_omegaOneDualFootprint_iff.mpr (Or.inl rfl))
        (mem_omegaOnePrimalFootprint_iff.mpr (Or.inl (congrArg Sum.inl heq)))
    have hne_inl : (Sum.inl (omegaOneNatPart α + 1) : ℕ ⊕ Ω₀) ≠ Sum.inl (omegaOneNatPart β) :=
      fun h ↦ hne_nat (Sum.inl.inj h)
    have hne_inr : (Sum.inr α : ℕ ⊕ Ω₀) ≠ Sum.inr β := fun h ↦ hαβ (Sum.inr.inj h)
    rw [omegaOneSupportDual_apply, omegaOneSupportVec, lp.coeFn_add, Pi.add_apply, Pi.add_apply,
      lpInftyIndicator_apply_ne hne_inl, lpInftyIndicator_apply_ne Sum.inl_ne_inr,
      lpInftyIndicator_apply_ne Sum.inr_ne_inl, lpInftyIndicator_apply_ne hne_inr]
    ring
  have hoverlap : ∀ γ : ℕ ⊕ Ω₀,
      {α : Ω₀ | γ ∈ omegaOneDualFootprint α ∩ omegaOnePrimalFootprint α}.Countable := by
    rintro (m | β)
    · have hemp : {α : Ω₀ | (Sum.inl m : ℕ ⊕ Ω₀) ∈
          omegaOneDualFootprint α ∩ omegaOnePrimalFootprint α} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun α h ↦ ?_
        rcases mem_omegaOneDualFootprint_iff.mp h.1 with h₁ | h₁
        · rcases mem_omegaOnePrimalFootprint_iff.mp h.2 with h₂ | h₂
          · have hm₁ := Sum.inl.inj h₁
            have hm₂ := Sum.inl.inj h₂
            omega
          · exact Sum.inl_ne_inr h₂
        · exact Sum.inl_ne_inr h₁
      rw [hemp]
      exact Set.countable_empty
    · refine Set.Subsingleton.countable fun α₁ h₁ α₂ h₂ ↦ ?_
      rcases h₁.1 with h | h
      · exact False.elim (Sum.inr_ne_inl h)
      · rcases h₂.1 with h' | h'
        · exact False.elim (Sum.inr_ne_inl h')
        · exact (Sum.inr.inj h).symm.trans (Sum.inr.inj h')
  have hemb_lt : ∀ (ξ : Ω₀) (M : ℕ), Ordinal.omega0 * ξ.1 + (M : Ordinal.{0}) <
      Ordinal.omega 1 := fun ξ M ↦
    Ordinal.isPrincipal_add_omega 1
      (Ordinal.isPrincipal_mul_omega 1 Ordinal.omega0_lt_omega_one ξ.2)
      ((Ordinal.natCast_lt_omega0 M).trans Ordinal.omega0_lt_omega_one)
  have hemb_nat : ∀ (ξ : Ω₀) (M : ℕ),
      omegaOneNatPart ⟨Ordinal.omega0 * ξ.1 + (M : Ordinal.{0}), hemb_lt ξ M⟩ = M := by
    intro ξ M
    apply Nat.cast_injective (R := Ordinal.{0})
    rw [natCast_omegaOneNatPart]
    dsimp only
    rw [Ordinal.mul_add_mod_self, Ordinal.natCast_mod_omega0]
  have hemb_inj : ∀ M : ℕ,
      Function.Injective (fun ξ : Ω₀ ↦ (⟨Ordinal.omega0 * ξ.1 + M, hemb_lt ξ M⟩ : Ω₀)) := by
    intro M ξ₁ ξ₂ h
    have hval : Ordinal.omega0 * ξ₁.1 + (M : Ordinal.{0}) =
        Ordinal.omega0 * ξ₂.1 + (M : Ordinal.{0}) := congrArg Subtype.val h
    have hdiv : ∀ ξ : Ω₀, (Ordinal.omega0 * ξ.1 + (M : Ordinal.{0})) / Ordinal.omega0 = ξ.1 :=
      fun ξ ↦ Ordinal.div_eq le_self_add <| by
        rw [mul_add, mul_one]
        exact (Ordinal.isNormal_add_right (Ordinal.omega0 * ξ.1)).strictMono
          (Ordinal.natCast_lt_omega0 M)
    exact Subtype.ext ((hdiv ξ₁).symm.trans ((congrArg (· / Ordinal.omega0) hval).trans (hdiv ξ₂)))
  have hext : ∀ s : Order.SupportDisjointPoset omegaOnePrimalFootprint omegaOneDualFootprint,
      ¬ {α : Ω₀ | (insert α (s : Set Ω₀)).Pairwise
        fun a b ↦ Disjoint (omegaOneDualFootprint a) (omegaOnePrimalFootprint b)}.Countable := by
    intro s hcnt
    classical
    let M : ℕ := (s.finite_carrier.image omegaOneNatPart).toFinset.sup id + 2
    have hM_gt : ∀ β ∈ s, omegaOneNatPart β + 2 ≤ M := fun β hβ ↦ by
      have hle : omegaOneNatPart β ≤ (s.finite_carrier.image omegaOneNatPart).toFinset.sup id :=
        Finset.le_sup (f := id)
          ((Set.Finite.mem_toFinset _).mpr (Set.mem_image_of_mem omegaOneNatPart hβ))
      dsimp only [M, id] at hle ⊢
      omega
    let emb : Ω₀ → Ω₀ := fun ξ ↦ ⟨Ordinal.omega0 * ξ.1 + M, hemb_lt ξ M⟩
    have hrange_unc : ¬ (Set.range emb).Countable := by
      intro hr_cnt
      have : Countable (Set.range emb) := hr_cnt.to_subtype
      have : Countable Ω₀ := (Set.rangeFactorization_injective.mpr (hemb_inj M)).countable
      exact not_countable_Iio_omega_one_zero inferInstance
    have hdiff_unc : ¬ (Set.range emb \ (s : Set Ω₀)).Countable := fun hd_cnt ↦
      hrange_unc ((hd_cnt.union s.finite_carrier.countable).mono fun α hα ↦ by
        by_cases hαs : α ∈ (s : Set Ω₀)
        · exact Or.inr hαs
        · exact Or.inl ⟨hα, hαs⟩)
    refine hdiff_unc (hcnt.mono fun α ⟨⟨ξ, hξ⟩, _⟩ ↦ ?_)
    have hα_nat : omegaOneNatPart α = M := hξ ▸ hemb_nat ξ M
    refine Set.pairwise_insert.mpr ⟨s.disjoint_offDiag, fun β hβ hαβ ↦ ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro γ hγF hγS
      have hbound := hM_gt β hβ
      rcases mem_omegaOneDualFootprint_iff.mp hγF with rfl | rfl
      · rcases mem_omegaOnePrimalFootprint_iff.mp hγS with h | h
        · have heq := Sum.inl.inj h
          omega
        · exact Sum.inl_ne_inr h
      · rcases mem_omegaOnePrimalFootprint_iff.mp hγS with h | h
        · exact Sum.inr_ne_inl h
        · exact hαβ (Sum.inr.inj h)
    · rw [Set.disjoint_left]
      intro γ hγF hγS
      have hbound := hM_gt β hβ
      rcases mem_omegaOneDualFootprint_iff.mp hγF with rfl | rfl
      · rcases mem_omegaOnePrimalFootprint_iff.mp hγS with h | h
        · have heq := Sum.inl.inj h
          omega
        · exact Sum.inl_ne_inr h
      · rcases mem_omegaOnePrimalFootprint_iff.mp hγS with h | h
        · exact Sum.inr_ne_inl h
        · exact hαβ (Sum.inr.inj h).symm
  have hnorms : ∀ α : Ω₀, ‖omegaOneSupportVec α‖ = 1 ∧ ‖omegaOneSupportDual α‖ = 2 := by
    intro α
    refine ⟨norm_add_lpInftyIndicator_eq_one Sum.inl_ne_inr, le_antisymm ?_ ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      rw [omegaOneSupportDual_apply, Real.norm_eq_abs]
      have h₁ : |v (Sum.inl (omegaOneNatPart α + 1))| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using
          lp.norm_apply_le_norm ENNReal.top_ne_zero v (Sum.inl (omegaOneNatPart α + 1))
      have h₂ : |v (Sum.inr α)| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero v (Sum.inr α)
      linarith [abs_add_le (v (Sum.inl (omegaOneNatPart α + 1))) (v (Sum.inr α))]
    · let w := lpInftyIndicator (Sum.inl (omegaOneNatPart α + 1)) + lpInftyIndicator (Sum.inr α)
      have hw_norm : ‖w‖ = 1 := norm_add_lpInftyIndicator_eq_one Sum.inl_ne_inr
      have hfw : omegaOneSupportDual α w = 2 := by
        rw [omegaOneSupportDual_apply, lp.coeFn_add, Pi.add_apply, Pi.add_apply,
          lpInftyIndicator_apply_self, lpInftyIndicator_apply_ne Sum.inl_ne_inr,
          lpInftyIndicator_apply_ne Sum.inr_ne_inl, lpInftyIndicator_apply_self]
        norm_num
      calc
        (2 : ℝ) = ‖(2 : ℝ)‖ := by norm_num
        _ = ‖omegaOneSupportDual α w‖ := by rw [hfw]
        _ ≤ ‖omegaOneSupportDual α‖ * ‖w‖ := (omegaOneSupportDual α).le_opNorm w
        _ = ‖omegaOneSupportDual α‖ := by rw [hw_norm, mul_one]
  have hlim_mk : Cardinal.mk {α : Ω₀ | Order.IsSuccLimit α.1} = Cardinal.aleph 1 := by
    let limEmb : Ω₀ → {α : Ω₀ | Order.IsSuccLimit α.1} := fun ξ ↦
      ⟨⟨Ordinal.omega0 * Order.succ ξ.1,
        Ordinal.isPrincipal_mul_omega 1 Ordinal.omega0_lt_omega_one
          ((Cardinal.isSuccLimit_omega 1).succ_lt ξ.2)⟩,
        Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0
          (lt_of_le_of_lt (zero_le : (0 : Ordinal.{0}) ≤ ξ.1) (Order.lt_succ ξ.1))⟩
    have hlim_inj : Function.Injective limEmb := by
      intro ξ₁ ξ₂ h
      have hmul : Ordinal.omega0 * Order.succ ξ₁.1 = Ordinal.omega0 * Order.succ ξ₂.1 :=
        congrArg (fun z : {α : Ω₀ | Order.IsSuccLimit α.1} ↦ z.1.1) h
      have hsucc : Order.succ ξ₁.1 = Order.succ ξ₂.1 :=
        (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono.injective hmul
      exact Subtype.ext (Order.succ_injective hsucc)
    have : Uncountable {α : Ω₀ | Order.IsSuccLimit α.1} := by
      rw [← not_countable_iff]
      intro hcnt
      exact not_countable_Iio_omega_one_zero hlim_inj.countable
    refine TauCeti.mk_eq_aleph_one_of_countable_preimage
      (r := fun z : {α : Ω₀ | Order.IsSuccLimit α.1} ↦ z.1.1) (fun z ↦ z.1.2) fun o _ ↦ ?_
    exact Set.Subsingleton.countable fun x hx y hy ↦
      Subtype.ext (Subtype.ext (hx.trans hy.symm))
  have hclash : ∀ α : Ω₀, Order.IsSuccLimit α.1 →
      ∃ β : Ω₀, β.1 = α.1 + 1 ∧ α ≠ β ∧ omegaOneSupportDual α (omegaOneSupportVec β) = 1 := by
    intro α hlim
    let β : Ω₀ := ⟨α.1 + 1, by
      rw [← Order.succ_eq_add_one]
      exact (Cardinal.isSuccLimit_omega 1).succ_lt α.2⟩
    have hα_nat : omegaOneNatPart α = 0 := by
      apply Nat.cast_injective (R := Ordinal.{0})
      rw [natCast_omegaOneNatPart, Nat.cast_zero]
      exact Ordinal.mod_eq_zero_of_dvd
        (Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hlim.isSuccPrelimit)
    have hβ_nat : omegaOneNatPart β = 1 := by
      apply Nat.cast_injective (R := Ordinal.{0})
      rw [natCast_omegaOneNatPart, Nat.cast_one]
      obtain ⟨q, hq⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hlim.isSuccPrelimit
      change (α.1 + 1) % Ordinal.omega0 = 1
      rw [hq, Ordinal.mul_add_mod_self, ← Nat.cast_one, Ordinal.natCast_mod_omega0, Nat.cast_one]
    have hα_ne_β : α ≠ β := fun h ↦ by
      have hlt : α.1 < β.1 := by
        change α.1 < α.1 + 1
        rw [← Order.succ_eq_add_one]
        exact Order.lt_succ α.1
      exact hlt.ne (congrArg Subtype.val h)
    refine ⟨β, rfl, hα_ne_β, ?_⟩
    rw [omegaOneSupportDual_apply, omegaOneSupportVec, lp.coeFn_add, Pi.add_apply, Pi.add_apply,
      hα_nat, zero_add, hβ_nat]
    have hne_inr : (Sum.inr α : ℕ ⊕ Ω₀) ≠ Sum.inr β := fun h ↦ hα_ne_β (Sum.inr.inj h)
    rw [lpInftyIndicator_apply_self, lpInftyIndicator_apply_ne Sum.inl_ne_inr,
      lpInftyIndicator_apply_ne Sum.inr_ne_inl, lpInftyIndicator_apply_ne hne_inr]
    ring
  refine ⟨hS_fin, hF_fin, hdiag, hoff, hoverlap, hext, hnorms, hlim_mk, hclash, fun hbi ↦ ?_⟩
  let ω_elt : Ω₀ := ⟨Ordinal.omega0, Ordinal.omega0_lt_omega_one⟩
  obtain ⟨β, -, hne, hval1⟩ := hclash ω_elt Ordinal.isSuccLimit_omega0
  exact one_ne_zero (hval1.symm.trans (hbi.apply_ne hne))

/-- Positive and negative `[Nontrivial]` witnesses for `NormedSpace.BiorthogonalPoset` on
`ℓ^∞(ℝ, ℝ)`: an authentic biorthogonal family gives a directed Knaster/`ccc` clique poset, whereas
a constant unit-vector/unit-dual family over `ℝ` gives a nontrivial clique poset failing `ccc`. -/
theorem exists_nontrivial_biorthogonalPoset_knaster_and_not_ccc :
    let E : Type := lp (fun _ : ℝ ↦ ℝ) ⊤
    (∃ (x : ℝ → E) (f : ℝ → StrongDual ℝ E),
      Nontrivial (BiorthogonalPoset x f) ∧
        Order.HasKnasterCondition (BiorthogonalPoset x f) ∧
        Order.HasCountableChainCondition (BiorthogonalPoset x f)) ∧
    (∃ (x : ℝ → E) (f : ℝ → StrongDual ℝ E),
      (∀ i, f i (x i) = 1) ∧ Nontrivial (BiorthogonalPoset x f) ∧
        ¬ Order.HasCountableChainCondition (BiorthogonalPoset x f)) := by
  intro E
  refine ⟨?_, ?_⟩
  · let x : ℝ → E := fun t ↦ lpInftyIndicator t
    let f : ℝ → StrongDual ℝ E := fun t ↦ lpInftyEvalCLM t
    have hK : Order.HasKnasterCondition (BiorthogonalPoset x f) :=
      ⟨fun U hU ↦ ⟨U, Subset.rfl, hU, fun s _ t _ _ ↦ by
        rw [compatible_biorthogonalPoset_iff]
        intro i _ j _ hij
        exact lpInftyIndicator_apply_ne hij⟩⟩
    exact ⟨x, f, inferInstance, hK, hK.hasCountableChainCondition⟩
  · let x : ℝ → E := fun _ ↦ lpInftyIndicator (0 : ℝ)
    let f : ℝ → StrongDual ℝ E := fun _ ↦ lpInftyEvalCLM (0 : ℝ)
    refine ⟨x, f, fun _ ↦ lpInftyIndicator_apply_self 0, inferInstance, fun hccc ↦ ?_⟩
    let A : Set (BiorthogonalPoset x f) := Set.range BiorthogonalPoset.singleton
    have hA_anti : Order.IsForcingAntichain A := by
      rw [Order.isForcingAntichain_iff]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      refine Order.incompatible_iff.mpr fun hcompat ↦ ?_
      have hij : i ≠ j := fun h ↦ hne (congrArg BiorthogonalPoset.singleton h)
      rw [compatible_biorthogonalPoset_iff, BiorthogonalPoset.coe_singleton,
        BiorthogonalPoset.coe_singleton] at hcompat
      have h0 : f i (x j) = 0 :=
        hcompat (Or.inl (Set.mem_singleton i)) (Or.inr (Set.mem_singleton j)) hij
      exact one_ne_zero ((lpInftyIndicator_apply_self (0 : ℝ)).symm.trans h0)
    have hA_cnt : A.Countable := hccc.countable_of_isForcingAntichain hA_anti
    have hsing_inj : Function.Injective (BiorthogonalPoset.singleton (x := x) (f := f)) := by
      intro i j h
      have heq : ((BiorthogonalPoset.singleton i : BiorthogonalPoset x f) : Set ℝ) =
          (BiorthogonalPoset.singleton j : Set ℝ) := congrArg SetLike.coe h
      rw [BiorthogonalPoset.coe_singleton, BiorthogonalPoset.coe_singleton] at heq
      exact Set.singleton_injective heq
    have : Countable A := hA_cnt.to_subtype
    have hR_cnt : Countable ℝ := (Set.rangeFactorization_injective.mpr hsing_inj).countable
    exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hR_cnt)

end OmegaOneSupportModel

/-! ### Unified set-theoretic consistency and independence dichotomy -/

/-- **Set-theoretic consistency and independence dichotomy for Banach biorthogonal systems**:
1. *ZFC baseline*: every continuous biorthogonal system in a separable seminormed space is
   countable, every nonseparable normed space over `ℝ` or `ℂ` admits an `ω₁`-indexed unit-dual
   `1`-separated half-biorthogonal system in ZFC, and every compact Hausdorff space containing an
   uncountable discrete subspace admits an uncountable Auerbach system in `C(K, ℝ)` in ZFC;
2. *Axiomatic `CH` vs. `MA(ℵ₁)` dichotomy*: `MA(κ)` holds in ZFC for all `κ ≤ ℵ₀` and fails at
   `κ = 𝔠`, `CH` implies `¬ MA(ℵ₁)` and `∀ κ < 𝔠, MA(κ)`, whereas `MA(ℵ₁)` implies `ℵ₁ < 𝔠` and
   `¬ CH`;
3. *Negative obstruction via finite-power countable spread*: any real normed space `E` whose dual is
   norm-generated by a bounded weak$^*$ subset `K` all of whose finite powers `Fin n → K` (`n ≥ 1`)
   have countable spread (in particular `C(X, ℝ)` over any compact Hausdorff space `X` with
   norm-dense Dirac span and countable spread on all `Fin n → X`) admits only countable continuous
   biorthogonal systems;
4. *Positive extraction under `MA(ℵ₁)`*: under `MA(ℵ₁)`, both `ccc` biorthogonal clique posets and
   support-disjoint posets with point-countable diagonal overlap and uncountably many one-point
   extensions extract continuous biorthogonal subsystems of exact cardinality `ℵ₁`. -/
theorem banach_biorthogonal_consistency_dichotomy :
    ((∀ (𝕜 E ι : Type u) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
        [TopologicalSpace.SeparableSpace E] (x : ι → E) (f : ι → StrongDual 𝕜 E),
        NormedSpace.IsBiorthogonal x f → Countable ι) ∧
      (∀ (𝕜 E : Type u) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E],
        ¬ TopologicalSpace.SeparableSpace E →
        ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → E)
          (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual 𝕜 E),
          NormedSpace.IsHalfBiorthogonal x f ∧ (∀ α, 1 ≤ ‖x α‖ ∧ ‖x α‖ ≤ 2) ∧
            (∀ α, ‖f α‖ = 1) ∧ ∀ α β, α ≠ β → 1 ≤ ‖x α - x β‖) ∧
      (∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K],
        (∃ D : Set K, ¬ D.Countable ∧ DiscreteTopology D) →
        ∃ (ι : Type u) (g : ι → C(K, ℝ)) (φ : ι → StrongDual ℝ C(K, ℝ)),
          ¬ Countable ι ∧ NormedSpace.IsAuerbach g φ)) ∧
    ((∀ κ : Cardinal.{u}, κ ≤ Cardinal.aleph0 → Cardinal.MartinsAxiom κ) ∧
      ¬ Cardinal.MartinsAxiom (Cardinal.continuum : Cardinal.{u}) ∧
      (Cardinal.ContinuumHypothesis →
        ¬ Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}) ∧
          ∀ κ : Cardinal.{u}, κ < Cardinal.continuum → Cardinal.MartinsAxiom κ) ∧
      (Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}) →
        (Cardinal.aleph 1 : Cardinal.{u}) < Cardinal.continuum ∧
          ¬ Cardinal.ContinuumHypothesis)) ∧
    ((∀ (E ι : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set (WeakDual ℝ E)),
        (∃ B : ℝ, ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ B) →
        (Submodule.span ℝ (WeakDual.toStrongDual '' K)).topologicalClosure = ⊤ →
        (∀ n : ℕ, 1 ≤ n → TopologicalSpace.HasCountableSpread (Fin n → K)) →
        ∀ (x : ι → E) (f : ι → StrongDual ℝ E), NormedSpace.IsBiorthogonal x f → Countable ι) ∧
      (∀ (X ι : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X],
        (Submodule.span ℝ
          (Set.range (ContinuousMap.evalCLM ℝ : X → StrongDual ℝ C(X, ℝ)))).topologicalClosure =
          ⊤ →
        (∀ n : ℕ, 1 ≤ n → TopologicalSpace.HasCountableSpread (Fin n → X)) →
        ∀ (g : ι → C(X, ℝ)) (φ : ι → StrongDual ℝ C(X, ℝ)),
          NormedSpace.IsBiorthogonal g φ → Countable ι)) ∧
    (Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}) →
      (∀ (𝕜 E ι : Type u) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
          (x : ι → E) (f : ι → StrongDual 𝕜 E)
          [Order.HasCountableChainCondition (NormedSpace.BiorthogonalPoset x f)],
          (∀ i, f i (x i) = 1) →
          (∀ s : NormedSpace.BiorthogonalPoset x f,
            ¬ {i : ι | (insert i (s : Set ι)).Pairwise fun a b ↦ f a (x b) = 0}.Countable) →
          ∃ J : Set ι, Cardinal.mk J = Cardinal.aleph 1 ∧ ¬ J.Countable ∧
            NormedSpace.IsBiorthogonal (fun i : J ↦ x i.1) (fun i : J ↦ f i.1)) ∧
      (∀ (𝕜 E ι Γ : Type u) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
          [NormedSpace 𝕜 E] (x : ι → E) (f : ι → StrongDual 𝕜 E) (S F : ι → Set Γ),
          (∀ i, (S i).Finite) → (∀ i, (F i).Finite) → (∀ i, f i (x i) = 1) →
          (∀ {i j : ι}, i ≠ j → Disjoint (F i) (S j) → f i (x j) = 0) →
          (∀ γ : Γ, {i : ι | γ ∈ F i ∩ S i}.Countable) →
          (∀ s : Order.SupportDisjointPoset S F,
            ¬ {i : ι | (insert i (s : Set ι)).Pairwise fun a b ↦ Disjoint (F a) (S b)}.Countable) →
          ∃ J : Set ι, Cardinal.mk J = Cardinal.aleph 1 ∧ ¬ J.Countable ∧
            NormedSpace.IsBiorthogonal (fun i : J ↦ x i.1) (fun i : J ↦ f i.1))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, fun hma ↦ ⟨?_, ?_⟩⟩
  · exact fun _ _ _ _ _ _ _ _ _ hbi ↦ hbi.countable_of_separableSpace
  · exact fun _ _ _ _ _ hns ↦ NormedSpace.exists_omega_one_isHalfBiorthogonal hns
  · exact fun _ _ _ _ hD ↦
      ContinuousMap.exists_uncountable_isAuerbach_of_exists_uncountable_discrete hD
  · exact fun _ hκ ↦ Cardinal.martinsAxiom_of_le_aleph0 hκ
  · exact Cardinal.not_martinsAxiom_continuum
  · exact fun hch ↦ ⟨hch.not_martinsAxiom_aleph_one, hch.forall_lt_continuum_martinsAxiom⟩
  · exact fun hma ↦ ⟨hma.aleph_one_lt_continuum, hma.not_continuumHypothesis⟩
  · exact fun _ _ _ _ _ hKbdd hKspan hKspread _ _ hbi ↦
      hbi.countable_of_forall_hasCountableSpread_weakDual_pi hKbdd hKspan hKspread
  · exact fun _ _ _ _ _ hspan hspread _ _ hbi ↦
      ContinuousMap.countable_of_isBiorthogonal_of_forall_hasCountableSpread_pi hspan hspread hbi
  · exact fun _ _ _ _ _ _ _ _ _ hdiag hext ↦
      NormedSpace.BiorthogonalPoset.exists_mk_eq_aleph_one_isBiorthogonal_of_martinsAxiom
        hma hdiag hext
  · intro _ _ _ _ _ _ _ x f S F hS hF hdiag hoff hoverlap hext
    obtain ⟨J, hJ_mk, hJ_unc, -, hbi⟩ :=
      NormedSpace.exists_mk_eq_aleph_one_isBiorthogonal_of_supportDisjoint_of_martinsAxiom
        hma hS hF hdiag hoff hoverlap hext
    exact ⟨J, hJ_mk, hJ_unc, hbi⟩

end NormedSpace

end
