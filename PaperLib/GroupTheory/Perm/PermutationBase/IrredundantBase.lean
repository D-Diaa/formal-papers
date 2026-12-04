module

public import PaperLib.GroupTheory.Perm.PermutationBase.RelationalComplexity

/-!
# Minimal Bases, Irredundant Stabilizer Chains, and the `b ≤ B ≤ H ≤ I` Inequality Chain

Theory of minimal bases `IsMinimalBase`, maximum minimal base size `B(G, Ω)`, irredundant
stabilizer chains `IsIrredundantChain`, irredundant bases `IsIrredundantBase`, maximum irredundant
base length `I(G, Ω)`, greedy extension of irredundant chains to irredundant bases, subgroup
monotonicity of `I(G, Ω)`, and the fundamental inequality chain
`b(G, Ω) ≤ B(G, Ω) ≤ H(G, Ω) ≤ I(G, Ω)`.

## Main declarations

- `PaperLib.MulAction.IsMinimalBase`, `PaperLib.MulAction.isMinimalBase_def`,
  `PaperLib.MulAction.isMinimalBase_iff_forall_erase`,
  `PaperLib.MulAction.isMinimalBase_iff_fixingSubgroup_and_isIndependentSet`,
  `PaperLib.MulAction.IsMinimalBase.fixingSubgroup_eq_bot`,
  `PaperLib.MulAction.IsMinimalBase.isIndependentSet`,
  `PaperLib.MulAction.isMinimalBase_empty_iff`, `PaperLib.MulAction.isMinimalBase_singleton_iff`,
  `PaperLib.MulAction.IsMinimalBase.smul`, `PaperLib.MulAction.isMinimalBase_iff_of_equivariant`,
  `PaperLib.MulAction.isMinimalBase_coe_finset_iff`,
  `PaperLib.MulAction.isMinimalBase_of_fixingSubgroup_eq_bot_of_forall_ne_one`,
  `PaperLib.MulAction.IsMinimalBase.isRegularTuple_finset`.
- `PaperLib.MulAction.maxBaseSize`, `PaperLib.MulAction.maxBaseSize_def`,
  `PaperLib.MulAction.exists_subset_isMinimalBase_of_fixingSubgroup_eq_bot`,
  `PaperLib.MulAction.exists_isMinimalBase`,
  `PaperLib.MulAction.le_maxBaseSize_of_isMinimalBase`,
  `PaperLib.MulAction.exists_isMinimalBase_card_eq_maxBaseSize`,
  `PaperLib.MulAction.maxBaseSize_le_iff`, `PaperLib.MulAction.maxBaseSize_le_natCard`,
  `PaperLib.MulAction.maxBaseSize_eq_zero_iff`,
  `PaperLib.MulAction.one_le_maxBaseSize_of_nontrivial`, `PaperLib.MulAction.maxBaseSize_congr`.
- `PaperLib.MulAction.IsIrredundantChain`, `PaperLib.MulAction.isIrredundantChain_def`,
  `PaperLib.MulAction.isIrredundantChain_iff_exists_smul_ne`,
  `PaperLib.MulAction.isIrredundantChain_zero`, `PaperLib.MulAction.isIrredundantChain_one_iff`,
  `PaperLib.MulAction.IsIrredundantChain.injective`,
  `PaperLib.MulAction.IsIrredundantChain.truncate`,
  `PaperLib.MulAction.isIrredundantChain_snoc_iff`, `PaperLib.MulAction.IsIrredundantChain.snoc`,
  `PaperLib.MulAction.IsIrredundantChain.smul`, `PaperLib.MulAction.IsIrredundantChain.mono`,
  `PaperLib.MulAction.IsIrredundantChain.mono_subgroup`,
  `PaperLib.MulAction.isIrredundantChain_iff_of_equivariant`.
- `PaperLib.MulAction.IsIrredundantBase`, `PaperLib.MulAction.isIrredundantBase_def`,
  `PaperLib.MulAction.isIrredundantBase_iff`,
  `PaperLib.MulAction.IsIrredundantBase.isIrredundantChain`,
  `PaperLib.MulAction.IsIrredundantBase.isRegularTuple`,
  `PaperLib.MulAction.IsIrredundantBase.injective`, `PaperLib.MulAction.IsIrredundantBase.smul`,
  `PaperLib.MulAction.isIrredundantBase_iff_of_equivariant`,
  `PaperLib.MulAction.isIrredundantBase_empty_iff`.
- `PaperLib.MulAction.irredundantBaseLength`, `PaperLib.MulAction.irredundantBaseLength_def`,
  `PaperLib.MulAction.le_irredundantBaseLength_of_isIrredundantBase`,
  `PaperLib.MulAction.exists_isIrredundantBase_eq_irredundantBaseLength`,
  `PaperLib.MulAction.irredundantBaseLength_le_iff`,
  `PaperLib.MulAction.irredundantBaseLength_le_natCard`,
  `PaperLib.MulAction.irredundantBaseLength_le_natCard_sub_one`,
  `PaperLib.MulAction.irredundantBaseLength_eq_zero_iff`,
  `PaperLib.MulAction.one_le_irredundantBaseLength_of_nontrivial`,
  `PaperLib.MulAction.irredundantBaseLength_congr`.
- `PaperLib.MulAction.IsIrredundantChain.exists_isIrredundantBase_extend`,
  `PaperLib.MulAction.le_irredundantBaseLength_of_isIrredundantChain`,
  `PaperLib.MulAction.irredundantBaseLength_subgroup_le`,
  `PaperLib.MulAction.irredundantBaseLength_subgroup_mono`,
  `PaperLib.MulAction.IsIndependentSet.isIrredundantChain_of_injective`,
  `PaperLib.MulAction.baseSize_le_maxBaseSize`, `PaperLib.MulAction.maxBaseSize_le_height`,
  `PaperLib.MulAction.height_le_irredundantBaseLength`,
  `PaperLib.MulAction.baseSize_le_irredundantBaseLength`.
-/

public section

open scoped Pointwise

namespace PaperLib

namespace MulAction

/-! ### Minimal Bases and Maximum Minimal Base Size -/

section MinimalBaseDefs
variable (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]

/-- A subset `S ⊆ Ω` is a minimal base for the action of `G` on `Ω` if its pointwise stabilizer
is trivial while every proper subset has nontrivial pointwise stabilizer. -/
def IsMinimalBase (S : Set Ω) : Prop :=
  fixingSubgroup G S = ⊥ ∧ ∀ T ⊂ S, fixingSubgroup G T ≠ ⊥

theorem isMinimalBase_def (S : Set Ω) :
    IsMinimalBase G S ↔ fixingSubgroup G S = ⊥ ∧ ∀ T ⊂ S, fixingSubgroup G T ≠ ⊥ := by rfl

end MinimalBaseDefs

section MinimalBaseLemmas
variable {G : Type*} {Ω : Type*} [Group G] [MulAction G Ω]

/-- A subset `S ⊆ Ω` is a minimal base iff it has trivial pointwise stabilizer and is
`G`-independent. -/
theorem isMinimalBase_iff_fixingSubgroup_and_isIndependentSet (S : Set Ω) :
    IsMinimalBase G S ↔ fixingSubgroup G S = ⊥ ∧ IsIndependentSet G S := by
  rw [isMinimalBase_def, isIndependentSet_def]
  refine and_congr_right fun hbot ↦ ⟨fun hmin x hx heq ↦ ?_, fun hind T hT hTbot ↦ ?_⟩
  · exact hmin (S \ {x}) ⟨Set.sdiff_subset, fun hsub ↦ (hsub hx).2 rfl⟩ (heq.trans hbot)
  · obtain ⟨x, hxS, hxT⟩ := Set.exists_of_ssubset hT
    have hle : fixingSubgroup G (S \ {x}) ≤ fixingSubgroup G T :=
      fixingSubgroup_antitone G Ω fun y hy ↦ ⟨hT.1 hy, fun hyx ↦ hxT (hyx ▸ hy)⟩
    rw [hTbot, le_bot_iff] at hle
    exact hind x hxS (hle.trans hbot.symm)

/-- A subset `S ⊆ Ω` is a minimal base iff `fixingSubgroup G S = ⊥` and removing any single
element yields a nontrivial pointwise stabilizer. -/
theorem isMinimalBase_iff_forall_erase (S : Set Ω) :
    IsMinimalBase G S ↔ fixingSubgroup G S = ⊥ ∧ ∀ x ∈ S, fixingSubgroup G (S \ {x}) ≠ ⊥ := by
  rw [isMinimalBase_iff_fixingSubgroup_and_isIndependentSet, isIndependentSet_def]
  exact and_congr_right fun hbot ↦ forall₂_congr fun x _ ↦ by rw [hbot]

/-- A minimal base has trivial pointwise stabilizer. -/
theorem IsMinimalBase.fixingSubgroup_eq_bot {S : Set Ω} (hS : IsMinimalBase G S) :
    fixingSubgroup G S = ⊥ :=
  ((isMinimalBase_def G S).mp hS).1

/-- Every minimal base is `G`-independent. -/
theorem IsMinimalBase.isIndependentSet {S : Set Ω} (hS : IsMinimalBase G S) :
    IsIndependentSet G S :=
  ((isMinimalBase_iff_fixingSubgroup_and_isIndependentSet S).mp hS).2

/-- The empty set is a minimal base iff `G` is a subsingleton. -/
theorem isMinimalBase_empty_iff : IsMinimalBase G (∅ : Set Ω) ↔ Subsingleton G := by
  rw [isMinimalBase_iff_forall_erase, fixingSubgroup_empty]
  refine ⟨fun ⟨htop, _⟩ ↦ ⟨fun a b ↦ ?_⟩, fun _ ↦ ⟨?_, fun _ hx ↦ False.elim hx⟩⟩
  · have ha : a ∈ (⊥ : Subgroup G) := htop ▸ Subgroup.mem_top a
    have hb : b ∈ (⊥ : Subgroup G) := htop ▸ Subgroup.mem_top b
    exact (Subgroup.mem_bot.mp ha).trans (Subgroup.mem_bot.mp hb).symm
  · rw [eq_comm, Subgroup.eq_top_iff']
    intro g
    exact Subgroup.mem_bot.mpr (Subsingleton.elim g 1)

/-- A singleton `{x}` is a minimal base iff `x` is a `G`-regular point and `G` is nontrivial. -/
theorem isMinimalBase_singleton_iff (x : Ω) :
    IsMinimalBase G ({x} : Set Ω) ↔ IsRegularPoint G x ∧ Nontrivial G := by
  rw [isMinimalBase_iff_forall_erase, isRegularPoint_iff_smul_eq_self]
  have hfix : fixingSubgroup G ({x} : Set Ω) = ⊥ ↔ ∀ g : G, g • x = x → g = 1 := by
    simp only [Subgroup.eq_bot_iff_forall, _root_.mem_fixingSubgroup_iff, Set.mem_singleton_iff,
      forall_eq]
  have hnontriv : (∀ y ∈ ({x} : Set Ω), fixingSubgroup G ({x} \ {y}) ≠ ⊥) ↔ Nontrivial G := by
    simp only [Set.mem_singleton_iff, forall_eq, Set.sdiff_self, fixingSubgroup_empty, ne_eq]
    refine ⟨fun h ↦ not_subsingleton_iff_nontrivial.mp fun _ ↦ h ?_, fun ⟨a, b, hab⟩ h ↦ hab ?_⟩
    · rw [eq_comm, Subgroup.eq_top_iff']
      intro g
      exact Subgroup.mem_bot.mpr (Subsingleton.elim g 1)
    · exact (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top a)).trans
        (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top b)).symm
  rw [hfix, hnontriv]

private lemma fixingSubgroup_smul_eq_bot_iff (g : G) (S : Set Ω) :
    fixingSubgroup G (g • S) = ⊥ ↔ fixingSubgroup G S = ⊥ := by
  simp only [Subgroup.eq_bot_iff_forall, _root_.mem_fixingSubgroup_iff]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hgk : g * k * g⁻¹ = 1 := h (g * k * g⁻¹) fun _ ⟨y, hy, hyz⟩ ↦ by
      rw [← hyz, mul_smul, mul_smul, inv_smul_smul, hk y hy]
    calc k = g⁻¹ * (g * k * g⁻¹) * g := by group
      _ = 1 := by rw [hgk]; group
  · have hgk : g⁻¹ * k * g = 1 := h (g⁻¹ * k * g) fun y hy ↦ by
      rw [mul_smul, mul_smul, hk (g • y) ⟨y, hy, rfl⟩, inv_smul_smul]
    calc k = g * (g⁻¹ * k * g) * g⁻¹ := by group
      _ = 1 := by rw [hgk]; group

/-- Translating a minimal base by `g ∈ G` yields a minimal base. -/
theorem IsMinimalBase.smul {S : Set Ω} (hS : IsMinimalBase G S) (g : G) :
    IsMinimalBase G (g • S) :=
  (isMinimalBase_iff_fixingSubgroup_and_isIndependentSet (g • S)).mpr
    ⟨(fixingSubgroup_smul_eq_bot_iff g S).mpr hS.fixingSubgroup_eq_bot, hS.isIndependentSet.smul g⟩

private lemma fixingSubgroup_image_eq_bot_iff {G₁ G₂ Ω₁ Ω₂ : Type*} [Group G₁] [Group G₂]
    [MulAction G₁ Ω₁] [MulAction G₂ Ω₂] (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (g : G₁) (x : Ω₁), eΩ (g • x) = eG g • eΩ x) (S : Set Ω₁) :
    fixingSubgroup G₂ (eΩ '' S) = ⊥ ↔ fixingSubgroup G₁ S = ⊥ := by
  simp only [Subgroup.eq_bot_iff_forall, _root_.mem_fixingSubgroup_iff]
  refine ⟨fun h g₁ hg₁ ↦ eG.injective ?_, fun h g₂ hg₂ ↦ ?_⟩
  · rw [map_one]
    refine h (eG g₁) fun _ ⟨x, hx, hxe⟩ ↦ ?_
    rw [← hxe, ← heq, hg₁ x hx]
  · obtain ⟨g₁, rfl⟩ := eG.surjective g₂
    rw [← map_one eG]; congr 1
    refine h g₁ fun x hx ↦ eΩ.injective ?_
    rw [heq]; exact hg₂ (eΩ x) ⟨x, hx, rfl⟩

/-- An equivariant bijection preserves `IsMinimalBase`. -/
theorem isMinimalBase_iff_of_equivariant {G₁ G₂ Ω₁ Ω₂ : Type*} [Group G₁] [Group G₂]
    [MulAction G₁ Ω₁] [MulAction G₂ Ω₂] (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (g : G₁) (x : Ω₁), eΩ (g • x) = eG g • eΩ x) (S : Set Ω₁) :
    IsMinimalBase G₂ (eΩ '' S) ↔ IsMinimalBase G₁ S := by
  rw [isMinimalBase_iff_fixingSubgroup_and_isIndependentSet,
    isMinimalBase_iff_fixingSubgroup_and_isIndependentSet,
    fixingSubgroup_image_eq_bot_iff eG eΩ heq,
    isIndependentSet_iff_of_equivariant eG eΩ heq]

/-- Finset characterization of `IsMinimalBase` using `Finset.erase`. -/
theorem isMinimalBase_coe_finset_iff [DecidableEq Ω] (S : Finset Ω) :
    IsMinimalBase G (S : Set Ω) ↔
      fixingSubgroup G (S : Set Ω) = ⊥ ∧
        ∀ x ∈ S, fixingSubgroup G ((S.erase x : Finset Ω) : Set Ω) ≠ ⊥ := by
  rw [isMinimalBase_iff_forall_erase]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [Finset.coe_erase]

/-- A finset `S` with trivial pointwise stabilizer is a minimal base if for every `x ∈ S` some
non-identity element fixes `S \ {x}` pointwise. -/
theorem isMinimalBase_of_fixingSubgroup_eq_bot_of_forall_ne_one (S : Finset Ω)
    (hbot : fixingSubgroup G (S : Set Ω) = ⊥)
    (hmov : ∀ x ∈ S, ∃ g : G, g ≠ 1 ∧ ∀ y ∈ S, y ≠ x → g • y = y) :
    IsMinimalBase G (S : Set Ω) := by
  refine (isMinimalBase_iff_fixingSubgroup_and_isIndependentSet (S : Set Ω)).mpr ⟨hbot, ?_⟩
  rw [isIndependentSet_iff_exists_smul_ne]
  intro x hx
  obtain ⟨g, hgne, hfix⟩ := hmov x hx
  refine ⟨g, fun y hy hyx ↦ hfix y hy hyx, fun hgx ↦ hgne ?_⟩
  have hgS : g ∈ fixingSubgroup G (S : Set Ω) := (_root_.mem_fixingSubgroup_iff G).mpr fun y hy ↦ by
    by_cases hyx : y = x
    · exact hyx ▸ hgx
    · exact hfix y hy hyx
  rw [hbot] at hgS
  exact Subgroup.mem_bot.mp hgS

private lemma finset_exists_enum (S : Finset Ω) :
    ∃ f : Fin S.card → Ω, Function.Injective f ∧ Set.range f = (S : Set Ω) := by
  classical
  let e : Fin S.card ≃ S :=
    (Equiv.cast (by rw [Fintype.card_coe])).trans (Fintype.equivFin S).symm
  refine ⟨fun i ↦ (e i).1, Subtype.val_injective.comp e.injective, ?_⟩
  ext x
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val
    (e.apply_symm_apply ⟨x, hx⟩)⟩⟩

/-- Every finite minimal base enumerates to an injective `G`-regular tuple of length `S.card`. -/
theorem IsMinimalBase.isRegularTuple_finset {S : Finset Ω} (hS : IsMinimalBase G (S : Set Ω)) :
    ∃ f : Fin S.card → Ω,
      Function.Injective f ∧ Set.range f = (S : Set Ω) ∧ IsRegularTuple G f := by
  obtain ⟨f, hinj, hrange⟩ := finset_exists_enum S
  refine ⟨f, hinj, hrange, (isRegularTuple_iff_forall_smul_eq G f).mpr fun g hg ↦ ?_⟩
  have hgS : g ∈ fixingSubgroup G (S : Set Ω) := (_root_.mem_fixingSubgroup_iff G).mpr fun y hy ↦ by
    have hyr : y ∈ Set.range f := hrange.symm ▸ hy
    obtain ⟨i, rfl⟩ := hyr
    exact hg i
  rw [hS.fixingSubgroup_eq_bot] at hgS
  exact Subgroup.mem_bot.mp hgS

end MinimalBaseLemmas

section MaxBaseSize
section
variable (G Ω : Type*) [Group G] [MulAction G Ω]

/-- The maximum minimal base size `B(G, Ω)` of the action of `G` on `Ω`: the supremum in `ℕ`
of the cardinalities of finite minimal bases. -/
noncomputable def maxBaseSize : ℕ :=
  sSup {k : ℕ | ∃ S : Finset Ω, S.card = k ∧ IsMinimalBase G (S : Set Ω)}

theorem maxBaseSize_def :
    maxBaseSize G Ω = sSup {k : ℕ | ∃ S : Finset Ω, S.card = k ∧ IsMinimalBase G (S : Set Ω)} := by
  rfl

end

variable {G Ω : Type*} [Group G] [MulAction G Ω]

private lemma fixingSubgroup_univ_eq_bot [FaithfulSMul G Ω] :
    fixingSubgroup G (Set.univ : Set Ω) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  exact eq_of_smul_eq_smul (α := Ω) fun x ↦ by
    rw [one_smul]; exact (_root_.mem_fixingSubgroup_iff G).mp hg x (Set.mem_univ x)

private lemma exists_subset_isMinimalBase_finset (S : Finset Ω)
    (hS : fixingSubgroup G (S : Set Ω) = ⊥) :
    ∃ T : Finset Ω, T ⊆ S ∧ IsMinimalBase G (T : Set Ω) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hmin : IsMinimalBase G (S : Set Ω)
    · exact ⟨S, Finset.Subset.rfl, hmin⟩
    · rw [isMinimalBase_coe_finset_iff] at hmin
      push Not at hmin
      obtain ⟨x, hxS, hxbot⟩ := hmin hS
      have hlt : (S.erase x).card < n := hn ▸ Finset.card_erase_lt_of_mem hxS
      obtain ⟨T, hTS, hTmin⟩ := ih (S.erase x).card hlt (S.erase x) hxbot rfl
      exact ⟨T, hTS.trans (Finset.erase_subset x S), hTmin⟩

/-- On a finite set `Ω`, any subset with trivial pointwise stabilizer contains a finite minimal
base. -/
theorem exists_subset_isMinimalBase_of_fixingSubgroup_eq_bot [Finite Ω] {S : Set Ω}
    (hS : fixingSubgroup G S = ⊥) :
    ∃ T : Finset Ω, (T : Set Ω) ⊆ S ∧ IsMinimalBase G (T : Set Ω) := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  have hSfin : (S.toFinset : Set Ω) = S := Set.coe_toFinset S
  obtain ⟨T, hTS, hTmin⟩ := exists_subset_isMinimalBase_finset S.toFinset (by rwa [hSfin])
  exact ⟨T, (Finset.coe_subset.mpr hTS).trans_eq hSfin, hTmin⟩

/-- Every faithful action on a finite set `Ω` admits a finite minimal base. -/
theorem exists_isMinimalBase [Finite Ω] [FaithfulSMul G Ω] :
    ∃ S : Finset Ω, IsMinimalBase G (S : Set Ω) := by
  obtain ⟨T, _, hT⟩ := exists_subset_isMinimalBase_of_fixingSubgroup_eq_bot
    (fixingSubgroup_univ_eq_bot (G := G) (Ω := Ω))
  exact ⟨T, hT⟩

private lemma bddAbove_maxBaseSize_set [Finite Ω] :
    BddAbove {k : ℕ | ∃ S : Finset Ω, S.card = k ∧ IsMinimalBase G (S : Set Ω)} :=
  ⟨Nat.card Ω, fun _ ⟨S, hcard, _⟩ ↦ hcard ▸ S.card_le_natCard⟩

private lemma nonempty_maxBaseSize_set [Finite Ω] [FaithfulSMul G Ω] :
    {k : ℕ | ∃ S : Finset Ω, S.card = k ∧ IsMinimalBase G (S : Set Ω)}.Nonempty :=
  let ⟨S, hS⟩ := exists_isMinimalBase (G := G) (Ω := Ω)
  ⟨S.card, S, rfl, hS⟩

/-- On finite `Ω`, every finite minimal base has cardinality at most `maxBaseSize G Ω`. -/
theorem le_maxBaseSize_of_isMinimalBase [Finite Ω] {S : Finset Ω}
    (hS : IsMinimalBase G (S : Set Ω)) : S.card ≤ maxBaseSize G Ω :=
  le_csSup bddAbove_maxBaseSize_set ⟨S, rfl, hS⟩

/-- For a faithful action on a finite set `Ω`, there exists a minimal base of cardinality
`maxBaseSize G Ω`. -/
theorem exists_isMinimalBase_card_eq_maxBaseSize [Finite Ω] [FaithfulSMul G Ω] :
    ∃ S : Finset Ω, S.card = maxBaseSize G Ω ∧ IsMinimalBase G (S : Set Ω) :=
  Nat.sSup_mem nonempty_maxBaseSize_set bddAbove_maxBaseSize_set

/-- On finite `Ω`, `maxBaseSize G Ω ≤ k` iff every finite minimal base has cardinality `≤ k`. -/
theorem maxBaseSize_le_iff [Finite Ω] {k : ℕ} :
    maxBaseSize G Ω ≤ k ↔ ∀ S : Finset Ω, IsMinimalBase G (S : Set Ω) → S.card ≤ k := by
  refine ⟨fun hk _ hS ↦ (le_maxBaseSize_of_isMinimalBase hS).trans hk, fun h ↦ ?_⟩
  by_cases hne : {n : ℕ | ∃ S : Finset Ω, S.card = n ∧ IsMinimalBase G (S : Set Ω)}.Nonempty
  · exact csSup_le hne fun _ ⟨S, hcard, hS⟩ ↦ hcard ▸ h S hS
  · have hempty : {n : ℕ | ∃ S : Finset Ω, S.card = n ∧ IsMinimalBase G (S : Set Ω)} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [maxBaseSize_def, hempty]
    simp

/-- On a finite set `Ω`, `maxBaseSize G Ω ≤ Nat.card Ω`. -/
theorem maxBaseSize_le_natCard [Finite Ω] : maxBaseSize G Ω ≤ Nat.card Ω :=
  maxBaseSize_le_iff.mpr fun S _ ↦ S.card_le_natCard

/-- For a faithful action on a finite set `Ω`, `maxBaseSize G Ω = 0 ↔ Subsingleton G`. -/
theorem maxBaseSize_eq_zero_iff [Finite Ω] [FaithfulSMul G Ω] :
    maxBaseSize G Ω = 0 ↔ Subsingleton G := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ Nat.eq_zero_of_le_zero (maxBaseSize_le_iff.mpr fun S hS ↦ ?_)⟩
  · obtain ⟨S, hcard, hS⟩ := exists_isMinimalBase_card_eq_maxBaseSize (G := G) (Ω := Ω)
    rw [h0] at hcard
    rw [Finset.card_eq_zero.mp hcard, Finset.coe_empty, isMinimalBase_empty_iff] at hS
    exact hS
  · by_contra hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero fun hc ↦ hpos (Nat.le_of_eq hc))
    obtain ⟨g, _, hmove⟩ :=
      (isIndependentSet_iff_exists_smul_ne G (S : Set Ω)).mp hS.isIndependentSet x hx
    exact hmove (by rw [Subsingleton.elim g 1, one_smul])

/-- For a faithful action of a nontrivial group on a finite set `Ω`, `1 ≤ maxBaseSize G Ω`. -/
theorem one_le_maxBaseSize_of_nontrivial [Finite Ω] [FaithfulSMul G Ω] [Nontrivial G] :
    1 ≤ maxBaseSize G Ω := by
  by_contra hlt
  have h0 : maxBaseSize G Ω = 0 := by omega
  exact not_subsingleton G (maxBaseSize_eq_zero_iff.mp h0)

/-- Equivariant bijections preserve `maxBaseSize`. -/
theorem maxBaseSize_congr {G₁ G₂ Ω₁ Ω₂ : Type*} [Group G₁] [Group G₂] [MulAction G₁ Ω₁]
    [MulAction G₂ Ω₂] (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (g : G₁) (x : Ω₁), eΩ (g • x) = eG g • eΩ x) :
    maxBaseSize G₁ Ω₁ = maxBaseSize G₂ Ω₂ := by
  classical
  have hset : {k : ℕ | ∃ S : Finset Ω₁, S.card = k ∧ IsMinimalBase G₁ (S : Set Ω₁)} =
      {k : ℕ | ∃ S : Finset Ω₂, S.card = k ∧ IsMinimalBase G₂ (S : Set Ω₂)} := by
    ext k
    constructor
    · rintro ⟨S, rfl, hS⟩
      refine ⟨S.map eΩ.toEmbedding, Finset.card_map _, ?_⟩
      rw [Finset.coe_map]
      exact (isMinimalBase_iff_of_equivariant eG eΩ heq (S : Set Ω₁)).mpr hS
    · rintro ⟨S, rfl, hS⟩
      refine ⟨S.map eΩ.symm.toEmbedding, Finset.card_map _, ?_⟩
      rw [← isMinimalBase_iff_of_equivariant eG eΩ heq]
      have himg : eΩ '' ((S.map eΩ.symm.toEmbedding : Finset Ω₁) : Set Ω₁) = (S : Set Ω₂) := by
        ext y; simp
      rwa [himg]
  rw [maxBaseSize_def, maxBaseSize_def, hset]

end MaxBaseSize

/-! ### Irredundant Stabilizer Chains and Irredundant Bases -/

section IrredundantDefs
variable (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]

/-- An `m`-tuple `f : Fin m → Ω` is an irredundant stabilizer chain if adding each successive
coordinate strictly decreases the pointwise stabilizer of the prefix. -/
def IsIrredundantChain {m : ℕ} (f : Fin m → Ω) : Prop :=
  ∀ i : Fin m,
    fixingSubgroup G (f '' {j : Fin m | j.1 ≤ i.1}) <
      fixingSubgroup G (f '' {j : Fin m | j.1 < i.1})

theorem isIrredundantChain_def {m : ℕ} (f : Fin m → Ω) :
    IsIrredundantChain G f ↔
      ∀ i : Fin m,
        fixingSubgroup G (f '' {j : Fin m | j.1 ≤ i.1}) <
          fixingSubgroup G (f '' {j : Fin m | j.1 < i.1}) := by
  rfl

/-- An `m`-tuple `f : Fin m → Ω` is an irredundant stabilizer chain iff at each step `i` some
`g ∈ G` fixes all earlier coordinates `f j` (`j < i`) while moving `f i`. -/
@[simp, grind =]
theorem isIrredundantChain_iff_exists_smul_ne {m : ℕ} (f : Fin m → Ω) :
    IsIrredundantChain G f ↔
      ∀ i : Fin m, ∃ g : G, (∀ j : Fin m, j < i → g • f j = f j) ∧ g • f i ≠ f i := by
  rw [isIrredundantChain_def]
  refine forall_congr' fun i ↦ ⟨fun hlt ↦ ?_, fun ⟨g, hfix, hmove⟩ ↦ ?_⟩
  · have hnotle : ¬ fixingSubgroup G (f '' {j : Fin m | j.1 < i.1}) ≤
        fixingSubgroup G (f '' {j : Fin m | j.1 ≤ i.1}) := not_le_of_gt hlt
    obtain ⟨g, hg_lt, hg_not_le⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    have hfix : ∀ j : Fin m, j < i → g • f j = f j := fun j hj ↦
      (_root_.mem_fixingSubgroup_iff G).mp hg_lt (f j) ⟨j, hj, rfl⟩
    refine ⟨g, hfix, fun hgi ↦ hg_not_le ((_root_.mem_fixingSubgroup_iff G).mpr ?_)⟩
    rintro _ ⟨j, hj, rfl⟩
    rcases lt_or_eq_of_le (show j.1 ≤ i.1 from hj) with hltj | heqj
    · exact hfix j hltj
    · rw [Fin.ext heqj, hgi]
  · refine lt_of_le_not_ge
      (fixingSubgroup_antitone G Ω (Set.image_mono fun j (hj : j.1 < i.1) ↦ le_of_lt hj))
      fun hle ↦ ?_
    have hg_lt : g ∈ fixingSubgroup G (f '' {j : Fin m | j.1 < i.1}) :=
      (_root_.mem_fixingSubgroup_iff G).mpr (by
        rintro _ ⟨j, hj, rfl⟩
        exact hfix j hj)
    exact hmove ((_root_.mem_fixingSubgroup_iff G).mp (hle hg_lt) (f i)
      ⟨i, show i.1 ≤ i.1 from le_rfl, rfl⟩)

/-- An `m`-tuple `f : Fin m → Ω` is an irredundant base for `G` on `Ω` if it is both an
irredundant stabilizer chain and a `G`-regular tuple. -/
def IsIrredundantBase {m : ℕ} (f : Fin m → Ω) : Prop :=
  IsIrredundantChain G f ∧ IsRegularTuple G f

theorem isIrredundantBase_def {m : ℕ} (f : Fin m → Ω) :
    IsIrredundantBase G f ↔ IsIrredundantChain G f ∧ IsRegularTuple G f := by rfl

/-- Characterization of `IsIrredundantBase` in terms of `IsIrredundantChain` and
`IsRegularTuple`. -/
@[simp, grind =]
theorem isIrredundantBase_iff {m : ℕ} (f : Fin m → Ω) :
    IsIrredundantBase G f ↔ IsIrredundantChain G f ∧ IsRegularTuple G f := by rfl

end IrredundantDefs

section IrredundantLemmas
variable {G : Type*} {Ω : Type*} [Group G] [MulAction G Ω]

/-- Every `0`-tuple is vacuously an irredundant stabilizer chain. -/
theorem isIrredundantChain_zero (f : Fin 0 → Ω) : IsIrredundantChain G f :=
  (isIrredundantChain_iff_exists_smul_ne G f).mpr fun i ↦ Fin.elim0 i

/-- A `1`-tuple `(x)` is an irredundant stabilizer chain iff some element of `G` moves `x`. -/
theorem isIrredundantChain_one_iff (f : Fin 1 → Ω) :
    IsIrredundantChain G f ↔ ∃ g : G, g • f 0 ≠ f 0 := by
  rw [isIrredundantChain_iff_exists_smul_ne, Fin.forall_fin_one]
  exact ⟨fun ⟨g, _, hm⟩ ↦ ⟨g, hm⟩, fun ⟨g, hm⟩ ↦ ⟨g, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hm⟩⟩

/-- Every irredundant stabilizer chain has pairwise distinct coordinates. -/
theorem IsIrredundantChain.injective {m : ℕ} {f : Fin m → Ω} (hf : IsIrredundantChain G f) :
    Function.Injective f := by
  rw [isIrredundantChain_iff_exists_smul_ne] at hf
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨g, hfix, hmove⟩ := hf b
    exact hmove (hab ▸ hfix a hlt)
  · obtain ⟨g, hfix, hmove⟩ := hf a
    exact hmove (hab.symm ▸ hfix b hgt)

/-- Truncating an irredundant stabilizer chain to an initial segment yields an irredundant
stabilizer chain. -/
theorem IsIrredundantChain.truncate {m k : ℕ} {f : Fin m → Ω} (hf : IsIrredundantChain G f)
    (hkm : k ≤ m) : IsIrredundantChain G (f ∘ Fin.castLE hkm) := by
  rw [isIrredundantChain_iff_exists_smul_ne] at hf ⊢
  intro i
  obtain ⟨g, hfix, hmove⟩ := hf (Fin.castLE hkm i)
  exact ⟨g, fun j hj ↦ hfix (Fin.castLE hkm j) hj, hmove⟩

/-- Appending `x : Ω` to `f : Fin m → Ω` yields an irredundant chain iff `f` is an irredundant
chain and some `g ∈ G` fixes every coordinate of `f` while moving `x`. -/
theorem isIrredundantChain_snoc_iff {m : ℕ} (f : Fin m → Ω) (x : Ω) :
    IsIrredundantChain G (Fin.snoc f x) ↔
      IsIrredundantChain G f ∧ ∃ g : G, (∀ j : Fin m, g • f j = f j) ∧ g • x ≠ x := by
  rw [isIrredundantChain_iff_exists_smul_ne, isIrredundantChain_iff_exists_smul_ne,
    Fin.forall_fin_succ']
  refine and_congr ?_ ?_
  · refine forall_congr' fun i ↦ ?_
    rw [Fin.snoc_castSucc]
    refine exists_congr fun g ↦ and_congr_left fun _ ↦ ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
    · simpa [Fin.snoc_castSucc] using h j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
    · obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.mpr
        (ne_of_lt (lt_trans hj (Fin.castSucc_lt_last i)))
      rw [Fin.snoc_castSucc]
      exact h j₀ (Fin.castSucc_lt_castSucc_iff.mp hj)
  · rw [Fin.snoc_last]
    refine exists_congr fun g ↦ and_congr_left fun _ ↦ ⟨fun h j ↦ ?_, fun h j hj ↦ ?_⟩
    · simpa [Fin.snoc_castSucc] using h j.castSucc (Fin.castSucc_lt_last j)
    · obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hj)
      rw [Fin.snoc_castSucc]
      exact h j₀

/-- Extending an irredundant stabilizer chain by an element `x` moved by some element fixing all
existing coordinates preserves irredundancy. -/
theorem IsIrredundantChain.snoc {m : ℕ} {f : Fin m → Ω} (hf : IsIrredundantChain G f)
    {x : Ω} {g : G} (hfix : ∀ j : Fin m, g • f j = f j) (hmove : g • x ≠ x) :
    IsIrredundantChain G (Fin.snoc f x) :=
  (isIrredundantChain_snoc_iff f x).mpr ⟨hf, g, hfix, hmove⟩

/-- Translating an irredundant stabilizer chain by `g ∈ G` yields an irredundant stabilizer
chain. -/
theorem IsIrredundantChain.smul {m : ℕ} {f : Fin m → Ω} (hf : IsIrredundantChain G f) (g : G) :
    IsIrredundantChain G (g • f) := by
  rw [isIrredundantChain_iff_exists_smul_ne] at hf ⊢
  intro i
  obtain ⟨h, hfix, hmove⟩ := hf i
  refine ⟨g * h * g⁻¹, fun j hj ↦ ?_, fun heq ↦ hmove ?_⟩
  · simp only [Pi.smul_apply]
    rw [mul_smul, mul_smul, inv_smul_smul, hfix j hj]
  · simp only [Pi.smul_apply] at heq
    exact (MulAction.toPerm g).injective (by simpa [mul_smul, inv_smul_smul] using heq)

/-- Irredundancy of a chain is monotone under passing from a subgroup `H` to `G`. -/
theorem IsIrredundantChain.mono {H : Subgroup G} {m : ℕ} {f : Fin m → Ω}
    (hf : IsIrredundantChain H f) : IsIrredundantChain G f := by
  rw [isIrredundantChain_iff_exists_smul_ne] at hf ⊢
  intro i
  obtain ⟨h, hfix, hmove⟩ := hf i
  exact ⟨h.1, hfix, hmove⟩

/-- Irredundancy of a chain is monotone with respect to subgroup inclusion `H ≤ K`. -/
theorem IsIrredundantChain.mono_subgroup {H K : Subgroup G} (hHK : H ≤ K) {m : ℕ} {f : Fin m → Ω}
    (hf : IsIrredundantChain H f) : IsIrredundantChain K f := by
  rw [isIrredundantChain_iff_exists_smul_ne] at hf ⊢
  intro i
  obtain ⟨h, hfix, hmove⟩ := hf i
  exact ⟨⟨h.1, hHK h.2⟩, hfix, hmove⟩

/-- An equivariant bijection preserves `IsIrredundantChain`. -/
theorem isIrredundantChain_iff_of_equivariant {G₁ G₂ Ω₁ Ω₂ : Type*} [Group G₁] [Group G₂]
    [MulAction G₁ Ω₁] [MulAction G₂ Ω₂] (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (g : G₁) (x : Ω₁), eΩ (g • x) = eG g • eΩ x) {m : ℕ} (f : Fin m → Ω₁) :
    IsIrredundantChain G₂ (eΩ ∘ f) ↔ IsIrredundantChain G₁ f := by
  rw [isIrredundantChain_iff_exists_smul_ne, isIrredundantChain_iff_exists_smul_ne]
  refine forall_congr' fun i ↦ ⟨fun ⟨g₂, hfix, hmove⟩ ↦ ?_, fun ⟨g₁, hfix, hmove⟩ ↦ ?_⟩
  · obtain ⟨g₁, rfl⟩ := eG.surjective g₂
    exact ⟨g₁, fun j hj ↦ eΩ.injective (by rw [heq]; exact hfix j hj),
      fun hEq ↦ hmove (by simp only [Function.comp_apply, ← heq, hEq])⟩
  · exact ⟨eG g₁, fun j hj ↦ by simp only [Function.comp_apply, ← heq, hfix j hj],
      fun hEq ↦ hmove (eΩ.injective (by simpa [heq] using hEq))⟩

/-- Every `G`-independent set yields an irredundant stabilizer chain under any injective
enumeration of a subset. -/
theorem IsIndependentSet.isIrredundantChain_of_injective {S : Set Ω} (hS : IsIndependentSet G S)
    {m : ℕ} {f : Fin m → Ω} (hinj : Function.Injective f) (hsub : Set.range f ⊆ S) :
    IsIrredundantChain G f := by
  rw [isIndependentSet_iff_exists_smul_ne] at hS
  rw [isIrredundantChain_iff_exists_smul_ne]
  intro i
  obtain ⟨g, hfix, hmove⟩ := hS (f i) (hsub ⟨i, rfl⟩)
  exact ⟨g, fun j hj ↦ hfix (f j) (hsub ⟨j, rfl⟩) (hinj.ne (ne_of_lt hj)), hmove⟩

/-- Every irredundant base is an irredundant stabilizer chain. -/
theorem IsIrredundantBase.isIrredundantChain {m : ℕ} {f : Fin m → Ω}
    (hf : IsIrredundantBase G f) : IsIrredundantChain G f := hf.1

/-- Every irredundant base is a `G`-regular tuple. -/
theorem IsIrredundantBase.isRegularTuple {m : ℕ} {f : Fin m → Ω}
    (hf : IsIrredundantBase G f) : IsRegularTuple G f := hf.2

/-- Every irredundant base has pairwise distinct coordinates. -/
theorem IsIrredundantBase.injective {m : ℕ} {f : Fin m → Ω} (hf : IsIrredundantBase G f) :
    Function.Injective f := hf.isIrredundantChain.injective

/-- Translating an irredundant base by `g ∈ G` yields an irredundant base. -/
theorem IsIrredundantBase.smul {m : ℕ} {f : Fin m → Ω} (hf : IsIrredundantBase G f) (g : G) :
    IsIrredundantBase G (g • f) :=
  ⟨hf.isIrredundantChain.smul g, hf.isRegularTuple.smul g⟩

/-- An equivariant bijection preserves `IsIrredundantBase`. -/
theorem isIrredundantBase_iff_of_equivariant {G₁ G₂ Ω₁ Ω₂ : Type*} [Group G₁] [Group G₂]
    [MulAction G₁ Ω₁] [MulAction G₂ Ω₂] (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (g : G₁) (x : Ω₁), eΩ (g • x) = eG g • eΩ x) {m : ℕ} (f : Fin m → Ω₁) :
    IsIrredundantBase G₂ (eΩ ∘ f) ↔ IsIrredundantBase G₁ f := by
  rw [isIrredundantBase_def, isIrredundantBase_def,
    isIrredundantChain_iff_of_equivariant eG eΩ heq,
    isRegularTuple_iff_of_equivariant eG eΩ heq]

/-- A `0`-tuple is an irredundant base iff `G` is a subsingleton. -/
theorem isIrredundantBase_empty_iff (f : Fin 0 → Ω) : IsIrredundantBase G f ↔ Subsingleton G := by
  rw [isIrredundantBase_def, isRegularTuple_iff_forall_smul_eq]
  refine ⟨fun ⟨_, hreg⟩ ↦ ⟨fun a b ↦ (hreg a fun i ↦ Fin.elim0 i).trans
    (hreg b fun i ↦ Fin.elim0 i).symm⟩, fun _ ↦ ⟨isIrredundantChain_zero f, fun g _ ↦ ?_⟩⟩
  exact Subsingleton.elim g 1

end IrredundantLemmas

section IrredundantBaseLength
section
variable (G Ω : Type*) [Group G] [MulAction G Ω]

/-- The maximum irredundant base length `I(G, Ω)` of the action of `G` on `Ω`: the supremum
in `ℕ` of lengths of `G`-irredundant bases. -/
noncomputable def irredundantBaseLength : ℕ :=
  sSup {m : ℕ | ∃ f : Fin m → Ω, IsIrredundantBase G f}

theorem irredundantBaseLength_def :
    irredundantBaseLength G Ω = sSup {m : ℕ | ∃ f : Fin m → Ω, IsIrredundantBase G f} := by rfl

end

variable {G Ω : Type*} [Group G] [MulAction G Ω]

private lemma bddAbove_irredundantBaseLength_set [Finite Ω] :
    BddAbove {m : ℕ | ∃ f : Fin m → Ω, IsIrredundantBase G f} :=
  ⟨Nat.card Ω, fun _ ⟨f, hf⟩ ↦ by
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective f hf.injective⟩

private lemma nonempty_irredundantBaseLength_set [Finite Ω] [FaithfulSMul G Ω] :
    {m : ℕ | ∃ f : Fin m → Ω, IsIrredundantBase G f}.Nonempty := by
  obtain ⟨S, hS⟩ := exists_isMinimalBase (G := G) (Ω := Ω)
  obtain ⟨f, hinj, hrange, hreg⟩ := hS.isRegularTuple_finset
  exact ⟨S.card, f, hS.isIndependentSet.isIrredundantChain_of_injective hinj hrange.le, hreg⟩

/-- On finite `Ω`, every irredundant base has length at most `irredundantBaseLength G Ω`. -/
theorem le_irredundantBaseLength_of_isIrredundantBase [Finite Ω] {m : ℕ} {f : Fin m → Ω}
    (hf : IsIrredundantBase G f) : m ≤ irredundantBaseLength G Ω :=
  le_csSup bddAbove_irredundantBaseLength_set ⟨f, hf⟩

/-- For a faithful action on a finite set `Ω`, there exists an irredundant base of length
`irredundantBaseLength G Ω`. -/
theorem exists_isIrredundantBase_eq_irredundantBaseLength [Finite Ω] [FaithfulSMul G Ω] :
    ∃ f : Fin (irredundantBaseLength G Ω) → Ω, IsIrredundantBase G f :=
  Nat.sSup_mem nonempty_irredundantBaseLength_set bddAbove_irredundantBaseLength_set

/-- On finite `Ω`, `irredundantBaseLength G Ω ≤ k` iff every irredundant base has length `≤ k`. -/
theorem irredundantBaseLength_le_iff [Finite Ω] {k : ℕ} :
    irredundantBaseLength G Ω ≤ k ↔ ∀ (m : ℕ) (f : Fin m → Ω), IsIrredundantBase G f → m ≤ k := by
  refine ⟨fun hk m f hf ↦ (le_irredundantBaseLength_of_isIrredundantBase hf).trans hk,
    fun h ↦ ?_⟩
  by_cases hne : {m : ℕ | ∃ f : Fin m → Ω, IsIrredundantBase G f}.Nonempty
  · exact csSup_le hne fun _ ⟨f, hf⟩ ↦ h _ f hf
  · have hempty : {m : ℕ | ∃ f : Fin m → Ω, IsIrredundantBase G f} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [irredundantBaseLength_def, hempty]
    simp

/-- On a finite set `Ω`, `irredundantBaseLength G Ω ≤ Nat.card Ω`. -/
theorem irredundantBaseLength_le_natCard [Finite Ω] :
    irredundantBaseLength G Ω ≤ Nat.card Ω :=
  irredundantBaseLength_le_iff.mpr fun _ f hf ↦ by
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective f hf.injective

private lemma length_le_natCard_sub_one_of_isIrredundantChain [Finite Ω] [Nonempty Ω]
    {m : ℕ} {f : Fin m → Ω} (hf : IsIrredundantChain G f) : m ≤ Nat.card Ω - 1 := by
  by_contra hgt
  have hle : m ≤ Nat.card Ω := by
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective f hf.injective
  have hcard : m = Nat.card Ω := by omega
  have hpos : 0 < m := hcard ▸ Nat.card_pos
  have : Fintype Ω := Fintype.ofFinite Ω
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf.injective, by rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card]⟩
  let i : Fin m := ⟨m - 1, Nat.sub_lt hpos one_pos⟩
  obtain ⟨g, hfix, hmove⟩ := (isIrredundantChain_iff_exists_smul_ne G f).mp hf i
  obtain ⟨j, hj⟩ := hbij.surjective (g • f i)
  rcases eq_or_ne j i with rfl | hji
  · exact hmove hj.symm
  · have hjlt : j.1 < m := j.isLt
    have hival : i.1 = m - 1 := rfl
    have hne : j.1 ≠ i.1 := Fin.val_ne_of_ne hji
    have hlt : j < i := Fin.lt_def.mpr (by omega)
    have heq : g • f j = g • f i := (hfix j hlt).trans hj
    exact hji (hf.injective ((MulAction.toPerm g).injective heq))

/-- On a finite nonempty set `Ω`, `irredundantBaseLength G Ω ≤ Nat.card Ω - 1`. -/
theorem irredundantBaseLength_le_natCard_sub_one [Finite Ω] [Nonempty Ω] :
    irredundantBaseLength G Ω ≤ Nat.card Ω - 1 :=
  irredundantBaseLength_le_iff.mpr fun _ _ hf ↦
    length_le_natCard_sub_one_of_isIrredundantChain hf.isIrredundantChain

/-- For a faithful action on a finite set `Ω`, `irredundantBaseLength G Ω = 0 ↔ Subsingleton G`. -/
theorem irredundantBaseLength_eq_zero_iff [Finite Ω] [FaithfulSMul G Ω] :
    irredundantBaseLength G Ω = 0 ↔ Subsingleton G := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ Nat.eq_zero_of_le_zero (irredundantBaseLength_le_iff.mpr
    fun m f hf ↦ ?_)⟩
  · obtain ⟨f, hf⟩ := exists_isIrredundantBase_eq_irredundantBaseLength (G := G) (Ω := Ω)
    have hreg := (isRegularTuple_iff_forall_smul_eq G f).mp hf.isRegularTuple
    exact ⟨fun a b ↦ (hreg a fun i ↦ absurd (Nat.lt_of_lt_of_eq i.isLt h0)
      (Nat.not_lt_zero _)).trans (hreg b fun i ↦ absurd (Nat.lt_of_lt_of_eq i.isLt h0)
        (Nat.not_lt_zero _)).symm⟩
  · by_contra hpos
    have hm : 0 < m := Nat.pos_of_ne_zero fun hz ↦ hpos (Nat.le_of_eq hz)
    obtain ⟨g, _, hmove⟩ :=
      (isIrredundantChain_iff_exists_smul_ne G f).mp hf.isIrredundantChain ⟨0, hm⟩
    exact hmove (by rw [Subsingleton.elim g 1, one_smul])

/-- For a faithful action of a nontrivial group on a finite set `Ω`,
`1 ≤ irredundantBaseLength G Ω`. -/
theorem one_le_irredundantBaseLength_of_nontrivial [Finite Ω] [FaithfulSMul G Ω] [Nontrivial G] :
    1 ≤ irredundantBaseLength G Ω := by
  by_contra hlt
  have h0 : irredundantBaseLength G Ω = 0 := by omega
  exact not_subsingleton G (irredundantBaseLength_eq_zero_iff.mp h0)

/-- Equivariant bijections preserve `irredundantBaseLength`. -/
theorem irredundantBaseLength_congr {G₁ G₂ Ω₁ Ω₂ : Type*} [Group G₁] [Group G₂] [MulAction G₁ Ω₁]
    [MulAction G₂ Ω₂] (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (g : G₁) (x : Ω₁), eΩ (g • x) = eG g • eΩ x) :
    irredundantBaseLength G₁ Ω₁ = irredundantBaseLength G₂ Ω₂ := by
  have hset : {m : ℕ | ∃ f : Fin m → Ω₁, IsIrredundantBase G₁ f} =
      {m : ℕ | ∃ f : Fin m → Ω₂, IsIrredundantBase G₂ f} := Set.ext fun _ ↦
    ⟨fun ⟨f, hf⟩ ↦ ⟨eΩ ∘ f, (isIrredundantBase_iff_of_equivariant eG eΩ heq f).mpr hf⟩,
      fun ⟨f, hf⟩ ↦ ⟨eΩ.symm ∘ f, (isIrredundantBase_iff_of_equivariant eG eΩ heq
        (eΩ.symm ∘ f)).mp <|
          by rwa [show eΩ ∘ (eΩ.symm ∘ f) = f from funext fun i ↦ eΩ.apply_symm_apply (f i)]⟩⟩
  rw [irredundantBaseLength_def, irredundantBaseLength_def, hset]

end IrredundantBaseLength

/-! ### Greedy Extension, Subgroup Monotonicity, and Fundamental Inequalities -/

section FundamentalInequalities
variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- Greedy extension: for a faithful action on a finite set `Ω`, every irredundant stabilizer
chain `f : Fin m → Ω` extends to an irredundant base `f' : Fin k → Ω` (`m ≤ k`). -/
theorem IsIrredundantChain.exists_isIrredundantBase_extend [Finite Ω] [FaithfulSMul G Ω]
    {m : ℕ} {f : Fin m → Ω} (hf : IsIrredundantChain G f) :
    ∃ (k : ℕ) (hmk : m ≤ k) (f' : Fin k → Ω),
      IsIrredundantBase G f' ∧ ∀ i : Fin m, f' (Fin.castLE hmk i) = f i := by
  induction hd : Nat.card Ω - m using Nat.strong_induction_on generalizing m f with
  | _ d ih =>
    by_cases hreg : IsRegularTuple G f
    · exact ⟨m, le_rfl, f, (isIrredundantBase_iff G f).mpr ⟨hf, hreg⟩, fun _ ↦ rfl⟩
    · rw [isRegularTuple_iff_forall_smul_eq] at hreg
      push Not at hreg
      obtain ⟨g, hfix, hg1⟩ := hreg
      obtain ⟨x, hx⟩ : ∃ x : Ω, g • x ≠ x := by
        by_contra hall
        push Not at hall
        exact hg1 (eq_of_smul_eq_smul (α := Ω) fun y ↦ by rw [one_smul]; exact hall y)
      have hsnoc : IsIrredundantChain G (Fin.snoc f x) := hf.snoc hfix hx
      have hle_card : m + 1 ≤ Nat.card Ω := by
        simpa [Nat.card_fin] using Nat.card_le_card_of_injective (Fin.snoc f x) hsnoc.injective
      have hlt : Nat.card Ω - (m + 1) < d := by omega
      obtain ⟨k, hm1k, f', hf', hagree⟩ := ih (Nat.card Ω - (m + 1)) hlt hsnoc rfl
      have hmk : m ≤ k := Nat.le_of_succ_le hm1k
      refine ⟨k, hmk, f', hf', fun i ↦ ?_⟩
      have hcast : Fin.castLE hmk i = Fin.castLE hm1k i.castSucc := Fin.ext rfl
      rw [hcast, hagree i.castSucc, Fin.snoc_castSucc]

/-- For a faithful action on a finite set `Ω`, every irredundant chain has length at most
`irredundantBaseLength G Ω`. -/
theorem le_irredundantBaseLength_of_isIrredundantChain [Finite Ω] [FaithfulSMul G Ω]
    {m : ℕ} {f : Fin m → Ω} (hf : IsIrredundantChain G f) :
    m ≤ irredundantBaseLength G Ω := by
  obtain ⟨k, hmk, f', hf', _⟩ := hf.exists_isIrredundantBase_extend
  exact hmk.trans (le_irredundantBaseLength_of_isIrredundantBase hf')

private lemma faithfulSMul_subgroup [FaithfulSMul G Ω] (H : Subgroup G) : FaithfulSMul H Ω where
  eq_of_smul_eq_smul h := Subtype.ext <| eq_of_smul_eq_smul (α := Ω) fun x ↦ h x

/-- Passing to a subgroup does not increase `irredundantBaseLength` for a faithful action on a
finite set `Ω`. -/
theorem irredundantBaseLength_subgroup_le [Finite Ω] [FaithfulSMul G Ω] (H : Subgroup G) :
    irredundantBaseLength H Ω ≤ irredundantBaseLength G Ω :=
  irredundantBaseLength_le_iff.mpr fun _ _ hf ↦
    le_irredundantBaseLength_of_isIrredundantChain hf.isIrredundantChain.mono

/-- Maximum irredundant base length is monotone with respect to subgroup inclusion `H ≤ K` for a
faithful action on a finite set `Ω`. -/
theorem irredundantBaseLength_subgroup_mono [Finite Ω] [FaithfulSMul G Ω] {H K : Subgroup G}
    (hHK : H ≤ K) : irredundantBaseLength H Ω ≤ irredundantBaseLength K Ω := by
  have : FaithfulSMul K Ω := faithfulSMul_subgroup K
  exact irredundantBaseLength_le_iff.mpr fun _ _ hf ↦
    le_irredundantBaseLength_of_isIrredundantChain (hf.isIrredundantChain.mono_subgroup hHK)

/-- For a faithful action on a finite set `Ω`, `baseSize G Ω ≤ maxBaseSize G Ω`. -/
theorem baseSize_le_maxBaseSize [Finite Ω] [FaithfulSMul G Ω] :
    baseSize G Ω ≤ maxBaseSize G Ω := by
  obtain ⟨S, hcard, hS⟩ := exists_isMinimalBase_card_eq_maxBaseSize (G := G) (Ω := Ω)
  obtain ⟨f, _, _, hf⟩ := hS.isRegularTuple_finset
  exact hcard ▸ baseSize_le_of_isRegularTuple hf

/-- On a finite set `Ω`, `maxBaseSize G Ω ≤ height G Ω`. -/
theorem maxBaseSize_le_height [Finite Ω] : maxBaseSize G Ω ≤ height G Ω :=
  maxBaseSize_le_iff.mpr fun _ hS ↦ le_height_of_isIndependentSet hS.isIndependentSet

/-- For a faithful action on a finite set `Ω`, `height G Ω ≤ irredundantBaseLength G Ω`. -/
theorem height_le_irredundantBaseLength [Finite Ω] [FaithfulSMul G Ω] :
    height G Ω ≤ irredundantBaseLength G Ω := by
  obtain ⟨S, hcard, hS⟩ := exists_isIndependentSet_card_eq_height (G := G) (Ω := Ω)
  obtain ⟨f, hinj, hrange⟩ := finset_exists_enum S
  exact hcard ▸ le_irredundantBaseLength_of_isIrredundantChain
    (hS.isIrredundantChain_of_injective hinj hrange.le)

/-- For a faithful action on a finite set `Ω`, `baseSize G Ω ≤ irredundantBaseLength G Ω`. -/
theorem baseSize_le_irredundantBaseLength [Finite Ω] [FaithfulSMul G Ω] :
    baseSize G Ω ≤ irredundantBaseLength G Ω :=
  baseSize_le_maxBaseSize.trans (maxBaseSize_le_height.trans height_le_irredundantBaseLength)

end FundamentalInequalities

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- On `Equiv.Perm (Fin 3)` acting naturally on `Fin 3`, `{0, 1}` is a minimal base while
`Set.univ` is not, `(0, 1)` is an irredundant chain and irredundant base while `(0, 1, 2)` is
neither, and `maxBaseSize = irredundantBaseLength = 2`. -/
private theorem perm_fin_three_irredundantBase_witness :
    IsMinimalBase (Equiv.Perm (Fin 3)) ({0, 1} : Set (Fin 3)) ∧
      ¬ IsMinimalBase (Equiv.Perm (Fin 3)) (Set.univ : Set (Fin 3)) ∧
      IsIrredundantChain (Equiv.Perm (Fin 3)) (![0, 1] : Fin 2 → Fin 3) ∧
      ¬ IsIrredundantChain (Equiv.Perm (Fin 3)) (![0, 1, 2] : Fin 3 → Fin 3) ∧
      IsIrredundantBase (Equiv.Perm (Fin 3)) (![0, 1] : Fin 2 → Fin 3) ∧
      ¬ IsIrredundantBase (Equiv.Perm (Fin 3)) (![0, 1, 2] : Fin 3 → Fin 3) ∧
      maxBaseSize (Equiv.Perm (Fin 3)) (Fin 3) = 2 ∧
      irredundantBaseLength (Equiv.Perm (Fin 3)) (Fin 3) = 2 := by
  let S : Finset (Fin 3) := {0, 1}
  have hSbot : fixingSubgroup (Equiv.Perm (Fin 3)) (S : Set (Fin 3)) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    have h0 : σ 0 = 0 := (_root_.mem_fixingSubgroup_iff (Equiv.Perm (Fin 3))).mp hσ 0 (by simp [S])
    have h1 : σ 1 = 1 := (_root_.mem_fixingSubgroup_iff (Equiv.Perm (Fin 3))).mp hσ 1 (by simp [S])
    refine Equiv.ext fun x ↦ ?_
    change σ x = x
    fin_cases x
    · exact h0
    · exact h1
    · change σ 2 = 2
      generalize hv : σ 2 = v
      fin_cases v
      · exact absurd (σ.injective (hv.trans h0.symm)) (by decide)
      · exact absurd (σ.injective (hv.trans h1.symm)) (by decide)
      · rfl
  have hSmin : IsMinimalBase (Equiv.Perm (Fin 3)) ({0, 1} : Set (Fin 3)) := by
    simpa [S] using isMinimalBase_of_fixingSubgroup_eq_bot_of_forall_ne_one S hSbot
      fun x hx ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · refine ⟨Equiv.swap 0 2, by decide, fun y hy hy0 ↦ ?_⟩
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact absurd rfl hy0
          · decide
        · refine ⟨Equiv.swap 1 2, by decide, fun y hy hy1 ↦ ?_⟩
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · decide
          · exact absurd rfl hy1
  have huniv_not : ¬ IsMinimalBase (Equiv.Perm (Fin 3)) (Set.univ : Set (Fin 3)) := fun h ↦ by
    have h3 : (Finset.univ : Finset (Fin 3)).card ≤ height (Equiv.Perm (Fin 3)) (Fin 3) :=
      le_height_of_isIndependentSet (by simpa using h.isIndependentSet)
    rw [height_perm_fin_three] at h3
    simp at h3
  have hchain2 : IsIrredundantChain (Equiv.Perm (Fin 3)) (![0, 1] : Fin 2 → Fin 3) :=
    (isIrredundantChain_iff_exists_smul_ne _ _).mpr <| by decide
  have hchain3_not : ¬ IsIrredundantChain (Equiv.Perm (Fin 3)) (![0, 1, 2] : Fin 3 → Fin 3) := by
    rw [isIrredundantChain_iff_exists_smul_ne]
    decide
  have hreg2 : IsRegularTuple (Equiv.Perm (Fin 3)) (![0, 1] : Fin 2 → Fin 3) :=
    (isRegularTuple_iff_forall_smul_eq _ _).mpr <| by decide
  have hbase2 : IsIrredundantBase (Equiv.Perm (Fin 3)) (![0, 1] : Fin 2 → Fin 3) :=
    ⟨hchain2, hreg2⟩
  have hbase3_not : ¬ IsIrredundantBase (Equiv.Perm (Fin 3)) (![0, 1, 2] : Fin 3 → Fin 3) :=
    fun h ↦ hchain3_not h.isIrredundantChain
  have hmax : maxBaseSize (Equiv.Perm (Fin 3)) (Fin 3) = 2 := by
    have hge : 2 ≤ maxBaseSize (Equiv.Perm (Fin 3)) (Fin 3) :=
      by simpa [S] using le_maxBaseSize_of_isMinimalBase (S := S) (by simpa [S] using hSmin)
    have hle : maxBaseSize (Equiv.Perm (Fin 3)) (Fin 3) ≤ 2 :=
      maxBaseSize_le_height.trans_eq height_perm_fin_three
    omega
  have hirred : irredundantBaseLength (Equiv.Perm (Fin 3)) (Fin 3) = 2 := by
    have hge : 2 ≤ irredundantBaseLength (Equiv.Perm (Fin 3)) (Fin 3) :=
      le_irredundantBaseLength_of_isIrredundantBase hbase2
    have hle : irredundantBaseLength (Equiv.Perm (Fin 3)) (Fin 3) ≤ 2 := by
      simpa [Nat.card_eq_fintype_card] using
        irredundantBaseLength_le_natCard_sub_one (G := Equiv.Perm (Fin 3)) (Ω := Fin 3)
    omega
  exact ⟨hSmin, huniv_not, hchain2, hchain3_not, hbase2, hbase3_not, hmax, hirred⟩

end Witnesses

end MulAction

end PaperLib
