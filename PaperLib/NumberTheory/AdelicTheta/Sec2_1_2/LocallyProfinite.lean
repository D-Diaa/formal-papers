module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import PaperLib.Topology.LocallyCompactGroupLie.BruhatFunction

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Schwartz--Bruhat and Bruhat Test Functions on Locally Profinite Groups

This module develops the general structure theory of Schwartz--Bruhat functions
$C_c^\infty(G) = \mathrm{localSchwartz}(G)$ and Bruhat test functions $\mathcal{D}(G)$ on locally
profinite (and locally compact Hausdorff totally disconnected) topological groups.

## Main declarations

- `AdelicTheta.exists_compact_open_addSubgroup_subset`,
  `AdelicTheta.finite_quotient_of_compact_open`,
  `AdelicTheta.isCompact_sup_addSubgroup_of_isCompact`,
  `AdelicTheta.isOpen_sup_addSubgroup_of_isOpen_left`: compact open subgroup neighborhood basis,
  finiteness of quotients of compact subgroups by open subgroups, and compactness/openness of joins
  of compact open additive subgroups.
- `AdelicTheta.localSchwartzStep`, `AdelicTheta.localSchwartzStep_mono`,
  `AdelicTheta.localSchwartzStep_le_localSchwartz`,
  `AdelicTheta.localSchwartzStepEquivQuotientFun`,
  `AdelicTheta.finiteDimensional_localSchwartzStep`,
  `AdelicTheta.localSchwartzStepIncl`, `AdelicTheta.localSchwartzStepSubmodule`: finite-dimensional
  step subspaces of functions supported in $K_2$ and invariant under right translation by $K_1$,
  with explicit linear equivalence to functions on $K_2 / (K_1 \cap K_2)$ when $K_1 \le K_2$ and
  canonical inclusions into `TauCeti.localSchwartz G`.
- `AdelicTheta.exists_compact_open_addSubgroup_invariant_of_mem_localSchwartz`,
  `AdelicTheta.exists_compact_open_step_of_mem_localSchwartz`,
  `AdelicTheta.localSchwartz_eq_iSup_localSchwartzStep`,
  `AdelicTheta.iSup_localSchwartzStepSubmodule_eq_top`,
  `AdelicTheta.localSchwartz_eq_span_coset_indicators`,
  `AdelicTheta.mem_localSchwartz_iff_mem_span_coset_indicators`: uniform local constancy of
  $f \in C_c^\infty(G)$, inductive-limit exhaustion by step subspaces when every element lies in a
  compact open subgroup, and spanning by compact-open coset indicators.
- `AdelicTheta.isLocallyConstant_of_isElementaryBruhatSmooth`,
  `AdelicTheta.isBruhatSmooth_iff_mem_localSchwartz`,
  `AdelicTheta.isBruhatSmooth_const_one_cantorGroup`,
  `AdelicTheta.isBruhatSmooth_cantorGroup_eval_zero_indicator`: equivalence between Bruhat's smooth
  test functions $\mathcal{D}(G)$ and $C_c^\infty(G)$ on any locally compact Hausdorff totally
  disconnected group $G$, with witnesses on `TopologicalGroup.CantorGroup`.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Pointwise Topology

namespace AdelicTheta

/-! ### Compact Open Subgroup Structure -/

section CompactOpenSubgroups

/-- **Additive Van Dantzig theorem**: in any locally compact Hausdorff totally disconnected
topological additive group $G$, every neighborhood $U \in \mathcal{N}(0)$ contains a compact open
additive subgroup $K \le G$. -/
theorem exists_compact_open_addSubgroup_subset {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {U : Set G} (hU : U ∈ 𝓝 (0 : G)) :
    ∃ K : OpenAddSubgroup G, IsCompact (K : Set G) ∧ (K : Set G) ⊆ U := by
  have _ : T2Space (Multiplicative G) := ‹T2Space G›
  have hU' : Multiplicative.toAdd ⁻¹' U ∈ 𝓝 (1 : Multiplicative G) :=
    continuous_toAdd.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨K₀, hK₀_comp, hK₀_sub⟩ :=
    TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
      (G := Multiplicative G) hU'
  let K : OpenAddSubgroup G :=
    ⟨K₀.toSubgroup.toAddSubgroup', K₀.isOpen.preimage continuous_ofAdd⟩
  have hK_eq : (K : Set G) = Homeomorph.ofAdd.symm '' (K₀ : Set (Multiplicative G)) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_image, Homeomorph.ofAdd_symm_apply]
    refine ⟨fun hx ↦ ⟨Multiplicative.ofAdd x, hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact hy
  have hK_comp : IsCompact (K : Set G) := by
    rw [hK_eq]
    exact (isCompact_iff_compactSpace.mpr hK₀_comp).image Homeomorph.ofAdd.symm.continuous
  exact ⟨K, hK_comp, fun x hx ↦ hK₀_sub hx⟩

/-- For additive subgroups $K_1, K_2 \le G$ of a topological additive group with $K_1$ open and
$K_2$ compact (in particular when $K_1 \le K_2$), the quotient $K_2 / (K_1 \cap K_2)$ is finite. -/
theorem finite_quotient_of_compact_open {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K₁ K₂ : AddSubgroup G}
    (hK₁ : IsOpen (K₁ : Set G)) (hK₂ : IsCompact (K₂ : Set G)) :
    Finite (K₂ ⧸ K₁.addSubgroupOf K₂) := by
  have _ : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂
  have hopen : IsOpen ((K₁.addSubgroupOf K₂ : AddSubgroup K₂) : Set K₂) :=
    hK₁.preimage continuous_subtype_val
  exact AddSubgroup.quotient_finite_of_isOpen (K₁.addSubgroupOf K₂) hopen

/-- In an abelian topological additive group $G$, the join $K_1 \sqcup K_2$ of two compact
additive subgroups is compact. -/
theorem isCompact_sup_addSubgroup_of_isCompact {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K₁ K₂ : AddSubgroup G}
    (hK₁ : IsCompact (K₁ : Set G)) (hK₂ : IsCompact (K₂ : Set G)) :
    IsCompact ((K₁ ⊔ K₂ : AddSubgroup G) : Set G) := by
  have himg : ((K₁ ⊔ K₂ : AddSubgroup G) : Set G) =
      (fun p : G × G ↦ p.1 + p.2) '' ((K₁ : Set G) ×ˢ (K₂ : Set G)) := by
    ext x
    simp only [SetLike.mem_coe, AddSubgroup.mem_sup, Set.mem_image, Set.mem_prod, Prod.exists]
    exact ⟨fun ⟨y, hy, z, hz, hyz⟩ ↦ ⟨y, z, ⟨hy, hz⟩, hyz⟩,
      fun ⟨y, z, ⟨hy, hz⟩, hyz⟩ ↦ ⟨y, hy, z, hz, hyz⟩⟩
  rw [himg]
  exact (hK₁.prod hK₂).image continuous_add

/-- If $K_1, K_2 \le G$ are additive subgroups of a topological additive group and $K_1$ is open,
then $K_1 \sqcup K_2$ is also open. -/
theorem isOpen_sup_addSubgroup_of_isOpen_left {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K₁ : AddSubgroup G} (K₂ : AddSubgroup G)
    (hK₁ : IsOpen (K₁ : Set G)) :
    IsOpen ((K₁ ⊔ K₂ : AddSubgroup G) : Set G) :=
  AddSubgroup.isOpen_mono le_sup_left hK₁

end CompactOpenSubgroups

/-! ### Finite-Dimensional Step Subspaces -/

section StepSubspaces

/-- The $\mathbb{C}$-linear step subspace of functions $f : G \to \mathbb{C}$ supported inside
$K_2$ and right-$K_1$-invariant ($f(x + k) = f(x)$ for all $x \in G$, $k \in K_1$). -/
def localSchwartzStep {G : Type*} [AddGroup G] (K₁ K₂ : AddSubgroup G) :
    Submodule ℂ (G → ℂ) where
  carrier := {f : G → ℂ | (∀ x, x ∉ K₂ → f x = 0) ∧ ∀ x, ∀ k ∈ K₁, f (x + k) = f x}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  add_mem' := fun {f g} hf hg ↦
    ⟨fun x hx ↦ by simp [hf.1 x hx, hg.1 x hx],
     fun x k hk ↦ by simp [hf.2 x k hk, hg.2 x k hk]⟩
  smul_mem' := fun c {f} hf ↦
    ⟨fun x hx ↦ by simp [hf.1 x hx],
     fun x k hk ↦ by simp [hf.2 x k hk]⟩

/-- Definitional carrier of `localSchwartzStep`. -/
lemma localSchwartzStep_def {G : Type*} [AddGroup G] (K₁ K₂ : AddSubgroup G) :
    (localSchwartzStep K₁ K₂ : Set (G → ℂ)) =
      {f : G → ℂ | (∀ x, x ∉ K₂ → f x = 0) ∧ ∀ x, ∀ k ∈ K₁, f (x + k) = f x} :=
  rfl

@[simp, grind =]
theorem mem_localSchwartzStep_iff {G : Type*} [AddGroup G] {K₁ K₂ : AddSubgroup G}
    {f : G → ℂ} :
    f ∈ localSchwartzStep K₁ K₂ ↔
      (∀ x, x ∉ K₂ → f x = 0) ∧ ∀ x, ∀ k ∈ K₁, f (x + k) = f x :=
  Iff.rfl

/-- `localSchwartzStep K₁ K₂` is antitone in the invariance subgroup $K_1$ and monotone in the
support subgroup $K_2$. -/
theorem localSchwartzStep_mono {G : Type*} [AddGroup G] {K₁ K₁' K₂ K₂' : AddSubgroup G}
    (h₁ : K₁' ≤ K₁) (h₂ : K₂ ≤ K₂') :
    localSchwartzStep K₁ K₂ ≤ localSchwartzStep K₁' K₂' := by
  intro f hf
  rw [mem_localSchwartzStep_iff] at hf ⊢
  exact ⟨fun x hx ↦ hf.1 x fun hx₂ ↦ hx (h₂ hx₂), fun x k hk ↦ hf.2 x k (h₁ hk)⟩

/-- When $K_1$ is open and $K_2$ is compact, every function in `localSchwartzStep K₁ K₂` is
locally constant and compactly supported, i.e. belongs to `TauCeti.localSchwartz G`. -/
theorem localSchwartzStep_le_localSchwartz {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K₁ K₂ : AddSubgroup G} (hK₁ : IsOpen (K₁ : Set G))
    (hK₂ : IsCompact (K₂ : Set G)) :
    localSchwartzStep K₁ K₂ ≤ TauCeti.localSchwartz G := by
  intro f hf
  rw [mem_localSchwartzStep_iff] at hf
  rw [TauCeti.mem_localSchwartz_iff]
  refine ⟨(IsLocallyConstant.iff_exists_open f).mpr fun x ↦ ?_,
    HasCompactSupport.of_support_subset_isCompact hK₂ fun x hx ↦
      by_contra fun hx₂ ↦ hx (hf.1 x hx₂)⟩
  refine ⟨x +ᵥ (K₁ : Set G), hK₁.vadd x, ⟨0, K₁.zero_mem, add_zero x⟩, ?_⟩
  rintro y ⟨k, hk, rfl⟩
  exact hf.2 x k hk

/-- Explicit $\mathbb{C}$-linear equivalence between `localSchwartzStep K₁ K₂` and functions on
the coset space $K_2 / (K_1 \cap K_2)$ when $K_1 \le K_2$. -/
noncomputable def localSchwartzStepEquivQuotientFun {G : Type*} [AddGroup G]
    {K₁ K₂ : AddSubgroup G} (hle : K₁ ≤ K₂) :
    localSchwartzStep K₁ K₂ ≃ₗ[ℂ] (K₂ ⧸ K₁.addSubgroupOf K₂ → ℂ) where
  toFun f q := Quotient.liftOn' q (fun x : K₂ ↦ f.1 x.1) fun a b hab ↦ by
    have hk : -a.1 + b.1 ∈ K₁ :=
      (QuotientAddGroup.leftRel_apply (s := K₁.addSubgroupOf K₂)).mp hab
    have hf := (mem_localSchwartzStep_iff.mp f.2).2 a.1 (-a.1 + b.1) hk
    simpa [add_neg_cancel_left] using hf.symm
  map_add' f g := by
    ext q
    refine Quotient.inductionOn' q fun _ ↦ rfl
  map_smul' c f := by
    ext q
    refine Quotient.inductionOn' q fun _ ↦ rfl
  invFun φ := ⟨by classical
    exact fun x ↦ if hx : x ∈ K₂ then φ (QuotientAddGroup.mk ⟨x, hx⟩) else 0, by
      classical
      rw [mem_localSchwartzStep_iff]
      refine ⟨fun x hx ↦ ?_, fun x k hk ↦ ?_⟩
      · change (if hx' : x ∈ K₂ then φ (QuotientAddGroup.mk ⟨x, hx'⟩) else 0) = 0
        simp only [hx, ↓reduceDIte]
      · have hk₂ : k ∈ K₂ := hle hk
        change (if hxk' : x + k ∈ K₂ then φ (QuotientAddGroup.mk ⟨x + k, hxk'⟩) else 0) =
          (if hx' : x ∈ K₂ then φ (QuotientAddGroup.mk ⟨x, hx'⟩) else 0)
        by_cases hx : x ∈ K₂
        · have hxk : x + k ∈ K₂ := K₂.add_mem hx hk₂
          simp only [hx, hxk, ↓reduceDIte]
          have hq : QuotientAddGroup.mk (s := K₁.addSubgroupOf K₂) ⟨x + k, hxk⟩ =
              QuotientAddGroup.mk ⟨x, hx⟩ := by
            refine QuotientAddGroup.eq.mpr ?_
            change -(x + k) + x ∈ K₁
            rw [neg_add_rev, add_assoc, neg_add_cancel, add_zero]
            exact K₁.neg_mem hk
          exact congrArg φ hq
        · have hxk : x + k ∉ K₂ := fun hmem ↦ hx (by
            simpa using K₂.add_mem hmem (K₂.neg_mem hk₂))
          simp only [hx, hxk, ↓reduceDIte]⟩
  left_inv f := by
    classical
    ext x
    change (if hx : x ∈ K₂ then f.1 x else 0) = f.1 x
    split_ifs with hx
    · rfl
    · exact ((mem_localSchwartzStep_iff.mp f.2).1 x hx).symm
  right_inv φ := by
    classical
    ext q
    refine Quotient.inductionOn' q fun x ↦ ?_
    change (if hx : x.1 ∈ K₂ then φ (QuotientAddGroup.mk ⟨x.1, hx⟩) else 0) = _
    split_ifs with hx
    · rfl
    · exact (hx x.2).elim

/-- Definitional evaluation of `localSchwartzStepEquivQuotientFun` on coset representatives. -/
lemma localSchwartzStepEquivQuotientFun_def {G : Type*} [AddGroup G]
    {K₁ K₂ : AddSubgroup G} (hle : K₁ ≤ K₂) (f : localSchwartzStep K₁ K₂) (x : K₂) :
    localSchwartzStepEquivQuotientFun hle f (QuotientAddGroup.mk x) = f.1 x.1 :=
  rfl

@[simp, grind =]
theorem localSchwartzStepEquivQuotientFun_apply {G : Type*} [AddGroup G]
    {K₁ K₂ : AddSubgroup G} (hle : K₁ ≤ K₂) (f : localSchwartzStep K₁ K₂) (x : K₂) :
    localSchwartzStepEquivQuotientFun hle f (QuotientAddGroup.mk x) = f.1 x.1 :=
  rfl

@[simp, grind =]
theorem localSchwartzStepEquivQuotientFun_symm_apply_of_mem {G : Type*} [AddGroup G]
    {K₁ K₂ : AddSubgroup G} (hle : K₁ ≤ K₂) (φ : K₂ ⧸ K₁.addSubgroupOf K₂ → ℂ)
    {x : G} (hx : x ∈ K₂) :
    ((localSchwartzStepEquivQuotientFun hle).symm φ : G → ℂ) x =
      φ (QuotientAddGroup.mk ⟨x, hx⟩) := by
  classical
  change (if hx' : x ∈ K₂ then φ (QuotientAddGroup.mk ⟨x, hx'⟩) else 0) = _
  split_ifs
  rfl

@[simp, grind =]
theorem localSchwartzStepEquivQuotientFun_symm_apply_of_notMem {G : Type*} [AddGroup G]
    {K₁ K₂ : AddSubgroup G} (hle : K₁ ≤ K₂) (φ : K₂ ⧸ K₁.addSubgroupOf K₂ → ℂ)
    {x : G} (hx : x ∉ K₂) :
    ((localSchwartzStepEquivQuotientFun hle).symm φ : G → ℂ) x = 0 := by
  classical
  change (if hx' : x ∈ K₂ then φ (QuotientAddGroup.mk ⟨x, hx'⟩) else 0) = 0
  split_ifs
  rfl

/-- When $K_1$ is open and $K_2$ is compact, the step subspace `localSchwartzStep K₁ K₂` is
finite-dimensional over $\mathbb{C}$. -/
theorem finiteDimensional_localSchwartzStep {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K₁ K₂ : AddSubgroup G} (hK₁ : IsOpen (K₁ : Set G))
    (hK₂ : IsCompact (K₂ : Set G)) :
    FiniteDimensional ℂ (localSchwartzStep K₁ K₂) := by
  by_cases hle : K₁ ≤ K₂
  · have _ : Finite (K₂ ⧸ K₁.addSubgroupOf K₂) := finite_quotient_of_compact_open hK₁ hK₂
    exact Module.Finite.equiv (localSchwartzStepEquivQuotientFun hle).symm
  · rw [IsConcreteLE.not_le_iff_exists] at hle
    obtain ⟨k₀, hk₀₁, hk₀₂⟩ := hle
    have _ : Subsingleton (localSchwartzStep K₁ K₂) := by
      refine ⟨fun f g ↦ Subtype.ext (funext fun x ↦ ?_)⟩
      have hzero (u : localSchwartzStep K₁ K₂) (y : G) : u.1 y = 0 := by
        have hu := mem_localSchwartzStep_iff.mp u.2
        by_cases hy : y ∈ K₂
        · have hyk : y + k₀ ∉ K₂ := fun hmem ↦ hk₀₂ (by
            simpa using K₂.add_mem (K₂.neg_mem hy) hmem)
          exact (hu.2 y k₀ hk₀₁).symm.trans (hu.1 (y + k₀) hyk)
        · exact hu.1 y hy
      exact (hzero f x).trans (hzero g x).symm
    exact Module.Finite.of_finite

/-- Canonical $\mathbb{C}$-linear inclusion `localSchwartzStep K₁ K₂ →ₗ[ℂ] TauCeti.localSchwartz G`
when $K_1$ is open and $K_2$ is compact. -/
def localSchwartzStepIncl {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K₁ K₂ : AddSubgroup G} (hK₁ : IsOpen (K₁ : Set G))
    (hK₂ : IsCompact (K₂ : Set G)) :
    localSchwartzStep K₁ K₂ →ₗ[ℂ] TauCeti.localSchwartz G :=
  Submodule.inclusion (localSchwartzStep_le_localSchwartz hK₁ hK₂)

/-- Definitional characterization of `localSchwartzStepIncl`. -/
lemma localSchwartzStepIncl_def {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K₁ K₂ : AddSubgroup G} (hK₁ : IsOpen (K₁ : Set G))
    (hK₂ : IsCompact (K₂ : Set G)) :
    localSchwartzStepIncl hK₁ hK₂ =
      Submodule.inclusion (localSchwartzStep_le_localSchwartz hK₁ hK₂) :=
  rfl

@[simp, grind =]
theorem coe_localSchwartzStepIncl_apply {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K₁ K₂ : AddSubgroup G} (hK₁ : IsOpen (K₁ : Set G))
    (hK₂ : IsCompact (K₂ : Set G)) (f : localSchwartzStep K₁ K₂) :
    ((localSchwartzStepIncl hK₁ hK₂ f : TauCeti.localSchwartz G) : G → ℂ) = f.1 :=
  rfl

/-- The inclusion `localSchwartzStepIncl` is injective. -/
theorem localSchwartzStepIncl_injective {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K₁ K₂ : AddSubgroup G} (hK₁ : IsOpen (K₁ : Set G))
    (hK₂ : IsCompact (K₂ : Set G)) :
    Function.Injective (localSchwartzStepIncl hK₁ hK₂) :=
  Submodule.inclusion_injective (localSchwartzStep_le_localSchwartz hK₁ hK₂)

/-- The step subspace `localSchwartzStep K₁ K₂` viewed as a $\mathbb{C}$-submodule of
`TauCeti.localSchwartz G`. -/
def localSchwartzStepSubmodule {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K₁ K₂ : AddSubgroup G} (hK₁ : IsOpen (K₁ : Set G))
    (hK₂ : IsCompact (K₂ : Set G)) :
    Submodule ℂ (TauCeti.localSchwartz G) :=
  LinearMap.range (localSchwartzStepIncl hK₁ hK₂)

/-- Definitional characterization of `localSchwartzStepSubmodule`. -/
lemma localSchwartzStepSubmodule_def {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K₁ K₂ : AddSubgroup G} (hK₁ : IsOpen (K₁ : Set G))
    (hK₂ : IsCompact (K₂ : Set G)) :
    localSchwartzStepSubmodule hK₁ hK₂ = LinearMap.range (localSchwartzStepIncl hK₁ hK₂) :=
  rfl

@[simp, grind =]
theorem mem_localSchwartzStepSubmodule_iff {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K₁ K₂ : AddSubgroup G} (hK₁ : IsOpen (K₁ : Set G))
    (hK₂ : IsCompact (K₂ : Set G)) {f : TauCeti.localSchwartz G} :
    f ∈ localSchwartzStepSubmodule hK₁ hK₂ ↔ (f : G → ℂ) ∈ localSchwartzStep K₁ K₂ := by
  refine ⟨?_, fun hf ↦ ⟨⟨f.1, hf⟩, Subtype.ext rfl⟩⟩
  rintro ⟨g, rfl⟩
  exact g.2

/-- Monotonicity of `localSchwartzStepSubmodule` inside `TauCeti.localSchwartz G`. -/
theorem localSchwartzStepSubmodule_mono {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K₁ K₁' K₂ K₂' : AddSubgroup G}
    (hK₁ : IsOpen (K₁ : Set G)) (hK₂ : IsCompact (K₂ : Set G))
    (hK₁' : IsOpen (K₁' : Set G)) (hK₂' : IsCompact (K₂' : Set G))
    (h₁ : K₁' ≤ K₁) (h₂ : K₂ ≤ K₂') :
    localSchwartzStepSubmodule hK₁ hK₂ ≤ localSchwartzStepSubmodule hK₁' hK₂' := by
  intro f hf
  rw [mem_localSchwartzStepSubmodule_iff] at hf ⊢
  exact localSchwartzStep_mono h₁ h₂ hf

/-- Each submodule `localSchwartzStepSubmodule hK₁ hK₂` of `TauCeti.localSchwartz G` is
finite-dimensional over $\mathbb{C}$. -/
theorem finiteDimensional_localSchwartzStepSubmodule {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K₁ K₂ : AddSubgroup G} (hK₁ : IsOpen (K₁ : Set G))
    (hK₂ : IsCompact (K₂ : Set G)) :
    FiniteDimensional ℂ (localSchwartzStepSubmodule hK₁ hK₂) := by
  have _ : FiniteDimensional ℂ (localSchwartzStep K₁ K₂) :=
    finiteDimensional_localSchwartzStep hK₁ hK₂
  exact Module.Finite.equiv
    (LinearEquiv.ofInjective (localSchwartzStepIncl hK₁ hK₂)
      (localSchwartzStepIncl_injective hK₁ hK₂))

end StepSubspaces

/-! ### Uniform Local Constancy, Exhaustion, and Coset-Indicator Span -/

section ExhaustionAndSpan

/-- Every locally constant compactly supported function $f \in C_c^\infty(G)$ on a locally compact
Hausdorff totally disconnected topological additive group $G$ is uniformly invariant under right
translation by some compact open additive subgroup $K_1 \le G$. -/
theorem exists_compact_open_addSubgroup_invariant_of_mem_localSchwartz {G : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] {f : G → ℂ} (hf : f ∈ TauCeti.localSchwartz G) :
    ∃ K₁ : OpenAddSubgroup G, IsCompact (K₁ : Set G) ∧ ∀ x : G, ∀ k ∈ K₁, f (x + k) = f x := by
  classical
  rcases TauCeti.mem_localSchwartz_iff.mp hf with ⟨hf_lc, hf_supp⟩
  have hlocal (x : G) :
      ∃ K : OpenAddSubgroup G, IsCompact (K : Set G) ∧ ∀ k ∈ K, f (x + k) = f x := by
    have hev : {y : G | f y = f x} ∈ 𝓝 (x + 0) := by
      rw [add_zero]
      exact hf_lc.eventually_eq x
    have hpre : (fun u : G ↦ x + u) ⁻¹' {y : G | f y = f x} ∈ 𝓝 (0 : G) :=
      (continuous_const_add x).continuousAt.preimage_mem_nhds hev
    exact exists_compact_open_addSubgroup_subset hpre
  choose K hK_comp hK_inv using hlocal
  obtain ⟨t, -, ht_cov⟩ := hf_supp.isCompact.elim_nhds_subcover
    (fun x ↦ x +ᵥ (K x : Set G)) fun x _ ↦
      ((K x).isOpen.vadd x).mem_nhds ⟨0, (K x).zero_mem, add_zero x⟩
  let t₀ : Finset G := insert 0 t
  let K₁ : OpenAddSubgroup G := OpenAddSubgroup.iInfOfFinite (fun z : t₀ ↦ K z.1)
  have hK₁_le (z : G) (hz : z ∈ t₀) : K₁ ≤ K z :=
    OpenAddSubgroup.iInfOfFinite_le (fun w : t₀ ↦ K w.1) ⟨z, hz⟩
  have hK₁_comp : IsCompact (K₁ : Set G) :=
    (hK_comp 0).of_isClosed_subset K₁.isClosed (hK₁_le 0 (Finset.mem_insert_self 0 t))
  refine ⟨K₁, hK₁_comp, fun x k hk ↦ ?_⟩
  by_cases hcov : ∃ z ∈ t, x ∈ z +ᵥ (K z : Set G)
  · rcases hcov with ⟨z, hz, v, hv, rfl⟩
    have hkz : k ∈ K z := hK₁_le z (Finset.mem_insert_of_mem hz) hk
    change f ((z + v) + k) = f (z + v)
    rw [add_assoc, hK_inv z (v + k) ((K z).add_mem hv hkz), hK_inv z v hv]
  · have hx0 : f x = 0 := by_contra fun hfx ↦ by
      rcases Set.mem_iUnion₂.mp (ht_cov (subset_tsupport f hfx)) with ⟨z, hz, hxz⟩
      exact hcov ⟨z, hz, hxz⟩
    have hxk0 : f (x + k) = 0 := by_contra fun hfxk ↦ by
      rcases Set.mem_iUnion₂.mp (ht_cov (subset_tsupport f hfxk)) with ⟨z, hz, v, hv, hzv⟩
      have hkz : k ∈ K z := hK₁_le z (Finset.mem_insert_of_mem hz) hk
      refine hcov ⟨z, hz, v + (-k), (K z).add_mem hv ((K z).neg_mem hkz), ?_⟩
      change z + (v + -k) = x
      rw [← add_assoc, (show z + v = x + k from hzv), add_assoc, add_neg_cancel, add_zero]
    rw [hxk0, hx0]

/-- In a locally compact Hausdorff totally disconnected abelian topological additive group $G$ where
every element belongs to a compact open subgroup, every $f \in C_c^\infty(G)$ lies in a step
subspace `localSchwartzStep K₁.toAddSubgroup K₂.toAddSubgroup` for compact open subgroups
$K_1 \le K_2$. -/
theorem exists_compact_open_step_of_mem_localSchwartz {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G]
    (hcov : ∀ x : G, ∃ K : OpenAddSubgroup G, IsCompact (K : Set G) ∧ x ∈ K)
    {f : G → ℂ} (hf : f ∈ TauCeti.localSchwartz G) :
    ∃ K₁ K₂ : OpenAddSubgroup G,
      IsCompact (K₁ : Set G) ∧ IsCompact (K₂ : Set G) ∧ K₁ ≤ K₂ ∧
      f ∈ localSchwartzStep K₁.toAddSubgroup K₂.toAddSubgroup := by
  classical
  obtain ⟨K₁, hK₁_comp, hf_inv⟩ := exists_compact_open_addSubgroup_invariant_of_mem_localSchwartz hf
  choose U hU_comp hxU using hcov
  have hf_supp : HasCompactSupport f := (TauCeti.mem_localSchwartz_iff.mp hf).2
  obtain ⟨s, -, hs_cov⟩ := hf_supp.isCompact.elim_nhds_subcover
    (fun x ↦ (U x : Set G)) fun x _ ↦ (U x).isOpen.mem_nhds (hxU x)
  have hjoin : ∀ t : Finset G, ∃ K₂ : OpenAddSubgroup G,
      IsCompact (K₂ : Set G) ∧ K₁ ≤ K₂ ∧ ∀ x ∈ t, U x ≤ K₂ := by
    intro t
    induction t using Finset.induction with
    | empty => exact ⟨K₁, hK₁_comp, le_rfl, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
    | @insert a t ha ih =>
      obtain ⟨K₂', hK₂'_comp, hK₁_le, hU_le⟩ := ih
      refine ⟨K₂' ⊔ U a, ?_, hK₁_le.trans le_sup_left, fun x hx ↦ ?_⟩
      · exact isCompact_sup_addSubgroup_of_isCompact hK₂'_comp (hU_comp a)
      · rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact le_sup_right
        · exact (hU_le x hxt).trans le_sup_left
  obtain ⟨K₂, hK₂_comp, hK₁_le, hU_le⟩ := hjoin s
  refine ⟨K₁, K₂, hK₁_comp, hK₂_comp, hK₁_le, mem_localSchwartzStep_iff.mpr ⟨fun x hx ↦ ?_, hf_inv⟩⟩
  by_contra hfx
  rcases Set.mem_iUnion₂.mp (hs_cov (subset_tsupport f hfx)) with ⟨z, hzs, hxz⟩
  exact hx (hU_le z hzs hxz)

/-- Under the hypotheses of `exists_compact_open_step_of_mem_localSchwartz`,
`TauCeti.localSchwartz G` is the supremum of all step subspaces `localSchwartzStep K₁ K₂` indexed
by pairs of compact open subgroups $K_1 \le K_2$. -/
theorem localSchwartz_eq_iSup_localSchwartzStep {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (hcov : ∀ x : G, ∃ K : OpenAddSubgroup G, IsCompact (K : Set G) ∧ x ∈ K) :
    TauCeti.localSchwartz G =
      ⨆ (K₁ : OpenAddSubgroup G) (_ : IsCompact (K₁ : Set G))
        (K₂ : OpenAddSubgroup G) (_ : IsCompact (K₂ : Set G)) (_ : K₁ ≤ K₂),
        localSchwartzStep K₁.toAddSubgroup K₂.toAddSubgroup := by
  refine le_antisymm ?_ (iSup_le fun K₁ ↦ iSup_le fun _ ↦ iSup_le fun K₂ ↦
    iSup_le fun hK₂ ↦ iSup_le fun _ ↦ localSchwartzStep_le_localSchwartz K₁.isOpen hK₂)
  intro f hf
  obtain ⟨K₁, K₂, hK₁, hK₂, hle, hstep⟩ := exists_compact_open_step_of_mem_localSchwartz hcov hf
  exact Submodule.mem_iSup_of_mem K₁ <| Submodule.mem_iSup_of_mem hK₁ <|
    Submodule.mem_iSup_of_mem K₂ <| Submodule.mem_iSup_of_mem hK₂ <|
      Submodule.mem_iSup_of_mem hle hstep

/-- Intrinsic exhaustion inside `TauCeti.localSchwartz G`: the supremum of the step submodules
`localSchwartzStepSubmodule K₁.isOpen hK₂` over compact open subgroups $K_1 \le K_2$ equals `⊤`. -/
theorem iSup_localSchwartzStepSubmodule_eq_top {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (hcov : ∀ x : G, ∃ K : OpenAddSubgroup G, IsCompact (K : Set G) ∧ x ∈ K) :
    ⨆ (K₁ : OpenAddSubgroup G) (_ : IsCompact (K₁ : Set G))
      (K₂ : OpenAddSubgroup G) (hK₂ : IsCompact (K₂ : Set G)) (_ : K₁ ≤ K₂),
      localSchwartzStepSubmodule K₁.isOpen hK₂ = ⊤ := by
  rw [eq_top_iff]
  intro f _
  obtain ⟨K₁, K₂, hK₁, hK₂, hle, hstep⟩ :=
    exists_compact_open_step_of_mem_localSchwartz hcov f.2
  exact Submodule.mem_iSup_of_mem K₁ <| Submodule.mem_iSup_of_mem hK₁ <|
    Submodule.mem_iSup_of_mem K₂ <| Submodule.mem_iSup_of_mem hK₂ <|
      Submodule.mem_iSup_of_mem hle ((mem_localSchwartzStepSubmodule_iff K₁.isOpen hK₂).mpr hstep)

@[to_additive exists_coset_representatives_of_isOpen_add]
private lemma exists_coset_representatives_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : OpenSubgroup G) {S : Set G} (hS : IsCompact S) :
    ∃ s : Finset G,
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (a • (K : Set G)) (b • (K : Set G))) ∧
      ∀ x ∈ S, ∃ a ∈ s, x ∈ a • (K : Set G) := by
  classical
  let q : G → G ⧸ K.toSubgroup := QuotientGroup.mk
  have _ : DiscreteTopology (G ⧸ K.toSubgroup) := QuotientGroup.discreteTopology K.isOpen
  have hfin : (q '' S).Finite := (hS.image QuotientGroup.continuous_mk).finite_of_discrete
  choose rep hrep using fun c : G ⧸ K.toSubgroup ↦ QuotientGroup.mk_surjective c
  refine ⟨hfin.toFinset.image rep, fun a ha b hb hab ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro x hxa hxb
    rcases Finset.mem_image.mp ha with ⟨ca, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨cb, _, rfl⟩
    rcases hxa with ⟨ka, hka, hxa⟩
    rcases hxb with ⟨kb, hkb, hxb⟩
    have hcab : rep ca * ka = rep cb * kb := by
      simpa [smul_eq_mul] using hxa.trans hxb.symm
    have hq_eq : QuotientGroup.mk (s := K.toSubgroup) (rep ca) =
        QuotientGroup.mk (s := K.toSubgroup) (rep cb) := by
      have h1 : QuotientGroup.mk (s := K.toSubgroup) (rep ca) =
          QuotientGroup.mk (s := K.toSubgroup) (rep ca * ka) :=
        (QuotientGroup.eq.mpr (by simpa using hka)).symm
      have h2 : QuotientGroup.mk (s := K.toSubgroup) (rep cb) =
          QuotientGroup.mk (s := K.toSubgroup) (rep cb * kb) :=
        (QuotientGroup.eq.mpr (by simpa using hkb)).symm
      exact h1.trans ((congrArg (QuotientGroup.mk (s := K.toSubgroup)) hcab).trans h2.symm)
    rw [hrep ca, hrep cb] at hq_eq
    exact hab (congrArg rep hq_eq)
  · have hqx : q x ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨x, hx, rfl⟩
    have hmem : (rep (q x))⁻¹ * x ∈ K.toSubgroup := QuotientGroup.eq.mp (hrep (q x))
    exact ⟨rep (q x), Finset.mem_image_of_mem rep hqx,
      (rep (q x))⁻¹ * x, hmem, mul_inv_cancel_left _ _⟩

/-- `TauCeti.localSchwartz G` equals the $\mathbb{C}$-linear span of indicator functions of left
cosets $a + K$ of compact open additive subgroups $K \le G$. -/
theorem localSchwartz_eq_span_coset_indicators (G : Type*) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] :
    TauCeti.localSchwartz G =
      Submodule.span ℂ {g : G → ℂ | ∃ (a : G) (K : OpenAddSubgroup G),
        IsCompact (K : Set G) ∧ g = (a +ᵥ (K : Set G)).indicator (fun _ ↦ (1 : ℂ))} := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro f hf
    obtain ⟨K, hK_comp, hf_inv⟩ :=
      exists_compact_open_addSubgroup_invariant_of_mem_localSchwartz hf
    have hf_supp : HasCompactSupport f := (TauCeti.mem_localSchwartz_iff.mp hf).2
    obtain ⟨s, hdisj, hcov⟩ := exists_coset_representatives_of_isOpen_add K hf_supp.isCompact
    have hf_eq : f = ∑ a ∈ s, f a • ((a +ᵥ (K : Set G)).indicator fun _ ↦ (1 : ℂ)) := by
      ext x
      rw [Finset.sum_apply]
      by_cases hxs : ∃ a ∈ s, x ∈ a +ᵥ (K : Set G)
      · rcases hxs with ⟨a, ha, hxa⟩
        rw [Finset.sum_eq_single a]
        · rw [Pi.smul_apply, Set.indicator_of_mem hxa, smul_eq_mul, mul_one]
          rcases hxa with ⟨k, hk, rfl⟩
          exact hf_inv a k hk
        · intro b hb hba
          rw [Pi.smul_apply,
            Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj a ha b hb hba.symm) hxa),
            smul_zero]
        · exact fun ha' ↦ (ha' ha).elim
      · push Not at hxs
        have hx0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hx_supp ↦ by
          obtain ⟨a, ha, hxa⟩ := hcov x hx_supp
          exact hxs a ha hxa
        rw [hx0, Finset.sum_eq_zero fun a ha ↦ by
          rw [Pi.smul_apply, Set.indicator_of_notMem (hxs a ha), smul_zero]]
    rw [hf_eq]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ (f a) ?_
    exact Submodule.subset_span ⟨a, K, hK_comp, rfl⟩
  · rintro _ ⟨a, K, hK_comp, rfl⟩
    exact TauCeti.localSchwartz_indicator_isCompact_isOpen (hK_comp.vadd a) (K.isOpen.vadd a) 1

/-- Membership in `TauCeti.localSchwartz G` is equivalent to membership in the $\mathbb{C}$-linear
span of indicator functions of left cosets $a + K$ of compact open additive subgroups $K \le G$. -/
theorem mem_localSchwartz_iff_mem_span_coset_indicators {G : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] {f : G → ℂ} :
    f ∈ TauCeti.localSchwartz G ↔
      f ∈ Submodule.span ℂ {g : G → ℂ | ∃ (a : G) (K : OpenAddSubgroup G),
        IsCompact (K : Set G) ∧ g = (a +ᵥ (K : Set G)).indicator (fun _ ↦ (1 : ℂ))} :=
  Submodule.ext_iff.mp (localSchwartz_eq_span_coset_indicators G) f

end ExhaustionAndSpan

/-! ### Bruhat Test Functions on Locally Profinite Groups -/

section BruhatEquivalence

/-- Every elementary Bruhat test function on a locally compact Hausdorff totally disconnected
topological group $G$ is locally constant. -/
theorem isLocallyConstant_of_isElementaryBruhatSmooth {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {f : G → ℂ} (hf : TopologicalGroup.IsElementaryBruhatSmooth G f) :
    IsLocallyConstant f := by
  obtain ⟨U, N, _, _, _, _, _, hlie, hout, φ, _, hpull⟩ :=
    (TopologicalGroup.isElementaryBruhatSmooth_iff G f).mp hf
  have _ : T2Space U := inferInstance
  have _ : TotallyDisconnectedSpace U :=
    totallyDisconnectedSpace_subtype_iff.mpr (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have _ : IsTopologicalGroup (U ⧸ N) := hlie.isTopologicalGroup
  obtain ⟨V, hV_nhds, htriv⟩ :=
    (TopologicalGroup.hasNoSmallSubgroups_iff (U ⧸ N)).mp hlie.hasNoSmallSubgroups
  have hpre_nhds : (QuotientGroup.mk : U → U ⧸ N) ⁻¹' V ∈ 𝓝 (1 : U) :=
    QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds (by simpa using hV_nhds)
  obtain ⟨K, _, hK_sub⟩ :=
    TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
      (G := U) hpre_nhds
  let H : Subgroup (U ⧸ N) := K.toSubgroup.map (QuotientGroup.mk' N)
  have hH_sub : (H : Set (U ⧸ N)) ⊆ V := by
    rintro _ ⟨k, hk, rfl⟩
    exact hK_sub hk
  have hH_bot : H = ⊥ := htriv H hH_sub
  have himg_eq : (QuotientGroup.mk : U → U ⧸ N) '' (K : Set U) = ({1} : Set (U ⧸ N)) := by
    ext q
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun ⟨k, hk, hkq⟩ ↦ ?_, fun hq ↦ ⟨1, K.one_mem, hq.symm⟩⟩
    have hqH : q ∈ H := ⟨k, hk, hkq⟩
    rw [hH_bot] at hqH
    exact hqH
  have _ : DiscreteTopology (U ⧸ N) :=
    discreteTopology_of_isOpen_singleton_one (himg_eq ▸ QuotientGroup.isOpenMap_coe _ K.isOpen)
  have hlc_U : IsLocallyConstant (fun u : U ↦ f u.1) := by
    rw [show (fun u : U ↦ f u.1) = φ ∘ QuotientGroup.mk from funext hpull]
    exact (IsLocallyConstant.of_discrete φ).comp_continuous QuotientGroup.continuous_mk
  refine (IsLocallyConstant.iff_eventually_eq f).mpr fun g ↦ ?_
  by_cases hg : g ∈ (U : Set G)
  · have hmap := (U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨g, hg⟩).symm
    obtain ⟨W, hW_nhds, hW_eq⟩ := Filter.eventually_iff_exists_mem.mp (hlc_U.eventually_eq ⟨g, hg⟩)
    refine Filter.eventually_iff_exists_mem.mpr ⟨(Subtype.val : U → G) '' W, ?_, ?_⟩
    · rw [hmap]
      exact Filter.image_mem_map hW_nhds
    · rintro _ ⟨u, huW, rfl⟩
      exact hW_eq u huW
  · filter_upwards [U.isClosed.isOpen_compl.mem_nhds hg] with x hx
    exact (hout x hx).trans (hout g hg).symm

/-- **Bruhat's equivalence on locally profinite groups**: on any locally compact Hausdorff totally
disconnected topological group $G$, a function $f : G \to \mathbb{C}$ is Bruhat smooth if and only
if it is locally constant and compactly supported ($f \in \mathrm{TauCeti.localSchwartz}\,G$). -/
theorem isBruhatSmooth_iff_mem_localSchwartz {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (f : G → ℂ) :
    TopologicalGroup.IsBruhatSmooth G f ↔ f ∈ TauCeti.localSchwartz G := by
  classical
  constructor
  · intro hf
    rw [TauCeti.mem_localSchwartz_iff]
    refine ⟨?_, hf.hasCompactSupport⟩
    obtain ⟨n, ψ, γ, hψ, heq⟩ := (TopologicalGroup.isBruhatSmooth_iff G f).mp hf
    have hterm (i : Fin n) : IsLocallyConstant (fun g : G ↦ ψ i (g * (γ i)⁻¹)) :=
      (isLocallyConstant_of_isElementaryBruhatSmooth (hψ i)).comp_continuous
        (continuous_mul_const (γ i)⁻¹)
    have hsum_lc : IsLocallyConstant (fun g : G ↦ ∑ i : Fin n, ψ i (g * (γ i)⁻¹)) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      have hfin : ∀ᶠ x in 𝓝 g, ∀ i : Fin n, ψ i (x * (γ i)⁻¹) = ψ i (g * (γ i)⁻¹) :=
        Filter.eventually_all.mpr fun i ↦ (hterm i).eventually_eq g
      filter_upwards [hfin] with x hx
      exact Finset.sum_congr rfl fun i _ ↦ hx i
    rwa [show f = fun g : G ↦ ∑ i : Fin n, ψ i (g * (γ i)⁻¹) from funext heq]
  · intro hf
    have _ : T2Space (Additive G) := ‹T2Space G›
    let eMul : Additive G ≃ₜ G :=
      { toEquiv := Additive.toMul
        continuous_toFun := continuous_toMul
        continuous_invFun := continuous_ofMul }
    have hf_add : (f ∘ eMul) ∈ TauCeti.localSchwartz (Additive G) := by
      rw [TauCeti.mem_localSchwartz_iff] at hf ⊢
      exact ⟨hf.1.comp_continuous eMul.continuous, hf.2.comp_homeomorph eMul⟩
    obtain ⟨K_add, hK_add_comp, hf_add_inv⟩ :=
      exists_compact_open_addSubgroup_invariant_of_mem_localSchwartz hf_add
    let K : OpenSubgroup G :=
      ⟨K_add.toAddSubgroup.toSubgroup, K_add.isOpen.preimage continuous_ofMul⟩
    have hK_eq : (K : Set G) = eMul '' (K_add : Set (Additive G)) := by
      ext g
      simp only [SetLike.mem_coe, Set.mem_image]
      exact ⟨fun hg ↦ ⟨Additive.ofMul g, hg, rfl⟩, fun ⟨a, ha, hga⟩ ↦ hga ▸ ha⟩
    have hK_comp : IsCompact (K : Set G) := by
      rw [hK_eq]
      exact hK_add_comp.image eMul.continuous
    have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
    have hf_inv (x k : G) (hk : k ∈ K) : f (x * k) = f x :=
      hf_add_inv (Additive.ofMul x) (Additive.ofMul k) hk
    have hf_supp : HasCompactSupport f := (TauCeti.mem_localSchwartz_iff.mp hf).2
    obtain ⟨s, hdisj, hcov⟩ := exists_coset_representatives_of_isOpen K hf_supp.isCompact
    have hf_eq : f = fun g ↦ ∑ a ∈ s, ((K : Set G).indicator fun _ ↦ f a) (a⁻¹ * g) := by
      ext g
      by_cases hgs : ∃ a ∈ s, g ∈ a • (K : Set G)
      · rcases hgs with ⟨a, ha, hga⟩
        rw [Finset.sum_eq_single a]
        · rcases hga with ⟨k, hk, rfl⟩
          dsimp only
          rw [smul_eq_mul, inv_mul_cancel_left, Set.indicator_of_mem hk]
          exact hf_inv a k hk
        · intro b hb hba
          have hnot : b⁻¹ * g ∉ (K : Set G) := fun hmem ↦
            Set.disjoint_left.mp (hdisj a ha b hb hba.symm) hga
              ⟨b⁻¹ * g, hmem, mul_inv_cancel_left b g⟩
          exact Set.indicator_of_notMem hnot _
        · exact fun ha' ↦ (ha' ha).elim
      · push Not at hgs
        have hg0 : f g = 0 := image_eq_zero_of_notMem_tsupport fun hg_supp ↦ by
          obtain ⟨a, ha, hga⟩ := hcov g hg_supp
          exact hgs a ha hga
        rw [hg0, Finset.sum_eq_zero fun a ha ↦ ?_]
        have hnot : a⁻¹ * g ∉ (K : Set G) := fun hmem ↦
          hgs a ha ⟨a⁻¹ * g, hmem, mul_inv_cancel_left a g⟩
        exact Set.indicator_of_notMem hnot _
    rw [hf_eq]
    refine TopologicalGroup.IsBruhatSmooth.finset_sum s fun a _ ↦ ?_
    exact (TopologicalGroup.isElementaryBruhatSmooth_indicator_const K
      (f a)).isBruhatSmooth.translate_left a

/-- Positive witness on a non-Lie profinite group: the constant function $1$ on
`TopologicalGroup.CantorGroup` is Bruhat smooth. -/
theorem isBruhatSmooth_const_one_cantorGroup :
    TopologicalGroup.IsBruhatSmooth TopologicalGroup.CantorGroup (fun _ ↦ (1 : ℂ)) :=
  (isBruhatSmooth_iff_mem_localSchwartz _).mpr
    ⟨IsLocallyConstant.const 1, HasCompactSupport.of_compactSpace _⟩

/-- Positive non-constant witness on `TopologicalGroup.CantorGroup`: the indicator of the
index-$2$ compact open subgroup $\{g \mid g(0) = 1\}$ is Bruhat smooth. -/
theorem isBruhatSmooth_cantorGroup_eval_zero_indicator :
    TopologicalGroup.IsBruhatSmooth TopologicalGroup.CantorGroup
      (({g : TopologicalGroup.CantorGroup | g 0 = 1} : Set TopologicalGroup.CantorGroup).indicator
        fun _ ↦ (1 : ℂ)) := by
  have hopen : IsOpen ({g : TopologicalGroup.CantorGroup | g 0 = 1} :
      Set TopologicalGroup.CantorGroup) :=
    (isOpen_discrete ({1} : Set _)).preimage (continuous_apply 0)
  have hclosed : IsClosed ({g : TopologicalGroup.CantorGroup | g 0 = 1} :
      Set TopologicalGroup.CantorGroup) :=
    (isClosed_discrete ({1} : Set _)).preimage (continuous_apply 0)
  exact (isBruhatSmooth_iff_mem_localSchwartz _).mpr
    (TauCeti.localSchwartz_indicator_isCompact_isOpen hclosed.isCompact hopen 1)

end BruhatEquivalence

end AdelicTheta
