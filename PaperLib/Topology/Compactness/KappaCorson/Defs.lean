module

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.Topology.Compactification.GleasonCover.Basic
public import PaperLib.Topology.Compactness.CorsonSigma
public import PaperLib.Topology.Separation.BasicallyDisconnected

/-!
# $\Sigma_\kappa$-Products, $\kappa$-Corson Spaces and Algebras, and Basic Disconnectedness

This module establishes the foundational carriers, permanence properties, and open-$F_\sigma$
characterization for $\Sigma_\kappa$-products, $\kappa$-Corson compact spaces, $\kappa$-Corson
Boolean algebras, and basically disconnected spaces:

1. **$\Sigma_\kappa$-products (`TopologicalSpace.sigmaProduct`)**: points of $\prod_{i \in \iota}
   X_i$ differing from a basepoint on fewer than $\kappa$ coordinates, degenerate cases at
   $\kappa = 0, 1$, monotonicity, full-product collapse when $\#\iota < \kappa$, agreement with
   `TopologicalSpace.corsonSigmaProduct` at $\kappa = \aleph_1$, finite-perturbation containment,
   and density in the Tychonoff product for $\kappa \ge \aleph_0$.
2. **$\kappa$-Corson compact spaces (`TopologicalSpace.IsKappaCorsonCompact`)**: compact spaces
   embedding topologically into $\Sigma_\kappa([0, 1]^\Gamma, 0)$, automatic Hausdorffness,
   monotonicity in $\kappa$, homeomorphism invariance, closed-subspace heredity, characterizations
   at $\kappa = 0, 1$, finite Hausdorff spaces for $\kappa \ge \aleph_0$, and universe-polymorphic
   coordinate-reduction from embeddings into $[0, 1]^{\Gamma'}$ over an arbitrary universe.
3. **Centered Boolean subsets and $\kappa$-Corson Boolean algebras (`BooleanAlgebra.IsCentered`,
   `BooleanAlgebra.IsKappaCorson`)**: finite-meet non-bottom centeredness, ultrafilter extension
   characterization on nontrivial Boolean algebras, and $\kappa$-Corson Boolean algebras via
   `StoneSpectrum` with monotonicity and order-isomorphism invariance.
4. **Open-$F_\sigma$ characterization of basically disconnected spaces
   (`TopologicalSpace.IsBasicallyDisconnected`)**: equivalence on normal spaces between
   `TopologicalSpace.IsBasicallyDisconnected` (open closures of cozero sets) and open closures of
   open $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$) sets, together with `[Nontrivial]` positive and
   negative witnesses for `TopologicalSpace.IsKappaCorsonCompact`.

## Main declarations

- `TopologicalSpace.sigmaProduct`, `TopologicalSpace.sigmaProduct_def`,
  `TopologicalSpace.mem_sigmaProduct_iff`, `TopologicalSpace.self_mem_sigmaProduct`,
  `TopologicalSpace.sigmaProduct_zero`, `TopologicalSpace.sigmaProduct_one`,
  `TopologicalSpace.sigmaProduct_mono`, `TopologicalSpace.sigmaProduct_eq_univ_of_card_lt`,
  `TopologicalSpace.corsonSigmaProduct_eq_sigmaProduct_aleph_one`,
  `TopologicalSpace.mem_sigmaProduct_of_finite_diff`, `TopologicalSpace.dense_sigmaProduct`:
  $\Sigma_\kappa$-products and compatibility with Corson $\Sigma$-products.
- `TopologicalSpace.IsKappaCorsonCompact`, `TopologicalSpace.isKappaCorsonCompact_def`,
  `TopologicalSpace.isKappaCorsonCompact_iff`, `TopologicalSpace.IsKappaCorsonCompact.compactSpace`,
  `TopologicalSpace.IsKappaCorsonCompact.t2Space`, `TopologicalSpace.IsKappaCorsonCompact.mono`,
  `Homeomorph.isKappaCorsonCompact_iff`, `TopologicalSpace.IsKappaCorsonCompact.of_isClosed`,
  `TopologicalSpace.isKappaCorsonCompact_of_isEmpty`,
  `TopologicalSpace.isKappaCorsonCompact_zero_iff`,
  `TopologicalSpace.isKappaCorsonCompact_one_iff`,
  `TopologicalSpace.isKappaCorsonCompact_of_finite`,
  `TopologicalSpace.isKappaCorsonCompact_of_isEmbedding`: $\kappa$-Corson compact spaces,
  permanence, and universe-polymorphic index reduction.
- `BooleanAlgebra.IsCentered`, `BooleanAlgebra.isCentered_def`, `BooleanAlgebra.isCentered_iff`,
  `BooleanAlgebra.IsCentered.mono`, `BooleanAlgebra.isCentered_empty`,
  `BooleanAlgebra.not_isCentered_of_bot_mem`, `StoneSpectrum.isCentered_coe`,
  `BooleanAlgebra.isCentered_iff_exists_stoneSpectrum`, `BooleanAlgebra.IsKappaCorson`,
  `BooleanAlgebra.isKappaCorson_def`, `BooleanAlgebra.isKappaCorson_iff`,
  `BooleanAlgebra.IsKappaCorson.mono`, `OrderIso.isKappaCorson_iff`: centered subsets and
  $\kappa$-Corson Boolean algebras.
- `TopologicalSpace.isOpen_isBoldfaceSigma0_two_mem_cozeroSets`,
  `TopologicalSpace.IsBasicallyDisconnected.isClopen_closure_of_isOpen_isBoldfaceSigma0_two`,
  `TopologicalSpace.isBasicallyDisconnected_of_forall_isOpen_isBoldfaceSigma0_two`,
  `TopologicalSpace.isBasicallyDisconnected_iff_forall_isOpen_isBoldfaceSigma0_two`:
  open-$F_\sigma$ characterization of `TopologicalSpace.IsBasicallyDisconnected`.
- `TopologicalSpace.isKappaCorsonCompact_bool`,
  `TopologicalSpace.not_isKappaCorsonCompact_one_bool`: `[Nontrivial]` positive and negative
  witnesses.
-/

@[expose] public section

open Cardinal Function Order PaperLib.Descriptive Set Topology

universe u v

/-! ### 1. $\Sigma_\kappa$-products -/

namespace TopologicalSpace

section SigmaProduct

/-- The $\Sigma_\kappa$-product based at `base : ∀ i, X i`: the set of all points in the product
$\prod_{i \in \iota} X_i$ differing from `base` on strictly fewer than `κ` coordinates. -/
def sigmaProduct (κ : Cardinal.{u}) {ι : Type u} {X : ι → Type v} (base : ∀ i, X i) :
    Set (∀ i, X i) :=
  {x | #{i : ι | x i ≠ base i} < κ}

/-- Definitional unfolding of `TopologicalSpace.sigmaProduct`. -/
theorem sigmaProduct_def (κ : Cardinal.{u}) {ι : Type u} {X : ι → Type v} (base : ∀ i, X i) :
    sigmaProduct κ base = {x | #{i : ι | x i ≠ base i} < κ} :=
  rfl

variable {ι : Type u} {X : ι → Type v}

@[simp, grind =]
theorem mem_sigmaProduct_iff {κ : Cardinal.{u}} {base x : ∀ i, X i} :
    x ∈ sigmaProduct κ base ↔ #{i : ι | x i ≠ base i} < κ :=
  Iff.rfl

/-- For every positive cardinal `κ`, the basepoint belongs to `sigmaProduct κ base`. -/
theorem self_mem_sigmaProduct {κ : Cardinal.{u}} (base : ∀ i, X i) (hκ : 0 < κ) :
    base ∈ sigmaProduct κ base := by
  simpa using hκ

/-- At `κ = 0`, the $\Sigma_0$-product is empty. -/
@[simp]
theorem sigmaProduct_zero (base : ∀ i, X i) : sigmaProduct 0 base = ∅ := by
  ext x
  simp

/-- At `κ = 1`, the $\Sigma_1$-product reduces to the singleton `{base}`. -/
@[simp]
theorem sigmaProduct_one (base : ∀ i, X i) : sigmaProduct 1 base = {base} := by
  ext x
  rw [mem_sigmaProduct_iff, Cardinal.lt_one_iff, Cardinal.mk_eq_zero_iff, isEmpty_subtype,
    mem_singleton_iff, funext_iff]
  simp

/-- Monotonicity of `TopologicalSpace.sigmaProduct` in the cardinal threshold `κ`. -/
theorem sigmaProduct_mono {κ₁ κ₂ : Cardinal.{u}} {base : ∀ i, X i} (h : κ₁ ≤ κ₂) :
    sigmaProduct κ₁ base ⊆ sigmaProduct κ₂ base :=
  fun _ hx ↦ lt_of_lt_of_le hx h

/-- When `#ι < κ`, the $\Sigma_\kappa$-product equals the full product `Set.univ`. -/
theorem sigmaProduct_eq_univ_of_card_lt {κ : Cardinal.{u}} (base : ∀ i, X i) (hι : #ι < κ) :
    sigmaProduct κ base = Set.univ :=
  eq_univ_of_forall fun _ ↦ (Cardinal.mk_subtype_le _).trans_lt hι

/-- At `κ = ℵ₁`, `sigmaProduct (Cardinal.aleph 1) base` coincides with the classical Corson
$\Sigma$-product `corsonSigmaProduct base`. -/
theorem corsonSigmaProduct_eq_sigmaProduct_aleph_one (base : ∀ i, X i) :
    corsonSigmaProduct base = sigmaProduct (Cardinal.aleph 1) base := by
  ext x
  rw [mem_corsonSigmaProduct_iff, mem_sigmaProduct_iff, Cardinal.lt_aleph_one_iff,
    Cardinal.mk_le_aleph0_iff]
  rfl

/-- Whenever `ℵ₀ ≤ κ`, any point differing from `base` on finitely many coordinates lies in
`sigmaProduct κ base`. -/
theorem mem_sigmaProduct_of_finite_diff {κ : Cardinal.{u}} {base x : ∀ i, X i}
    (hκ : ℵ₀ ≤ κ) (hfin : {i : ι | x i ≠ base i}.Finite) :
    x ∈ sigmaProduct κ base := by
  have : Finite {i : ι | x i ≠ base i} := hfin
  exact (Cardinal.lt_aleph0_of_finite _).trans_le hκ

/-- Whenever `ℵ₀ ≤ κ`, `sigmaProduct κ base` is dense in the ambient Tychonoff product
`∀ i, X i`. -/
theorem dense_sigmaProduct {κ : Cardinal.{u}} [∀ i, TopologicalSpace (X i)]
    (base : ∀ i, X i) (hκ : ℵ₀ ≤ κ) : Dense (sigmaProduct κ base) := by
  classical
  refine dense_iff_inter_open.mpr fun U hUo ⟨f, hfU⟩ ↦ ?_
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hUo f hfU
  let z : ∀ i, X i := fun i ↦ if i ∈ I then f i else base i
  refine ⟨z, hIu fun i hi ↦ ?_, mem_sigmaProduct_of_finite_diff hκ <|
    I.finite_toSet.subset fun i hi ↦ ?_⟩
  · dsimp only [z]
    rw [ite_eq_left (Finset.mem_coe.mp hi)]
    exact (hu i hi).2
  · by_contra hnot
    exact hi (ite_eq_right hnot)

end SigmaProduct

/-! ### 3. $\kappa$-Corson compact spaces -/

section KappaCorsonCompact

/-- A topological space `K` is **$\kappa$-Corson compact** if `K` is compact and embeds
topologically into `sigmaProduct κ (fun _ : Γ ↦ (0 : unitInterval))` for some index type `Γ`. -/
def IsKappaCorsonCompact (κ : Cardinal.{u}) (K : Type u) [TopologicalSpace K] : Prop :=
  CompactSpace K ∧
    ∃ (Γ : Type u) (f : K → sigmaProduct κ (fun _ : Γ ↦ (0 : unitInterval))),
      Topology.IsEmbedding f

/-- Definitional unfolding of `TopologicalSpace.IsKappaCorsonCompact`. -/
theorem isKappaCorsonCompact_def (κ : Cardinal.{u}) (K : Type u) [TopologicalSpace K] :
    IsKappaCorsonCompact κ K =
      (CompactSpace K ∧
        ∃ (Γ : Type u) (f : K → sigmaProduct κ (fun _ : Γ ↦ (0 : unitInterval))),
          Topology.IsEmbedding f) :=
  rfl

@[simp, grind =]
theorem isKappaCorsonCompact_iff {κ : Cardinal.{u}} {K : Type u} [TopologicalSpace K] :
    IsKappaCorsonCompact κ K ↔
      CompactSpace K ∧
        ∃ (Γ : Type u) (f : K → sigmaProduct κ (fun _ : Γ ↦ (0 : unitInterval))),
          Topology.IsEmbedding f :=
  Iff.rfl

/-- Every $\kappa$-Corson compact space is compact. -/
theorem IsKappaCorsonCompact.compactSpace {κ : Cardinal.{u}} {K : Type u} [TopologicalSpace K]
    (h : IsKappaCorsonCompact κ K) : CompactSpace K :=
  h.1

/-- Every $\kappa$-Corson compact space is Hausdorff (`T2Space`), since `[0, 1]^\Gamma` is
Hausdorff. -/
theorem IsKappaCorsonCompact.t2Space {κ : Cardinal.{u}} {K : Type u} [TopologicalSpace K]
    (h : IsKappaCorsonCompact κ K) : T2Space K := by
  obtain ⟨_, _, _, hf⟩ := h
  exact hf.t2Space

/-- Monotonicity of `TopologicalSpace.IsKappaCorsonCompact` in `κ`. -/
theorem IsKappaCorsonCompact.mono {κ₁ κ₂ : Cardinal.{u}} {K : Type u} [TopologicalSpace K]
    (h : IsKappaCorsonCompact κ₁ K) (hle : κ₁ ≤ κ₂) : IsKappaCorsonCompact κ₂ K := by
  obtain ⟨hcpt, Γ, f, hf⟩ := h
  have hincl : Topology.IsEmbedding
      (Set.inclusion (sigmaProduct_mono (base := fun _ : Γ ↦ (0 : unitInterval)) hle)) :=
    .of_comp (continuous_inclusion _) continuous_subtype_val .subtypeVal
  exact ⟨hcpt, Γ, Set.inclusion (sigmaProduct_mono hle) ∘ f, hincl.comp hf⟩

/-- Every closed subspace of a $\kappa$-Corson compact space is $\kappa$-Corson compact. -/
theorem IsKappaCorsonCompact.of_isClosed {κ : Cardinal.{u}} {K : Type u} [TopologicalSpace K]
    (h : IsKappaCorsonCompact κ K) {s : Set K} (hs : IsClosed s) :
    IsKappaCorsonCompact κ s := by
  have := h.compactSpace
  obtain ⟨Γ, f, hf⟩ := h.2
  exact ⟨isCompact_iff_compactSpace.mp hs.isCompact, Γ, f ∘ Subtype.val, hf.comp .subtypeVal⟩

/-- Every empty topological space is $\kappa$-Corson compact for every cardinal `κ`. -/
theorem isKappaCorsonCompact_of_isEmpty (κ : Cardinal.{u}) (K : Type u) [TopologicalSpace K]
    [IsEmpty K] : IsKappaCorsonCompact κ K :=
  ⟨inferInstance, PEmpty.{u + 1}, isEmptyElim,
    { eq_induced := Subsingleton.elim _ _
      injective := fun x ↦ isEmptyElim x }⟩

/-- A topological space `K` is $0$-Corson compact if and only if `K` is empty. -/
theorem isKappaCorsonCompact_zero_iff {K : Type u} [TopologicalSpace K] :
    IsKappaCorsonCompact 0 K ↔ IsEmpty K :=
  ⟨fun ⟨_, _, f, _⟩ ↦ ⟨fun x ↦ not_lt_zero (mem_sigmaProduct_iff.mp (f x).2)⟩,
    fun _ ↦ isKappaCorsonCompact_of_isEmpty 0 K⟩

/-- A topological space `K` is $1$-Corson compact if and only if `K` is a subsingleton. -/
theorem isKappaCorsonCompact_one_iff {K : Type u} [TopologicalSpace K] :
    IsKappaCorsonCompact 1 K ↔ Subsingleton K := by
  constructor
  · rintro ⟨_, Γ, f, hf⟩
    refine ⟨fun x y ↦ hf.injective (Subtype.ext ?_)⟩
    have hx : (f x).1 = fun _ : Γ ↦ (0 : unitInterval) := by
      simpa [sigmaProduct_one] using (f x).2
    have hy : (f y).1 = fun _ : Γ ↦ (0 : unitInterval) := by
      simpa [sigmaProduct_one] using (f y).2
    exact hx.trans hy.symm
  · intro _
    exact ⟨inferInstance, PEmpty.{u + 1},
      fun _ ↦ ⟨fun _ ↦ 0, self_mem_sigmaProduct (fun _ ↦ (0 : unitInterval)) zero_lt_one⟩,
      { eq_induced := Subsingleton.elim _ _
        injective := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩

/-- Every finite Hausdorff space is $\kappa$-Corson compact whenever `ℵ₀ ≤ κ`. -/
theorem isKappaCorsonCompact_of_finite {κ : Cardinal.{u}} (K : Type u) [TopologicalSpace K]
    [Finite K] [T2Space K] (hκ : ℵ₀ ≤ κ) : IsKappaCorsonCompact κ K := by
  classical
  have : DiscreteTopology K :=
    discreteTopology_iff_forall_isOpen.mpr fun s ↦ isClosed_compl_iff.mp (Set.toFinite sᶜ).isClosed
  let g : K → K → unitInterval := fun x y ↦ if x = y then 1 else 0
  let f : K → sigmaProduct κ (fun _ : K ↦ (0 : unitInterval)) :=
    fun x ↦ ⟨g x, mem_sigmaProduct_of_finite_diff hκ (Set.toFinite _)⟩
  have hcont : Continuous f := continuous_of_discreteTopology
  have hinj : Injective f := fun x y hxy ↦ by
    have hval := congrFun (congrArg Subtype.val hxy) x
    dsimp only [f, g] at hval
    rw [ite_eq_left rfl] at hval
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at hval
    exact one_ne_zero hval
  exact ⟨inferInstance, K, f, (hcont.isClosedEmbedding hinj).isEmbedding⟩

/-- **Universe-polymorphic index reduction for $\kappa$-Corson compacta**: if a compact space
`K : Type u` admits a topological embedding `f : K → Γ' → unitInterval` over an index type
`Γ' : Type v` in an arbitrary universe `v` whose coordinate supports have lifted cardinality
strictly less than `κ`, then `K` is $\kappa$-Corson compact ( witnessed over a `Type u` index set
obtained by shrinking pairwise-separating coordinates). -/
theorem isKappaCorsonCompact_of_isEmbedding {κ : Cardinal.{u}} {K : Type u} [TopologicalSpace K]
    [CompactSpace K] {Γ' : Type v} {f : K → Γ' → unitInterval} (hf : Topology.IsEmbedding f)
    (hsupp : ∀ x : K, Cardinal.lift.{u, v} #{γ : Γ' | f x γ ≠ 0} < Cardinal.lift.{v, u} κ) :
    IsKappaCorsonCompact κ K := by
  have hex : ∀ p : {p : K × K // p.1 ≠ p.2}, ∃ γ : Γ', f p.1.1 γ ≠ f p.1.2 γ := fun p ↦
    Function.ne_iff.mp (hf.injective.ne p.2)
  choose sel hsel using hex
  let S : Set Γ' := range sel
  have : Small.{u} S := small_range sel
  let Γ : Type u := Shrink.{u} S
  let e : Γ ≃ S := (equivShrink S).symm
  let g₀ : K → Γ → unitInterval := fun x γ ↦ f x (e γ).1
  have hg₀_supp : ∀ x : K, g₀ x ∈ sigmaProduct κ (fun _ : Γ ↦ (0 : unitInterval)) := fun x ↦ by
    rw [mem_sigmaProduct_iff]
    refine Cardinal.lift_lt.mp ?_
    have hinj : Injective (fun z : {γ : Γ | g₀ x γ ≠ 0} ↦
        (⟨(e z.1).1, z.2⟩ : {γ' : Γ' | f x γ' ≠ 0})) := fun z₁ z₂ hz ↦ by
      have hval : (e z₁.1).1 = (e z₂.1).1 := congrArg (fun u ↦ u.1) hz
      exact Subtype.ext (e.injective (Subtype.ext hval))
    exact (Cardinal.lift_mk_le_lift_mk_of_injective hinj).trans_lt (hsupp x)
  let g : K → sigmaProduct κ (fun _ : Γ ↦ (0 : unitInterval)) := fun x ↦ ⟨g₀ x, hg₀_supp x⟩
  have hg_cont : Continuous g :=
    Continuous.subtype_mk (continuous_pi fun γ ↦ (continuous_apply (e γ).1).comp hf.continuous) _
  have hg_inj : Injective g := fun x y hxy ↦ by
    by_contra hne
    let p : {p : K × K // p.1 ≠ p.2} := ⟨(x, y), hne⟩
    let γ : Γ := e.symm ⟨sel p, ⟨p, rfl⟩⟩
    have hcoord := congrFun (congrArg Subtype.val hxy) γ
    dsimp only [g, g₀] at hcoord
    rw [Equiv.apply_symm_apply] at hcoord
    exact hsel p hcoord
  exact ⟨inferInstance, Γ, g, (hg_cont.isClosedEmbedding hg_inj).isEmbedding⟩

end KappaCorsonCompact

end TopologicalSpace

namespace Homeomorph

/-- Homeomorphisms preserve and reflect `TopologicalSpace.IsKappaCorsonCompact`. -/
theorem isKappaCorsonCompact_iff {κ : Cardinal.{u}} {K L : Type u}
    [TopologicalSpace K] [TopologicalSpace L] (e : K ≃ₜ L) :
    TopologicalSpace.IsKappaCorsonCompact κ K ↔ TopologicalSpace.IsKappaCorsonCompact κ L := by
  have aux : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B],
      TopologicalSpace.IsKappaCorsonCompact κ A → (A ≃ₜ B) →
        TopologicalSpace.IsKappaCorsonCompact κ B := by
    rintro A B _ _ ⟨hcpt, Γ, f, hf⟩ h
    have : CompactSpace A := hcpt
    exact ⟨h.compactSpace, Γ, f ∘ h.symm, hf.comp h.symm.isEmbedding⟩
  exact ⟨fun h ↦ aux h e, fun h ↦ aux h e.symm⟩

end Homeomorph

/-! ### 4. Centered Boolean subsets and $\kappa$-Corson Boolean algebras -/

namespace BooleanAlgebra

section Centered

variable {B : Type*} [BooleanAlgebra B]

/-- A subset `S` of a Boolean algebra `B` is **centered** (has the finite intersection property) if
every finite subset `F ⊆ S` has nonzero meet `F.inf id ≠ ⊥`. -/
def IsCentered (S : Set B) : Prop :=
  ∀ F : Finset B, (F : Set B) ⊆ S → F.inf id ≠ ⊥

/-- Definitional unfolding of `BooleanAlgebra.IsCentered`. -/
theorem isCentered_def (S : Set B) :
    IsCentered S = ∀ F : Finset B, (F : Set B) ⊆ S → F.inf id ≠ ⊥ :=
  rfl

@[simp, grind =]
theorem isCentered_iff {S : Set B} :
    IsCentered S ↔ ∀ F : Finset B, (F : Set B) ⊆ S → F.inf id ≠ ⊥ :=
  Iff.rfl

/-- Subsets of centered sets are centered. -/
theorem IsCentered.mono {S T : Set B} (hT : IsCentered T) (hST : S ⊆ T) : IsCentered S :=
  fun F hF ↦ hT F (hF.trans hST)

/-- On any nontrivial Boolean algebra, the empty subset is centered. -/
theorem isCentered_empty [Nontrivial B] : IsCentered (∅ : Set B) := by
  intro F hF
  rw [subset_empty_iff, Finset.coe_eq_empty] at hF
  subst hF
  exact top_ne_bot

/-- No subset containing `⊥` is centered. -/
theorem not_isCentered_of_bot_mem {S : Set B} (h : (⊥ : B) ∈ S) : ¬ IsCentered S := fun hC ↦
  hC {⊥} (by simpa using h) (by simp)

end Centered

end BooleanAlgebra

namespace StoneSpectrum

/-- The underlying set of any ultrafilter `U : StoneSpectrum B` is centered in `B`. -/
theorem isCentered_coe {B : Type*} [BooleanAlgebra B] (U : StoneSpectrum B) :
    BooleanAlgebra.IsCentered (U : Set B) := by
  classical
  intro F hFU
  have hmem : F.inf id ∈ U := by
    induction F using Finset.induction_on with
    | empty => exact U.top_mem
    | insert a G _ ih =>
      rw [Finset.inf_insert, inf_mem_iff]
      exact ⟨hFU (Finset.mem_coe.mpr (Finset.mem_insert_self a G)),
        ih fun b hb ↦ hFU (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb))⟩
  exact fun hbot ↦ U.bot_notMem (hbot ▸ hmem)

end StoneSpectrum

namespace BooleanAlgebra

/-- On any Boolean algebra `B`, a subset `S ⊆ B` is centered if and only if `S` is contained in
some ultrafilter `U : StoneSpectrum B` (when `B` is trivial, both sides are false via `F = ∅`). -/
theorem isCentered_iff_exists_stoneSpectrum {B : Type*} [BooleanAlgebra B] {S : Set B} :
    IsCentered S ↔ ∃ U : StoneSpectrum B, S ⊆ (U : Set B) := by
  classical
  refine ⟨fun hS ↦ ?_, fun ⟨U, hSU⟩ ↦ U.isCentered_coe.mono hSU⟩
  let F₀ : Order.PFilter B := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def
      (F := {b : B | ∃ F : Finset B, (F : Set B) ⊆ S ∧ F.inf id ≤ b})
      ⟨⊤, ∅, by simp⟩
      (fun b₁ ⟨F₁, hF₁, hb₁⟩ b₂ ⟨F₂, hF₂, hb₂⟩ ↦
        ⟨b₁ ⊓ b₂, ⟨F₁ ∪ F₂, by rw [Finset.coe_union]; exact union_subset hF₁ hF₂,
          by rw [Finset.inf_union]; exact inf_le_inf hb₁ hb₂⟩,
          inf_le_left, inf_le_right⟩)
      (fun hxy ⟨F, hF, hb⟩ ↦ ⟨F, hF, hb.trans hxy⟩)
  have hdisj : Disjoint (F₀ : Set B) (Order.Ideal.principal (⊥ : B) : Set B) := by
    rw [Set.disjoint_left]
    rintro b ⟨F, hFS, hle⟩ hbot
    exact hS F hFS (le_bot_iff.mp (hle.trans (Order.Ideal.mem_principal.mp hbot)))
  obtain ⟨P, hP, hF₀P, -⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  exact ⟨⟨P, hP⟩, fun s hs ↦ hF₀P ⟨{s}, by simpa using hs, by simp⟩⟩

section KappaCorson

/-- A Boolean algebra `B` is **$\kappa$-Corson** if its Stone spectrum `StoneSpectrum B` is
$\kappa$-Corson compact. -/
def IsKappaCorson (κ : Cardinal.{u}) (B : Type u) [BooleanAlgebra B] : Prop :=
  TopologicalSpace.IsKappaCorsonCompact κ (StoneSpectrum B)

/-- Definitional unfolding of `BooleanAlgebra.IsKappaCorson`. -/
theorem isKappaCorson_def (κ : Cardinal.{u}) (B : Type u) [BooleanAlgebra B] :
    IsKappaCorson κ B = TopologicalSpace.IsKappaCorsonCompact κ (StoneSpectrum B) :=
  rfl

@[simp, grind =]
theorem isKappaCorson_iff {κ : Cardinal.{u}} {B : Type u} [BooleanAlgebra B] :
    IsKappaCorson κ B ↔ TopologicalSpace.IsKappaCorsonCompact κ (StoneSpectrum B) :=
  Iff.rfl

/-- Monotonicity of `BooleanAlgebra.IsKappaCorson` in `κ`. -/
theorem IsKappaCorson.mono {κ₁ κ₂ : Cardinal.{u}} {B : Type u} [BooleanAlgebra B]
    (h : IsKappaCorson κ₁ B) (hle : κ₁ ≤ κ₂) : IsKappaCorson κ₂ B :=
  TopologicalSpace.IsKappaCorsonCompact.mono h hle

end KappaCorson

end BooleanAlgebra

namespace OrderIso

/-- Order isomorphisms of Boolean algebras preserve and reflect `BooleanAlgebra.IsKappaCorson`. -/
theorem isKappaCorson_iff {κ : Cardinal.{u}} {A B : Type u} [BooleanAlgebra A] [BooleanAlgebra B]
    (e : A ≃o B) : BooleanAlgebra.IsKappaCorson κ A ↔ BooleanAlgebra.IsKappaCorson κ B :=
  (StoneSpectrum.homeomorphOfOrderIso e).symm.isKappaCorsonCompact_iff

end OrderIso

/-! ### 4. Open-$F_\sigma$ characterization of basically disconnected spaces and witnesses -/

namespace TopologicalSpace

section OpenFSigmaBridge

variable {X : Type*} [TopologicalSpace X]

/-- In a normal space, every open $F_\sigma$ (`PaperLib.Descriptive.IsBoldfaceSigma0 2`) subset is
a cozero set. -/
theorem isOpen_isBoldfaceSigma0_two_mem_cozeroSets [NormalSpace X] {U : Set X}
    (hUo : IsOpen U) (hUf : IsBoldfaceSigma0 2 U) :
    U ∈ cozeroSets X := by
  obtain ⟨F, hFc, hUeq⟩ := isBoldfaceSigma0_two_iff_exists_isClosed.mp hUf
  have hex_fn : ∀ k : ℕ, ∃ g : C(X, ℝ), F k ⊆ {x : X | g x ≠ 0} ∧ {x : X | g x ≠ 0} ⊆ U := by
    intro k
    have hdisj : Disjoint (F k) Uᶜ :=
      Set.disjoint_compl_right_iff_subset.mpr (hUeq ▸ Set.subset_iUnion F k)
    obtain ⟨f, hfF, hfUc, -⟩ :=
      exists_continuous_zero_one_of_isClosed (hFc k) hUo.isClosed_compl hdisj
    refine ⟨(1 : C(X, ℝ)) - f, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hfx : f x = 0 := hfF hx
      change (1 : ℝ) - f x ≠ 0
      rw [hfx]
      norm_num
    · by_contra hxU
      have hfx : f x = 1 := hfUc hxU
      have hgx : (1 : ℝ) - f x ≠ 0 := hx
      rw [hfx] at hgx
      exact hgx (sub_self 1)
  choose g hgF hgU using hex_fn
  have hU_union : U = ⋃ k : ℕ, {x : X | g k x ≠ 0} := by
    refine Subset.antisymm ?_ (iUnion_subset hgU)
    rw [hUeq]
    exact iUnion_mono hgF
  rw [hU_union]
  exact iUnion_mem_cozeroSets fun k ↦ mem_cozeroSets_iff.mpr ⟨g k, rfl⟩

/-- In a normal basically disconnected space (`TopologicalSpace.IsBasicallyDisconnected`), the
closure of every open $F_\sigma$ (`PaperLib.Descriptive.IsBoldfaceSigma0 2`) subset is clopen. -/
theorem IsBasicallyDisconnected.isClopen_closure_of_isOpen_isBoldfaceSigma0_two
    [NormalSpace X] [IsBasicallyDisconnected X] {U : Set X}
    (hUo : IsOpen U) (hUf : IsBoldfaceSigma0 2 U) :
    IsClopen (closure U) :=
  IsBasicallyDisconnected.isClopen_closure_of_mem_cozeroSets
    (isOpen_isBoldfaceSigma0_two_mem_cozeroSets hUo hUf)

/-- If the closure of every open $F_\sigma$ (`PaperLib.Descriptive.IsBoldfaceSigma0 2`) subset of
`X` is open, then `X` is basically disconnected (`TopologicalSpace.IsBasicallyDisconnected`). -/
theorem isBasicallyDisconnected_of_forall_isOpen_isBoldfaceSigma0_two
    (h : ∀ U : Set X, IsOpen U → IsBoldfaceSigma0 2 U → IsOpen (closure U)) :
    IsBasicallyDisconnected X := by
  refine ⟨fun U hU ↦ h U (isOpen_of_mem_cozeroSets hU) ?_⟩
  obtain ⟨f, rfl⟩ := mem_cozeroSets_iff.mp hU
  rw [isBoldfaceSigma0_two_iff_exists_isClosed]
  refine ⟨fun n : ℕ ↦ {x : X | (1 : ℝ) / ((n : ℝ) + 1) ≤ |f x|},
    fun _ ↦ isClosed_le continuous_const f.continuous.abs, ?_⟩
  ext x
  simp only [mem_ofPred_eq, ne_eq, mem_iUnion]
  refine ⟨fun hfx ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hfx)
    exact ⟨n, hn.le⟩
  · have hpos : (0 : ℝ) < |f x| := lt_of_lt_of_le (by positivity) hn
    exact abs_pos.mp hpos

/-- On any normal topological space `X`, `TopologicalSpace.IsBasicallyDisconnected X` holds if and
only if the closure of every open $F_\sigma$ (`PaperLib.Descriptive.IsBoldfaceSigma0 2`) subset is
open. -/
theorem isBasicallyDisconnected_iff_forall_isOpen_isBoldfaceSigma0_two [NormalSpace X] :
    IsBasicallyDisconnected X ↔
      ∀ U : Set X, IsOpen U → IsBoldfaceSigma0 2 U → IsOpen (closure U) :=
  ⟨fun _ _ hUo hUf ↦
    (IsBasicallyDisconnected.isClopen_closure_of_isOpen_isBoldfaceSigma0_two hUo hUf).isOpen,
    isBasicallyDisconnected_of_forall_isOpen_isBoldfaceSigma0_two⟩

end OpenFSigmaBridge

section Witnesses

/-- Positive `[Nontrivial]` witness for `TopologicalSpace.IsKappaCorsonCompact`: `Bool` is
$\kappa$-Corson compact for every `κ ≥ ℵ₀`. -/
theorem isKappaCorsonCompact_bool {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) :
    IsKappaCorsonCompact κ Bool :=
  isKappaCorsonCompact_of_finite Bool hκ

/-- Negative `[Nontrivial]` witness for `TopologicalSpace.IsKappaCorsonCompact`: `Bool` is not
$1$-Corson compact. -/
theorem not_isKappaCorsonCompact_one_bool :
    ¬ IsKappaCorsonCompact 1 Bool := by
  rw [isKappaCorsonCompact_one_iff]
  exact not_subsingleton Bool

end Witnesses

end TopologicalSpace
