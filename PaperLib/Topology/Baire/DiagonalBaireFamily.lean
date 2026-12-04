module

public import PaperLib.Topology.Baire.NormalSquareFunctor
public import PaperLib.Topology.Baire.SemiNbhdDiag

/-!
# $\Delta(\mathcal{P}; \mathfrak{Q})$-Baire and
$\Delta(\mathcal{P}; \mathfrak{Q})$-Nonmeager Spaces

This module defines $\Delta(\mathcal{P}; \mathfrak{Q})$-nonmeager and
$\Delta(\mathcal{P}; \mathfrak{Q})$-Baire spaces, the open union operators $W(P, \mathfrak{Q})$
and $B(\mathcal{P}, \mathfrak{Q})$, monotonicity and diagram implications across normal square
functors and diagonal operators, coincidence of $\Delta(\mathcal{P}; \mathfrak{Q})$-Baireness
and nonmeagerness for partible families on $\mathcal{P}$-homogeneous spaces, and dense subspace
permanence theorems.

## Main declarations

- `TopologicalSpace.IsDiagFamilyNonmeager`, `TopologicalSpace.IsDiagFamilyBaire`,
  `TopologicalSpace.diagWinOpenSet`, `TopologicalSpace.diagWinUnion`,
  `TopologicalSpace.diagBaireOpenSet`, `TopologicalSpace.diagBaireUnion`.
- `TopologicalSpace.diagDiagram2_nonmeager`, `TopologicalSpace.diagDiagram2_baire`,
  `TopologicalSpace.diagDiagram4_nonmeager`, `TopologicalSpace.diagDiagram4_baire`.
- `TopologicalSpace.isDiagFamilyNonmeager_iff_diagBaireUnion_nonempty_of_isPartibleDiagFamily`,
  `TopologicalSpace.isDiagFamilyBaire_iff_isDiagFamilyNonmeager_of_isPartibleDiagFamily`.
- `TopologicalSpace.IsDiagFamilyNonmeager.of_dense_nsfDense`,
  `TopologicalSpace.IsDiagFamilyNonmeager.of_dense_nsfSection`.

## Axioms

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Set Filter Topology

namespace TopologicalSpace

universe u

/-! ### $\Delta(\mathcal{P}; \mathfrak{Q})$-Baire and Nonmeager Spaces -/

section DiagonalBaireFamilies

/-- A space $X$ is *$\Delta(\mathcal{P}; \mathfrak{Q})$-nonmeager* if for every
$P \in \mathcal{P}$ there exists nonempty open $V \subseteq X$ with $P|_V \in \mathfrak{Q}(V)$. -/
def IsDiagFamilyNonmeager (X : Type u) [TopologicalSpace X]
    (ℱ : Set (Set (X × X))) (𝔔 : NormalSquareFunctor.{u}) : Prop :=
  ∀ P ∈ ℱ, ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ diagRestrict P V ∈ 𝔔.functor V

theorem isDiagFamilyNonmeager_def (X : Type u) [TopologicalSpace X]
    (ℱ : Set (Set (X × X))) (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagFamilyNonmeager X ℱ 𝔔 =
      ∀ P ∈ ℱ, ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ diagRestrict P V ∈ 𝔔.functor V := by rfl

theorem isDiagFamilyNonmeager_iff {X : Type u} [TopologicalSpace X]
    {ℱ : Set (Set (X × X))} {𝔔 : NormalSquareFunctor.{u}} :
    IsDiagFamilyNonmeager X ℱ 𝔔 ↔
      ∀ P ∈ ℱ, ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ diagRestrict P V ∈ 𝔔.functor V := by rfl

/-- A space $X$ is *$\Delta(\mathcal{P}; \mathfrak{Q})$-Baire* if for every $P \in \mathcal{P}$
and every nonempty open $U \subseteq X$ there exists a nonempty open $V \subseteq U$ with
$P|_V \in \mathfrak{Q}(V)$. -/
def IsDiagFamilyBaire (X : Type u) [TopologicalSpace X]
    (ℱ : Set (Set (X × X))) (𝔔 : NormalSquareFunctor.{u}) : Prop :=
  ∀ P ∈ ℱ, ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ diagRestrict P V ∈ 𝔔.functor V

theorem isDiagFamilyBaire_def (X : Type u) [TopologicalSpace X]
    (ℱ : Set (Set (X × X))) (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagFamilyBaire X ℱ 𝔔 = ∀ P ∈ ℱ, ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ diagRestrict P V ∈ 𝔔.functor V := by rfl

theorem isDiagFamilyBaire_iff {X : Type u} [TopologicalSpace X]
    {ℱ : Set (Set (X × X))} {𝔔 : NormalSquareFunctor.{u}} :
    IsDiagFamilyBaire X ℱ 𝔔 ↔ ∀ P ∈ ℱ, ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ diagRestrict P V ∈ 𝔔.functor V := by rfl

section FamilyOps
variable {X : Type u} [TopologicalSpace X]

/-- The family $\mathcal{W}(P, \mathfrak{Q})$ of nonempty open sets $V \subseteq X$ with
$P|_V \in \mathfrak{Q}(V)$. -/
def diagWinOpenSet (P : Set (X × X)) (𝔔 : NormalSquareFunctor.{u}) : Set (Set X) :=
  {V : Set X | IsOpen V ∧ V.Nonempty ∧ diagRestrict P V ∈ 𝔔.functor V}

@[simp, grind =] theorem mem_diagWinOpenSet_iff {P : Set (X × X)} {𝔔 : NormalSquareFunctor.{u}}
    {V : Set X} :
    V ∈ diagWinOpenSet P 𝔔 ↔ IsOpen V ∧ V.Nonempty ∧ diagRestrict P V ∈ 𝔔.functor V := by rfl

/-- The open union $W(P, \mathfrak{Q}) = \bigcup \mathcal{W}(P, \mathfrak{Q})$. -/
def diagWinUnion (P : Set (X × X)) (𝔔 : NormalSquareFunctor.{u}) : Set X :=
  ⋃₀ diagWinOpenSet P 𝔔

theorem diagWinUnion_def (P : Set (X × X)) (𝔔 : NormalSquareFunctor.{u}) :
    diagWinUnion P 𝔔 = ⋃₀ diagWinOpenSet P 𝔔 := by rfl

theorem isOpen_diagWinUnion (P : Set (X × X)) (𝔔 : NormalSquareFunctor.{u}) :
    IsOpen (diagWinUnion P 𝔔) := isOpen_sUnion fun _ hV ↦ hV.1

/-- The family $\mathcal{B}(\mathcal{P}, \mathfrak{Q})$ of nonempty open sets $V \subseteq X$
that are $\Delta(\mathcal{P}|_V; \mathfrak{Q})$-Baire. -/
def diagBaireOpenSet (ℱ : Set (Set (X × X))) (𝔔 : NormalSquareFunctor.{u}) : Set (Set X) :=
  {V : Set X | IsOpen V ∧ V.Nonempty ∧ IsDiagFamilyBaire V (diagFamilyRestrict ℱ V) 𝔔}

@[simp, grind =] theorem mem_diagBaireOpenSet_iff {ℱ : Set (Set (X × X))}
    {𝔔 : NormalSquareFunctor.{u}} {V : Set X} :
    V ∈ diagBaireOpenSet ℱ 𝔔 ↔
      IsOpen V ∧ V.Nonempty ∧ IsDiagFamilyBaire V (diagFamilyRestrict ℱ V) 𝔔 := by rfl

/-- The open union $B(\mathcal{P}, \mathfrak{Q}) =
\bigcup \mathcal{B}(\mathcal{P}, \mathfrak{Q})$. -/
def diagBaireUnion (ℱ : Set (Set (X × X))) (𝔔 : NormalSquareFunctor.{u}) : Set X :=
  ⋃₀ diagBaireOpenSet ℱ 𝔔

theorem diagBaireUnion_def (ℱ : Set (Set (X × X))) (𝔔 : NormalSquareFunctor.{u}) :
    diagBaireUnion ℱ 𝔔 = ⋃₀ diagBaireOpenSet ℱ 𝔔 := by rfl

theorem isOpen_diagBaireUnion (ℱ : Set (Set (X × X))) (𝔔 : NormalSquareFunctor.{u}) :
    IsOpen (diagBaireUnion ℱ 𝔔) := isOpen_sUnion fun _ hV ↦ hV.1

/-- Antitonicity in $\mathfrak{Q}$ and monotonicity in $\mathcal{P}$. -/
theorem IsDiagFamilyBaire.mono {ℱ₁ ℱ₂ : Set (Set (X × X))} {𝔔₁ 𝔔₂ : NormalSquareFunctor.{u}}
    (h𝔔 : 𝔔₂ ≤ 𝔔₁) (hℱ : RelFamilyLE ℱ₁ ℱ₂) (hX : IsDiagFamilyBaire X ℱ₁ 𝔔₁) :
    IsDiagFamilyBaire X ℱ₂ 𝔔₂ := by
  intro R hR U hUo hUne; obtain ⟨P, hP, hPR⟩ := relFamilyLE_iff.mp hℱ R hR
  obtain ⟨V, hVo, hVne, hVU, hPV⟩ := isDiagFamilyBaire_iff.mp hX P hP U hUo hUne
  exact ⟨V, hVo, hVne, hVU, h𝔔 V (𝔔₁.upward_closed hPV (diagRestrict_mono hPR V))⟩

theorem IsDiagFamilyNonmeager.mono {ℱ₁ ℱ₂ : Set (Set (X × X))} {𝔔₁ 𝔔₂ : NormalSquareFunctor.{u}}
    (h𝔔 : 𝔔₂ ≤ 𝔔₁) (hℱ : RelFamilyLE ℱ₁ ℱ₂) (hX : IsDiagFamilyNonmeager X ℱ₁ 𝔔₁) :
    IsDiagFamilyNonmeager X ℱ₂ 𝔔₂ := by
  intro R hR; obtain ⟨P, hP, hPR⟩ := relFamilyLE_iff.mp hℱ R hR
  obtain ⟨V, hVo, hVne, hPV⟩ := isDiagFamilyNonmeager_iff.mp hX P hP
  exact ⟨V, hVo, hVne, h𝔔 V (𝔔₁.upward_closed hPV (diagRestrict_mono hPR V))⟩

omit [TopologicalSpace X] in
private lemma mem_of_mem_image_subtypeVal {U : Set X} {W : Set U} {y : X}
    (hy : y ∈ Subtype.val '' W) : y ∈ U := by
  obtain ⟨w, _, rfl⟩ := hy; exact w.2

omit [TopologicalSpace X] in
private lemma mk_mem_of_mem_image_subtypeVal {U : Set X} {W : Set U} {y : X}
    (hy : y ∈ Subtype.val '' W) : (⟨y, mem_of_mem_image_subtypeVal hy⟩ : U) ∈ W := by
  obtain ⟨w, hw, hyw⟩ := hy
  have hwy : (⟨y, mem_of_mem_image_subtypeVal ⟨w, hw, hyw⟩⟩ : U) = w := Subtype.ext hyw.symm
  rwa [hwy]

private def homeomorphImageSubtypeVal {U : Set X} (W : Set U) :
    W ≃ₜ (Subtype.val '' W : Set X) where
  toFun w := ⟨w.1.1, ⟨w.1, w.2, rfl⟩⟩
  invFun y := ⟨⟨y.1, mem_of_mem_image_subtypeVal y.2⟩, mk_mem_of_mem_image_subtypeVal y.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private lemma diagRestrict_subtypeVal_image_iff {P : Set (X × X)} {𝔔 : NormalSquareFunctor.{u}}
    {U : Set X} (W : Set U) :
    diagRestrict (diagRestrict P U) W ∈ 𝔔.functor W ↔
      diagRestrict P (Subtype.val '' W) ∈ 𝔔.functor (Subtype.val '' W) := by
  let e := homeomorphImageSubtypeVal W
  have himg : Prod.map e e '' diagRestrict (diagRestrict P U) W =
      diagRestrict P (Subtype.val '' W) := by
    ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; simp only [mem_image, Prod.exists, mem_diagRestrict_iff,
      Prod.map_apply, Prod.mk.injEq]
    exact ⟨fun ⟨a, b, hab, h1, h2⟩ ↦ by
        have ha : a.1.1 = x := congrArg (fun z : Subtype.val '' W ↦ z.1) h1
        have hb : b.1.1 = y := congrArg (fun z : Subtype.val '' W ↦ z.1) h2
        rwa [← ha, ← hb],
      fun hxy ↦ ⟨⟨⟨x, by obtain ⟨w, _, hw⟩ := hx; exact hw ▸ w.2⟩,
          by obtain ⟨w, hw, hyw⟩ := hx
             have hwx : (⟨x, hyw ▸ w.2⟩ : U) = w := Subtype.ext hyw.symm; rwa [hwx]⟩,
        ⟨⟨y, by obtain ⟨w, _, hw⟩ := hy; exact hw ▸ w.2⟩,
          by obtain ⟨w, hw, hyw⟩ := hy
             have hwy : (⟨y, hyw ▸ w.2⟩ : U) = w := Subtype.ext hyw.symm; rwa [hwy]⟩,
        hxy, Subtype.ext rfl, Subtype.ext rfl⟩⟩
  rw [𝔔.map_homeomorph e, mem_image]
  exact ⟨fun h ↦ ⟨_, h, himg⟩, fun ⟨S, hS, hSeq⟩ ↦ by
    have : S = diagRestrict (diagRestrict P U) W := by
      ext ⟨a, b⟩; have hp := Set.ext_iff.mp (hSeq.trans himg.symm) (e a, e b)
      simpa [e, mem_diagRestrict_iff] using hp
    rwa [← this]⟩

private lemma diagWinOpenSet_inter_mem {P : Set (X × X)} {𝔔 : NormalSquareFunctor.{u}}
    {U V : Set X} (hU : IsOpen U) (hV : V ∈ diagWinOpenSet P 𝔔) (hUVne : (U ∩ V).Nonempty) :
    U ∩ V ∈ diagWinOpenSet P 𝔔 := by
  let W : Set V := (Subtype.val : V → X) ⁻¹' U
  have hWo : IsOpen W := hU.preimage continuous_subtype_val
  have hWne : W.Nonempty := let ⟨x, hxU, hxV⟩ := hUVne; ⟨⟨x, hxV⟩, hxU⟩
  have hWimg : (Subtype.val : V → X) '' W = U ∩ V := by
    ext x; simp only [W, mem_image, mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right, mem_inter_iff]; tauto
  have hres : diagRestrict (diagRestrict P V) W ∈ 𝔔.functor W := by
    rw [𝔔.map_isOpen hWo hWne]
    exact mem_diagFamilyRestrict_iff.mpr ⟨diagRestrict P V, hV.2.2, rfl⟩
  refine mem_diagWinOpenSet_iff.mpr ⟨hU.inter hV.1, hUVne, ?_⟩
  rw [← hWimg]; exact (diagRestrict_subtypeVal_image_iff W).mp hres

/-- Inclusion $B(\mathcal{P}, \mathfrak{Q}) \subseteq \overline{W(P, \mathfrak{Q})}$ for
$P \in \mathcal{P}$. -/
theorem diagBaireUnion_subset_closure_diagWinUnion {ℱ : Set (Set (X × X))}
    {𝔔 : NormalSquareFunctor.{u}} {P : Set (X × X)} (hP : P ∈ ℱ) :
    diagBaireUnion ℱ 𝔔 ⊆ closure (diagWinUnion P 𝔔) := by
  rintro x ⟨V, hV, hxV⟩; rw [mem_closure_iff]; intro U hUo hxU
  have hUVo : IsOpen ((Subtype.val : V → X) ⁻¹' U) := hUo.preimage continuous_subtype_val
  obtain ⟨W₀, hW₀o, hW₀ne, hW₀sub, hPW₀⟩ :=
    hV.2.2 (diagRestrict P V) (mem_diagFamilyRestrict_iff.mpr ⟨P, hP, rfl⟩) _ hUVo ⟨⟨x, hxV⟩, hxU⟩
  let W : Set X := Subtype.val '' W₀
  have hWin : W ∈ diagWinOpenSet P 𝔔 := mem_diagWinOpenSet_iff.mpr
    ⟨hV.1.isOpenEmbedding_subtypeVal.isOpenMap W₀ hW₀o, hW₀ne.image _,
      (diagRestrict_subtypeVal_image_iff W₀).mp hPW₀⟩
  obtain ⟨y, hyW⟩ := hWin.2.1
  obtain ⟨w, hwW₀, rfl⟩ := hyW
  exact ⟨w.1, hW₀sub hwW₀, subset_sUnion_of_mem hWin ⟨w, hwW₀, rfl⟩⟩

/-- Union characterizations of $\Delta(\mathcal{P}; \mathfrak{Q})$-nonmeager and
$\Delta(\mathcal{P}; \mathfrak{Q})$-Baire spaces. -/
theorem isDiagFamilyNonmeager_iff_diagWinUnion_nonempty {ℱ : Set (Set (X × X))}
    {𝔔 : NormalSquareFunctor.{u}} :
    IsDiagFamilyNonmeager X ℱ 𝔔 ↔ ∀ P ∈ ℱ, (diagWinUnion P 𝔔).Nonempty := by
  refine ⟨fun h P hP ↦ ?_, fun h P hP ↦ ?_⟩
  · obtain ⟨V, hVo, hVne, hPV⟩ := h P hP
    obtain ⟨x, hx⟩ := hVne
    exact ⟨x, subset_sUnion_of_mem (mem_diagWinOpenSet_iff.mpr ⟨hVo, ⟨x, hx⟩, hPV⟩) hx⟩
  · obtain ⟨_, V, hV, _⟩ := h P hP
    exact ⟨V, hV.1, hV.2.1, hV.2.2⟩

theorem isDiagFamilyBaire_iff_closure_diagWinUnion_eq_univ {ℱ : Set (Set (X × X))}
    {𝔔 : NormalSquareFunctor.{u}} :
    IsDiagFamilyBaire X ℱ 𝔔 ↔ ∀ P ∈ ℱ, closure (diagWinUnion P 𝔔) = univ := by
  refine ⟨fun h P hP ↦ eq_univ_iff_forall.mpr fun x ↦ mem_closure_iff.mpr fun U hUo hxU ↦ ?_,
    fun h P hP U hUo hUne ↦ ?_⟩
  · obtain ⟨V, hVo, hVne, hVU, hPV⟩ := h P hP U hUo ⟨x, hxU⟩
    obtain ⟨y, hyV⟩ := hVne
    exact ⟨y, hVU hyV, subset_sUnion_of_mem (mem_diagWinOpenSet_iff.mpr ⟨hVo, ⟨y, hyV⟩, hPV⟩) hyV⟩
  · obtain ⟨x, hxU⟩ := hUne
    obtain ⟨y, hyU, hyW⟩ := mem_closure_iff.mp (h P hP ▸ mem_univ x) U hUo hxU
    obtain ⟨V, hV, hyV⟩ := hyW
    have hUV := diagWinOpenSet_inter_mem hUo hV ⟨y, hyU, hyV⟩
    exact ⟨U ∩ V, hUV.1, hUV.2.1, inter_subset_left, hUV.2.2⟩

/-- Open subspace restriction $W(P, \mathfrak{Q}) \cap V = W(P|_V, \mathfrak{Q})$. -/
theorem diagWinUnion_inter_eq (P : Set (X × X)) (𝔔 : NormalSquareFunctor.{u})
    {V : Set X} (hV : IsOpen V) :
    diagWinUnion P 𝔔 ∩ V = Subtype.val '' diagWinUnion (diagRestrict P V) 𝔔 := by
  ext x; constructor
  · rintro ⟨⟨O, hO, hxO⟩, hxV⟩
    have hVO := diagWinOpenSet_inter_mem hV hO ⟨x, hxV, hxO⟩
    let W₀ : Set V := Subtype.val ⁻¹' (V ∩ O)
    have hW₀img : (Subtype.val : V → X) '' W₀ = V ∩ O := by ext z; simp [W₀]
    have hW₀ne : W₀.Nonempty := ⟨⟨x, hxV⟩, hxV, hxO⟩
    refine ⟨⟨x, hxV⟩, subset_sUnion_of_mem (mem_diagWinOpenSet_iff.mpr
      ⟨(hV.inter hO.1).preimage continuous_subtype_val,
        hW₀ne, (diagRestrict_subtypeVal_image_iff W₀).mpr (hW₀img.symm ▸ hVO.2.2)⟩)
      ⟨hxV, hxO⟩, rfl⟩
  · rintro ⟨⟨x, hxV⟩, ⟨W₀, hW₀, hxW₀⟩, rfl⟩
    refine ⟨subset_sUnion_of_mem (mem_diagWinOpenSet_iff.mpr
      ⟨hV.isOpenEmbedding_subtypeVal.isOpenMap W₀ hW₀.1, hW₀.2.1.image _,
        (diagRestrict_subtypeVal_image_iff W₀).mp hW₀.2.2⟩) ⟨⟨x, hxV⟩, hxW₀, rfl⟩, hxV⟩

/-- Every $\Delta(\mathcal{P}; \mathfrak{Q})$-Baire nonempty space is
$\Delta(\mathcal{P}; \mathfrak{Q})$-nonmeager, and $\Delta(\mathcal{P}; \mathfrak{Q})$-Baire
is characterized by nonmeagerness on nonempty open subspaces. -/
theorem IsDiagFamilyBaire.to_isDiagFamilyNonmeager [Nonempty X] {ℱ : Set (Set (X × X))}
    {𝔔 : NormalSquareFunctor.{u}} (hX : IsDiagFamilyBaire X ℱ 𝔔) :
    IsDiagFamilyNonmeager X ℱ 𝔔 := fun P hP ↦
  let ⟨V, hVo, hVne, _, hPV⟩ := hX P hP univ isOpen_univ univ_nonempty; ⟨V, hVo, hVne, hPV⟩

theorem isDiagFamilyBaire_iff_forall_isOpen_nonempty_isDiagFamilyNonmeager {ℱ : Set (Set (X × X))}
    {𝔔 : NormalSquareFunctor.{u}} :
    IsDiagFamilyBaire X ℱ 𝔔 ↔ ∀ U : Set X,
      IsOpen U → U.Nonempty → IsDiagFamilyNonmeager U (diagFamilyRestrict ℱ U) 𝔔 := by
  simp only [isDiagFamilyNonmeager_iff_diagWinUnion_nonempty,
    isDiagFamilyBaire_iff_closure_diagWinUnion_eq_univ]
  refine ⟨fun h U hUo hUne R hR ↦ ?_, fun h P hP ↦ ?_⟩
  · obtain ⟨P, hP, rfl⟩ := mem_diagFamilyRestrict_iff.mp hR
    obtain ⟨x₀, hx₀U⟩ := hUne
    obtain ⟨y, hyU, hyW⟩ := mem_closure_iff.mp (h P hP ▸ mem_univ x₀) U hUo hx₀U
    obtain ⟨u, huW, rfl⟩ := (diagWinUnion_inter_eq P 𝔔 hUo).subset ⟨hyW, hyU⟩
    exact ⟨u, huW⟩
  · refine eq_univ_iff_forall.mpr fun x ↦ mem_closure_iff.mpr fun U hUo hxU ↦ ?_
    obtain ⟨u, huW⟩ :=
      h U hUo ⟨x, hxU⟩ (diagRestrict P U) (mem_diagFamilyRestrict_iff.mpr ⟨P, hP, rfl⟩)
    obtain ⟨hyW, hyU⟩ := (diagWinUnion_inter_eq P 𝔔 hUo).superset ⟨u, huW, rfl⟩
    exact ⟨u.1, hyU, hyW⟩

theorem IsDiagFamilyNonmeager.of_isOpen_nonempty {ℱ : Set (Set (X × X))}
    {𝔔 : NormalSquareFunctor.{u}} {U : Set X} (hU : IsOpen U)
    (h : IsDiagFamilyNonmeager U (diagFamilyRestrict ℱ U) 𝔔) :
    IsDiagFamilyNonmeager X ℱ 𝔔 := by
  rw [isDiagFamilyNonmeager_iff_diagWinUnion_nonempty] at h ⊢; intro P hP
  obtain ⟨u, huW⟩ := h (diagRestrict P U) (mem_diagFamilyRestrict_iff.mpr ⟨P, hP, rfl⟩)
  exact ⟨u.1, ((diagWinUnion_inter_eq P 𝔔 hU).superset ⟨u, huW, rfl⟩).1⟩

/-- Composition and increment behavior for $W(Q, \mathfrak{Q})$ and
$\Delta(\mathsf{P}_+(\mathcal{P}); \mathfrak{Q}^+)$. -/
theorem diagWinUnion_subset_diagWinUnion_diagComp_succ {P Q : Set (X × X)}
    (hP : IsSemiNbhdDiag P) (𝔔 : NormalSquareFunctor.{u}) :
    diagWinUnion Q 𝔔 ⊆ diagWinUnion (diagComp P Q) 𝔔.succ := by
  rintro x ⟨V, hV, hxV⟩
  refine subset_sUnion_of_mem (mem_diagWinOpenSet_iff.mpr
    ⟨hV.1, hV.2.1, NormalSquareFunctor.mem_succ_functor_iff.mpr
      ⟨diagRestrict P V, mem_semiNbhdDiagSet_iff.mpr (hP.diagRestrict V),
        diagRestrict Q V, hV.2.2, diagRestrict_diagComp_subset P Q V⟩⟩) hxV

theorem IsDiagFamilyNonmeager.diagPlus_succ {ℱ : Set (Set (X × X))}
    {𝔔 : NormalSquareFunctor.{u}} (hX : IsDiagFamilyNonmeager X ℱ 𝔔) :
    IsDiagFamilyNonmeager X (diagPlus ℱ) 𝔔.succ := by
  rw [isDiagFamilyNonmeager_iff_diagWinUnion_nonempty] at hX ⊢
  intro R hR; obtain ⟨P, hP, Q, hQ, rfl⟩ := mem_diagPlus_iff.mp hR
  exact (hX Q hQ).mono (diagWinUnion_subset_diagWinUnion_diagComp_succ
    (mem_semiNbhdDiagSet_iff.mp hP) 𝔔)

theorem IsDiagFamilyBaire.diagPlus_succ {ℱ : Set (Set (X × X))}
    {𝔔 : NormalSquareFunctor.{u}} (hX : IsDiagFamilyBaire X ℱ 𝔔) :
    IsDiagFamilyBaire X (diagPlus ℱ) 𝔔.succ := by
  rw [isDiagFamilyBaire_iff_closure_diagWinUnion_eq_univ] at hX ⊢
  intro R hR; obtain ⟨P, hP, Q, hQ, rfl⟩ := mem_diagPlus_iff.mp hR
  exact eq_univ_of_univ_subset ((hX Q hQ) ▸ closure_mono
    (diagWinUnion_subset_diagWinUnion_diagComp_succ (mem_semiNbhdDiagSet_iff.mp hP) 𝔔))

/-- Closure behavior for $W(P, \mathfrak{Q}_d)$ and
$\Delta(\mathsf{P}^c(\mathcal{P}); \mathfrak{Q}_a)$. -/
theorem diagWinUnion_nsfDense_subset_nsfAll (P : Set (X × X)) :
    diagWinUnion P nsfDense.{u} ⊆ diagWinUnion (closure P) nsfAll.{u} := by
  rintro x ⟨V, hV, hxV⟩
  have hopen := hV.1.isOpenEmbedding_subtypeVal.prodMap hV.1.isOpenEmbedding_subtypeVal
  have huniv : diagRestrict (closure P) V = univ := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; simp only [mem_diagRestrict_iff, mem_univ, iff_true]
    have hab : ((⟨a, ha⟩ : V), (⟨b, hb⟩ : V)) ∈ closure (diagRestrict P V) :=
      (mem_nsfDense_iff.mp hV.2.2).2 ▸ mem_univ _
    rw [hopen.isInducing.closure_eq_preimage_closure_image] at hab
    have hsub : Prod.map (Subtype.val : V → X) (Subtype.val : V → X) '' diagRestrict P V ⊆ P := by
      rintro _ ⟨⟨u, v⟩, huv, rfl⟩; exact mem_diagRestrict_iff.mp huv
    exact closure_mono hsub hab
  exact subset_sUnion_of_mem (mem_diagWinOpenSet_iff.mpr ⟨hV.1, hV.2.1, mem_nsfAll_iff.mpr
    ⟨let ⟨u, hu⟩ := hV.2.1; ⟨(⟨u, hu⟩, ⟨u, hu⟩), huniv ▸ mem_univ _⟩, huniv⟩⟩) hxV

theorem IsDiagFamilyNonmeager.diagClos_nsfAll {ℱ : Set (Set (X × X))}
    (hX : IsDiagFamilyNonmeager X ℱ nsfDense.{u}) :
    IsDiagFamilyNonmeager X (diagClos ℱ) nsfAll.{u} := by
  rw [isDiagFamilyNonmeager_iff_diagWinUnion_nonempty] at hX ⊢
  intro R hR; obtain ⟨P, hP, rfl⟩ := mem_diagClos_iff.mp hR
  exact (hX P hP).mono (diagWinUnion_nsfDense_subset_nsfAll P)

theorem IsDiagFamilyBaire.diagClos_nsfAll {ℱ : Set (Set (X × X))}
    (hX : IsDiagFamilyBaire X ℱ nsfDense.{u}) :
    IsDiagFamilyBaire X (diagClos ℱ) nsfAll.{u} := by
  rw [isDiagFamilyBaire_iff_closure_diagWinUnion_eq_univ] at hX ⊢
  intro R hR; obtain ⟨P, hP, rfl⟩ := mem_diagClos_iff.mp hR
  exact eq_univ_of_univ_subset ((hX P hP) ▸ closure_mono (diagWinUnion_nsfDense_subset_nsfAll P))

/-- Equivalence of $\Delta(\mathcal{P}; \mathfrak{Q})$ and $\Delta(\mathcal{P}; \mathfrak{Q}_a)$
when $\mathsf{P}^c(\mathcal{P}) = \mathcal{P}$. -/
theorem isDiagFamilyNonmeager_iff_nsfAll_of_diagClos_eq {ℱ : Set (Set (X × X))}
    (hℱ : diagClos ℱ = ℱ) (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagFamilyNonmeager X ℱ 𝔔 ↔ IsDiagFamilyNonmeager X ℱ nsfAll.{u} :=
  ⟨fun h ↦ hℱ ▸ (h.mono (nsfDense_le 𝔔) (RelFamilyLE.refl ℱ)).diagClos_nsfAll,
   fun h ↦ h.mono (le_nsfAll 𝔔) (RelFamilyLE.refl ℱ)⟩

theorem isDiagFamilyBaire_iff_nsfAll_of_diagClos_eq {ℱ : Set (Set (X × X))}
    (hℱ : diagClos ℱ = ℱ) (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagFamilyBaire X ℱ 𝔔 ↔ IsDiagFamilyBaire X ℱ nsfAll.{u} :=
  ⟨fun h ↦ hℱ ▸ (h.mono (nsfDense_le 𝔔) (RelFamilyLE.refl ℱ)).diagClos_nsfAll,
   fun h ↦ h.mono (le_nsfAll 𝔔) (RelFamilyLE.refl ℱ)⟩

/-- Collapse of normal square functors on $\mathsf{P}^c(\mathcal{P})$ and
$\mathsf{P}_\alpha^c(\mathcal{P})$ ($\alpha > 0$) (Diagrams 1 and 3). -/
theorem isDiagFamilyNonmeager_diagClos_iff (ℱ : Set (Set (X × X)))
    (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagFamilyNonmeager X (diagClos ℱ) 𝔔 ↔ IsDiagFamilyNonmeager X (diagClos ℱ) nsfAll.{u} :=
  isDiagFamilyNonmeager_iff_nsfAll_of_diagClos_eq (by ext R; simp [mem_diagClos_iff]) 𝔔

theorem isDiagFamilyBaire_diagClos_iff (ℱ : Set (Set (X × X)))
    (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagFamilyBaire X (diagClos ℱ) 𝔔 ↔ IsDiagFamilyBaire X (diagClos ℱ) nsfAll.{u} :=
  isDiagFamilyBaire_iff_nsfAll_of_diagClos_eq (by ext R; simp [mem_diagClos_iff]) 𝔔

private lemma diagClos_diagClosIter_eq {α : Ordinal.{u}} (hα : 0 < α) (ℱ : Set (Set (X × X))) :
    diagClos (diagClosIter α ℱ) = diagClosIter α ℱ := by
  have hcl :
      ∀ S : Ordinal.{u} → Set (X × X), closure (diagClosSeqEval α S) = diagClosSeqEval α S := by
    induction α using Ordinal.limitRecOn with
    | zero => exact (not_lt_bot hα).elim
    | add_one β _ =>
      intro S; by_cases hβ : β = 0
      · subst hβ; rw [zero_add, diagClosSeqEval_one, closure_closure]
      · rw [diagClosSeqEval_add_one_of_ne_zero hβ, closure_closure]
    | limit β hlim _ => intro S; rw [diagClosSeqEval_of_isSuccLimit hlim, closure_closure]
  ext R; simp only [mem_diagClos_iff, mem_diagClosIter_iff]
  exact ⟨fun ⟨_, ⟨S, hS, rfl⟩, hR⟩ ↦ ⟨S, hS, (hcl S).symm.trans hR⟩,
    fun ⟨S, hS, hR⟩ ↦ ⟨diagClosSeqEval α S, ⟨S, hS, rfl⟩, by rw [hcl S]; exact hR⟩⟩

private lemma relFamilyLE_diagClos_diagIter_diagClosIter {α : Ordinal.{u}} (hα : 0 < α)
    (ℱ : Set (Set (X × X))) :
    RelFamilyLE (diagClos (diagIter α ℱ)) (diagClosIter α ℱ) := by
  rw [relFamilyLE_iff]; intro R hR
  obtain ⟨T, hT, hTR⟩ := relFamilyLE_iff.mp (relFamilyLE_diagIter_diagClosIter α ℱ) R hR
  have hRcl : IsClosed R := by
    rcases mem_diagClosIter_iff.mp hR with ⟨S, _, rfl⟩
    induction α using Ordinal.limitRecOn with
    | zero => exact (not_lt_bot hα).elim
    | add_one β _ =>
      by_cases hβ : β = 0
      · subst hβ; rw [zero_add, diagClosSeqEval_one]; exact isClosed_closure
      · rw [diagClosSeqEval_add_one_of_ne_zero hβ]; exact isClosed_closure
    | limit β hlim _ => rw [diagClosSeqEval_of_isSuccLimit hlim]; exact isClosed_closure
  exact ⟨closure T, mem_diagClos_iff.mpr ⟨T, hT, rfl⟩, hRcl.closure_subset_iff.mpr hTR⟩

theorem isDiagFamilyNonmeager_diagClosIter_iff {α : Ordinal.{u}} (hα : 0 < α)
    (ℱ : Set (Set (X × X))) (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagFamilyNonmeager X (diagClosIter α ℱ) 𝔔 ↔
      IsDiagFamilyNonmeager X (diagClosIter α ℱ) nsfAll.{u} :=
  isDiagFamilyNonmeager_iff_nsfAll_of_diagClos_eq (diagClos_diagClosIter_eq hα ℱ) 𝔔

theorem isDiagFamilyBaire_diagClosIter_iff {α : Ordinal.{u}} (hα : 0 < α)
    (ℱ : Set (Set (X × X))) (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagFamilyBaire X (diagClosIter α ℱ) 𝔔 ↔
      IsDiagFamilyBaire X (diagClosIter α ℱ) nsfAll.{u} :=
  isDiagFamilyBaire_iff_nsfAll_of_diagClos_eq (diagClos_diagClosIter_eq hα ℱ) 𝔔

private lemma diagWinUnion_nsfVert_subset_vertClosure_nsfAll (P : Set (X × X)) :
    diagWinUnion P nsfVert.{u} ⊆ diagWinUnion (vertClosure P) nsfAll.{u} := by
  rintro x ⟨V, hV, hxV⟩
  have huniv : diagRestrict (vertClosure P) V = univ := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only [mem_diagRestrict_iff, mem_vertClosure_iff, mem_univ, iff_true]
    have hbV : ⟨b, hb⟩ ∈ closure (diagSlice (diagRestrict P V) ⟨a, ha⟩) :=
      (mem_nsfVert_iff.mp hV.2.2).2 ⟨a, ha⟩ ▸ mem_univ _
    rw [diagSlice_diagRestrict,
      hV.1.isOpenEmbedding_subtypeVal.isInducing.closure_eq_preimage_closure_image,
      image_preimage_eq_inter_range] at hbV
    exact (closure_mono inter_subset_left) hbV
  exact subset_sUnion_of_mem (mem_diagWinOpenSet_iff.mpr ⟨hV.1, hV.2.1, mem_nsfAll_iff.mpr
    ⟨let ⟨u, hu⟩ := hV.2.1; ⟨(⟨u, hu⟩, ⟨u, hu⟩), huniv ▸ mem_univ _⟩, huniv⟩⟩) hxV

/-- Diagram 2 implications for $\Delta(\mathcal{P}; \mathfrak{Q})$-nonmeager spaces. -/
theorem diagDiagram2_nonmeager {ℱ : Set (Set (X × X))} (hℱ : ℱ ⊆ semiNbhdDiagSet X) :
    (IsDiagFamilyNonmeager X ℱ nsfAll → IsDiagFamilyNonmeager X ℱ nsfSection) ∧
    (IsDiagFamilyNonmeager X ℱ nsfSection → IsDiagFamilyNonmeager X ℱ nsfHoriz) ∧
    (IsDiagFamilyNonmeager X ℱ nsfHoriz → IsDiagFamilyNonmeager X ℱ nsfDense) ∧
    (IsDiagFamilyNonmeager X ℱ nsfAll → IsDiagFamilyNonmeager X ℱ nsfVert) ∧
    (IsDiagFamilyNonmeager X ℱ nsfVert → IsDiagFamilyNonmeager X ℱ nsfDense) ∧
    (IsDiagFamilyNonmeager X ℱ nsfHoriz → IsDiagFamilyNonmeager X (diagPlus ℱ) nsfAll) ∧
    (IsDiagFamilyNonmeager X ℱ nsfDense → IsDiagFamilyNonmeager X (diagPlus ℱ) nsfVert) ∧
    (IsDiagFamilyNonmeager X ℱ nsfDense → IsDiagFamilyNonmeager X (diagClos ℱ) nsfAll) ∧
    (IsDiagFamilyNonmeager X (diagPlus ℱ) nsfAll → IsDiagFamilyNonmeager X (diagPlus ℱ) nsfVert) ∧
    (IsDiagFamilyNonmeager X (diagPlus ℱ) nsfAll →
      IsDiagFamilyNonmeager X (diagIter 2 ℱ) nsfAll) ∧
    (IsDiagFamilyNonmeager X (diagPlus ℱ) nsfVert →
      IsDiagFamilyNonmeager X (diagPlusClos ℱ) nsfAll) ∧
    (IsDiagFamilyNonmeager X (diagPlus ℱ) nsfVert →
      IsDiagFamilyNonmeager X (diagIter 2 ℱ) nsfVert) ∧
    (IsDiagFamilyNonmeager X (diagClos ℱ) nsfAll →
      IsDiagFamilyNonmeager X (diagPlusClos ℱ) nsfAll) ∧
    (IsDiagFamilyNonmeager X (diagClos ℱ) nsfAll ↔
      IsDiagFamilyNonmeager X (diagClosIter 1 ℱ) nsfAll) ∧
    (IsDiagFamilyNonmeager X (diagPlusClos ℱ) nsfAll →
      IsDiagFamilyNonmeager X (diagClosIter 2 ℱ) nsfAll) ∧
    (IsDiagFamilyNonmeager X (diagClosIter 1 ℱ) nsfAll →
      IsDiagFamilyNonmeager X (diagClosIter 2 ℱ) nsfAll) ∧
    (IsDiagFamilyNonmeager X (diagIter 2 ℱ) nsfDense →
      IsDiagFamilyNonmeager X (diagClosIter 2 ℱ) nsfAll) := by
  refine ⟨fun h ↦ h.mono (le_nsfAll _) (RelFamilyLE.refl _),
    fun h ↦ h.mono nsfHoriz_le_nsfSection (RelFamilyLE.refl _),
    fun h ↦ h.mono (nsfDense_le _) (RelFamilyLE.refl _),
    fun h ↦ h.mono (le_nsfAll _) (RelFamilyLE.refl _),
    fun h ↦ h.mono (nsfDense_le _) (RelFamilyLE.refl _),
    fun h ↦ nsfHoriz_succ_eq_nsfAll ▸ h.diagPlus_succ,
    fun h ↦ h.diagPlus_succ.mono nsfVert_le_nsfDense_succ (RelFamilyLE.refl _),
    fun h ↦ h.diagClos_nsfAll,
    fun h ↦ h.mono (le_nsfAll _) (RelFamilyLE.refl _),
    fun h ↦ h.mono (le_refl _) (relFamilyLE_diagPlus_diagIter_two hℱ),
    fun h ↦ by
      rw [isDiagFamilyNonmeager_iff_diagWinUnion_nonempty] at h ⊢
      intro S hS; obtain ⟨R, hR, rfl⟩ := mem_diagVert_iff.mp (diagPlusClos_def ℱ ▸ hS)
      exact (h R hR).mono (diagWinUnion_nsfVert_subset_vertClosure_nsfAll R),
    fun h ↦ h.mono (le_refl _) (relFamilyLE_diagPlus_diagIter_two hℱ),
    fun h ↦ h.mono (le_refl _) (relFamilyLE_diagClos_diagPlusClos ℱ),
    by simp [diagClosIter_one],
    fun h ↦ h.mono (le_refl _) (relFamilyLE_diagPlusClos_diagClosIter_two hℱ),
    fun h ↦ h.mono (le_refl _) (relFamilyLE_diagClosIter_of_le zero_lt_one one_le_two hℱ),
    fun h ↦ h.diagClos_nsfAll.mono (le_refl _)
      (relFamilyLE_diagClos_diagIter_diagClosIter zero_lt_two ℱ)⟩

/-- Diagram 2 implications for $\Delta(\mathcal{P}; \mathfrak{Q})$-Baire spaces. -/
theorem diagDiagram2_baire {ℱ : Set (Set (X × X))} (hℱ : ℱ ⊆ semiNbhdDiagSet X) :
    (IsDiagFamilyBaire X ℱ nsfAll → IsDiagFamilyBaire X ℱ nsfSection) ∧
    (IsDiagFamilyBaire X ℱ nsfSection → IsDiagFamilyBaire X ℱ nsfHoriz) ∧
    (IsDiagFamilyBaire X ℱ nsfHoriz → IsDiagFamilyBaire X ℱ nsfDense) ∧
    (IsDiagFamilyBaire X ℱ nsfAll → IsDiagFamilyBaire X ℱ nsfVert) ∧
    (IsDiagFamilyBaire X ℱ nsfVert → IsDiagFamilyBaire X ℱ nsfDense) ∧
    (IsDiagFamilyBaire X ℱ nsfHoriz → IsDiagFamilyBaire X (diagPlus ℱ) nsfAll) ∧
    (IsDiagFamilyBaire X ℱ nsfDense → IsDiagFamilyBaire X (diagPlus ℱ) nsfVert) ∧
    (IsDiagFamilyBaire X ℱ nsfDense → IsDiagFamilyBaire X (diagClos ℱ) nsfAll) ∧
    (IsDiagFamilyBaire X (diagPlus ℱ) nsfAll → IsDiagFamilyBaire X (diagPlus ℱ) nsfVert) ∧
    (IsDiagFamilyBaire X (diagPlus ℱ) nsfAll → IsDiagFamilyBaire X (diagIter 2 ℱ) nsfAll) ∧
    (IsDiagFamilyBaire X (diagPlus ℱ) nsfVert → IsDiagFamilyBaire X (diagPlusClos ℱ) nsfAll) ∧
    (IsDiagFamilyBaire X (diagPlus ℱ) nsfVert → IsDiagFamilyBaire X (diagIter 2 ℱ) nsfVert) ∧
    (IsDiagFamilyBaire X (diagClos ℱ) nsfAll → IsDiagFamilyBaire X (diagPlusClos ℱ) nsfAll) ∧
    (IsDiagFamilyBaire X (diagClos ℱ) nsfAll ↔ IsDiagFamilyBaire X (diagClosIter 1 ℱ) nsfAll) ∧
    (IsDiagFamilyBaire X (diagPlusClos ℱ) nsfAll →
      IsDiagFamilyBaire X (diagClosIter 2 ℱ) nsfAll) ∧
    (IsDiagFamilyBaire X (diagClosIter 1 ℱ) nsfAll →
      IsDiagFamilyBaire X (diagClosIter 2 ℱ) nsfAll) ∧
    (IsDiagFamilyBaire X (diagIter 2 ℱ) nsfDense →
      IsDiagFamilyBaire X (diagClosIter 2 ℱ) nsfAll) := by
  refine ⟨fun h ↦ h.mono (le_nsfAll _) (RelFamilyLE.refl _),
    fun h ↦ h.mono nsfHoriz_le_nsfSection (RelFamilyLE.refl _),
    fun h ↦ h.mono (nsfDense_le _) (RelFamilyLE.refl _),
    fun h ↦ h.mono (le_nsfAll _) (RelFamilyLE.refl _),
    fun h ↦ h.mono (nsfDense_le _) (RelFamilyLE.refl _),
    fun h ↦ nsfHoriz_succ_eq_nsfAll ▸ h.diagPlus_succ,
    fun h ↦ h.diagPlus_succ.mono nsfVert_le_nsfDense_succ (RelFamilyLE.refl _),
    fun h ↦ h.diagClos_nsfAll,
    fun h ↦ h.mono (le_nsfAll _) (RelFamilyLE.refl _),
    fun h ↦ h.mono (le_refl _) (relFamilyLE_diagPlus_diagIter_two hℱ),
    fun h ↦ by
      rw [isDiagFamilyBaire_iff_closure_diagWinUnion_eq_univ] at h ⊢
      intro S hS; obtain ⟨R, hR, rfl⟩ := mem_diagVert_iff.mp (diagPlusClos_def ℱ ▸ hS)
      exact eq_univ_of_univ_subset ((h R hR) ▸ closure_mono
        (diagWinUnion_nsfVert_subset_vertClosure_nsfAll R)),
    fun h ↦ h.mono (le_refl _) (relFamilyLE_diagPlus_diagIter_two hℱ),
    fun h ↦ h.mono (le_refl _) (relFamilyLE_diagClos_diagPlusClos ℱ),
    by simp [diagClosIter_one],
    fun h ↦ h.mono (le_refl _) (relFamilyLE_diagPlusClos_diagClosIter_two hℱ),
    fun h ↦ h.mono (le_refl _) (relFamilyLE_diagClosIter_of_le zero_lt_one one_le_two hℱ),
    fun h ↦ h.diagClos_nsfAll.mono (le_refl _)
      (relFamilyLE_diagClos_diagIter_diagClosIter zero_lt_two ℱ)⟩

/-- Diagram 4 implications for ordinals $1 < \alpha < \beta$. -/
theorem diagDiagram4_nonmeager {α β : Ordinal.{u}} (hα : 1 < α) (hαβ : α < β)
    {ℱ : Set (Set (X × X))} (hℱ : ℱ ⊆ semiNbhdDiagSet X) :
    (IsDiagFamilyNonmeager X (diagIter α ℱ) nsfHoriz →
      IsDiagFamilyNonmeager X (diagIter β ℱ) nsfAll) ∧
    (IsDiagFamilyNonmeager X (diagIter α ℱ) nsfDense →
      IsDiagFamilyNonmeager X (diagIter β ℱ) nsfVert) ∧
    (IsDiagFamilyNonmeager X (diagIter α ℱ) nsfDense →
      IsDiagFamilyNonmeager X (diagClosIter α ℱ) nsfAll) ∧
    (IsDiagFamilyNonmeager X (diagClosIter α ℱ) nsfAll →
      IsDiagFamilyNonmeager X (diagClosIter β ℱ) nsfAll) ∧
    (IsDiagFamilyNonmeager X (diagIter β ℱ) nsfDense →
      IsDiagFamilyNonmeager X (diagClosIter β ℱ) nsfAll) :=
  ⟨fun h ↦ (nsfHoriz_succ_eq_nsfAll ▸ h.diagPlus_succ).mono (le_refl _)
      (relFamilyLE_diagPlus_diagIter_iter hα hαβ hℱ),
   fun h ↦ h.diagPlus_succ.mono nsfVert_le_nsfDense_succ
      (relFamilyLE_diagPlus_diagIter_iter hα hαβ hℱ),
   fun h ↦ h.diagClos_nsfAll.mono (le_refl _)
      (relFamilyLE_diagClos_diagIter_diagClosIter (zero_lt_one.trans hα) ℱ),
   fun h ↦ h.mono (le_refl _)
      (relFamilyLE_diagClosIter_of_le (zero_lt_one.trans hα) (le_of_lt hαβ) hℱ),
   fun h ↦ h.diagClos_nsfAll.mono (le_refl _)
      (relFamilyLE_diagClos_diagIter_diagClosIter (zero_lt_one.trans (hα.trans hαβ)) ℱ)⟩

theorem diagDiagram4_baire {α β : Ordinal.{u}} (hα : 1 < α) (hαβ : α < β)
    {ℱ : Set (Set (X × X))} (hℱ : ℱ ⊆ semiNbhdDiagSet X) :
    (IsDiagFamilyBaire X (diagIter α ℱ) nsfHoriz →
      IsDiagFamilyBaire X (diagIter β ℱ) nsfAll) ∧
    (IsDiagFamilyBaire X (diagIter α ℱ) nsfDense →
      IsDiagFamilyBaire X (diagIter β ℱ) nsfVert) ∧
    (IsDiagFamilyBaire X (diagIter α ℱ) nsfDense →
      IsDiagFamilyBaire X (diagClosIter α ℱ) nsfAll) ∧
    (IsDiagFamilyBaire X (diagClosIter α ℱ) nsfAll →
      IsDiagFamilyBaire X (diagClosIter β ℱ) nsfAll) ∧
    (IsDiagFamilyBaire X (diagIter β ℱ) nsfDense →
      IsDiagFamilyBaire X (diagClosIter β ℱ) nsfAll) :=
  ⟨fun h ↦ (nsfHoriz_succ_eq_nsfAll ▸ h.diagPlus_succ).mono (le_refl _)
      (relFamilyLE_diagPlus_diagIter_iter hα hαβ hℱ),
   fun h ↦ h.diagPlus_succ.mono nsfVert_le_nsfDense_succ
      (relFamilyLE_diagPlus_diagIter_iter hα hαβ hℱ),
   fun h ↦ h.diagClos_nsfAll.mono (le_refl _)
      (relFamilyLE_diagClos_diagIter_diagClosIter (zero_lt_one.trans hα) ℱ),
   fun h ↦ h.mono (le_refl _)
      (relFamilyLE_diagClosIter_of_le (zero_lt_one.trans hα) (le_of_lt hαβ) hℱ),
   fun h ↦ h.diagClos_nsfAll.mono (le_refl _)
      (relFamilyLE_diagClos_diagIter_diagClosIter (zero_lt_one.trans (hα.trans hαβ)) ℱ)⟩

private def homeomorphImageHomeomorph {Y : Type u} [TopologicalSpace Y] (f : X ≃ₜ Y)
    (U : Set X) : U ≃ₜ (f '' U : Set Y) where
  toFun u := ⟨f u.1, ⟨u.1, u.2, rfl⟩⟩
  invFun y := ⟨f.symm y.1, by obtain ⟨u, hu, hy⟩ := y.2; simpa [← hy] using hu⟩
  left_inv u := Subtype.ext (f.symm_apply_apply u.1)
  right_inv y := Subtype.ext (f.apply_symm_apply y.1)
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk
    (fun u ↦ ⟨u.1, u.2, rfl⟩)
  continuous_invFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk
    (fun y ↦ by obtain ⟨u, hu, hy⟩ := y.2; simpa [← hy] using hu)

/-- Homeomorphism equivariance of $W(P, \mathfrak{Q})$ and
$\mathrm{Aut}_{\mathcal{P}}(X)$-invariance of $B(\mathcal{P}, \mathfrak{Q})$. -/
theorem image_diagWinUnion_homeomorph {Y : Type u} [TopologicalSpace Y] (f : X ≃ₜ Y)
    (P : Set (X × X)) (𝔔 : NormalSquareFunctor.{u}) :
    f '' diagWinUnion P 𝔔 = diagWinUnion (Prod.map f f '' P) 𝔔 := by
  have hmem : ∀ (U : Set X),
      U ∈ diagWinOpenSet P 𝔔 ↔ f '' U ∈ diagWinOpenSet (Prod.map f f '' P) 𝔔 := by
    intro U; simp only [mem_diagWinOpenSet_iff, f.isOpen_image, image_nonempty]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    let e := homeomorphImageHomeomorph f U
    have himg : Prod.map e e '' diagRestrict P U = diagRestrict (Prod.map f f '' P) (f '' U) := by
      ext ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩; simp only [mem_image, Prod.exists, mem_diagRestrict_iff,
        Prod.map_apply, Prod.mk.injEq]
      exact ⟨fun ⟨a, b, hab, h1, h2⟩ ↦
          ⟨a.1, b.1, hab, Subtype.ext_iff.mp h1, Subtype.ext_iff.mp h2⟩,
        fun ⟨a, b, hab, h1, h2⟩ ↦ ⟨⟨a, by obtain ⟨u, hu, rfl⟩ := hy₁; exact f.injective h1 ▸ hu⟩,
          ⟨b, by obtain ⟨v, hv, rfl⟩ := hy₂; exact f.injective h2 ▸ hv⟩,
          hab, Subtype.ext h1, Subtype.ext h2⟩⟩
    rw [𝔔.map_homeomorph e, mem_image, ← himg]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨S, hS, hSeq⟩ ↦
      (e.injective.prodMap e.injective).image_injective hSeq ▸ hS⟩
  ext y; simp only [mem_image, diagWinUnion, mem_sUnion]
  exact ⟨fun ⟨x, ⟨U, hU, hxU⟩, hxy⟩ ↦ ⟨f '' U, (hmem U).mp hU, x, hxU, hxy⟩,
    fun ⟨V, hV, hyV⟩ ↦ by
      have hVV : f '' (f.symm '' V) = V := by ext z; simp
      exact ⟨f.symm y, ⟨f.symm '' V, (hmem _).mpr (hVV.symm ▸ hV), ⟨y, hyV, rfl⟩⟩,
        f.apply_symm_apply y⟩⟩

theorem image_diagBaireUnion_eq_of_mem_diagAutGroup {ℱ : Set (Set (X × X))}
    {𝔔 : NormalSquareFunctor.{u}} {f : X ≃ₜ X} (hf : f ∈ diagAutGroup ℱ) :
    f '' diagBaireUnion ℱ 𝔔 = diagBaireUnion ℱ 𝔔 := by
  have hsub :
      ∀ {g : X ≃ₜ X}, g ∈ diagAutGroup ℱ → g '' diagBaireUnion ℱ 𝔔 ⊆ diagBaireUnion ℱ 𝔔 := by
    intro g hg _ ⟨x, ⟨V, hV, hxV⟩, hgx⟩
    refine subset_sUnion_of_mem (mem_diagBaireOpenSet_iff.mpr
      ⟨g.isOpen_image.mpr hV.1, hV.2.1.image _, ?_⟩) ⟨x, hxV, hgx⟩
    rw [isDiagFamilyBaire_iff_closure_diagWinUnion_eq_univ]; intro R hR
    obtain ⟨P, hP, rfl⟩ := mem_diagFamilyRestrict_iff.mp hR
    have hgP : Prod.map g.symm g.symm '' P ∈ ℱ := (mem_diagAutGroup_iff.mp hg P hP).2
    have hcl := isDiagFamilyBaire_iff_closure_diagWinUnion_eq_univ.mp hV.2.2
      (diagRestrict (Prod.map g.symm g.symm '' P) V)
      (mem_diagFamilyRestrict_iff.mpr ⟨_, hgP, rfl⟩)
    let e := homeomorphImageHomeomorph g V
    have hrel : Prod.map e e '' diagRestrict (Prod.map g.symm g.symm '' P) V =
        diagRestrict P (g '' V) := by
      ext ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩; simp only [mem_image, Prod.exists, mem_diagRestrict_iff,
        Prod.map_apply, Prod.mk.injEq]
      exact ⟨fun ⟨a, b, ⟨u, v, huv, hgu, hgv⟩, h1, h2⟩ ↦ by
          have hu1 : u = y₁ :=
            (g.apply_symm_apply u).symm.trans ((congrArg g hgu).trans (Subtype.ext_iff.mp h1))
          have hv2 : v = y₂ :=
            (g.apply_symm_apply v).symm.trans ((congrArg g hgv).trans (Subtype.ext_iff.mp h2))
          rwa [← hu1, ← hv2],
        fun hxy ↦
          ⟨⟨g.symm y₁, by obtain ⟨v, hv, hy⟩ := hy₁; rwa [g.symm_apply_eq.mpr hy.symm]⟩,
           ⟨g.symm y₂, by obtain ⟨v, hv, hy⟩ := hy₂; rwa [g.symm_apply_eq.mpr hy.symm]⟩,
           ⟨y₁, y₂, hxy, rfl, rfl⟩,
           Subtype.ext (g.apply_symm_apply y₁), Subtype.ext (g.apply_symm_apply y₂)⟩⟩
    have hwin := image_diagWinUnion_homeomorph e (diagRestrict (Prod.map g.symm g.symm '' P) V) 𝔔
    rw [hrel] at hwin
    rw [← hwin, ← e.image_closure, hcl, image_univ, e.surjective.range_eq]
  refine Subset.antisymm (hsub hf) fun y hy ↦
    ⟨f.symm y, hsub ((diagAutGroup ℱ).inv_mem hf) ⟨y, hy, rfl⟩, f.apply_symm_apply y⟩

/-- In a $\mathcal{P}$-homogeneous space, $B(\mathcal{P}, \mathfrak{Q}) \ne \emptyset$ implies
$X$ is $\Delta(\mathcal{P}; \mathfrak{Q})$-Baire. -/
theorem IsDiagFamilyBaire.of_isDiagHomogeneous_of_diagBaireUnion_nonempty {ℱ : Set (Set (X × X))}
    {𝔔 : NormalSquareFunctor.{u}} (hX : IsDiagHomogeneous X ℱ)
    (hB : (diagBaireUnion ℱ 𝔔).Nonempty) : IsDiagFamilyBaire X ℱ 𝔔 := by
  obtain ⟨x, hxB⟩ := hB
  have huniv : diagBaireUnion ℱ 𝔔 = univ := eq_univ_iff_forall.mpr fun y ↦ by
    obtain ⟨f, hf, rfl⟩ := isDiagHomogeneous_iff.mp hX x y
    exact (image_diagBaireUnion_eq_of_mem_diagAutGroup hf) ▸ ⟨x, hxB, rfl⟩
  rw [isDiagFamilyBaire_iff_closure_diagWinUnion_eq_univ]; intro P hP
  exact eq_univ_of_univ_subset (huniv ▸ diagBaireUnion_subset_closure_diagWinUnion hP)

/-- For a partible family $\mathcal{P}$, $X$ is $\Delta(\mathcal{P}; \mathfrak{Q})$-nonmeager
iff $B(\mathcal{P}, \mathfrak{Q}) \ne \emptyset$. -/
theorem isDiagFamilyNonmeager_iff_diagBaireUnion_nonempty_of_isPartibleDiagFamily
    {ℱ : Set (Set (X × X))} (hℱ : IsPartibleDiagFamily ℱ) (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagFamilyNonmeager X ℱ 𝔔 ↔ (diagBaireUnion ℱ 𝔔).Nonempty := by
  refine ⟨fun hnm ↦ by_contra fun hBempty ↦ ?_, fun ⟨x, V, hV, hxV⟩ ↦ ?_⟩
  · rw [not_nonempty_iff_eq_empty] at hBempty
    let ν : Set (Set X) :=
      {V : Set X | IsOpen V ∧ V.Nonempty ∧ ¬ IsDiagFamilyNonmeager V (diagFamilyRestrict ℱ V) 𝔔}
    have hpibase : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ V ∈ ν, V ⊆ U := by
      intro U hUo hUne
      have hnotB : ¬ IsDiagFamilyBaire U (diagFamilyRestrict ℱ U) 𝔔 := fun hBU ↦
        Set.eq_empty_iff_forall_notMem.mp hBempty hUne.some
          (subset_sUnion_of_mem (mem_diagBaireOpenSet_iff.mpr ⟨hUo, hUne, hBU⟩) hUne.some_mem)
      rw [isDiagFamilyBaire_iff_forall_isOpen_nonempty_isDiagFamilyNonmeager] at hnotB
      push Not at hnotB; obtain ⟨W₀, hW₀o, hW₀ne, hW₀nnm⟩ := hnotB
      let W : Set X := Subtype.val '' W₀
      refine ⟨W, ⟨hUo.isOpenEmbedding_subtypeVal.isOpenMap W₀ hW₀o, hW₀ne.image _,
        fun hnmW ↦ hW₀nnm ?_⟩, Subtype.coe_image_subset U W₀⟩
      rw [isDiagFamilyNonmeager_iff_diagWinUnion_nonempty] at hnmW ⊢
      intro R hR; obtain ⟨_, hP', rfl⟩ := mem_diagFamilyRestrict_iff.mp hR
      obtain ⟨P, hP, rfl⟩ := mem_diagFamilyRestrict_iff.mp hP'
      obtain ⟨w, hw⟩ := hnmW (diagRestrict P W) (mem_diagFamilyRestrict_iff.mpr ⟨P, hP, rfl⟩)
      let e := homeomorphImageSubtypeVal W₀
      have himg := image_diagWinUnion_homeomorph e (diagRestrict (diagRestrict P U) W₀) 𝔔
      have hrel : Prod.map e e '' diagRestrict (diagRestrict P U) W₀ = diagRestrict P W := by
        ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; simp only [mem_image, Prod.exists, mem_diagRestrict_iff,
          Prod.map_apply, Prod.mk.injEq]
        exact ⟨fun ⟨u, v, huv, h1, h2⟩ ↦ by
            have ha' : u.1.1 = a := congrArg (fun z : W ↦ z.1) h1
            have hb' : v.1.1 = b := congrArg (fun z : W ↦ z.1) h2
            rwa [← ha', ← hb'],
          fun hab ↦ ⟨⟨⟨a, mem_of_mem_image_subtypeVal ha⟩, mk_mem_of_mem_image_subtypeVal ha⟩,
            ⟨⟨b, mem_of_mem_image_subtypeVal hb⟩, mk_mem_of_mem_image_subtypeVal hb⟩,
            hab, Subtype.ext rfl, Subtype.ext rfl⟩⟩
      rw [hrel] at himg
      have hw' : (⟨w.1, w.2⟩ : W) ∈ diagWinUnion (diagRestrict P W) 𝔔 := hw
      rw [← himg] at hw'
      obtain ⟨u, hu, _⟩ := hw'
      exact ⟨u, hu⟩
    let ℭ : Set (Set (Set X)) := {c : Set (Set X) | c ⊆ ν ∧ c.PairwiseDisjoint id}
    obtain ⟨γ, hγm⟩ := zorn_subset ℭ fun K hK hchain ↦ ⟨⋃₀ K,
      ⟨sUnion_subset fun c hc ↦ (hK hc).1, fun V ⟨c₁, hc₁, hVc₁⟩ W ⟨c₂, hc₂, hWc₂⟩ hne ↦ by
        rcases hchain.total hc₁ hc₂ with h12 | h21
        · exact (hK hc₂).2 (h12 hVc₁) hWc₂ hne
        · exact (hK hc₁).2 hVc₁ (h21 hWc₂) hne⟩, fun _ hc ↦ subset_sUnion_of_mem hc⟩
    obtain ⟨hγν, hγdisj⟩ := hγm.prop
    have hγdense : closure (⋃₀ γ) = univ := eq_univ_iff_forall.mpr fun x ↦ by_contra fun hxnc ↦ by
      obtain ⟨V₀, hV₀ν, hV₀sub⟩ :=
        hpibase (closure (⋃₀ γ))ᶜ isClosed_closure.isOpen_compl ⟨x, hxnc⟩
      have hdisj₀ : Disjoint V₀ (⋃₀ γ) :=
        disjoint_left.mpr fun y hyV₀ hyUγ ↦ hV₀sub hyV₀ (subset_closure hyUγ)
      have hγins : insert V₀ γ ∈ ℭ := ⟨insert_subset hV₀ν hγν,
        hγdisj.insert fun W hW _ ↦ hdisj₀.mono_right (subset_sUnion_of_mem hW)⟩
      obtain ⟨y, hy⟩ := hV₀ν.2.1
      exact hdisj₀.le_bot ⟨hy, subset_sUnion_of_mem
        (hγm.eq_of_subset hγins (subset_insert V₀ γ) ▸ mem_insert V₀ γ) hy⟩
    have hPV : ∀ V : γ, ∃ P ∈ ℱ, diagWinUnion (diagRestrict P V.1) 𝔔 = ∅ := by
      intro V; have hnnm := (hγν V.2).2.2
      rw [isDiagFamilyNonmeager_iff_diagWinUnion_nonempty] at hnnm; push Not at hnnm
      obtain ⟨_, hP', hPempty⟩ := hnnm; obtain ⟨P, hP, rfl⟩ := mem_diagFamilyRestrict_iff.mp hP'
      exact ⟨P, hP, hPempty⟩
    choose PV hPVmem hPVempty using hPV
    obtain ⟨P, hP, W, hW⟩ := isPartibleDiagFamily_iff.mp hℱ (fun V : γ ↦ V.1) PV
      (fun V ↦ ⟨(hγν V.2).1, (hγν V.2).2.1⟩)
      (fun V₁ V₂ hne ↦ hγdisj V₁.2 V₂.2 (Subtype.coe_ne_coe.mpr hne))
      hPVmem
    have hWPempty : ∀ V : γ, (diagWinUnion P 𝔔 ∩ W V).Nonempty → False := by
      rintro V ⟨x, hxWP, hxWV⟩; obtain ⟨O, hO, hxO⟩ := hxWP
      have hOW := diagWinOpenSet_inter_mem (hW V).1 hO ⟨x, hxWV, hxO⟩
      have hsub : diagRestrict P (W V ∩ O) ⊆ diagRestrict (PV V) (W V ∩ O) := by
        rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
        exact mem_diagRestrict_iff.mpr (mem_diagSlice_iff.mp
          ((hW V).2.2.2.2.2 a ha.1 (mem_diagSlice_iff.mpr (mem_diagRestrict_iff.mp hab))))
      have hPVOW : W V ∩ O ∈ diagWinOpenSet (PV V) 𝔔 :=
        mem_diagWinOpenSet_iff.mpr ⟨hOW.1, hOW.2.1, 𝔔.upward_closed hOW.2.2 hsub⟩
      have hxWPV : x ∈ diagWinUnion (PV V) 𝔔 ∩ V.1 :=
        ⟨subset_sUnion_of_mem hPVOW ⟨hxWV, hxO⟩, (hW V).2.2.1 hxWV⟩
      rw [diagWinUnion_inter_eq (PV V) 𝔔 (hγν V.2).1, hPVempty V, image_empty] at hxWPV
      exact hxWPV
    have hWdense : closure (⋃ V : γ, W V) = univ := eq_univ_of_univ_subset (hγdense ▸
      isClosed_closure.closure_subset_iff.mpr (sUnion_subset fun V hV ↦
        ((hW ⟨V, hV⟩).2.2.2.1).trans (closure_mono (subset_iUnion W ⟨V, hV⟩))))
    obtain ⟨x, hxWP⟩ := isDiagFamilyNonmeager_iff_diagWinUnion_nonempty.mp hnm P hP
    obtain ⟨y, hyWP, hyW⟩ :=
      mem_closure_iff.mp (hWdense ▸ mem_univ x) (diagWinUnion P 𝔔) (isOpen_diagWinUnion P 𝔔) hxWP
    obtain ⟨V, hyWV⟩ := mem_iUnion.mp (show y ∈ ⋃ V : γ, W V from hyW)
    exact hWPempty V ⟨y, hyWP, hyWV⟩
  · have : Nonempty V := ⟨⟨x, hxV⟩⟩
    exact hV.2.2.to_isDiagFamilyNonmeager.of_isOpen_nonempty hV.1

/-- For a partible family $\mathcal{P}$ on a $\mathcal{P}$-homogeneous nonempty space,
$\Delta(\mathcal{P}; \mathfrak{Q})$-Baire and $\Delta(\mathcal{P}; \mathfrak{Q})$-nonmeager
coincide. -/
theorem isDiagFamilyBaire_iff_isDiagFamilyNonmeager_of_isPartibleDiagFamily [Nonempty X]
    {ℱ : Set (Set (X × X))} (hℱ : IsPartibleDiagFamily ℱ) (hX : IsDiagHomogeneous X ℱ)
    (𝔔 : NormalSquareFunctor.{u}) :
    IsDiagFamilyBaire X ℱ 𝔔 ↔ IsDiagFamilyNonmeager X ℱ 𝔔 :=
  ⟨fun h ↦ h.to_isDiagFamilyNonmeager,
   fun h ↦ IsDiagFamilyBaire.of_isDiagHomogeneous_of_diagBaireUnion_nonempty hX
      ((isDiagFamilyNonmeager_iff_diagBaireUnion_nonempty_of_isPartibleDiagFamily hℱ 𝔔).mp h)⟩

/-- If $Y \subseteq X$ is dense and $U \subseteq X$ is open, then $U \cap Y$ is dense in $U$. -/
theorem dense_inter_isOpen_subtype {Y U : Set X} (hY : Dense Y) (hU : IsOpen U) :
    Dense ((Subtype.val : U → X) ⁻¹' Y) := by
  refine dense_iff_closure_eq.mpr
    (eq_univ_iff_forall.mpr fun u ↦ mem_closure_iff.mpr fun W hWo huW ↦ ?_)
  obtain ⟨y, hyW, hyY⟩ := mem_closure_iff.mp (hY u.1) (Subtype.val '' W)
    (hU.isOpenEmbedding_subtypeVal.isOpenMap W hWo) ⟨u, huW, rfl⟩
  obtain ⟨w, hwW, rfl⟩ := hyW
  exact ⟨w, hwW, hyY⟩

/-- Lifting a nonempty open witness `(P|_Y)|_{V₀} ∈ 𝔔(V₀)` on a subspace $Y \subseteq X$ to an
open subset $U \subseteq X$ with `(P|_U)|_{U ∩ Y} ∈ 𝔔(U ∩ Y)`. -/
theorem exists_isOpen_nonempty_diagRestrict_mem_of_dense {Y : Set X}
    {P : Set (X × X)} {𝔔 : NormalSquareFunctor.{u}}
    (h : ∃ V₀ : Set Y, IsOpen V₀ ∧ V₀.Nonempty ∧
      diagRestrict (diagRestrict P Y) V₀ ∈ 𝔔.functor V₀) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      diagRestrict (diagRestrict P U) ((Subtype.val : U → X) ⁻¹' Y) ∈
        𝔔.functor ((Subtype.val : U → X) ⁻¹' Y) := by
  obtain ⟨V₀, hV₀o, ⟨y₀, hy₀V₀⟩, hPV₀⟩ := h
  obtain ⟨U, hUo, hUV₀⟩ := isOpen_induced_iff.mp hV₀o
  let e : V₀ ≃ₜ ((Subtype.val : U → X) ⁻¹' Y : Set U) :=
    { toFun := fun v ↦ ⟨⟨v.1.1, (Set.ext_iff.mp hUV₀ v.1).mpr v.2⟩, v.1.2⟩
      invFun := fun u ↦ ⟨⟨u.1.1, u.2⟩, (Set.ext_iff.mp hUV₀ ⟨u.1.1, u.2⟩).mp u.1.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have hrel : Prod.map e e '' diagRestrict (diagRestrict P Y) V₀ =
      diagRestrict (diagRestrict P U) ((Subtype.val : U → X) ⁻¹' Y) := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; simp only [mem_image, Prod.exists, mem_diagRestrict_iff,
      Prod.map_apply, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, huv, h1, h2⟩ ↦
        (Subtype.ext_iff.mp (Subtype.ext_iff.mp h1)) ▸
        (Subtype.ext_iff.mp (Subtype.ext_iff.mp h2)) ▸ huv,
      fun hab ↦ ⟨⟨⟨a.1, ha⟩, (Set.ext_iff.mp hUV₀ ⟨a.1, ha⟩).mp a.2⟩,
        ⟨⟨b.1, hb⟩, (Set.ext_iff.mp hUV₀ ⟨b.1, hb⟩).mp b.2⟩,
        hab, Subtype.ext (Subtype.ext rfl), Subtype.ext (Subtype.ext rfl)⟩⟩
  refine ⟨U, hUo, ⟨y₀.1, (Set.ext_iff.mp hUV₀ y₀).mpr hy₀V₀⟩, ?_⟩
  rw [𝔔.map_homeomorph e, mem_image, ← hrel]; exact ⟨_, hPV₀, rfl⟩

/-- Dense subspace permanence for $\Delta(\mathcal{P}; \mathfrak{Q}_d)$ and
$\Delta(\mathsf{P}^v(\mathcal{P}); \mathfrak{Q}_s)$. -/
theorem IsDiagFamilyNonmeager.of_dense_nsfDense {ℱ : Set (Set (X × X))} {Y : Set X}
    (hY : Dense Y) (h : IsDiagFamilyNonmeager Y (diagFamilyRestrict ℱ Y) nsfDense.{u}) :
    IsDiagFamilyNonmeager X ℱ nsfDense.{u} := by
  intro P hP
  obtain ⟨U, hUo, hUne, hres⟩ :=
    exists_isOpen_nonempty_diagRestrict_mem_of_dense
      (h (diagRestrict P Y) (mem_diagFamilyRestrict_iff.mpr ⟨P, hP, rfl⟩))
  have hYU : Dense ((Subtype.val : U → X) ⁻¹' Y) := dense_inter_isOpen_subtype hY hUo
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩ := (mem_nsfDense_iff.mp hres).1
  refine ⟨U, hUo, hUne, mem_nsfDense_iff.mpr
    ⟨⟨(a, b), mem_diagRestrict_iff.mp hab⟩, eq_univ_of_univ_subset fun p _ ↦ ?_⟩⟩
  have hsub : Prod.map Subtype.val Subtype.val ''
      diagRestrict (diagRestrict P U) ((Subtype.val : U → X) ⁻¹' Y) ⊆ diagRestrict P U := by
    rintro _ ⟨⟨u, v⟩, huv, rfl⟩; exact mem_diagRestrict_iff.mp huv
  refine closure_mono hsub (mem_closure_iff.mpr fun O hOo hpO ↦ ?_)
  obtain ⟨q, hqO, hq1, hq2⟩ := mem_closure_iff.mp ((hYU.prod hYU) p) O hOo hpO
  obtain ⟨w, hwO, hwP⟩ := mem_closure_iff.mp ((mem_nsfDense_iff.mp hres).2 ▸ mem_univ
    ((⟨q.1, hq1⟩ : (Subtype.val : U → X) ⁻¹' Y), (⟨q.2, hq2⟩ : (Subtype.val : U → X) ⁻¹' Y)))
    ((Prod.map Subtype.val Subtype.val) ⁻¹' O)
    (hOo.preimage (continuous_subtype_val.prodMap continuous_subtype_val)) hqO
  exact ⟨Prod.map Subtype.val Subtype.val w, hwO, ⟨w, hwP, rfl⟩⟩

theorem IsDiagFamilyNonmeager.of_dense_nsfSection {ℱ : Set (Set (X × X))} {Y : Set X}
    (hY : Dense Y) (h : IsDiagFamilyNonmeager Y (diagFamilyRestrict ℱ Y) nsfSection.{u}) :
    IsDiagFamilyNonmeager X (diagVert ℱ) nsfSection.{u} := by
  intro R hR; obtain ⟨P, hP, rfl⟩ := mem_diagVert_iff.mp hR
  obtain ⟨U, hUo, hUne, hres⟩ :=
    exists_isOpen_nonempty_diagRestrict_mem_of_dense
      (h (diagRestrict P Y) (mem_diagFamilyRestrict_iff.mpr ⟨P, hP, rfl⟩))
  have hYU : Dense ((Subtype.val : U → X) ⁻¹' Y) := dense_inter_isOpen_subtype hY hUo
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩ := (mem_nsfSection_iff.mp hres).1
  obtain ⟨M₀, hM₀, hM₀prod⟩ := (mem_nsfSection_iff.mp hres).2
  refine ⟨U, hUo, hUne, mem_nsfSection_iff.mpr
    ⟨⟨(a, b), mem_diagRestrict_iff.mpr
        (subset_vertClosure P (mem_diagRestrict_iff.mp (mem_diagRestrict_iff.mp hab)))⟩,
      Subtype.val '' M₀,
      (hYU.denseRange_val.dense_image continuous_subtype_val
        (dense_iff_closure_eq.mpr hM₀)).closure_eq, ?_⟩⟩
  rintro ⟨m, v⟩ ⟨⟨m₀, hm₀, rfl⟩, _⟩
  refine mem_diagRestrict_iff.mpr (mem_vertClosure_iff.mpr
    (mem_closure_iff.mpr fun O hOo hvO ↦ ?_))
  obtain ⟨w, hwW, hwY⟩ := mem_closure_iff.mp (hYU v) (Subtype.val ⁻¹' O)
    (hOo.preimage continuous_subtype_val) hvO
  have hmw : (m₀.1.1, w.1) ∈ P := mem_diagRestrict_iff.mp (mem_diagRestrict_iff.mp
    (hM₀prod (mk_mem_prod hm₀ (mem_univ (⟨w, hwY⟩ : (Subtype.val : U → X) ⁻¹' Y)))))
  exact ⟨w.1, hwW, mem_diagSlice_iff.mpr hmw⟩

end FamilyOps
end DiagonalBaireFamilies
end TopologicalSpace
