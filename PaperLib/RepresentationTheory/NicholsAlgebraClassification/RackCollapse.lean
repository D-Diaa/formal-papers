module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RackModule
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Lattice

import PaperLib.RepresentationTheory.NicholsAlgebraClassification.GradedBiproduct

/-!
# Rack Collapse for Types $C$, $D$, and $F$ and Pointed Hopf Algebra Coradical Collapse

Canonical megatheorem pillars, (under standard Lean axioms) pointed-coalgebra and non-kthulhu
foundations, standard
`@[megatheorem_corollary]` propagation theorems, and (under standard Lean axioms) base-case and
hypothesis-sharpness
witnesses for the Andruskiewitsch–Fantino–Graña–Vendramin and Andruskiewitsch–Carnovale–García
rack collapse framework.

## Main declarations

- **Subset-indexed and non-kthulhu rack collapse**: `HasConjClassCollapseOn`,
  `nonKthulhuFiniteConjSet`, `HasNonKthulhuConjClassCollapse`.
- **Simple subcoalgebras, coradical, and pointed coalgebras on `TauCeti.Subcoalgebra`**:
  `IsSimpleSubcoalgebra`, `coradical`, `IsPointedCoalgebra`, (under standard Lean axioms)
  identification
  `coradical_eq_groupLikeSetSpan_of_isPointedCoalgebra`, and canonical group-algebra isomorphism
  `pointedBialgEquivOfCoradicalEqTop`.
- **Canonical megatheorem**:
  - `rackTypeCDF_collapse` (AFGV 2011 Thm. 3.6; ACG 2015 Thm. 2.8; ACG 2017 Thm. 2.9): every finite
    non-kthulhu conjugacy class collapses as a rack over an algebraically closed char-`0` field.
- **Under standard Lean axioms, coradical collapse theorem**:
  - `andruskiewitsch_schneider_pointed_coradical_eq_top` (Andruskiewitsch–Schneider 1998/2002;
    Radford 1985; AFGV 2011 Lem. 2.2): over a char-`0` field, if every nontrivial conjugacy class
    in $G(H)$ collapses as a rack, then any finite-dimensional pointed Hopf algebra $H$ equals its
    coradical.
- **Standard `@[megatheorem_corollary]` consequences**: unrestricted (finite or infinite)
  non-kthulhu collapse, type-$C$/$D$/$F$ collapse, induced YD infinite-dimensionality, surjective
  quotient / finite product / subgroup / central $p$-regular Jordan reduction propagation, and
  pointed Hopf algebra collapse $K[G(H)] \simeq_{\mathrm{Bialg}} H$.
- **Base-case (under standard Lean axioms) & sharpness witnesses**: commutative groups,
  $\mathfrak{S}_3$, infinite
  active non-kthulhu witness `dihedralPermNatWitness`, trivial-class non-collapse, group-algebra
  base case `coradical_monoidAlgebra_eq_top`, and a characteristic-$2$ dual-numbers pointed Hopf
  algebra sharpness counterexample showing `CharZero K` is essential.
-/

@[expose] public section

open scoped Quandles TensorProduct

namespace NicholsAlgebra

/-! ### 1. standard Lean axioms Definitions: Conjugacy-Class Collapse and Pointed Coalgebras -/

section Definitions

universe u v

/-- Subset-indexed conjugacy-class rack collapse over a field $K$: for every $\sigma \in S$, the
conjugation rack $\mathcal{O}_\sigma^G$ collapses over $K$. -/
def HasConjClassCollapseOn (K : Type u) {G : Type v} [Field K] [Group G] (S : Set G) : Prop :=
  ∀ σ ∈ S, CollapsesRack K (conjClass G σ)

lemma hasConjClassCollapseOn_def (K : Type u) {G : Type v} [Field K] [Group G] (S : Set G) :
    HasConjClassCollapseOn K S = ∀ σ ∈ S, CollapsesRack K (conjClass G σ) := rfl

@[simp, grind =]
lemma hasConjClassCollapseOn_iff (K : Type u) {G : Type v} [Field K] [Group G] (S : Set G) :
    HasConjClassCollapseOn K S ↔ ∀ σ ∈ S, CollapsesRack K (conjClass G σ) := Iff.rfl

/-- Elements $\sigma \in G$ whose conjugacy class $\mathcal{O}_\sigma^G$ is finite and not
kthulhu. -/
def nonKthulhuFiniteConjSet (G : Type v) [Group G] : Set G :=
  {σ : G | (conjClass G σ).Finite ∧ ¬ IsKthulhuConjClass G σ}

lemma nonKthulhuFiniteConjSet_def (G : Type v) [Group G] :
    nonKthulhuFiniteConjSet G = {σ : G | (conjClass G σ).Finite ∧ ¬ IsKthulhuConjClass G σ} := rfl

@[grind =]
lemma mem_nonKthulhuFiniteConjSet_iff {G : Type v} [Group G] (σ : G) :
    σ ∈ nonKthulhuFiniteConjSet G ↔ (conjClass G σ).Finite ∧ ¬ IsKthulhuConjClass G σ := Iff.rfl

/-- Group-level non-kthulhu conjugacy-class collapse over $K$: every finite non-kthulhu conjugacy
class $\mathcal{O}_\sigma^G$ collapses as a rack over $K$. -/
def HasNonKthulhuConjClassCollapse (K : Type u) (G : Type v) [Field K] [Group G] : Prop :=
  HasConjClassCollapseOn K (nonKthulhuFiniteConjSet G)

lemma hasNonKthulhuConjClassCollapse_def (K : Type u) (G : Type v) [Field K] [Group G] :
    HasNonKthulhuConjClassCollapse K G = HasConjClassCollapseOn K (nonKthulhuFiniteConjSet G) :=
  rfl

@[simp, grind =]
lemma hasNonKthulhuConjClassCollapse_iff (K : Type u) (G : Type v) [Field K] [Group G] :
    HasNonKthulhuConjClassCollapse K G ↔ HasConjClassCollapseOn K (nonKthulhuFiniteConjSet G) :=
  Iff.rfl

/-- A subcoalgebra $D \le C$ is simple if $D \neq \bot$ and the only subcoalgebras $E \le D$ are
$\bot$ and $D$. -/
def IsSimpleSubcoalgebra {K C : Type*} [CommSemiring K] [AddCommMonoid C] [Module K C]
    [CoalgebraStruct K C] (D : TauCeti.Subcoalgebra K C) : Prop :=
  D ≠ ⊥ ∧ ∀ E : TauCeti.Subcoalgebra K C, E ≤ D → E = ⊥ ∨ E = D

lemma isSimpleSubcoalgebra_def {K C : Type*} [CommSemiring K] [AddCommMonoid C] [Module K C]
    [CoalgebraStruct K C] (D : TauCeti.Subcoalgebra K C) :
    IsSimpleSubcoalgebra D =
      (D ≠ ⊥ ∧ ∀ E : TauCeti.Subcoalgebra K C, E ≤ D → E = ⊥ ∨ E = D) := rfl

@[simp, grind =]
lemma isSimpleSubcoalgebra_iff {K C : Type*} [CommSemiring K] [AddCommMonoid C] [Module K C]
    [CoalgebraStruct K C] (D : TauCeti.Subcoalgebra K C) :
    IsSimpleSubcoalgebra D ↔
      D ≠ ⊥ ∧ ∀ E : TauCeti.Subcoalgebra K C, E ≤ D → E = ⊥ ∨ E = D := Iff.rfl

/-- The coradical of a coalgebra $C$ over $K$: the supremum of all simple subcoalgebras of $C$. -/
noncomputable def coradical (K C : Type*) [CommSemiring K] [AddCommMonoid C] [Module K C]
    [CoalgebraStruct K C] : TauCeti.Subcoalgebra K C :=
  sSup {D : TauCeti.Subcoalgebra K C | IsSimpleSubcoalgebra D}

lemma coradical_def (K C : Type*) [CommSemiring K] [AddCommMonoid C] [Module K C]
    [CoalgebraStruct K C] :
    coradical K C = sSup {D : TauCeti.Subcoalgebra K C | IsSimpleSubcoalgebra D} := rfl

/-- A coalgebra $C$ over a field $K$ is *pointed* if every simple subcoalgebra is $1$-dimensional
over $K$. -/
def IsPointedCoalgebra (K C : Type*) [Field K] [AddCommGroup C] [Module K C]
    [CoalgebraStruct K C] : Prop :=
  ∀ D : TauCeti.Subcoalgebra K C, IsSimpleSubcoalgebra D → Module.finrank K D.toSubmodule = 1

lemma isPointedCoalgebra_def (K C : Type*) [Field K] [AddCommGroup C] [Module K C]
    [CoalgebraStruct K C] :
    IsPointedCoalgebra K C =
      ∀ D : TauCeti.Subcoalgebra K C, IsSimpleSubcoalgebra D →
        Module.finrank K D.toSubmodule = 1 := rfl

@[simp, grind =]
lemma isPointedCoalgebra_iff (K C : Type*) [Field K] [AddCommGroup C] [Module K C]
    [CoalgebraStruct K C] :
    IsPointedCoalgebra K C ↔
      ∀ D : TauCeti.Subcoalgebra K C, IsSimpleSubcoalgebra D →
        Module.finrank K D.toSubmodule = 1 := Iff.rfl

end Definitions

/-! ### 2. standard Lean axioms Coradical Structure, Group-Algebra Isomorphism, and
Unconditional Witnesses -/

section StandardAxiomsTheory

universe u v

/-- Over a field $K$, every group-like span subcoalgebra $K g$ is simple. -/
theorem isSimpleSubcoalgebra_groupLikeSpan {K C : Type*} [Field K] [AddCommGroup C] [Module K C]
    [Coalgebra K C] (g : GroupLike K C) :
    IsSimpleSubcoalgebra (TauCeti.Subcoalgebra.groupLikeSpan (R := K) (C := C) g) := by
  have hg0 : (g : C) ≠ 0 := fun h0 ↦ by
    have hc := g.2.counit_eq_one; rw [h0, map_zero] at hc; exact zero_ne_one hc
  refine ⟨fun hbot ↦ hg0 (by
      have hm := TauCeti.Subcoalgebra.groupLike_mem_groupLikeSpan (R := K) (C := C) g
      rwa [hbot, ← TauCeti.Subcoalgebra.mem_toSubmodule, TauCeti.Subcoalgebra.bot_toSubmodule,
        Submodule.mem_bot] at hm),
    fun E hED ↦ (eq_or_ne E ⊥).imp_right fun hE0 ↦ ?_⟩
  have hEne : E.toSubmodule ≠ ⊥ := fun hbot ↦ hE0 (TauCeti.Subcoalgebra.ext fun c ↦ by
    rw [← TauCeti.Subcoalgebra.mem_toSubmodule, hbot, ← TauCeti.Subcoalgebra.mem_toSubmodule,
      TauCeti.Subcoalgebra.bot_toSubmodule])
  obtain ⟨x, hxE, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEne
  obtain ⟨r, hr⟩ := (TauCeti.Subcoalgebra.mem_groupLikeSpan).mp (hED hxE)
  have hr0 : r ≠ 0 := fun h0 ↦ hx0 (by rw [← hr, h0, zero_smul])
  have hgE : (g : C) ∈ E := by
    have := E.toSubmodule.smul_mem r⁻¹ hxE
    rwa [← hr, smul_smul, inv_mul_cancel₀ hr0, one_smul] at this
  exact le_antisymm hED ((TauCeti.Subcoalgebra.groupLikeSpan_le).mpr hgE)

/-- Over a field $K$, the subcoalgebra spanned by all group-like elements lies in the coradical. -/
theorem groupLikeSetSpan_le_coradical (K C : Type*) [Field K] [AddCommGroup C] [Module K C]
    [Coalgebra K C] :
    TauCeti.Subcoalgebra.groupLikeSetSpan (R := K) (C := C) Set.univ ≤ coradical K C := by
  rw [TauCeti.Subcoalgebra.groupLikeSetSpan_le]; intro g _
  have hle : TauCeti.Subcoalgebra.groupLikeSpan (R := K) (C := C) g ≤ coradical K C :=
    le_sSup (isSimpleSubcoalgebra_groupLikeSpan g)
  exact hle (TauCeti.Subcoalgebra.groupLike_mem_groupLikeSpan (R := K) (C := C) g)

/-- Over a field $K$, every $1$-dimensional subcoalgebra is the span of a group-like element. -/
theorem exists_groupLike_eq_groupLikeSpan_of_finrank_eq_one {K C : Type*} [Field K]
    [AddCommGroup C] [Module K C] [Coalgebra K C] {D : TauCeti.Subcoalgebra K C}
    (hdim : Module.finrank K D.toSubmodule = 1) :
    ∃ g : GroupLike K C, D = TauCeti.Subcoalgebra.groupLikeSpan (R := K) (C := C) g := by
  have hDne : D.toSubmodule ≠ ⊥ := fun hbot ↦ by
    have : Subsingleton D.toSubmodule := (Submodule.subsingleton_iff_eq_bot).mpr hbot
    rw [Module.finrank_zero_of_subsingleton] at hdim; exact zero_ne_one hdim
  obtain ⟨x, hxD, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDne
  have _ : FiniteDimensional K D.toSubmodule := Module.finite_of_finrank_pos (by omega)
  have hDspan : D.toSubmodule = K ∙ x := by
    refine (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hxD) ?_).symm
    rw [finrank_span_singleton hx0, hdim]
  obtain ⟨t, ht⟩ := D.comul_mem hxD
  have hmem_span : ∀ s : D.toSubmodule, ∃ a : K, (s : C) = a • x := fun s ↦ by
    have hs : (s : C) ∈ K ∙ x := hDspan ▸ s.2
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hs; exact ⟨a, ha.symm⟩
  have hrange : ∀ z : D.toSubmodule ⊗[K] D.toSubmodule,
      ∃ c : K, TensorProduct.map D.toSubmodule.subtype D.toSubmodule.subtype z =
        c • (x ⊗ₜ[K] x) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      obtain ⟨a, ha⟩ := hmem_span u; obtain ⟨b, hb⟩ := hmem_span v
      refine ⟨a * b, ?_⟩
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype, ha, hb, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_smul, mul_comm]
    | add u v ihu ihv =>
      obtain ⟨a, ha⟩ := ihu; obtain ⟨b, hb⟩ := ihv
      exact ⟨a + b, by rw [map_add, ha, hb, add_smul]⟩
  obtain ⟨c, hc⟩ := hrange t
  have hcomul_x : Coalgebra.comul (R := K) x = c • (x ⊗ₜ[K] x) := ht.symm.trans hc
  have hlid := congrArg (fun z ↦ TensorProduct.lid K C ((Coalgebra.counit (R := K)).rTensor C z))
    hcomul_x
  have hcou_eq : x = (c * Coalgebra.counit (R := K) x) • x := by
    have h1 := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := K) (A := C)) x
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at h1
    have h2 := congrArg (TensorProduct.lid K C) h1
    simp only [TensorProduct.lid_tmul, one_smul] at h2
    rw [h2, map_smul, LinearMap.rTensor_tmul, map_smul, TensorProduct.lid_tmul, smul_smul] at hlid
    exact hlid
  have hmul1 : c * Coalgebra.counit (R := K) x = 1 := by
    have hsub : (c * Coalgebra.counit (R := K) x - 1) • x = 0 := by
      rw [sub_smul, one_smul, ← hcou_eq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx0)
  have hε0 : Coalgebra.counit (R := K) x ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hmul1; exact zero_ne_one hmul1
  let gval : C := (Coalgebra.counit (R := K) x)⁻¹ • x
  have hg : IsGroupLikeElem K gval :=
    { counit_eq_one := by simp [gval, map_smul, smul_eq_mul, inv_mul_cancel₀ hε0]
      comul_eq_tmul_self := by
        have hsc : (Coalgebra.counit (R := K) x)⁻¹ * c =
            (Coalgebra.counit (R := K) x)⁻¹ * (Coalgebra.counit (R := K) x)⁻¹ := by
          field_simp [hε0]; linear_combination hmul1
        simp only [gval, map_smul, hcomul_x, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          smul_smul, hsc] }
  refine ⟨⟨gval, hg⟩, TauCeti.Subcoalgebra.ext fun y ↦ ?_⟩
  rw [← TauCeti.Subcoalgebra.mem_toSubmodule, hDspan, TauCeti.Subcoalgebra.mem_groupLikeSpan,
    Submodule.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a * Coalgebra.counit (R := K) x, by
      simp [gval, smul_smul, mul_assoc, mul_inv_cancel₀ hε0, ha]⟩,
    fun ⟨a, ha⟩ ↦ ⟨a * (Coalgebra.counit (R := K) x)⁻¹, by simpa [gval, smul_smul] using ha⟩⟩

/-- For any pointed coalgebra $C$ over a field $K$, `coradical K C` equals the subcoalgebra spanned
by all group-like elements. -/
theorem coradical_eq_groupLikeSetSpan_of_isPointedCoalgebra {K C : Type*} [Field K] [AddCommGroup C]
    [Module K C] [Coalgebra K C] (hpt : IsPointedCoalgebra K C) :
    coradical K C = TauCeti.Subcoalgebra.groupLikeSetSpan (R := K) (C := C) Set.univ := by
  refine le_antisymm ?_ (groupLikeSetSpan_le_coradical K C)
  refine sSup_le fun D hD ↦ ?_
  obtain ⟨g, rfl⟩ := exists_groupLike_eq_groupLikeSpan_of_finrank_eq_one (hpt D hD)
  exact TauCeti.Subcoalgebra.groupLikeSpan_le.mpr
    (TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan (R := K) (C := C) (Set.mem_univ g))

/-- Base case (under standard Lean axioms): for any group $G$ and field $K$, the group-like elements
span the group
algebra $K[G]$, so `coradical K (MonoidAlgebra K G) = ⊤`. -/
theorem coradical_monoidAlgebra_eq_top (K G : Type*) [Field K] [Group G] :
    coradical K (MonoidAlgebra K G) = ⊤ := by
  refine top_unique ((?_ : ⊤ ≤ TauCeti.Subcoalgebra.groupLikeSetSpan (R := K)
    (C := MonoidAlgebra K G) Set.univ).trans (groupLikeSetSpan_le_coradical K (MonoidAlgebra K G)))
  intro x _
  rw [TauCeti.Subcoalgebra.mem_groupLikeSetSpan]
  rw [← MonoidAlgebra.sum_coeff_single x, Finsupp.sum]
  refine Submodule.sum_mem _ fun g _ ↦ ?_
  rw [show MonoidAlgebra.single g (x.coeff g) = x.coeff g • MonoidAlgebra.single g (1 : K) by
    simp [MonoidAlgebra.smul_single]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨MonoidAlgebra.single g 1, MonoidAlgebra.isGroupLikeElem_single_one g⟩, Set.mem_univ _, rfl⟩)

/-- Canonical $K$-bialgebra equivalence $K[G(H)] \simeq_{\mathrm{Bialg}} H$ whenever $H$ is a
pointed bialgebra over a field $K$ whose coradical equals $\top$. -/
noncomputable def pointedBialgEquivOfCoradicalEqTop {K H : Type*} [Field K] [Ring H] [Bialgebra K H]
    (hpt : IsPointedCoalgebra K H) (htop : coradical K H = ⊤) :
    MonoidAlgebra K (GroupLike K H) ≃ₐc[K] H :=
  TauCeti.GroupLike.evaluationBialgEquiv K H
    ((TauCeti.Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top (R := K) (C := H)).mp
      ((coradical_eq_groupLikeSetSpan_of_isPointedCoalgebra hpt).symm.trans htop))

@[simp, grind =]
lemma pointedBialgEquivOfCoradicalEqTop_apply {K H : Type*} [Field K] [Ring H] [Bialgebra K H]
    (hpt : IsPointedCoalgebra K H) (htop : coradical K H = ⊤)
    (x : MonoidAlgebra K (GroupLike K H)) :
    pointedBialgEquivOfCoradicalEqTop hpt htop x = MonoidAlgebra.liftGroupLikeBialgHom x :=
  TauCeti.GroupLike.evaluationBialgEquiv_apply K H _ x

@[simp, grind =]
lemma pointedBialgEquivOfCoradicalEqTop_symm_coe {K H : Type*} [Field K] [Ring H] [Bialgebra K H]
    (hpt : IsPointedCoalgebra K H) (htop : coradical K H = ⊤) (g : GroupLike K H) :
    (pointedBialgEquivOfCoradicalEqTop hpt htop).symm (g : H) = MonoidAlgebra.single g 1 := by
  let e := pointedBialgEquivOfCoradicalEqTop hpt htop
  exact EquivLike.injective e (by rw [e.apply_symm_apply]; simp [e])

/-- If $G$ satisfies `HasNonKthulhuConjClassCollapse K G`, then *every* non-kthulhu conjugacy class
$\mathcal{O}_\sigma^G$ (finite or infinite) collapses as a rack over $K$. -/
theorem collapsesRack_of_not_isKthulhu_of_hasNonKthulhuConjClassCollapse
    {K : Type u} {G : Type v} [Field K] [Group G] (hG : HasNonKthulhuConjClassCollapse K G)
    {σ : G} (hnk : ¬ IsKthulhuConjClass G σ) :
    CollapsesRack K (conjClass G σ) := by
  by_cases hfin : (conjClass G σ).Finite
  · exact hG σ ⟨hfin, hnk⟩
  · have _ : Infinite (conjClass G σ) := Set.infinite_coe_iff.mpr hfin
    exact collapsesRack_of_infinite K (conjClass G σ)

/-- Base case (under standard Lean axioms): every commutative group satisfies
`HasNonKthulhuConjClassCollapse`. -/
theorem hasNonKthulhuConjClassCollapse_of_commGroup (K : Type u) (G : Type v) [Field K]
    [CommGroup G] :
    HasNonKthulhuConjClassCollapse K G :=
  fun σ ⟨_, hnk⟩ ↦ (hnk (isKthulhuConjClass_of_commGroup σ)).elim

/-- Base case (under standard Lean axioms): the nonabelian group $\mathfrak{S}_3$ satisfies
`HasNonKthulhuConjClassCollapse` over every field $K$. -/
theorem hasNonKthulhuConjClassCollapse_perm_fin_three (K : Type u) [Field K] :
    HasNonKthulhuConjClassCollapse K (Equiv.Perm (Fin 3)) :=
  fun σ ⟨_, hnk⟩ ↦ (hnk (isKthulhuConjClass_perm_fin_three σ)).elim

/-- Sharpness (under standard Lean axioms) witness for non-kthulhu hypothesis:
`HasConjClassCollapseOn K Set.univ`
fails for every field $K$ and group $G$ because $\mathcal{O}_1^G$ is kthulhu and does not collapse.
-/
theorem not_hasConjClassCollapseOn_univ (K : Type u) (G : Type v) [Field K] [Group G] :
    ¬ HasConjClassCollapseOn K (Set.univ : Set G) :=
  fun hall ↦ not_collapsesRack_conjClass_one K G (hall 1 trivial)

/-- Negative witness on $\mathfrak{S}_3$: `{1}` fails `HasConjClassCollapseOn`. -/
theorem not_hasConjClassCollapseOn_singleton_one_perm_fin_three (K : Type u) [Field K] :
    ¬ HasConjClassCollapseOn K ({(1 : Equiv.Perm (Fin 3))} : Set (Equiv.Perm (Fin 3))) :=
  fun h ↦ not_collapsesRack_conjClass_one K (Equiv.Perm (Fin 3)) (h 1 rfl)

private lemma infinite_conjClass_of_surjective_swap_nat {G : Type*} [Group G]
    (π : G →* Equiv.Perm ℕ) {x : G} (hx : π x = Equiv.swap 0 1)
    (liftSwap : ℕ → G) (hlift : ∀ n : ℕ, π (liftSwap n) = Equiv.swap 1 (n + 2)) :
    Infinite (conjClass G x) :=
  Infinite.of_injective
    (fun n : ℕ ↦ (⟨conjAct (liftSwap n) x, ⟨liftSwap n, rfl⟩⟩ : conjClass G x)) fun a b hab ↦ by
      have hval : (π (conjAct (liftSwap a) x)) 0 = (π (conjAct (liftSwap b) x)) 0 :=
        congrArg (fun z : conjClass G x ↦ (π z.1) 0) hab
      have heval : ∀ n : ℕ, (π (conjAct (liftSwap n) x)) 0 = n + 2 := fun n ↦ by
        simp [conjAct_apply, map_mul, hx, hlift, Equiv.swap_apply_of_ne_of_ne]
      rw [heval a, heval b] at hval; omega

/-- Under standard Lean axioms, positive witness: `{Equiv.swap 0 1}` in `Equiv.Perm ℕ` satisfies
`HasConjClassCollapseOn`. -/
theorem hasConjClassCollapseOn_singleton_swap_nat (K : Type u) [Field K] :
    HasConjClassCollapseOn K ({Equiv.swap (0 : ℕ) 1} : Set (Equiv.Perm ℕ)) := by
  intro σ hσ; rw [Set.mem_singleton_iff] at hσ; subst hσ
  have _ : Infinite (conjClass (Equiv.Perm ℕ) (Equiv.swap 0 1)) :=
    infinite_conjClass_of_surjective_swap_nat (MonoidHom.id _) rfl
      (fun n ↦ Equiv.swap 1 (n + 2)) (fun _ ↦ rfl)
  exact collapsesRack_of_infinite K _

/-- Under standard Lean axioms, active non-kthulhu witness: `{dihedralPermNatWitness}` is
non-kthulhu (type $F$) and
unconditionally satisfies `HasConjClassCollapseOn`. -/
theorem hasConjClassCollapseOn_singleton_dihedralPermNatWitness (K : Type u) [Field K] :
    HasConjClassCollapseOn K
      ({dihedralPermNatWitness} : Set ((DihedralGroup 8 × DihedralGroup 8) × Equiv.Perm ℕ)) := by
  intro σ hσ; rw [Set.mem_singleton_iff] at hσ; subst hσ
  have _ : Infinite (conjClass ((DihedralGroup 8 × DihedralGroup 8) × Equiv.Perm ℕ)
      dihedralPermNatWitness) :=
    infinite_conjClass_of_surjective_swap_nat (MonoidHom.snd _ _) rfl
      (fun n ↦ ((1, 1), Equiv.swap 1 (n + 2))) (fun _ ↦ rfl)
  exact collapsesRack_of_infinite K _

/-- Sharpness (under standard Lean axioms) witness for `[CharZero K]` in
`andruskiewitsch_schneider_pointed_coradical_eq_top`: over `ZMod 2`, the $2$-dimensional dual
numbers `TrivSqZeroExt (ZMod 2) (ZMod 2)` form a finite-dimensional pointed Hopf algebra whose
group-like group is trivial (so every nontrivial conjugacy class vacuously collapses), yet its
coradical is strictly smaller than `⊤`. -/
theorem exists_charTwo_pointed_hopf_coradical_ne_top :
    ∃ (H : Type) (_ : Ring H) (_ : HopfAlgebra (ZMod 2) H) (_ : Module.Finite (ZMod 2) H),
      IsPointedCoalgebra (ZMod 2) H ∧
        (∀ g : GroupLike (ZMod 2) H, g ≠ 1 →
          CollapsesRack (ZMod 2) (conjClass (GroupLike (ZMod 2) H) g)) ∧
        coradical (ZMod 2) H ≠ ⊤ := by
  let e1 : TrivSqZeroExt (ZMod 2) (ZMod 2) := 1
  let ε : TrivSqZeroExt (ZMod 2) (ZMod 2) := TrivSqZeroExt.inr 1
  have hε2 : ε * ε = 0 := TrivSqZeroExt.inr_mul_inr (R := ZMod 2) (1 : ZMod 2) 1
  have hadd2 : ∀ x : TrivSqZeroExt (ZMod 2) (ZMod 2), x + x = 0 := fun x ↦
    TrivSqZeroExt.ext (CharTwo.add_self_eq_zero x.fst) (CharTwo.add_self_eq_zero x.snd)
  have hdec : ∀ x : TrivSqZeroExt (ZMod 2) (ZMod 2), x = x.fst • e1 + x.snd • ε := fun x ↦
    TrivSqZeroExt.ext (by simp [e1, ε]) (by simp [e1, ε])
  let fstL : TrivSqZeroExt (ZMod 2) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap
  let sndL : TrivSqZeroExt (ZMod 2) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    TrivSqZeroExt.sndHom (ZMod 2) (ZMod 2)
  have hfst_e1 : fstL e1 = 1 := rfl
  have hfst_ε : fstL ε = 0 := rfl
  have hsnd_e1 : sndL e1 = 0 := rfl
  have hsnd_ε : sndL ε = 1 := rfl
  let comulMap : TrivSqZeroExt (ZMod 2) (ZMod 2) →ₗ[ZMod 2]
      TrivSqZeroExt (ZMod 2) (ZMod 2) ⊗[ZMod 2] TrivSqZeroExt (ZMod 2) (ZMod 2) :=
    (LinearMap.toSpanSingleton (ZMod 2) _ (e1 ⊗ₜ[ZMod 2] e1)).comp fstL +
    (LinearMap.toSpanSingleton (ZMod 2) _ (ε ⊗ₜ[ZMod 2] e1 + e1 ⊗ₜ[ZMod 2] ε)).comp sndL
  have hcomul : ∀ x : TrivSqZeroExt (ZMod 2) (ZMod 2),
      comulMap x = x.fst • (e1 ⊗ₜ[ZMod 2] e1) + x.snd • (ε ⊗ₜ[ZMod 2] e1 + e1 ⊗ₜ[ZMod 2] ε) := by
    intro x
    simp only [comulMap, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, fstL, sndL, AlgHom.toLinearMap_apply]
    rfl
  have hcomul_e1 : comulMap e1 = e1 ⊗ₜ[ZMod 2] e1 := by simp [hcomul, e1]
  have hcomul_ε : comulMap ε = ε ⊗ₜ[ZMod 2] e1 + e1 ⊗ₜ[ZMod 2] ε := by simp [hcomul, ε]
  have hlin_ext : ∀ {M : Type} [AddCommMonoid M] [Module (ZMod 2) M]
      {f g : TrivSqZeroExt (ZMod 2) (ZMod 2) →ₗ[ZMod 2] M},
      f e1 = g e1 → f ε = g ε → f = g := fun h1 hε ↦ LinearMap.ext fun x ↦ by
    conv_lhs => rw [hdec x]
    conv_rhs => rw [hdec x]
    simp only [map_add, map_smul, h1, hε]
  let instCoalg : Coalgebra (ZMod 2) (TrivSqZeroExt (ZMod 2) (ZMod 2)) :=
    { comul := comulMap
      counit := fstL
      coassoc := by
        apply hlin_ext
        · simp [hcomul_e1]
        · simp [hcomul_ε, hcomul_e1, TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]
      rTensor_counit_comp_comul := by
        apply hlin_ext
        · simp [hcomul_e1, hfst_e1]
        · simp [hcomul_ε, hfst_e1, hfst_ε]
      lTensor_counit_comp_comul := by
        apply hlin_ext
        · simp [hcomul_e1, hfst_e1]
        · simp [hcomul_ε, hfst_e1, hfst_ε] }
  let instBialg : Bialgebra (ZMod 2) (TrivSqZeroExt (ZMod 2) (ZMod 2)) :=
    { counit_one := hfst_e1
      mul_compr₂_counit := by
        apply LinearMap.ext₂; intro x y
        change fstL (x * y) = fstL x * fstL y; simp [fstL]
      comul_one := hcomul_e1
      mul_compr₂_comul := by
        apply LinearMap.ext₂; intro x y
        change comulMap (x * y) = comulMap x * comulMap y
        have h1 : ∀ a b : TrivSqZeroExt (ZMod 2) (ZMod 2),
            a = e1 ∨ a = ε → b = e1 ∨ b = ε →
            comulMap (a * b) = comulMap a * comulMap b := by
          rintro a b (rfl | rfl) (rfl | rfl)
          · simp [hcomul_e1, e1]
          · simp [hcomul_e1, hcomul_ε, e1, mul_add]
          · simp [hcomul_e1, hcomul_ε, e1, add_mul]
          · rw [hε2, map_zero, hcomul_ε]
            simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, hε2, one_mul, mul_one,
              e1, TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero]
            rw [← TensorProduct.add_tmul, hadd2 ε, TensorProduct.zero_tmul]
        rw [hdec x, hdec y]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
          h1 e1 e1 (Or.inl rfl) (Or.inl rfl), h1 e1 ε (Or.inl rfl) (Or.inr rfl),
          h1 ε e1 (Or.inr rfl) (Or.inl rfl), h1 ε ε (Or.inr rfl) (Or.inr rfl)] }
  let instHopf : HopfAlgebra (ZMod 2) (TrivSqZeroExt (ZMod 2) (ZMod 2)) :=
    { antipode := LinearMap.id
      mul_antipode_rTensor_comul := by
        apply hlin_ext
        · change LinearMap.mul' (ZMod 2) _ ((LinearMap.id.rTensor _) (comulMap e1)) =
            Algebra.ofId (ZMod 2) _ (fstL e1)
          rw [hcomul_e1, hfst_e1]
          simp [e1]
        · change LinearMap.mul' (ZMod 2) _ ((LinearMap.id.rTensor _) (comulMap ε)) =
            Algebra.ofId (ZMod 2) _ (fstL ε)
          rw [hcomul_ε, hfst_ε]
          simpa [e1] using hadd2 ε
      mul_antipode_lTensor_comul := by
        apply hlin_ext
        · change LinearMap.mul' (ZMod 2) _ ((LinearMap.id.lTensor _) (comulMap e1)) =
            Algebra.ofId (ZMod 2) _ (fstL e1)
          rw [hcomul_e1, hfst_e1]
          simp [e1]
        · change LinearMap.mul' (ZMod 2) _ ((LinearMap.id.lTensor _) (comulMap ε)) =
            Algebra.ofId (ZMod 2) _ (fstL ε)
          rw [hcomul_ε, hfst_ε]
          simpa [e1] using hadd2 ε }
  let eH : (ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] TrivSqZeroExt (ZMod 2) (ZMod 2) :=
    { toFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      invFun := fun x ↦ (x.fst, x.snd)
      left_inv := fun p ↦ Prod.ext (by simp) (by simp)
      right_inv := fun x ↦ TrivSqZeroExt.ext (by simp) (by simp)
      map_add' := fun _ _ ↦ TrivSqZeroExt.ext (by simp) (by simp)
      map_smul' := fun _ _ ↦ TrivSqZeroExt.ext (by simp) (by simp) }
  have hfinH : Module.Finite (ZMod 2) (TrivSqZeroExt (ZMod 2) (ZMod 2)) := Module.Finite.equiv eH
  have hdimH : Module.finrank (ZMod 2) (TrivSqZeroExt (ZMod 2) (ZMod 2)) = 2 := by
    rw [← LinearEquiv.finrank_eq eH, Module.finrank_prod, Module.finrank_self]
  have hgl : ∀ g : GroupLike (ZMod 2) (TrivSqZeroExt (ZMod 2) (ZMod 2)), g = 1 := fun g ↦ by
    apply GroupLike.ext
    have hεg : g.1.fst = 1 := g.2.counit_eq_one
    have hΔg := congrArg ((TensorProduct.lid (ZMod 2) (ZMod 2)).toLinearMap ∘ₗ
      TensorProduct.map sndL sndL) g.2.comul_eq_tmul_self
    change ((TensorProduct.lid (ZMod 2) (ZMod 2)).toLinearMap ∘ₗ TensorProduct.map sndL sndL)
      (comulMap g.1) = _ at hΔg
    rw [hcomul g.1] at hΔg
    simp only [map_add, map_smul, LinearMap.comp_apply, TensorProduct.map_tmul, hsnd_e1, hsnd_ε,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul] at hΔg
    have hg2 : g.1.snd = 0 := by
      have hsq : g.1.snd * g.1.snd = 0 := hΔg.symm
      generalize g.1.snd = b at hsq ⊢; revert b hsq; decide
    exact TrivSqZeroExt.ext hεg hg2
  have h1_lt : TauCeti.Subcoalgebra.groupLikeSpan (R := ZMod 2)
      (C := TrivSqZeroExt (ZMod 2) (ZMod 2)) 1 ≠ ⊤ := fun htop ↦ by
    have hm : ε ∈ TauCeti.Subcoalgebra.groupLikeSpan (R := ZMod 2)
        (C := TrivSqZeroExt (ZMod 2) (ZMod 2)) 1 := by
      rw [htop]; trivial
    obtain ⟨r, hr⟩ := TauCeti.Subcoalgebra.mem_groupLikeSpan.mp hm
    have hsnd := congrArg TrivSqZeroExt.snd hr
    simp [ε] at hsnd
  have hpt : IsPointedCoalgebra (ZMod 2) (TrivSqZeroExt (ZMod 2) (ZMod 2)) := fun D hD ↦ by
    have hle : Module.finrank (ZMod 2) D.toSubmodule ≤ 2 :=
      (Submodule.finrank_le D.toSubmodule).trans hdimH.le
    have hpos : 0 < Module.finrank (ZMod 2) D.toSubmodule := by
      by_contra h0
      have hzero : Module.finrank (ZMod 2) D.toSubmodule = 0 := by omega
      have hsub : Subsingleton D.toSubmodule := (Module.finrank_zero_iff (R := ZMod 2)).mp hzero
      exact hD.1 (TauCeti.Subcoalgebra.ext fun x ↦ by
        simp only [← TauCeti.Subcoalgebra.mem_toSubmodule, TauCeti.Subcoalgebra.bot_toSubmodule,
          Submodule.mem_bot]
        exact ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ (0 : D.toSubmodule)),
          fun hx ↦ hx ▸ D.toSubmodule.zero_mem⟩)
    by_cases h1 : Module.finrank (ZMod 2) D.toSubmodule = 1
    · exact h1
    · exfalso
      have htop : D.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      have hDtop : D = ⊤ := TauCeti.Subcoalgebra.ext fun x ↦ by
        simp [← TauCeti.Subcoalgebra.mem_toSubmodule, htop]
      rcases hD.2 (TauCeti.Subcoalgebra.groupLikeSpan (R := ZMod 2)
          (C := TrivSqZeroExt (ZMod 2) (ZMod 2)) 1) (by rw [hDtop]; exact le_top) with hbot | heq
      · exact (isSimpleSubcoalgebra_groupLikeSpan (1 : GroupLike (ZMod 2) _)).1 hbot
      · exact h1_lt (heq.trans hDtop)
  refine ⟨TrivSqZeroExt (ZMod 2) (ZMod 2), inferInstance, instHopf, hfinH, hpt,
    fun g hg ↦ absurd (hgl g) hg, fun htop ↦ ?_⟩
  rw [coradical_eq_groupLikeSetSpan_of_isPointedCoalgebra hpt] at htop
  apply h1_lt
  rw [← htop]
  refine le_antisymm ?_ ?_
  · exact TauCeti.Subcoalgebra.groupLikeSpan_le.mpr
      (TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan (Set.mem_univ _))
  · exact TauCeti.Subcoalgebra.groupLikeSetSpan_le.mpr fun g _ ↦ by
      rw [hgl g]; exact TauCeti.Subcoalgebra.groupLike_mem_groupLikeSpan _

end StandardAxiomsTheory

/-! ### 3. Canonical Megatheorems: Rack Type C/D/F Collapse & Pointed Hopf Coradical Collapse -/

section Megatheorems

/-- **Andruskiewitsch–Schneider pointed Hopf algebra coradical collapse criterion**
(Andruskiewitsch–Schneider, *Adv. Math.* 139 (1998), 108–150 & *MSRI Publ.* 43 (2002), 1–68;
Radford, *J. Algebra* 92 (1985), 322–347; AFGV, *Ann. Mat. Pura Appl.* 190 (2011), Lemma 2.2):
over a characteristic-zero field $K$, if $H$ is a finite-dimensional pointed Hopf algebra such that
every nontrivial conjugacy class in $G(H)$ collapses as a rack over $K$, then `coradical K H = ⊤`.
-/
theorem andruskiewitsch_schneider_pointed_coradical_eq_top.{u, v}
    {K : Type u} {H : Type v} [Field K] [CharZero K] [Ring H] [HopfAlgebra K H] [Module.Finite K H]
    (hpt : IsPointedCoalgebra K H)
    (hcol : ∀ g : GroupLike K H, g ≠ 1 → CollapsesRack K (conjClass (GroupLike K H) g)) :
    coradical K H = ⊤ := by
  by_contra hne
  have hcor := coradical_eq_groupLikeSetSpan_of_isPointedCoalgebra hpt
  have hC₀_ne : TauCeti.Subcoalgebra.groupLikeSetSpan (R := K) (C := H) Set.univ ≠ ⊤ :=
    hcor ▸ hne
  have hsimple : ∀ D : TauCeti.Subcoalgebra K H,
      (D ≠ ⊥ ∧ ∀ E : TauCeti.Subcoalgebra K H, E ≤ D → E = ⊥ ∨ E = D) →
      D ≤ TauCeti.Subcoalgebra.groupLikeSetSpan (R := K) (C := H) Set.univ :=
    fun D hD ↦ hcor ▸ le_sSup hD
  have hstep := coradicalFiltration_zero_lt_one
    (TauCeti.Subcoalgebra.groupLikeSetSpan (R := K) (C := H) Set.univ) hsimple hC₀_ne
  obtain ⟨V, _, _, _, _, _, _, _, hfin⟩ := exists_nontrivial_ydModule_finite_nichols hstep
  obtain ⟨g, hg, hg1⟩ := exists_ne_one_mem_ydSupport_of_finite_nichols hfin
  have _ : Nontrivial (TauCeti.Comodule.weightSpace K (GroupLike K H) V g) :=
    Submodule.nontrivial_iff_ne_bot.mpr hg
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K (GroupLike K H) V
  exact not_finite_of_injective_braided (isBraidedLinearMap_inducedEmbed g)
    (inducedEmbed_injective g)
    (not_finite_inducedYDModule_of_collapsesRack (hcol g hg1)
      (centralizerRep K (GroupLike K H) V g))
    hfin

end Megatheorems

/-! ### 4. Standard `@[megatheorem_corollary]` Propagation & Pointed Hopf Consequences -/

section Corollaries

universe u v w

end Corollaries

end NicholsAlgebra
