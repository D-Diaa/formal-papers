module

public import PaperLib.Analysis.CStarAlgebra.AmpleGroupoid.Basic
public import PaperLib.Analysis.CStarAlgebra.LocallyUnital
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Star.NonUnitalSubalgebra
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Algebra.Support

/-!
# Steinberg Convolution Algebras of Ample Groupoids

This module constructs the Steinberg algebra `AmpleGroupoid.SteinbergAlgebra R C` of a Hausdorff
ample groupoid `C` over a commutative ring `R`, following Steinberg (2010), Clark–Farthing–Sims–
Tomforde (2014), and Sims (2020).

## Main declarations

* `AmpleGroupoid.SteinbergAlgebra`: locally constant, compactly supported functions
  `Quiver.Total C → R`, equipped with `FunLike`, `AddCommGroup`, `Module R`, and clopen compact
  support lemmas (`isClopen_support`, `tsupport_eq_support`, `isCompact_support`).
* `AmpleGroupoid.SteinbergAlgebra.indicator`: indicator function `1_U` of a compact open bisection
  `U : CompactOpenBisection C`.
* `AmpleGroupoid.SteinbergAlgebra.exists_disjoint_bisection_decomposition` and
  `AmpleGroupoid.SteinbergAlgebra.induction_on_indicator`: canonical decomposition of every element
  as a finite `R`-linear combination of indicators of pairwise disjoint compact open bisections.
* `AmpleGroupoid.SteinbergAlgebra.instNonUnitalRing`, `instIsScalarTower`, `instSMulCommClass`,
  `instStarRing`, `instStarModule`: convolution product
  `(f * g) γ = ∑ᶠ β : SourceFiber C γ.left, f (γ β⁻¹) * g β` and involution
  `(star f) γ = star (f γ⁻¹)`, satisfying `indicator R U * indicator R V = indicator R (U * V)` and
  `star (indicator R U) = indicator R (star U)`.
* `AmpleGroupoid.SteinbergAlgebra.diagonalSubalgebra`, `diagonalStarSubalgebra`,
  `mul_apply_of_mem_diagonal`, `mul_comm_of_mem_diagonal`: the commutative diagonal subalgebra
  supported on the unit space `G^{(0)}`.
* `AmpleGroupoid.SteinbergAlgebra.isLocallyUnital`, `unitOfCompact`: every Steinberg `⋆`-algebra
  is locally unital in the sense of `CStarAlgebra.IsLocallyUnital`, and unital when `C` is compact.
* `AmpleGroupoid.SteinbergAlgebra.ringEquivMonoidAlgebra`,
  `AmpleGroupoid.SteinbergAlgebra.ringEquivMonoidAlgebra_smul`,
  `AmpleGroupoid.SteinbergAlgebra.coeff_ringEquivMonoidAlgebra_star`: canonical `R`-linear
  `⋆`-preserving ring isomorphism between the Steinberg algebra of a discrete group `SingleObj G`
  and `MonoidAlgebra R G`.
* Non-vacuity witnesses `nontrivial_of_nonempty` and
  `exists_nontrivial_steinbergAlgebra_locallyUnital`.
-/

public section

open CategoryTheory Filter Set Topology

namespace AmpleGroupoid

universe u v w

/-! ### Carrier, Clopen Compact Support, and Module Structure -/

/-- The **Steinberg algebra** `A_R(G)` of a topological groupoid `C` over a commutative ring `R`,
whose elements are locally constant, compactly supported functions `Quiver.Total C → R`. -/
structure SteinbergAlgebra (R : Type w) (C : Type u) [CommRing R] [Category.{v} C]
    [TopologicalSpace (Quiver.Total C)] where
  /-- The underlying function on the total arrow space. -/
  toFun : Quiver.Total C → R
  /-- Local constancy of the underlying function. -/
  isLocallyConstant' : IsLocallyConstant toFun
  /-- Compactness of the support of the underlying function. -/
  hasCompactSupport' : HasCompactSupport toFun

namespace SteinbergAlgebra

section ModuleStructure

variable {R : Type w} {C : Type u} [CommRing R] [Category.{v} C]
  [TopologicalSpace (Quiver.Total C)]

instance instFunLike : FunLike (SteinbergAlgebra R C) (Quiver.Total C) R where
  coe := SteinbergAlgebra.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : SteinbergAlgebra R C} (h : ∀ γ, f γ = g γ) : f = g := DFunLike.ext f g h

@[simp, grind =]
theorem coe_mk (f : Quiver.Total C → R) (hlc : IsLocallyConstant f) (hcs : HasCompactSupport f) :
    ((⟨f, hlc, hcs⟩ : SteinbergAlgebra R C) : Quiver.Total C → R) = f := rfl

theorem isLocallyConstant (f : SteinbergAlgebra R C) : IsLocallyConstant (f : Quiver.Total C → R) :=
  f.isLocallyConstant'

theorem hasCompactSupport (f : SteinbergAlgebra R C) : HasCompactSupport (f : Quiver.Total C → R) :=
  f.hasCompactSupport'

/-- The support of any locally constant function into `R` is clopen. -/
theorem isClopen_support (f : SteinbergAlgebra R C) :
    IsClopen (Function.support (f : Quiver.Total C → R)) := by
  have hzero : IsOpen ((f : Quiver.Total C → R) ⁻¹' {0}) := f.isLocallyConstant {0}
  have hsupp : Function.support (f : Quiver.Total C → R) = ((f : Quiver.Total C → R) ⁻¹' {0})ᶜ := by
    ext γ; simp [Function.mem_support]
  refine ⟨?_, ?_⟩
  · rw [hsupp]; exact hzero.isClosed_compl
  · rw [hsupp, ← Set.preimage_compl]; exact f.isLocallyConstant _

theorem isOpen_support (f : SteinbergAlgebra R C) :
    IsOpen (Function.support (f : Quiver.Total C → R)) := f.isClopen_support.isOpen

theorem isClosed_support (f : SteinbergAlgebra R C) :
    IsClosed (Function.support (f : Quiver.Total C → R)) := f.isClopen_support.isClosed

/-- Because the support of a locally constant function is closed,
`tsupport f = Function.support f`. -/
theorem tsupport_eq_support (f : SteinbergAlgebra R C) :
    tsupport (f : Quiver.Total C → R) = Function.support (f : Quiver.Total C → R) :=
  f.isClosed_support.closure_eq

/-- The support of every element of `SteinbergAlgebra R C` is compact. -/
theorem isCompact_support (f : SteinbergAlgebra R C) :
    IsCompact (Function.support (f : Quiver.Total C → R)) := by
  rw [← f.tsupport_eq_support]; exact f.hasCompactSupport

instance instZero : Zero (SteinbergAlgebra R C) where
  zero := ⟨0, IsLocallyConstant.const 0, HasCompactSupport.zero⟩

instance instAdd : Add (SteinbergAlgebra R C) where
  add f g := ⟨f + g, f.isLocallyConstant.add g.isLocallyConstant,
    f.hasCompactSupport.add g.hasCompactSupport⟩

instance instNeg : Neg (SteinbergAlgebra R C) where
  neg f := ⟨-f, f.isLocallyConstant.neg, f.hasCompactSupport.neg⟩

instance instSub : Sub (SteinbergAlgebra R C) where
  sub f g := ⟨f - g, f.isLocallyConstant.sub g.isLocallyConstant,
    f.hasCompactSupport.sub g.hasCompactSupport⟩

instance instSMul : SMul R (SteinbergAlgebra R C) where
  smul r f := ⟨r • (f : Quiver.Total C → R),
    f.isLocallyConstant.comp (r * ·),
    f.hasCompactSupport.smul_left⟩

@[simp, grind =] theorem zero_apply (γ : Quiver.Total C) : (0 : SteinbergAlgebra R C) γ = 0 := rfl

@[simp, grind =] theorem add_apply (f g : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    (f + g) γ = f γ + g γ := rfl

@[simp, grind =] theorem neg_apply (f : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    (-f) γ = -f γ := rfl

@[simp, grind =] theorem sub_apply (f g : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    (f - g) γ = f γ - g γ := rfl

@[simp, grind =] theorem smul_apply (r : R) (f : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    (r • f) γ = r * f γ := rfl

instance instAddCommGroup : AddCommGroup (SteinbergAlgebra R C) where
  add_assoc f g h := by ext γ; exact add_assoc (f γ) (g γ) (h γ)
  zero_add f := by ext γ; exact zero_add (f γ)
  add_zero f := by ext γ; exact add_zero (f γ)
  nsmul := nsmulRec
  add_comm f g := by ext γ; exact add_comm (f γ) (g γ)
  zsmul := zsmulRec
  neg_add_cancel f := by ext γ; exact neg_add_cancel (f γ)
  sub_eq_add_neg f g := by ext γ; exact sub_eq_add_neg (f γ) (g γ)

instance instModule : Module R (SteinbergAlgebra R C) where
  one_smul f := by ext γ; simp
  mul_smul r s f := by ext γ; simp [mul_assoc]
  smul_zero r := by ext γ; simp
  smul_add r f g := by ext γ; simp [mul_add]
  add_smul r s f := by ext γ; simp [add_mul]
  zero_smul f := by ext γ; simp

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → SteinbergAlgebra R C) (γ : Quiver.Total C) :
    (∑ i ∈ s, f i) γ = ∑ i ∈ s, f i γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end ModuleStructure

/-! ### Bisection Indicators and Disjoint Bisection Decomposition -/

section Indicators

variable (R : Type w) {C : Type u} [CommRing R] [Category.{v} C]
  [TopologicalSpace (Quiver.Total C)]

private lemma isLocallyConstant_indicator_of_isClopen {s : Set (Quiver.Total C)} (hs : IsClopen s) :
    IsLocallyConstant (fun γ : Quiver.Total C ↦
      by classical exact if γ ∈ s then (1 : R) else 0) := by
  classical
  rw [IsLocallyConstant.iff_eventually_eq]
  intro γ
  by_cases hγ : γ ∈ s
  · filter_upwards [hs.isOpen.mem_nhds hγ] with δ hδ
    simp [hγ, hδ]
  · filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hγ] with δ hδ
    have hδ' : δ ∉ s := hδ
    simp [hγ, hδ']

/-- The indicator function `1_U ∈ SteinbergAlgebra R C` of a compact open bisection `U` in a
Hausdorff groupoid. -/
noncomputable def indicator [T2Space (Quiver.Total C)] (U : CompactOpenBisection C) :
    SteinbergAlgebra R C where
  toFun γ := by classical exact if γ ∈ U then (1 : R) else 0
  isLocallyConstant' := isLocallyConstant_indicator_of_isClopen R U.isClopen
  hasCompactSupport' := by
    classical
    refine HasCompactSupport.of_support_subset_isCompact U.isCompact fun γ hγ ↦ ?_
    by_contra hnot
    have hnot' : γ ∉ U := hnot
    exact hγ (by simp [hnot'])

@[simp, grind =]
theorem indicator_apply [T2Space (Quiver.Total C)] (U : CompactOpenBisection C)
    (γ : Quiver.Total C) [Decidable (γ ∈ U)] :
    indicator R U γ = if γ ∈ U then (1 : R) else 0 := by
  unfold indicator
  rw [coe_mk]
  split_ifs <;> rfl

theorem indicator_apply_of_mem [T2Space (Quiver.Total C)] {U : CompactOpenBisection C}
    {γ : Quiver.Total C} (hγ : γ ∈ U) : indicator R U γ = 1 := by
  classical simp [hγ]

theorem indicator_apply_of_notMem [T2Space (Quiver.Total C)] {U : CompactOpenBisection C}
    {γ : Quiver.Total C} (hγ : γ ∉ U) : indicator R U γ = 0 := by
  classical simp [hγ]

@[simp]
theorem indicator_bot [T2Space (Quiver.Total C)] :
    indicator R (⊥ : CompactOpenBisection C) = 0 := by
  ext γ; exact indicator_apply_of_notMem R (CompactOpenBisection.notMem_bot γ)

theorem indicator_eq_inter_add_sdiff [T2Space (Quiver.Total C)] (U V : CompactOpenBisection C) :
    indicator R U = indicator R (U.inter V) + indicator R (U.sdiff V) := by
  classical
  ext γ
  simp only [add_apply, indicator_apply, CompactOpenBisection.mem_inter_iff,
    CompactOpenBisection.mem_sdiff_iff]
  by_cases hU : γ ∈ U <;> by_cases hV : γ ∈ V <;> simp [hU, hV]

/-- Disjointifying a finite list of compact open bisections via iterated set difference. -/
private def disjointifyList [T2Space (Quiver.Total C)] :
    List (CompactOpenBisection C) → List (CompactOpenBisection C)
  | [] => []
  | U :: L => L.foldl CompactOpenBisection.sdiff U :: disjointifyList L

private lemma mem_foldl_sdiff [T2Space (Quiver.Total C)]
    (U : CompactOpenBisection C) (L : List (CompactOpenBisection C)) (γ : Quiver.Total C) :
    γ ∈ L.foldl CompactOpenBisection.sdiff U ↔ γ ∈ U ∧ ∀ V ∈ L, γ ∉ V := by
  induction L generalizing U with
  | nil => simp
  | cons W L ih =>
    simp only [List.foldl_cons, ih, CompactOpenBisection.mem_sdiff_iff, List.mem_cons,
      forall_eq_or_imp, and_assoc]

private lemma disjointifyList_subset [T2Space (Quiver.Total C)]
    (L : List (CompactOpenBisection C)) :
    ∀ W ∈ disjointifyList L, ∃ U ∈ L, (W : Set (Quiver.Total C)) ⊆ U := by
  induction L with
  | nil => intro W hW; simp [disjointifyList] at hW
  | cons U L ih =>
    intro W hW
    simp only [disjointifyList, List.mem_cons] at hW
    rcases hW with rfl | hW'
    · exact ⟨U, List.mem_cons_self, fun γ hγ ↦ ((mem_foldl_sdiff U L γ).mp hγ).1⟩
    · obtain ⟨V, hVL, hWV⟩ := ih W hW'
      exact ⟨V, List.mem_cons_of_mem U hVL, hWV⟩

private lemma disjointifyList_pairwise [T2Space (Quiver.Total C)]
    (L : List (CompactOpenBisection C)) :
    (disjointifyList L).Pairwise
      (fun U V : CompactOpenBisection C ↦
        Disjoint (U : Set (Quiver.Total C)) (V : Set (Quiver.Total C))) := by
  induction L with
  | nil => simp [disjointifyList]
  | cons U L ih =>
    simp only [disjointifyList, List.pairwise_cons]
    refine ⟨fun W hW ↦ ?_, ih⟩
    obtain ⟨V, hVL, hWV⟩ := disjointifyList_subset L W hW
    rw [Set.disjoint_left]
    intro γ hγ1 hγ2
    exact ((mem_foldl_sdiff U L γ).mp hγ1).2 V hVL (hWV hγ2)

private lemma mem_disjointifyList_iff [T2Space (Quiver.Total C)]
    (L : List (CompactOpenBisection C)) (γ : Quiver.Total C) :
    (∃ W ∈ disjointifyList L, γ ∈ W) ↔ ∃ U ∈ L, γ ∈ U := by
  induction L with
  | nil => simp [disjointifyList]
  | cons U L ih =>
    simp only [disjointifyList, List.mem_cons, exists_eq_or_imp, mem_foldl_sdiff, ih]
    constructor
    · rintro (⟨hγU, _⟩ | ⟨V, hVL, hγV⟩)
      · exact Or.inl hγU
      · exact Or.inr ⟨V, hVL, hγV⟩
    · rintro (hγU | ⟨V, hVL, hγV⟩)
      · by_cases hL : ∃ V ∈ L, γ ∈ V
        · exact Or.inr hL
        · push Not at hL; exact Or.inl ⟨hγU, hL⟩
      · exact Or.inr ⟨V, hVL, hγV⟩

variable {R}

/-- **Steinberg's disjoint bisection decomposition**: every element of `SteinbergAlgebra R C` on a
Hausdorff ample groupoid is a finite `R`-linear combination of indicators of pairwise disjoint
compact open bisections. -/
theorem exists_disjoint_bisection_decomposition [IsGroupoid C] [TopologicalSpace C]
    [IsAmpleGroupoid C] [T2Space (Quiver.Total C)] (f : SteinbergAlgebra R C) :
    ∃ (n : ℕ) (c : Fin n → R) (U : Fin n → CompactOpenBisection C),
      Pairwise (fun i j ↦ Disjoint (U i : Set (Quiver.Total C)) (U j : Set (Quiver.Total C))) ∧
      f = ∑ i : Fin n, c i • indicator R (U i) := by
  classical
  have hcov : ∀ γ ∈ Function.support (f : Quiver.Total C → R),
      ∃ U : CompactOpenBisection C, γ ∈ U ∧ (U : Set (Quiver.Total C)) ⊆ f ⁻¹' {f γ} := by
    intro γ _
    have hopen : IsOpen ((f : Quiver.Total C → R) ⁻¹' {f γ}) := f.isLocallyConstant {f γ}
    obtain ⟨s, hs, hγs, hssub⟩ :=
      (IsAmpleGroupoid.isTopologicalBasis_compactOpenBisections (C := C)).mem_nhds_iff.mp
        (hopen.mem_nhds rfl)
    refine ⟨CompactOpenBisection.mkOfMem hs, ?_, ?_⟩
    · change γ ∈ ((CompactOpenBisection.mkOfMem hs : CompactOpenBisection C) : Set (Quiver.Total C))
      rw [CompactOpenBisection.coe_mkOfMem hs]; exact hγs
    · rw [CompactOpenBisection.coe_mkOfMem hs]; exact hssub
  choose U_of hmem_of hsub_of using hcov
  have hopen_cov : Function.support (f : Quiver.Total C → R) ⊆
      ⋃ (γ : Function.support (f : Quiver.Total C → R)), (U_of γ.1 γ.2 : Set (Quiver.Total C)) :=
    fun γ hγ ↦ Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, hmem_of γ hγ⟩
  obtain ⟨t, ht⟩ := f.isCompact_support.elim_finite_subcover
    (fun γ : Function.support (f : Quiver.Total C → R) ↦ (U_of γ.1 γ.2 : Set (Quiver.Total C)))
    (fun γ ↦ (U_of γ.1 γ.2).isOpen) hopen_cov
  let L₀ : List (CompactOpenBisection C) := t.toList.map (fun γ ↦ U_of γ.1 γ.2)
  let L : List (CompactOpenBisection C) := disjointifyList L₀
  have hconst : ∀ W ∈ L, ∀ γ₁ ∈ W, ∀ γ₂ ∈ W, f γ₁ = f γ₂ := by
    intro W hW γ₁ hγ₁ γ₂ hγ₂
    obtain ⟨U, hUL₀, hWU⟩ := disjointifyList_subset L₀ W hW
    obtain ⟨γ₀, _, rfl⟩ := List.mem_map.mp hUL₀
    have e1 : f γ₁ = f γ₀.1 := hsub_of γ₀.1 γ₀.2 (hWU hγ₁)
    have e2 : f γ₂ = f γ₀.1 := hsub_of γ₀.1 γ₀.2 (hWU hγ₂)
    exact e1.trans e2.symm
  have hLsub : ∀ W ∈ L, ∀ γ ∈ W, γ ∈ Function.support (f : Quiver.Total C → R) := by
    intro W hW γ hγ
    obtain ⟨U, hUL₀, hWU⟩ := disjointifyList_subset L₀ W hW
    obtain ⟨γ₀, _, rfl⟩ := List.mem_map.mp hUL₀
    have e : f γ = f γ₀.1 := hsub_of γ₀.1 γ₀.2 (hWU hγ)
    change f γ ≠ 0
    rw [e]
    exact γ₀.2
  let U_fin : Fin L.length → CompactOpenBisection C := fun i ↦ L[i]
  let c_fin : Fin L.length → R := fun i ↦
    if h : (U_fin i : Set (Quiver.Total C)).Nonempty then f h.choose else 0
  have hpw := List.pairwise_iff_getElem.mp (disjointifyList_pairwise L₀)
  refine ⟨L.length, c_fin, U_fin, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hpw i.1 j.1 i.2 j.2 hlt
    · exact (hpw j.1 i.1 j.2 i.2 hgt).symm
  · ext γ
    rw [sum_apply]
    by_cases hγ : γ ∈ Function.support (f : Quiver.Total C → R)
    · obtain ⟨γ₀, hγ₀t, hγU₀⟩ := Set.mem_iUnion₂.mp (ht hγ)
      have hexL₀ : ∃ U ∈ L₀, γ ∈ U :=
        ⟨U_of γ₀.1 γ₀.2, List.mem_map.mpr ⟨γ₀, Finset.mem_toList.mpr hγ₀t, rfl⟩, hγU₀⟩
      obtain ⟨W, hWL, hγW⟩ := (mem_disjointifyList_iff L₀ γ).mpr hexL₀
      obtain ⟨k, hk, hWk⟩ := List.mem_iff_getElem.mp hWL
      let i : Fin L.length := ⟨k, hk⟩
      have hγi : γ ∈ U_fin i := by
        change γ ∈ L[k]
        rwa [hWk]
      rw [Finset.sum_eq_single i]
      · simp only [smul_apply, indicator_apply_of_mem R hγi, mul_one, c_fin]
        have hne : (U_fin i : Set (Quiver.Total C)).Nonempty := ⟨γ, hγi⟩
        simp only [hne, ↓reduceDIte]
        exact hconst (U_fin i) (List.getElem_mem i.2) γ hγi hne.choose hne.choose_spec
      · intro j _ hji
        have hnot : γ ∉ U_fin j := by
          intro hγj
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
          · exact Set.disjoint_left.mp (hpw j.1 i.1 j.2 i.2 hlt) hγj hγi
          · exact Set.disjoint_left.mp (hpw i.1 j.1 i.2 j.2 hgt) hγi hγj
        simp [indicator_apply_of_notMem R hnot]
      · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
    · have hf0 : f γ = 0 := by simpa [Function.mem_support] using hγ
      rw [hf0]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : γ ∉ U_fin i := fun hγi ↦ hγ (hLsub (U_fin i) (List.getElem_mem i.2) γ hγi)
      simp [indicator_apply_of_notMem R hnot]

/-- Induction principle for `SteinbergAlgebra R C` along bisection indicators
`r • indicator R U`. -/
theorem induction_on_indicator [IsGroupoid C] [TopologicalSpace C] [IsAmpleGroupoid C]
    [T2Space (Quiver.Total C)] {P : SteinbergAlgebra R C → Prop}
    (hzero : P 0)
    (hadd : ∀ f g, P f → P g → P (f + g))
    (hind : ∀ (r : R) (U : CompactOpenBisection C), P (r • indicator R U))
    (f : SteinbergAlgebra R C) : P f := by
  obtain ⟨n, c, U, _, rfl⟩ := exists_disjoint_bisection_decomposition f
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => exact hzero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hadd _ _ (hind (c a) (U a)) ih

end Indicators

/-! ### Convolution Multiplication and Involution -/

section Convolution

variable {R : Type w} {C : Type u} [CommRing R] [Category.{v} C] [IsGroupoid C]
  [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]

/-- Pointwise convolution sum `(f * g)(γ) = ∑ᶠ β ∈ G_{s(γ)}, f(γ β⁻¹) g(β)`. -/
noncomputable def convFun (f g : SteinbergAlgebra R C) (γ : Quiver.Total C) : R :=
  ∑ᶠ β : SourceFiber C γ.left,
    f (mulArrow γ (invArrow β.1) β.2.symm) * g β.1

omit [TopologicalSpace C] in
theorem convFun_def (f g : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    convFun f g γ = ∑ᶠ β : SourceFiber C γ.left,
      f (mulArrow γ (invArrow β.1) β.2.symm) * g β.1 := by rfl

private lemma finite_convFun_support [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    (f g : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    Set.Finite (Function.support fun β : SourceFiber C γ.left ↦
      f (mulArrow γ (invArrow β.1) β.2.symm) * g β.1) := by
  have hfin := finite_sourceFiber_inter_of_isCompact g.isCompact_support γ.left
  refine (hfin.preimage Subtype.val_injective.injOn).subset fun β hβ ↦ ?_
  have hg : g β.1 ≠ 0 := right_ne_zero_of_mul hβ
  exact ⟨hg, β.2⟩

private lemma convFun_add_left [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    (f₁ f₂ g : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    convFun (f₁ + f₂) g γ = convFun f₁ g γ + convFun f₂ g γ := by
  simp only [convFun_def, add_apply, add_mul]
  exact finsum_add_distrib (finite_convFun_support f₁ g γ) (finite_convFun_support f₂ g γ)

private lemma convFun_add_right [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    (f g₁ g₂ : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    convFun f (g₁ + g₂) γ = convFun f g₁ γ + convFun f g₂ γ := by
  simp only [convFun_def, add_apply, mul_add]
  exact finsum_add_distrib (finite_convFun_support f g₁ γ) (finite_convFun_support f g₂ γ)

omit [TopologicalSpace C] in
private lemma convFun_zero_left (g : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    convFun (0 : SteinbergAlgebra R C) g γ = 0 := by
  simp [convFun_def]

omit [TopologicalSpace C] in
private lemma convFun_zero_right (f : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    convFun f (0 : SteinbergAlgebra R C) γ = 0 := by
  simp [convFun_def]

private lemma convFun_smul_left [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    (r : R) (f g : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    convFun (r • f) g γ = r * convFun f g γ := by
  simp only [convFun_def, smul_apply, mul_assoc]
  exact (smul_finsum' r (finite_convFun_support f g γ)).symm

private lemma convFun_smul_right [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    (r : R) (f g : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    convFun f (r • g) γ = r * convFun f g γ := by
  simp only [convFun_def, smul_apply, mul_left_comm]
  exact (smul_finsum' r (finite_convFun_support f g γ)).symm

private lemma convFun_indicator [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    (U V : CompactOpenBisection C) (γ : Quiver.Total C) :
    convFun (indicator R U) (indicator R V) γ = indicator R (U * V) γ := by
  classical
  simp only [convFun_def]
  by_cases hγ : γ ∈ U * V
  · obtain ⟨α, hαU, β, hβV, hαβ, rfl⟩ := (CompactOpenBisection.mem_mul_iff U V γ).mp hγ
    rw [indicator_apply_of_mem R hγ]
    let β₀ : SourceFiber C (mulArrow α β hαβ).left := ⟨β, rfl⟩
    rw [finsum_eq_single _ β₀]
    · have h1 : mulArrow (mulArrow α β hαβ) (invArrow β) rfl = α := mulArrow_mul_invArrow α β hαβ
      simp [β₀, h1, indicator_apply_of_mem R hαU, indicator_apply_of_mem R hβV]
    · intro β' hne
      have hnotV : β'.1 ∉ V := fun hβ'V ↦
        hne (Subtype.ext (V.injOn_source hβ'V hβV β'.2))
      simp [indicator_apply_of_notMem R hnotV]
  · rw [indicator_apply_of_notMem R hγ]
    refine finsum_eq_zero_of_forall_eq_zero fun β ↦ ?_
    by_cases hβV : β.1 ∈ V
    · have hnotU : mulArrow γ (invArrow β.1) β.2.symm ∉ U := by
        intro hU
        have hcomp : mulArrow (mulArrow γ (invArrow β.1) β.2.symm) β.1 rfl = γ := by
          refine (mulArrow_assoc γ (invArrow β.1) β.1 β.2.symm rfl).trans ?_
          have h1 : mulArrow γ (mulArrow (invArrow β.1) β.1 rfl) β.2.symm =
              mulArrow γ (unitArrow γ.left) rfl :=
            mulArrow_congr rfl (by rw [invArrow_mulArrow_self β.1, β.2]) β.2.symm rfl
          exact h1.trans (mulArrow_unitArrow γ rfl)
        exact hγ ((CompactOpenBisection.mem_mul_iff U V γ).mpr
          ⟨mulArrow γ (invArrow β.1) β.2.symm, hU, β.1, hβV, rfl, hcomp⟩)
      simp [indicator_apply_of_notMem R hnotU]
    · simp [indicator_apply_of_notMem R hβV]

private lemma convFun_eq_sum_indicators [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (f g : SteinbergAlgebra R C) :
    ∃ h : SteinbergAlgebra R C, ∀ γ, convFun f g γ = h γ := by
  induction f using induction_on_indicator with
  | hzero => exact ⟨0, fun γ ↦ convFun_zero_left g γ⟩
  | hadd f₁ f₂ ih₁ ih₂ =>
    obtain ⟨h₁, hh₁⟩ := ih₁; obtain ⟨h₂, hh₂⟩ := ih₂
    exact ⟨h₁ + h₂, fun γ ↦ by rw [convFun_add_left, hh₁, hh₂, add_apply]⟩
  | hind r U =>
    induction g using induction_on_indicator with
    | hzero => exact ⟨0, fun γ ↦ convFun_zero_right _ γ⟩
    | hadd g₁ g₂ ih₁ ih₂ =>
      obtain ⟨h₁, hh₁⟩ := ih₁; obtain ⟨h₂, hh₂⟩ := ih₂
      exact ⟨h₁ + h₂, fun γ ↦ by rw [convFun_add_right, hh₁, hh₂, add_apply]⟩
    | hind s V =>
      exact ⟨(r * s) • indicator R (U * V), fun γ ↦ by
        rw [convFun_smul_left, convFun_smul_right, convFun_indicator, smul_apply, mul_assoc]⟩

/-- Convolution multiplication on `SteinbergAlgebra R C`. -/
noncomputable instance instMul [IsAmpleGroupoid C] [T2Space (Quiver.Total C)] :
    Mul (SteinbergAlgebra R C) where
  mul f g :=
    ⟨convFun f g,
      by
        obtain ⟨h, hh⟩ := convFun_eq_sum_indicators f g
        have heq : convFun f g = h := funext hh
        exact heq ▸ h.isLocallyConstant,
      by
        obtain ⟨h, hh⟩ := convFun_eq_sum_indicators f g
        have heq : convFun f g = h := funext hh
        exact heq ▸ h.hasCompactSupport⟩

theorem mul_apply [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (f g : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    (f * g) γ = ∑ᶠ β : SourceFiber C γ.left,
      f (mulArrow γ (invArrow β.1) β.2.symm) * g β.1 := by rfl

/-- Alternative range-fiber form of convolution:
`(f * g)(γ) = ∑ᶠ α ∈ G^{r(γ)}, f(α) g(α⁻¹ γ)`. -/
theorem mul_apply_rangeFiber [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (f g : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    (f * g) γ = ∑ᶠ α : RangeFiber C γ.right,
      f α.1 * g (mulArrow (invArrow α.1) γ α.2) := by
  classical
  rw [mul_apply]
  let e : SourceFiber C γ.left ≃ RangeFiber C γ.right :=
    quotientLeftEquiv (⟨γ, rfl⟩ : SourceFiber C γ.left)
  let F : SourceFiber C γ.left → R :=
    fun β ↦ f (mulArrow γ (invArrow β.1) β.2.symm) * g β.1
  let G : RangeFiber C γ.right → R :=
    fun α ↦ f α.1 * g (mulArrow (invArrow α.1) γ α.2)
  have hFG : ∀ β : SourceFiber C γ.left, F β = G (e β) := by
    intro β
    have h1 : (e β).1 = mulArrow γ (invArrow β.1) β.2.symm :=
      quotientLeftEquiv_apply (⟨γ, rfl⟩ : SourceFiber C γ.left) β
    have h2 : mulArrow (invArrow (e β).1) γ (e β).2 = β.1 := by
      have hsub : ∀ (α : Quiver.Total C) (hα : α = mulArrow γ (invArrow β.1) β.2.symm)
          (hr : α.right = γ.right), mulArrow (invArrow α) γ hr = β.1 := by
        intro α hα hr
        subst hα
        have hi : invArrow (mulArrow γ (invArrow β.1) β.2.symm) =
            mulArrow β.1 (invArrow γ) β.2 := by
          refine (invArrow_mulArrow γ (invArrow β.1) β.2.symm).trans ?_
          exact mulArrow_congr (invArrow_invArrow β.1) (rfl : invArrow γ = invArrow γ)
            (by simp [β.2]) β.2
        have hstep1 : mulArrow (invArrow (mulArrow γ (invArrow β.1) β.2.symm)) γ hr =
            mulArrow (mulArrow β.1 (invArrow γ) β.2) γ rfl :=
          mulArrow_congr hi (rfl : γ = γ) hr rfl
        have hstep2 : mulArrow (mulArrow β.1 (invArrow γ) β.2) γ rfl =
            mulArrow β.1 (mulArrow (invArrow γ) γ rfl) β.2 :=
          mulArrow_assoc β.1 (invArrow γ) γ β.2 rfl
        have hstep3 : mulArrow β.1 (mulArrow (invArrow γ) γ rfl) β.2 =
            mulArrow β.1 (unitArrow β.1.left) rfl :=
          mulArrow_congr (rfl : β.1 = β.1)
            ((invArrow_mulArrow_self γ).trans (congrArg unitArrow β.2.symm)) β.2 rfl
        exact hstep1.trans (hstep2.trans (hstep3.trans (mulArrow_unitArrow β.1 rfl)))
      exact hsub (e β).1 h1 (e β).2
    change f (mulArrow γ (invArrow β.1) β.2.symm) * g β.1 =
      f (e β).1 * g (mulArrow (invArrow (e β).1) γ (e β).2)
    rw [h2, h1]
  have hFfin : (Function.support F).Finite := finite_convFun_support f g γ
  have hGfin : (Function.support G).Finite := by
    refine (hFfin.preimage e.symm.injective.injOn).subset fun α hα ↦ ?_
    change F (e.symm α) ≠ 0
    rw [hFG (e.symm α), e.apply_symm_apply]; exact hα
  rw [finsum_eq_sum F hFfin, finsum_eq_sum G hGfin]
  refine Finset.sum_equiv e (fun β ↦ ?_) (fun β _ ↦ hFG β)
  simp only [Set.Finite.mem_toFinset, Function.mem_support, hFG β]

/-- The fundamental Steinberg algebra product relation: `1_U * 1_V = 1_{U * V}`. -/
@[simp, grind =]
theorem indicator_mul_indicator [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (U V : CompactOpenBisection C) :
    indicator R U * indicator R V = indicator R (U * V) := by
  ext γ; exact convFun_indicator U V γ

instance instIsScalarTower [IsAmpleGroupoid C] [T2Space (Quiver.Total C)] :
    IsScalarTower R (SteinbergAlgebra R C) (SteinbergAlgebra R C) where
  smul_assoc r f g := by ext γ; exact convFun_smul_left r f g γ

instance instSMulCommClass [IsAmpleGroupoid C] [T2Space (Quiver.Total C)] :
    SMulCommClass R (SteinbergAlgebra R C) (SteinbergAlgebra R C) where
  smul_comm r f g := by ext γ; exact (convFun_smul_right r f g γ).symm

/-- `SteinbergAlgebra R C` is a non-unital associative ring under convolution. -/
noncomputable instance instNonUnitalRing [IsAmpleGroupoid C] [T2Space (Quiver.Total C)] :
    NonUnitalRing (SteinbergAlgebra R C) where
  left_distrib f g h := by ext γ; exact convFun_add_right f g h γ
  right_distrib f g h := by ext γ; exact convFun_add_left f g h γ
  zero_mul f := by ext γ; exact convFun_zero_left f γ
  mul_zero f := by ext γ; exact convFun_zero_right f γ
  mul_assoc f g h := by
    induction f using induction_on_indicator with
    | hzero =>
      have hz2 : ∀ x : SteinbergAlgebra R C, 0 * x = 0 :=
        fun x ↦ by ext γ; exact convFun_zero_left x γ
      rw [hz2, hz2, hz2]
    | hadd f₁ f₂ ih₁ ih₂ =>
      have hl : ∀ x y z : SteinbergAlgebra R C, (x + y) * z = x * z + y * z :=
        fun x y z ↦ by ext γ; exact convFun_add_left x y z γ
      rw [hl, hl, hl, ih₁, ih₂]
    | hind r U =>
      induction g using induction_on_indicator with
      | hzero =>
        have hz1 : ∀ x : SteinbergAlgebra R C, x * 0 = 0 :=
          fun x ↦ by ext γ; exact convFun_zero_right x γ
        have hz2 : ∀ x : SteinbergAlgebra R C, 0 * x = 0 :=
          fun x ↦ by ext γ; exact convFun_zero_left x γ
        rw [hz1, hz2]
        exact (hz1 _).symm
      | hadd g₁ g₂ ih₁ ih₂ =>
        have hr : ∀ x y z : SteinbergAlgebra R C, x * (y + z) = x * y + x * z :=
          fun x y z ↦ by ext γ; exact convFun_add_right x y z γ
        have hl : ∀ x y z : SteinbergAlgebra R C, (x + y) * z = x * z + y * z :=
          fun x y z ↦ by ext γ; exact convFun_add_left x y z γ
        rw [hr, hl, hl, hr, ih₁, ih₂]
      | hind s V =>
        induction h using induction_on_indicator with
        | hzero =>
          have hz1 : ∀ x : SteinbergAlgebra R C, x * 0 = 0 :=
            fun x ↦ by ext γ; exact convFun_zero_right x γ
          rw [hz1, hz1, hz1]
        | hadd h₁ h₂ ih₁ ih₂ =>
          have hr : ∀ x y z : SteinbergAlgebra R C, x * (y + z) = x * y + x * z :=
            fun x y z ↦ by ext γ; exact convFun_add_right x y z γ
          rw [hr, hr, hr, ih₁, ih₂]
        | hind t W =>
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, indicator_mul_indicator,
            mul_assoc]

section StarStructure

variable [StarRing R]

/-- The canonical involution `(star f)(γ) = star (f (γ⁻¹))` on `SteinbergAlgebra R C`. -/
noncomputable instance instStar [TauCeti.IsTopologicalGroupoid C] [T2Space (Quiver.Total C)] :
    Star (SteinbergAlgebra R C) where
  star f :=
    { toFun := fun γ ↦ Star.star (f (invArrow γ))
      isLocallyConstant' :=
        (f.isLocallyConstant.comp_continuous continuous_invArrow).comp Star.star
      hasCompactSupport' := by
        have hsub : Function.support (fun γ ↦ Star.star (f (invArrow γ))) ⊆
            invArrow '' Function.support (f : Quiver.Total C → R) := by
          intro γ hγ
          have hne : f (invArrow γ) ≠ 0 := fun h0 ↦
            hγ (by simp [h0])
          exact ⟨invArrow γ, hne, invArrow_invArrow γ⟩
        exact HasCompactSupport.of_support_subset_isCompact
          (f.isCompact_support.image continuous_invArrow) hsub }

@[simp, grind =]
theorem star_apply [TauCeti.IsTopologicalGroupoid C] [T2Space (Quiver.Total C)]
    (f : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    (Star.star f) γ = Star.star (f (invArrow γ)) := by rfl

/-- The involution sends a bisection indicator `1_U` to `1_{U⁻¹}`. -/
@[simp, grind =]
theorem star_indicator [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    (U : CompactOpenBisection C) :
    Star.star (indicator R U) = indicator R (Star.star U) := by
  classical
  ext γ
  simp only [star_apply, indicator_apply, CompactOpenBisection.mem_star_iff]
  split_ifs <;> simp

noncomputable instance instStarAddMonoid [TauCeti.IsTopologicalGroupoid C]
    [T2Space (Quiver.Total C)] : StarAddMonoid (SteinbergAlgebra R C) where
  star_involutive f := by ext γ; simp
  star_add f g := by ext γ; simp

noncomputable instance instStarModule [TauCeti.IsTopologicalGroupoid C]
    [T2Space (Quiver.Total C)] : StarModule R (SteinbergAlgebra R C) where
  star_smul r f := by ext γ; simp

/-- `SteinbergAlgebra R C` is a `StarRing` under convolution and `(star f)(γ) = star (f (γ⁻¹))`. -/
noncomputable instance instStarRing [IsAmpleGroupoid C] [T2Space (Quiver.Total C)] :
    StarRing (SteinbergAlgebra R C) where
  star_involutive := star_involutive
  star_add := star_add
  star_mul f g := by
    induction f using induction_on_indicator with
    | hzero => simp
    | hadd f₁ f₂ ih₁ ih₂ => simp only [add_mul, mul_add, star_add, ih₁, ih₂]
    | hind r U =>
      induction g using induction_on_indicator with
      | hzero => simp
      | hadd g₁ g₂ ih₁ ih₂ => simp only [mul_add, add_mul, star_add, ih₁, ih₂]
      | hind s V =>
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, indicator_mul_indicator,
          star_smul, star_smul, star_smul, star_indicator, star_indicator, star_indicator,
          smul_mul_assoc, mul_smul_comm, smul_smul, indicator_mul_indicator,
          StarMul.star_mul r s, StarMul.star_mul U V, mul_comm (Star.star s) (Star.star r)]

end StarStructure

end Convolution

/-! ### Diagonal Subalgebra, Local Units, and Unitality -/

section DiagonalAndLocalUnits

variable (R : Type w) (C : Type u) [CommRing R] [Category.{v} C] [IsGroupoid C]
  [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
  [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]

/-- The **diagonal subalgebra** of `SteinbergAlgebra R C`, consisting of locally constant
compactly supported functions supported inside the unit space `G^{(0)}`. -/
noncomputable def diagonalSubalgebra : NonUnitalSubalgebra R (SteinbergAlgebra R C) where
  carrier := {f : SteinbergAlgebra R C | Function.support (f : Quiver.Total C → R) ⊆ unitSpace C}
  zero_mem' := by simp
  add_mem' {f g} hf hg := (Function.support_add f g).trans (Set.union_subset hf hg)
  smul_mem' r {f} hf := (Function.support_const_smul_subset r (f : Quiver.Total C → R)).trans hf
  mul_mem' {f g} hf hg γ hγ := by
    rw [Function.mem_support, mul_apply] at hγ
    by_contra hnot
    apply hγ
    refine finsum_eq_zero_of_forall_eq_zero fun β ↦ ?_
    by_cases hβ : g β.1 = 0
    · simp [hβ]
    · obtain ⟨x, hx⟩ := hg hβ
      have hxeq : x = γ.left := by rw [← β.2, ← hx]; rfl
      subst hxeq
      have hmul : mulArrow γ (invArrow β.1) β.2.symm = γ := by
        have hi : invArrow β.1 = unitArrow γ.left := by
          rw [← hx, invArrow_unitArrow]
        have hstep : mulArrow γ (invArrow β.1) β.2.symm = mulArrow γ (unitArrow γ.left) rfl :=
          mulArrow_congr rfl hi β.2.symm rfl
        exact hstep.trans (mulArrow_unitArrow γ rfl)
      have hf0 : f γ = 0 := by
        by_contra hne; exact hnot (hf hne)
      rw [hmul, hf0, zero_mul]

variable {R C}

@[simp, grind =]
theorem mem_diagonalSubalgebra_iff (f : SteinbergAlgebra R C) :
    f ∈ diagonalSubalgebra R C ↔ Function.support (f : Quiver.Total C → R) ⊆ unitSpace C :=
  Iff.rfl

/-- Multiplication of a diagonal element on the left scales pointwise by its value at `r(γ)`. -/
theorem mul_apply_of_mem_diagonal_left {d : SteinbergAlgebra R C}
    (hd : d ∈ diagonalSubalgebra R C) (f : SteinbergAlgebra R C) (γ : Quiver.Total C) :
    (d * f) γ = d (unitArrow γ.right) * f γ := by
  rw [mul_apply_rangeFiber]
  rw [finsum_eq_single _ (RangeFiber.unit γ.right)]
  · have hstep : mulArrow (invArrow (unitArrow γ.right)) γ rfl =
        mulArrow (unitArrow γ.right) γ rfl :=
      mulArrow_congr (invArrow_unitArrow γ.right) (rfl : γ = γ) rfl rfl
    have h1 : mulArrow (invArrow (unitArrow γ.right)) γ rfl = γ :=
      hstep.trans (unitArrow_mulArrow γ rfl)
    change d (unitArrow γ.right) * f (mulArrow (invArrow (unitArrow γ.right)) γ rfl) =
      d (unitArrow γ.right) * f γ
    rw [h1]
  · intro α hne
    have h0 : d α.1 = 0 := by
      by_contra hne'
      obtain ⟨x, hx⟩ := hd hne'
      have hxr : x = γ.right := by rw [← α.2, ← hx]; rfl
      subst hxr
      exact hne (Subtype.ext hx.symm)
    simp [h0]

/-- Multiplication of a diagonal element on the right scales pointwise by its value at `s(γ)`. -/
theorem mul_apply_of_mem_diagonal_right (f : SteinbergAlgebra R C)
    {d : SteinbergAlgebra R C} (hd : d ∈ diagonalSubalgebra R C) (γ : Quiver.Total C) :
    (f * d) γ = f γ * d (unitArrow γ.left) := by
  rw [mul_apply]
  rw [finsum_eq_single _ (SourceFiber.unit γ.left)]
  · have hstep : mulArrow γ (invArrow (unitArrow γ.left)) rfl =
        mulArrow γ (unitArrow γ.left) rfl :=
      mulArrow_congr (rfl : γ = γ) (invArrow_unitArrow γ.left) rfl rfl
    have h1 : mulArrow γ (invArrow (unitArrow γ.left)) rfl = γ :=
      hstep.trans (mulArrow_unitArrow γ rfl)
    change f (mulArrow γ (invArrow (unitArrow γ.left)) rfl) * d (unitArrow γ.left) =
      f γ * d (unitArrow γ.left)
    rw [h1]
  · intro β hne
    have h0 : d β.1 = 0 := by
      by_contra hne'
      obtain ⟨x, hx⟩ := hd hne'
      have hxl : x = γ.left := by rw [← β.2, ← hx]; rfl
      subst hxl
      exact hne (Subtype.ext hx.symm)
    simp [h0]

/-- On the unit space, convolution of diagonal elements is pointwise multiplication. -/
theorem mul_apply_of_mem_diagonal {d₁ d₂ : SteinbergAlgebra R C}
    (hd₁ : d₁ ∈ diagonalSubalgebra R C) (x : C) :
    (d₁ * d₂) (unitArrow x) = d₁ (unitArrow x) * d₂ (unitArrow x) :=
  mul_apply_of_mem_diagonal_left hd₁ d₂ (unitArrow x)

/-- The diagonal subalgebra of `SteinbergAlgebra R C` is commutative. -/
theorem mul_comm_of_mem_diagonal {d₁ d₂ : SteinbergAlgebra R C}
    (hd₁ : d₁ ∈ diagonalSubalgebra R C) (hd₂ : d₂ ∈ diagonalSubalgebra R C) :
    d₁ * d₂ = d₂ * d₁ := by
  ext γ
  by_cases hγ : γ ∈ unitSpace C
  · obtain ⟨x, rfl⟩ := hγ
    rw [mul_apply_of_mem_diagonal hd₁, mul_apply_of_mem_diagonal hd₂, mul_comm]
  · have h1 : (d₁ * d₂) γ = 0 := by
      by_contra hne; exact hγ ((diagonalSubalgebra R C).mul_mem hd₁ hd₂ hne)
    have h2 : (d₂ * d₁) γ = 0 := by
      by_contra hne; exact hγ ((diagonalSubalgebra R C).mul_mem hd₂ hd₁ hne)
    rw [h1, h2]

variable (R C)

/-- The diagonal `⋆`-subalgebra of `SteinbergAlgebra R C` when `R` is a `StarRing`. -/
noncomputable def diagonalStarSubalgebra [StarRing R] :
    NonUnitalStarSubalgebra R (SteinbergAlgebra R C) :=
  (diagonalSubalgebra R C).toNonUnitalStarSubalgebra fun f hf γ hγ ↦ by
    have hne : f (invArrow γ) ≠ 0 := fun h0 ↦ hγ (by simp [h0])
    obtain ⟨x, hx⟩ := hf hne
    have hinv : γ = unitArrow x := by
      rw [← invArrow_invArrow γ, ← hx, invArrow_unitArrow]
    exact ⟨x, hinv.symm⟩

/-- Every Steinberg `⋆`-algebra over a Hausdorff ample groupoid is **locally unital** in the
sense of `CStarAlgebra.IsLocallyUnital`. -/
theorem isLocallyUnital [StarRing R] : CStarAlgebra.IsLocallyUnital (SteinbergAlgebra R C) := by
  rw [CStarAlgebra.isLocallyUnital_iff]
  intro f
  let K : Set C :=
    Quiver.Total.left '' Function.support (f : Quiver.Total C → R) ∪
      Quiver.Total.right '' Function.support (f : Quiver.Total C → R)
  have hKc : IsCompact K :=
    (f.isCompact_support.image TauCeti.IsTopologicalGroupoid.continuous_source).union
      (f.isCompact_support.image TauCeti.IsTopologicalGroupoid.continuous_target)
  have hKo : IsOpen K :=
    (isOpenMap_source _ f.isOpen_support).union (isOpenMap_target _ f.isOpen_support)
  let E : CompactOpenBisection C := CompactOpenBisection.ofUnitCompactOpen hKc hKo
  let h : SteinbergAlgebra R C := indicator R E
  have hdiag : h ∈ diagonalSubalgebra R C := by
    intro γ hγ
    by_contra hnot
    have hnotE : γ ∉ E := fun hE ↦ by
      obtain ⟨x, _, rfl⟩ := (CompactOpenBisection.mem_ofUnitCompactOpen_iff hKc hKo γ).mp hE
      exact hnot (unitArrow_mem_unitSpace x)
    exact hγ (indicator_apply_of_notMem R hnotE)
  refine ⟨h, ?_, ?_, ?_⟩
  · change Star.star h = h
    ext γ
    simp only [h, star_apply]
    by_cases hγ : γ ∈ E
    · obtain ⟨x, hxK, rfl⟩ := (CompactOpenBisection.mem_ofUnitCompactOpen_iff hKc hKo γ).mp hγ
      have hinv : invArrow (unitArrow x) ∈ E := by
        rw [invArrow_unitArrow]
        exact (CompactOpenBisection.mem_ofUnitCompactOpen_iff hKc hKo _).mpr ⟨x, hxK, rfl⟩
      rw [indicator_apply_of_mem R hinv, indicator_apply_of_mem R hγ, star_one]
    · have hinv : invArrow γ ∉ E := by
        intro hE
        obtain ⟨x, hxK, hx⟩ := (CompactOpenBisection.mem_ofUnitCompactOpen_iff hKc hKo _).mp hE
        have heq : γ = unitArrow x := by rw [← invArrow_invArrow γ, ← hx, invArrow_unitArrow]
        exact hγ ((CompactOpenBisection.mem_ofUnitCompactOpen_iff hKc hKo γ).mpr ⟨x, hxK, heq.symm⟩)
      rw [indicator_apply_of_notMem R hinv, indicator_apply_of_notMem R hγ, star_zero]
  · ext γ
    rw [mul_apply_of_mem_diagonal_right f hdiag γ]
    by_cases hf0 : f γ = 0
    · simp [hf0]
    · have hmem : unitArrow γ.left ∈ E :=
        (CompactOpenBisection.mem_ofUnitCompactOpen_iff hKc hKo _).mpr
          ⟨γ.left, Or.inl ⟨γ, hf0, rfl⟩, rfl⟩
      simp [h, indicator_apply_of_mem R hmem]
  · ext γ
    rw [mul_apply_of_mem_diagonal_left hdiag f γ]
    by_cases hf0 : f γ = 0
    · simp [hf0]
    · have hmem : unitArrow γ.right ∈ E :=
        (CompactOpenBisection.mem_ofUnitCompactOpen_iff hKc hKo _).mpr
          ⟨γ.right, Or.inr ⟨γ, hf0, rfl⟩, rfl⟩
      simp [h, indicator_apply_of_mem R hmem]

/-- When the unit space `C` is compact, the indicator `1_{G^{(0)}}` is a two-sided multiplicative
identity for `SteinbergAlgebra R C`. -/
noncomputable def unitOfCompact [CompactSpace C] : SteinbergAlgebra R C :=
  indicator R (CompactOpenBisection.ofUnitCompactOpen isCompact_univ isOpen_univ)

theorem unitOfCompact_mem_diagonal [CompactSpace C] :
    unitOfCompact R C ∈ diagonalSubalgebra R C := by
  intro γ hγ
  by_contra hnot
  have hnotE : γ ∉ CompactOpenBisection.ofUnitCompactOpen (C := C) isCompact_univ isOpen_univ := by
    intro hE
    obtain ⟨x, _, rfl⟩ :=
      (CompactOpenBisection.mem_ofUnitCompactOpen_iff isCompact_univ isOpen_univ γ).mp hE
    exact hnot (unitArrow_mem_unitSpace x)
  exact hγ (indicator_apply_of_notMem R hnotE)

@[simp]
theorem unitOfCompact_mul [CompactSpace C] (f : SteinbergAlgebra R C) :
    unitOfCompact R C * f = f := by
  ext γ
  rw [mul_apply_of_mem_diagonal_left (unitOfCompact_mem_diagonal R C) f γ]
  have hmem : unitArrow γ.right ∈
      CompactOpenBisection.ofUnitCompactOpen (C := C) isCompact_univ isOpen_univ :=
    (CompactOpenBisection.mem_ofUnitCompactOpen_iff isCompact_univ isOpen_univ _).mpr
      ⟨γ.right, Set.mem_univ _, rfl⟩
  simp [unitOfCompact, indicator_apply_of_mem R hmem]

@[simp]
theorem mul_unitOfCompact [CompactSpace C] (f : SteinbergAlgebra R C) :
    f * unitOfCompact R C = f := by
  ext γ
  rw [mul_apply_of_mem_diagonal_right f (unitOfCompact_mem_diagonal R C) γ]
  have hmem : unitArrow γ.left ∈
      CompactOpenBisection.ofUnitCompactOpen (C := C) isCompact_univ isOpen_univ :=
    (CompactOpenBisection.mem_ofUnitCompactOpen_iff isCompact_univ isOpen_univ _).mpr
      ⟨γ.left, Set.mem_univ _, rfl⟩
  simp [unitOfCompact, indicator_apply_of_mem R hmem]

@[simp]
theorem star_unitOfCompact [CompactSpace C] [StarRing R] :
    Star.star (unitOfCompact R C) = unitOfCompact R C := by
  ext γ
  simp only [star_apply, unitOfCompact]
  by_cases hγ : γ ∈ unitSpace C
  · obtain ⟨x, rfl⟩ := hγ
    have h1 : unitArrow x ∈
        CompactOpenBisection.ofUnitCompactOpen (C := C) isCompact_univ isOpen_univ :=
      (CompactOpenBisection.mem_ofUnitCompactOpen_iff isCompact_univ isOpen_univ _).mpr
        ⟨x, Set.mem_univ _, rfl⟩
    simp [invArrow_unitArrow, indicator_apply_of_mem R h1]
  · have h1 : γ ∉ CompactOpenBisection.ofUnitCompactOpen (C := C) isCompact_univ isOpen_univ := by
      intro hE
      obtain ⟨x, _, rfl⟩ :=
        (CompactOpenBisection.mem_ofUnitCompactOpen_iff isCompact_univ isOpen_univ γ).mp hE
      exact hγ (unitArrow_mem_unitSpace x)
    have h2 : invArrow γ ∉
        CompactOpenBisection.ofUnitCompactOpen (C := C) isCompact_univ isOpen_univ := by
      intro hE
      obtain ⟨x, _, hx⟩ :=
        (CompactOpenBisection.mem_ofUnitCompactOpen_iff isCompact_univ isOpen_univ _).mp hE
      have heq : γ = unitArrow x := by rw [← invArrow_invArrow γ, ← hx, invArrow_unitArrow]
      exact hγ ⟨x, heq.symm⟩
    simp [indicator_apply_of_notMem R h1, indicator_apply_of_notMem R h2]

end DiagonalAndLocalUnits

/-! ### Group Algebra Isomorphism for Discrete Groups `SingleObj G` -/

section GroupAlgebraEquiv

variable (R : Type w) (G : Type u) [CommRing R] [Group G]
  [TopologicalSpace G] [DiscreteTopology G]

omit [Group G] in
private lemma discreteTopology_total_singleObj' :
    DiscreteTopology (Quiver.Total (SingleObj G)) :=
  DiscreteTopology.of_continuous_injective
    (TauCeti.OneObjectGroupoid.arrowHomeomorph G).continuous
    (TauCeti.OneObjectGroupoid.arrowHomeomorph G).injective

omit [Group G] in
/-- The total arrow space of a discrete one-object groupoid `SingleObj G` is Hausdorff. -/
theorem t2Space_total_singleObj : T2Space (Quiver.Total (SingleObj G)) :=
  (TauCeti.OneObjectGroupoid.arrowHomeomorph G).symm.t2Space

/-- Singleton compact open bisection `{g}` in `SingleObj G`. -/
def singletonBisection (g : G) : CompactOpenBisection (SingleObj G) where
  carrier := {(TauCeti.OneObjectGroupoid.arrowHomeomorph G).symm g}
  isOpen' := by
    have : DiscreteTopology (Quiver.Total (SingleObj G)) := discreteTopology_total_singleObj' G
    exact isOpen_discrete _
  injOn_source' := Set.injOn_singleton _ _
  injOn_target' := Set.injOn_singleton _ _
  isCompact' := isCompact_singleton

@[simp, grind =]
theorem mem_singletonBisection_iff (g : G) (γ : Quiver.Total (SingleObj G)) :
    γ ∈ singletonBisection G g ↔ γ = (TauCeti.OneObjectGroupoid.arrowHomeomorph G).symm g := by
  rfl

private lemma singletonBisection_mul [T2Space (Quiver.Total (SingleObj G))] (g h : G) :
    singletonBisection G g * singletonBisection G h = singletonBisection G (g * h) := by
  ext γ
  simp only [CompactOpenBisection.mem_mul_iff, mem_singletonBisection_iff]
  constructor
  · rintro ⟨_, rfl, _, rfl, hcomp, rfl⟩
    apply (TauCeti.OneObjectGroupoid.arrowHomeomorph G).injective
    rw [mulArrow_eq_comp, TauCeti.OneObjectGroupoid.arrowHomeomorph_comp,
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  · rintro rfl
    refine ⟨_, rfl, _, rfl, rfl, ?_⟩
    apply (TauCeti.OneObjectGroupoid.arrowHomeomorph G).injective
    rw [mulArrow_eq_comp, TauCeti.OneObjectGroupoid.arrowHomeomorph_comp,
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

private lemma singletonBisection_star (g : G) :
    Star.star (singletonBisection G g) = singletonBisection G g⁻¹ := by
  ext γ
  simp only [CompactOpenBisection.mem_star_iff, mem_singletonBisection_iff]
  constructor
  · intro h
    apply (TauCeti.OneObjectGroupoid.arrowHomeomorph G).injective
    have h1 := congrArg (TauCeti.OneObjectGroupoid.arrowHomeomorph G) h
    rw [invArrow_def, TauCeti.OneObjectGroupoid.arrowHomeomorph_inverse,
      Homeomorph.apply_symm_apply] at h1
    rw [Homeomorph.apply_symm_apply, ← inv_inv (TauCeti.OneObjectGroupoid.arrowHomeomorph G γ), h1]
  · rintro rfl
    apply (TauCeti.OneObjectGroupoid.arrowHomeomorph G).injective
    rw [invArrow_def, TauCeti.OneObjectGroupoid.arrowHomeomorph_inverse,
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, inv_inv]

/-- Underlying equivalence `SteinbergAlgebra R (SingleObj G) ≃ MonoidAlgebra R G` sending `f` to
the finitely supported element with `g`-th coefficient `f ((arrowHomeomorph G).symm g)`. -/
noncomputable def equivMonoidAlgebra :
    SteinbergAlgebra R (SingleObj G) ≃ MonoidAlgebra R G where
  toFun f :=
    MonoidAlgebra.coeffEquiv.symm <|
      Finsupp.onFinset
        (f.isCompact_support.image
          (TauCeti.OneObjectGroupoid.arrowHomeomorph G).continuous).finite_of_discrete.toFinset
        (fun g ↦ f ((TauCeti.OneObjectGroupoid.arrowHomeomorph G).symm g))
        fun g hg ↦ by
          rw [Set.Finite.mem_toFinset]
          exact ⟨(TauCeti.OneObjectGroupoid.arrowHomeomorph G).symm g, hg,
            Homeomorph.apply_symm_apply _ g⟩
  invFun a :=
    { toFun := fun γ ↦ a.coeff (TauCeti.OneObjectGroupoid.arrowHomeomorph G γ)
      isLocallyConstant' := by
        have : DiscreteTopology (Quiver.Total (SingleObj G)) := discreteTopology_total_singleObj' G
        exact IsLocallyConstant.of_discrete _
      hasCompactSupport' := by
        have : T2Space (Quiver.Total (SingleObj G)) := t2Space_total_singleObj G
        have hsub : Function.support
            (fun γ ↦ a.coeff (TauCeti.OneObjectGroupoid.arrowHomeomorph G γ)) ⊆
            (TauCeti.OneObjectGroupoid.arrowHomeomorph G).symm '' (a.coeff.support : Set G) := by
          intro γ hγ
          exact ⟨TauCeti.OneObjectGroupoid.arrowHomeomorph G γ,
            Finsupp.mem_support_iff.mpr hγ, Homeomorph.symm_apply_apply _ γ⟩
        exact HasCompactSupport.of_support_subset_isCompact
          (a.coeff.support.finite_toSet.isCompact.image
            (TauCeti.OneObjectGroupoid.arrowHomeomorph G).symm.continuous) hsub }
  left_inv f := by
    ext γ
    dsimp only
    rw [coe_mk]
    change ((MonoidAlgebra.coeffEquiv (R := R) (M := G))
      ((MonoidAlgebra.coeffEquiv (R := R) (M := G)).symm _)) _ = _
    rw [Equiv.apply_symm_apply]
    exact congrArg f (Homeomorph.symm_apply_apply _ γ)
  right_inv a := by
    apply MonoidAlgebra.coeffEquiv.injective
    ext g
    change ((MonoidAlgebra.coeffEquiv (R := R) (M := G))
      ((MonoidAlgebra.coeffEquiv (R := R) (M := G)).symm _)) g = a.coeff g
    simp

@[simp, grind =]
theorem coeff_equivMonoidAlgebra (f : SteinbergAlgebra R (SingleObj G)) (g : G) :
    (equivMonoidAlgebra R G f).coeff g =
      f ((TauCeti.OneObjectGroupoid.arrowHomeomorph G).symm g) := by
  change ((MonoidAlgebra.coeffEquiv (R := R) (M := G))
    ((MonoidAlgebra.coeffEquiv (R := R) (M := G)).symm _)) g = _
  simp

@[simp, grind =]
theorem equivMonoidAlgebra_symm_apply (a : MonoidAlgebra R G)
    (γ : Quiver.Total (SingleObj G)) :
    (equivMonoidAlgebra R G).symm a γ =
      a.coeff (TauCeti.OneObjectGroupoid.arrowHomeomorph G γ) := by
  rfl

theorem equivMonoidAlgebra_indicator_singleton [T2Space (Quiver.Total (SingleObj G))] (g : G) :
    equivMonoidAlgebra R G (indicator R (singletonBisection G g)) = MonoidAlgebra.single g 1 := by
  classical
  apply MonoidAlgebra.coeffEquiv.injective
  ext h
  change (equivMonoidAlgebra R G (indicator R (singletonBisection G g))).coeff h =
    (MonoidAlgebra.single g (1 : R)).coeff h
  rw [coeff_equivMonoidAlgebra, indicator_apply, mem_singletonBisection_iff,
    MonoidAlgebra.coeff_single, Finsupp.single_apply,
    (TauCeti.OneObjectGroupoid.arrowHomeomorph G).symm.injective.eq_iff]
  by_cases hgh : g = h <;> simp [hgh, eq_comm]

theorem equivMonoidAlgebra_symm_single [T2Space (Quiver.Total (SingleObj G))] (g : G) (r : R) :
    (equivMonoidAlgebra R G).symm (MonoidAlgebra.single g r) =
      r • indicator R (singletonBisection G g) := by
  classical
  ext γ
  rw [equivMonoidAlgebra_symm_apply, smul_apply, indicator_apply,
    mem_singletonBisection_iff, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · exact (mul_one r).symm
  · exact False.elim (h2 (by rw [h1, Homeomorph.symm_apply_apply]))
  · exact False.elim (h1 (by rw [h2, Homeomorph.apply_symm_apply]))
  · exact (mul_zero r).symm

/-- Canonical ring isomorphism `SteinbergAlgebra R (SingleObj G) ≃+* MonoidAlgebra R G`. -/
noncomputable def ringEquivMonoidAlgebra [T2Space (Quiver.Total (SingleObj G))] :
    SteinbergAlgebra R (SingleObj G) ≃+* MonoidAlgebra R G := by
  have hadd_to : ∀ f₁ f₂ : SteinbergAlgebra R (SingleObj G),
      equivMonoidAlgebra R G (f₁ + f₂) =
        equivMonoidAlgebra R G f₁ + equivMonoidAlgebra R G f₂ := fun f₁ f₂ ↦ by
    apply MonoidAlgebra.coeffEquiv.injective
    ext g
    change (equivMonoidAlgebra R G (f₁ + f₂)).coeff g =
      (equivMonoidAlgebra R G f₁ + equivMonoidAlgebra R G f₂).coeff g
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_equivMonoidAlgebra,
      coeff_equivMonoidAlgebra, coeff_equivMonoidAlgebra, add_apply]
  have hadd_symm : ∀ x y : MonoidAlgebra R G,
      (equivMonoidAlgebra R G).symm (x + y) =
        (equivMonoidAlgebra R G).symm x + (equivMonoidAlgebra R G).symm y := fun x y ↦ by
    ext γ
    simp only [equivMonoidAlgebra_symm_apply, add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hzero_symm : (equivMonoidAlgebra R G).symm (0 : MonoidAlgebra R G) = 0 := by
    ext γ; simp
  have hzero_to : equivMonoidAlgebra R G 0 = 0 := by
    apply MonoidAlgebra.coeffEquiv.injective; ext g
    change (equivMonoidAlgebra R G 0).coeff g = (0 : MonoidAlgebra R G).coeff g
    simp
  have hsmul_to : ∀ (r : R) (f : SteinbergAlgebra R (SingleObj G)),
      equivMonoidAlgebra R G (r • f) = r • equivMonoidAlgebra R G f := fun r f ↦ by
    apply MonoidAlgebra.coeffEquiv.injective; ext g
    change (equivMonoidAlgebra R G (r • f)).coeff g = (r • equivMonoidAlgebra R G f).coeff g
    rw [MonoidAlgebra.coeff_smul_apply, coeff_equivMonoidAlgebra, coeff_equivMonoidAlgebra,
      smul_apply, smul_eq_mul]
  refine
    { toEquiv := equivMonoidAlgebra R G
      map_add' := hadd_to
      map_mul' := fun f₁ f₂ ↦ ?_ }
  have heq : ∀ f : SteinbergAlgebra R (SingleObj G),
      f = (equivMonoidAlgebra R G).symm (equivMonoidAlgebra R G f) :=
    fun f ↦ ((equivMonoidAlgebra R G).symm_apply_apply f).symm
  have hmul : ∀ a b : MonoidAlgebra R G,
      equivMonoidAlgebra R G
        ((equivMonoidAlgebra R G).symm a * (equivMonoidAlgebra R G).symm b) = a * b := by
    intro a b
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [hzero_symm, zero_mul, zero_mul, hzero_to]
    | add a₁ a₂ ih₁ ih₂ => rw [hadd_symm, add_mul, add_mul, hadd_to, ih₁, ih₂]
    | single g₁ r₁ =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => rw [hzero_symm, mul_zero, mul_zero, hzero_to]
      | add b₁ b₂ ih₁ ih₂ => rw [hadd_symm, mul_add, mul_add, hadd_to, ih₁, ih₂]
      | single g₂ r₂ =>
        rw [equivMonoidAlgebra_symm_single, equivMonoidAlgebra_symm_single,
          smul_mul_assoc, mul_smul_comm, smul_smul, indicator_mul_indicator,
          singletonBisection_mul, MonoidAlgebra.single_mul_single, hsmul_to,
          equivMonoidAlgebra_indicator_singleton, MonoidAlgebra.smul_single', mul_one]
  conv_lhs => rw [heq f₁, heq f₂]
  exact hmul (equivMonoidAlgebra R G f₁) (equivMonoidAlgebra R G f₂)

@[simp]
theorem coeff_ringEquivMonoidAlgebra [T2Space (Quiver.Total (SingleObj G))]
    (f : SteinbergAlgebra R (SingleObj G)) (g : G) :
    (ringEquivMonoidAlgebra R G f).coeff g =
      f ((TauCeti.OneObjectGroupoid.arrowHomeomorph G).symm g) :=
  coeff_equivMonoidAlgebra R G f g

theorem ringEquivMonoidAlgebra_smul [T2Space (Quiver.Total (SingleObj G))]
    (r : R) (f : SteinbergAlgebra R (SingleObj G)) :
    ringEquivMonoidAlgebra R G (r • f) = r • ringEquivMonoidAlgebra R G f := by
  apply MonoidAlgebra.coeffEquiv.injective
  ext g
  change (ringEquivMonoidAlgebra R G (r • f)).coeff g = (r • ringEquivMonoidAlgebra R G f).coeff g
  rw [MonoidAlgebra.coeff_smul_apply, coeff_ringEquivMonoidAlgebra, coeff_ringEquivMonoidAlgebra,
    smul_apply, smul_eq_mul]

/-- The isomorphism `ringEquivMonoidAlgebra` intertwines the Steinberg involution with the group
ring involution `g ↦ g⁻¹` with coefficientwise `star`. -/
theorem coeff_ringEquivMonoidAlgebra_star [T2Space (Quiver.Total (SingleObj G))] [StarRing R]
    (f : SteinbergAlgebra R (SingleObj G)) (g : G) :
    (ringEquivMonoidAlgebra R G (Star.star f)).coeff g =
      Star.star ((ringEquivMonoidAlgebra R G f).coeff g⁻¹) := by
  rw [coeff_ringEquivMonoidAlgebra, coeff_ringEquivMonoidAlgebra, star_apply]
  congr 2
  apply (TauCeti.OneObjectGroupoid.arrowHomeomorph G).injective
  rw [invArrow_def, TauCeti.OneObjectGroupoid.arrowHomeomorph_inverse,
    Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

end GroupAlgebraEquiv

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Every Hausdorff ample groupoid with a nonempty object space has a nontrivial Steinberg algebra
over any nontrivial commutative ring `R`. -/
theorem nontrivial_of_nonempty {R : Type w} {C : Type u} [CommRing R] [Nontrivial R]
    [Category.{v} C] [IsGroupoid C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
    [IsAmpleGroupoid C] [T2Space (Quiver.Total C)] [Nonempty C] :
    Nontrivial (SteinbergAlgebra R C) := by
  obtain ⟨x⟩ := ‹Nonempty C›
  obtain ⟨s, hs, hxs, _⟩ :=
    (IsAmpleGroupoid.isTopologicalBasis_compactOpenBisections (C := C)).mem_nhds_iff.mp
      (Filter.univ_mem : Set.univ ∈ 𝓝 (unitArrow x))
  refine ⟨⟨indicator R (CompactOpenBisection.mkOfMem hs), 0, fun heq ↦ ?_⟩⟩
  have h1 : indicator R (CompactOpenBisection.mkOfMem hs) (unitArrow x) = 0 :=
    congrArg (fun f : SteinbergAlgebra R C ↦ f (unitArrow x)) heq
  have hmem : unitArrow x ∈ CompactOpenBisection.mkOfMem hs := by
    change unitArrow x ∈ ((CompactOpenBisection.mkOfMem hs : CompactOpenBisection C) :
      Set (Quiver.Total C))
    rw [CompactOpenBisection.coe_mkOfMem hs]; exact hxs
  rw [indicator_apply_of_mem R hmem] at h1
  exact one_ne_zero h1

/-- Concrete nontrivial witness: the complex Steinberg `⋆`-algebra of
`SingleObj (Multiplicative (ZMod 2))` is nontrivial and locally unital. -/
theorem exists_nontrivial_steinbergAlgebra_locallyUnital :
    ∃ (C : Type) (instCat : Category.{0} C) (instGrp : IsGroupoid C)
      (instTopC : TopologicalSpace C) (instTopT : TopologicalSpace (Quiver.Total C))
      (_ : @IsAmpleGroupoid C instCat instGrp instTopC instTopT)
      (_ : @T2Space (Quiver.Total C) instTopT),
      Nontrivial (@SteinbergAlgebra ℂ C _ instCat instTopT) ∧
      @CStarAlgebra.IsLocallyUnital (@SteinbergAlgebra ℂ C _ instCat instTopT)
        (@instMul ℂ C _ instCat instGrp instTopC instTopT _ _)
        (@instStar ℂ C _ instCat instGrp instTopC instTopT _ _ _) := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  have : T2Space (Quiver.Total (SingleObj (Multiplicative (ZMod 2)))) :=
    (TauCeti.OneObjectGroupoid.arrowHomeomorph (Multiplicative (ZMod 2))).symm.t2Space
  refine ⟨SingleObj (Multiplicative (ZMod 2)),
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    nontrivial_of_nonempty, isLocallyUnital ℂ (SingleObj (Multiplicative (ZMod 2)))⟩

end Witnesses

end SteinbergAlgebra

end AmpleGroupoid
