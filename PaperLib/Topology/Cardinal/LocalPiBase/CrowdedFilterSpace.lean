module

public import PaperLib.Topology.Cardinal.LocalPiBase.FilterSpace
public import Mathlib.Topology.Instances.Rat

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Crowded Rational-Replacement Filter Spaces

This module formalizes the crowded rational-replacement space $Y(\mathcal{F})$
(`PaperLib.TopologicalSpace.CrowdedFilterSpace F`) obtained by replacing each isolated point
$s \in S$ of the one-point filter space $X(\mathcal{F})$ with a disjoint copy $\mathbb{Q}_s$ of the
rationals. For every free filter $\mathcal{F}$ on $S$, $Y(\mathcal{F})$ is a crowded,
zero-dimensional, Hausdorff, Tychonoff space of cardinality $\#S$ whose distinguished point `pt`
matches all four local $\pi$-characters, existence of a decreasing local $\pi$-base, and $r$-linked
local $\pi$-base cardinality bounds of `FilterSpace.pt`, while every point inside a rational fiber
$\mathbb{Q}_s$ admits a decreasing local $\pi$-base and has all four $\pi$-characters equal to
$\aleph_0$.

## Main definitions

- `PaperLib.TopologicalSpace.CrowdedFilterSpace`,
  `PaperLib.TopologicalSpace.CrowdedFilterSpace.pt`,
  `PaperLib.TopologicalSpace.CrowdedFilterSpace.of`,
  `PaperLib.TopologicalSpace.CrowdedFilterSpace.supp`,
  `PaperLib.TopologicalSpace.CrowdedFilterSpace.liftSet`,
  `PaperLib.TopologicalSpace.CrowdedFilterSpace.nbhd`,
  `PaperLib.TopologicalSpace.CrowdedFilterSpace.instTopologicalSpace`: carrier type, support map,
  and rational-fiber topology on $Y(\mathcal{F})$.

## Main results

- `PaperLib.TopologicalSpace.CrowdedFilterSpace.card_eq_mk`,
  `PaperLib.TopologicalSpace.CrowdedFilterSpace.t2Space`,
  `PaperLib.TopologicalSpace.CrowdedFilterSpace.zeroDimensionalSpace`,
  `PaperLib.TopologicalSpace.CrowdedFilterSpace.t35Space`,
  `PaperLib.TopologicalSpace.CrowdedFilterSpace.isCrowdedSpace`: cardinality $\#S$, separation
  axioms, zero-dimensionality, and crowdedness for free $\mathcal{F}$.
- `PaperLib.TopologicalSpace.CrowdedFilterSpace.piCharacterAt_pt_eq`,
  `PaperLib.TopologicalSpace.CrowdedFilterSpace.linkedPiCharacterAt_pt_eq`,
  `PaperLib.TopologicalSpace.CrowdedFilterSpace.centeredPiCharacterAt_pt_eq`,
  `PaperLib.TopologicalSpace.CrowdedFilterSpace.hasDecreasingLocalPiBaseAt_pt_iff`,
  `PaperLib.TopologicalSpace.CrowdedFilterSpace.decreasingPiCharacterAt_pt_eq`,
  `PaperLib.TopologicalSpace.CrowdedFilterSpace.exists_rLinked_localPiBaseAt_pt_iff`,
  `PaperLib.TopologicalSpace.CrowdedFilterSpace.piCharactersAt_of`: invariance of all four local
  $\pi$-characters and $r$-linked bases at `pt`, and value $\aleph_0$ at all rational fiber points.

## References

- N. Bourbaki, *General Topology*, Springer, 1989, doi:10.1007/978-3-642-61703-4.
- R. C. Walker, *The Stone–Čech Compactification*, Springer, 1974,
  doi:10.1007/978-3-642-61935-9.
- R. Hodel, *Cardinal Functions I*, Handbook of Set-Theoretic Topology, North-Holland, 1984,
  doi:10.1016/b978-0-444-86580-9.50004-5.
-/

public section

open Cardinal Filter Set Topology

universe u

namespace PaperLib.TopologicalSpace

/-- Carrier type $Y(\mathcal{F}) = \{p\} \cup \bigsqcup_{s \in S} \mathbb{Q}_s$ of the crowded
rational-replacement space associated with a filter $\mathcal{F}$ on $S$. -/
@[ext]
structure CrowdedFilterSpace {S : Type u} (F : Filter S) where
  /-- Underlying `Option (S × ULift ℚ)` representation. -/
  toOption : Option (S × ULift.{u} ℚ)

namespace CrowdedFilterSpace

section BasicAPI

variable {S : Type u} {F : Filter S}

/-- The distinguished point $p$ of `CrowdedFilterSpace F`. -/
def pt : CrowdedFilterSpace F :=
  ⟨none⟩

/-- Embedding of rational fiber point `(s, q)` into `CrowdedFilterSpace F`. -/
def of (s : S) (q : ℚ) : CrowdedFilterSpace F :=
  ⟨some (s, ULift.up q)⟩

lemma pt_def : (pt : CrowdedFilterSpace F) = ⟨none⟩ := by
  rfl

lemma of_def (s : S) (q : ℚ) : (of s q : CrowdedFilterSpace F) = ⟨some (s, ULift.up q)⟩ := by
  rfl

@[simp]
lemma of_ne_pt (s : S) (q : ℚ) : (of s q : CrowdedFilterSpace F) ≠ pt :=
  fun h ↦ Option.some_ne_none _ (congrArg CrowdedFilterSpace.toOption h)

@[simp]
lemma pt_ne_of (s : S) (q : ℚ) : (pt : CrowdedFilterSpace F) ≠ of s q :=
  (of_ne_pt s q).symm

@[simp, grind =]
lemma of_inj {s₁ s₂ : S} {q₁ q₂ : ℚ} :
    (of s₁ q₁ : CrowdedFilterSpace F) = of s₂ q₂ ↔ s₁ = s₂ ∧ q₁ = q₂ := by
  constructor
  · intro h
    have h1 := Option.some.inj (congrArg CrowdedFilterSpace.toOption h)
    exact ⟨congrArg Prod.fst h1, congrArg ULift.down (congrArg Prod.snd h1)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma eq_pt_or_exists_of (x : CrowdedFilterSpace F) :
    x = pt ∨ ∃ (s : S) (q : ℚ), x = of s q := by
  rcases x with ⟨_ | ⟨s, ⟨q⟩⟩⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨s, q, rfl⟩

variable (F) in
/-- Canonical bijection `CrowdedFilterSpace F ≃ Option (S × ULift ℚ)`. -/
def equivOption : CrowdedFilterSpace F ≃ Option (S × ULift.{u} ℚ) where
  toFun := CrowdedFilterSpace.toOption
  invFun := CrowdedFilterSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma equivOption_apply (x : CrowdedFilterSpace F) : equivOption F x = x.toOption := by
  rfl

@[simp, grind =]
lemma equivOption_symm_apply (o : Option (S × ULift.{u} ℚ)) :
    (equivOption F).symm o = ⟨o⟩ := by
  rfl

/-- Cardinality of `CrowdedFilterSpace F` equals `#S` whenever `S` is infinite. -/
theorem card_eq_mk_of_infinite [Infinite S] : #(CrowdedFilterSpace F) = #S := by
  have hS : Cardinal.aleph0 ≤ #S := Cardinal.aleph0_le_mk S
  have hQ_le : #(ULift.{u} ℚ) ≤ Cardinal.aleph0 := by
    rw [Cardinal.mk_uLift, ← Cardinal.lift_aleph0.{u, 0}, Cardinal.lift_le]
    exact Cardinal.mk_le_aleph0
  have hQ_pos : (1 : Cardinal.{u}) ≤ #(ULift.{u} ℚ) :=
    Cardinal.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero _))
  rw [Cardinal.mk_congr (equivOption F), Cardinal.mk_option, Cardinal.mk_prod,
    Cardinal.lift_id, Cardinal.lift_id]
  refine le_antisymm ?_ ?_
  · have hmul : #S * #(ULift.{u} ℚ) ≤ #S :=
      (mul_le_mul' le_rfl (hQ_le.trans hS)).trans (Cardinal.mul_eq_self hS).le
    exact (add_le_add hmul (Cardinal.one_lt_aleph0.le.trans hS)).trans
      (Cardinal.add_eq_self hS).le
  · refine le_self_add.trans' ?_
    calc #S = #S * 1 := (mul_one #S).symm
      _ ≤ #S * #(ULift.{u} ℚ) := mul_le_mul' le_rfl hQ_pos

/-- Cardinality of `CrowdedFilterSpace F` equals `#S` whenever `F` is free. -/
theorem card_eq_mk (hF : F.IsFree) : #(CrowdedFilterSpace F) = #S :=
  @card_eq_mk_of_infinite S F hF.infinite

/-- Fiberwise support `supp B = {s ∈ S | B ∩ ℚ_s ≠ ∅}` of a subset `B ⊆ CrowdedFilterSpace F`. -/
def supp (B : Set (CrowdedFilterSpace F)) : Set S :=
  {s : S | ∃ q : ℚ, of s q ∈ B}

lemma supp_def (B : Set (CrowdedFilterSpace F)) :
    supp B = {s : S | ∃ q : ℚ, of s q ∈ B} := by
  rfl

@[grind =]
lemma mem_supp_iff {B : Set (CrowdedFilterSpace F)} {s : S} :
    s ∈ supp B ↔ ∃ q : ℚ, of s q ∈ B :=
  Iff.rfl

lemma supp_mono {B₁ B₂ : Set (CrowdedFilterSpace F)} (h : B₁ ⊆ B₂) : supp B₁ ⊆ supp B₂ :=
  fun _ ⟨q, hq⟩ ↦ ⟨q, h hq⟩

/-- Full rational-fiber union `⋃_{s ∈ A} ℚ_s` inside `CrowdedFilterSpace F`. -/
def liftSet (A : Set S) : Set (CrowdedFilterSpace F) :=
  {x : CrowdedFilterSpace F | ∃ s ∈ A, ∃ q : ℚ, x = of s q}

lemma liftSet_def (A : Set S) :
    (liftSet A : Set (CrowdedFilterSpace F)) = {x | ∃ s ∈ A, ∃ q : ℚ, x = of s q} := by
  rfl

@[simp]
lemma pt_notMem_liftSet (A : Set S) : (pt : CrowdedFilterSpace F) ∉ liftSet A := by
  rintro ⟨s, _, q, h⟩
  exact pt_ne_of s q h

@[simp, grind =]
lemma of_mem_liftSet_iff {A : Set S} {s : S} {q : ℚ} :
    (of s q : CrowdedFilterSpace F) ∈ liftSet A ↔ s ∈ A := by
  refine ⟨?_, fun hs ↦ ⟨s, hs, q, rfl⟩⟩
  rintro ⟨s', hs', q', h⟩
  obtain ⟨rfl, _⟩ := of_inj.mp h
  exact hs'

lemma liftSet_mono {A₁ A₂ : Set S} (h : A₁ ⊆ A₂) :
    (liftSet A₁ : Set (CrowdedFilterSpace F)) ⊆ liftSet A₂ := by
  rintro x ⟨s, hs, q, rfl⟩
  exact ⟨s, h hs, q, rfl⟩

@[simp]
lemma supp_liftSet (A : Set S) : supp (liftSet A : Set (CrowdedFilterSpace F)) = A := by
  ext s
  simp [mem_supp_iff]

lemma liftSet_iInter {ι : Type*} [Nonempty ι] (A : ι → Set S) :
    (liftSet (⋂ i, A i) : Set (CrowdedFilterSpace F)) = ⋂ i, liftSet (A i) := by
  ext x
  rcases eq_pt_or_exists_of x with rfl | ⟨s, q, rfl⟩
  · simp
  · simp

/-- Basic neighborhood `{p} ∪ ⋃_{s ∈ A} ℚ_s` at `pt` in `CrowdedFilterSpace F`. -/
def nbhd (A : Set S) : Set (CrowdedFilterSpace F) :=
  insert pt (liftSet A)

lemma nbhd_def (A : Set S) : (nbhd A : Set (CrowdedFilterSpace F)) = insert pt (liftSet A) := by
  rfl

@[simp]
lemma pt_mem_nbhd (A : Set S) : (pt : CrowdedFilterSpace F) ∈ nbhd A :=
  Set.mem_insert pt _

@[simp, grind =]
lemma of_mem_nbhd_iff {A : Set S} {s : S} {q : ℚ} :
    (of s q : CrowdedFilterSpace F) ∈ nbhd A ↔ s ∈ A := by
  simp [nbhd]

end BasicAPI

section Topology

variable {S : Type u} {F : Filter S}

/-- Topology on `CrowdedFilterSpace F`: each fiber `ℚ_s` is open and homeomorphic to `ℚ`, while
basic neighborhoods of `pt` are `{p} ∪ ⋃_{s ∈ A} ℚ_s` ($A \in \mathcal{F}$). -/
instance instTopologicalSpace (F : Filter S) : TopologicalSpace (CrowdedFilterSpace F) where
  IsOpen U :=
    (∀ s : S, IsOpen {q : ℚ | of s q ∈ U}) ∧
      (pt ∈ U → ∃ A ∈ F, ∀ s ∈ A, ∀ q : ℚ, of s q ∈ U)
  isOpen_univ := ⟨fun _ ↦ isOpen_univ, fun _ ↦ ⟨Set.univ, Filter.univ_mem, fun _ _ _ ↦ trivial⟩⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun s ↦ (hU.1 s).inter (hV.1 s), fun hpt ↦ ?_⟩
    obtain ⟨A, hAF, hAU⟩ := hU.2 hpt.1
    obtain ⟨B, hBF, hBV⟩ := hV.2 hpt.2
    exact ⟨A ∩ B, Filter.inter_mem hAF hBF, fun s ⟨hsA, hsB⟩ q ↦ ⟨hAU s hsA q, hBV s hsB q⟩⟩
  isOpen_sUnion 𝒮 h𝒮 := by
    refine ⟨fun s ↦ ?_, fun hpt ↦ ?_⟩
    · have heq : {q : ℚ | of s q ∈ ⋃₀ 𝒮} = ⋃ U ∈ 𝒮, {q : ℚ | of s q ∈ U} := by
        ext q
        simp
      rw [heq]
      exact isOpen_biUnion fun U hU𝒮 ↦ (h𝒮 U hU𝒮).1 s
    · rcases Set.mem_sUnion.mp hpt with ⟨U, hU𝒮, hptU⟩
      obtain ⟨A, hAF, hAU⟩ := (h𝒮 U hU𝒮).2 hptU
      exact ⟨A, hAF, fun s hsA q ↦ Set.mem_sUnion.mpr ⟨U, hU𝒮, hAU s hsA q⟩⟩

lemma isOpen_iff {U : Set (CrowdedFilterSpace F)} :
    IsOpen U ↔ (∀ s : S, IsOpen {q : ℚ | of s q ∈ U}) ∧
      (pt ∈ U → ∃ A ∈ F, ∀ s ∈ A, ∀ q : ℚ, of s q ∈ U) :=
  Iff.rfl

lemma isOpen_liftSet (A : Set S) : IsOpen (liftSet A : Set (CrowdedFilterSpace F)) := by
  classical
  refine ⟨fun s ↦ ?_, fun h ↦ False.elim (pt_notMem_liftSet A h)⟩
  by_cases hs : s ∈ A
  · simp [hs]
  · simp [hs]

lemma isOpen_nbhd {A : Set S} (hA : A ∈ F) : IsOpen (nbhd A : Set (CrowdedFilterSpace F)) := by
  classical
  refine ⟨fun s ↦ ?_, fun _ ↦ ⟨A, hA, fun s hs q ↦ of_mem_nbhd_iff.mpr hs⟩⟩
  by_cases hs : s ∈ A
  · simp [hs]
  · simp [hs]

lemma isClopen_nbhd {A : Set S} (hA : A ∈ F) : IsClopen (nbhd A : Set (CrowdedFilterSpace F)) := by
  classical
  refine ⟨⟨⟨fun s ↦ ?_, fun hpt ↦ False.elim (hpt (pt_mem_nbhd A))⟩⟩, isOpen_nbhd hA⟩
  by_cases hs : s ∈ A
  · simp [hs]
  · simp [hs]

private def liftRatSet (s : S) (W : Set ℚ) : Set (CrowdedFilterSpace F) :=
  {x | ∃ q ∈ W, x = of s q}

private lemma isOpen_liftRatSet (s : S) {W : Set ℚ} (hW : IsOpen W) :
    IsOpen (liftRatSet s W : Set (CrowdedFilterSpace F)) := by
  classical
  refine ⟨fun s' ↦ ?_, fun hpt ↦ ?_⟩
  · by_cases hs' : s' = s
    · subst hs'
      have hWeq : {q : ℚ | (of s' q : CrowdedFilterSpace F) ∈ liftRatSet s' W} = W := by
        ext q
        simp [liftRatSet]
      rw [hWeq]
      exact hW
    · simp [liftRatSet, hs']
  · rcases hpt with ⟨q, -, h⟩
    exact False.elim (pt_ne_of s q h)

private lemma isClopen_liftRatSet (hF : F.IsFree) (s : S) {W : Set ℚ} (hW : IsClopen W) :
    IsClopen (liftRatSet s W : Set (CrowdedFilterSpace F)) := by
  classical
  refine ⟨⟨⟨fun s' ↦ ?_, fun _ ↦ ⟨{s}ᶜ, hF.compl_mem_of_finite (Set.finite_singleton s),
      fun s' hs' q hmem ↦ ?_⟩⟩⟩, isOpen_liftRatSet s hW.isOpen⟩
  · by_cases hs' : s' = s
    · subst hs'
      have hWc :
          {q : ℚ | (of s' q : CrowdedFilterSpace F) ∈ (liftRatSet s' W)ᶜ} = Wᶜ := by
        ext q
        simp [liftRatSet]
      rw [hWc]
      exact hW.isClosed.isOpen_compl
    · simp [liftRatSet, hs']
  · rcases hmem with ⟨q', -, h⟩
    obtain ⟨rfl, _⟩ := of_inj.mp h
    exact hs' rfl

/-- Whenever `F` is free, `CrowdedFilterSpace F` is Hausdorff. -/
theorem t2Space (hF : F.IsFree) : T2Space (CrowdedFilterSpace F) := by
  refine ⟨fun {x y} hne ↦ ?_⟩
  rcases eq_pt_or_exists_of x with rfl | ⟨s₁, q₁, rfl⟩ <;>
    rcases eq_pt_or_exists_of y with rfl | ⟨s₂, q₂, rfl⟩
  · exact (hne rfl).elim
  · refine ⟨nbhd ({s₂}ᶜ : Set S), liftSet {s₂},
      isOpen_nbhd (hF.compl_mem_of_finite (Set.finite_singleton s₂)), isOpen_liftSet {s₂},
      pt_mem_nbhd _, of_mem_liftSet_iff.mpr rfl, Set.disjoint_left.mpr ?_⟩
    rintro z hz ⟨s, hs, q, rfl⟩
    have hs' : s = s₂ := hs
    exact (of_mem_nbhd_iff.mp hz) hs'
  · refine ⟨liftSet {s₁}, nbhd ({s₁}ᶜ : Set S), isOpen_liftSet {s₁},
      isOpen_nbhd (hF.compl_mem_of_finite (Set.finite_singleton s₁)),
      of_mem_liftSet_iff.mpr rfl, pt_mem_nbhd _, Set.disjoint_left.mpr ?_⟩
    rintro z ⟨s, hs, q, rfl⟩ hz
    have hs' : s = s₁ := hs
    exact (of_mem_nbhd_iff.mp hz) hs'
  · by_cases hs : s₁ = s₂
    · subst hs
      have hqne : q₁ ≠ q₂ := fun hq ↦ hne (congrArg (of s₁) hq)
      obtain ⟨U, V, hUo, hVo, hq₁U, hq₂V, hdisj⟩ := t2_separation hqne
      refine ⟨liftRatSet s₁ U, liftRatSet s₁ V, isOpen_liftRatSet s₁ hUo,
        isOpen_liftRatSet s₁ hVo, ⟨q₁, hq₁U, rfl⟩, ⟨q₂, hq₂V, rfl⟩, Set.disjoint_left.mpr ?_⟩
      rintro z ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, h⟩
      obtain ⟨-, rfl⟩ := of_inj.mp h
      exact Set.disjoint_left.mp hdisj hr₁ hr₂
    · refine ⟨liftSet {s₁}, liftSet {s₂}, isOpen_liftSet {s₁}, isOpen_liftSet {s₂},
        of_mem_liftSet_iff.mpr rfl, of_mem_liftSet_iff.mpr rfl, Set.disjoint_left.mpr ?_⟩
      rintro z ⟨t₁, ht₁, r, rfl⟩ h₂
      have ht₁' : t₁ = s₁ := ht₁
      have ht₂' : t₁ = s₂ := of_mem_liftSet_iff.mp h₂
      exact hs (ht₁'.symm.trans ht₂')

/-- Whenever `F` is free, `CrowdedFilterSpace F` is zero-dimensional. -/
theorem zeroDimensionalSpace (hF : F.IsFree) : ZeroDimensionalSpace (CrowdedFilterSpace F) := by
  refine ZeroDimensionalSpace.of_hasBasis fun x ↦ ?_
  rcases eq_pt_or_exists_of x with rfl | ⟨s, q, rfl⟩
  · refine ⟨Set (CrowdedFilterSpace F), fun V ↦ ∃ A ∈ F, V = nbhd A, id, ?_, ?_⟩
    · rintro _ ⟨A, hA, rfl⟩
      exact isClopen_nbhd hA
    · refine Filter.hasBasis_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, fun ⟨_, ⟨A, hAF, hEq⟩, hVU⟩ ↦ ?_⟩
      · obtain ⟨V, hVU, hVo, hptV⟩ := mem_nhds_iff.mp hU
        obtain ⟨A, hAF, hAV⟩ := hVo.2 hptV
        refine ⟨nbhd A, ⟨A, hAF, rfl⟩, fun z hz ↦ hVU ?_⟩
        rcases eq_pt_or_exists_of z with rfl | ⟨s, r, rfl⟩
        · exact hptV
        · exact hAV s (of_mem_nbhd_iff.mp hz) r
      · exact Filter.mem_of_superset ((isOpen_nbhd hAF).mem_nhds (pt_mem_nbhd A)) (hEq ▸ hVU)
  · refine ⟨ULift.{u} (Set ℚ), fun W ↦ IsClopen W.down ∧ q ∈ W.down, fun W ↦ liftRatSet s W.down,
      fun _ hW ↦ isClopen_liftRatSet hF s hW.1, ?_⟩
    refine Filter.hasBasis_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, fun ⟨W, hW, hWU⟩ ↦ ?_⟩
    · obtain ⟨V, hVU, hVo, hsqV⟩ := mem_nhds_iff.mp hU
      have hq_nhds : {r : ℚ | of s r ∈ V} ∈ 𝓝 q := (hVo.1 s).mem_nhds hsqV
      obtain ⟨W, ⟨hWcl, hqW⟩, hWV⟩ := (nhds_basis_isClopen q).mem_iff.mp hq_nhds
      refine ⟨ULift.up W, ⟨hWcl, hqW⟩, fun z hz ↦ hVU ?_⟩
      rcases hz with ⟨r, hrW, rfl⟩
      exact hWV hrW
    · exact Filter.mem_of_superset
        ((isOpen_liftRatSet s hW.1.isOpen).mem_nhds ⟨q, hW.2, rfl⟩) hWU

/-- Whenever `F` is free, `CrowdedFilterSpace F` is Tychonoff (`T35Space`). -/
theorem t35Space (hF : F.IsFree) : T35Space (CrowdedFilterSpace F) :=
  let _ : T2Space (CrowdedFilterSpace F) := t2Space hF
  let _ : ZeroDimensionalSpace (CrowdedFilterSpace F) := zeroDimensionalSpace hF
  inferInstance

/-- For every free filter $\mathcal{F}$, `CrowdedFilterSpace F` is crowded (no isolated points).
-/
theorem isCrowdedSpace (hF : F.IsFree) : IsCrowdedSpace (CrowdedFilterSpace F) := by
  rw [isCrowdedSpace_iff]
  intro x hx
  rcases eq_pt_or_exists_of x with rfl | ⟨s, q, rfl⟩
  · obtain ⟨A, hAF, hA⟩ := hx.2 rfl
    obtain ⟨s, hs⟩ := @Filter.nonempty_of_mem _ F hF.neBot _ hAF
    exact pt_ne_of s 0 (hA s hs 0).symm
  · have hq_open : IsOpen ({q} : Set ℚ) := by
      convert hx.1 s using 1
      ext r
      simp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hq_open q rfl
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (q : ℝ) < q + min (ε / 2) 1 by
      linarith [lt_min (half_pos hε) zero_lt_one])
    have hr_ball : r ∈ Metric.ball q ε := by
      rw [Metric.mem_ball, Rat.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_left (ε / 2) 1]
    have hreq : r = q := hball hr_ball
    linarith [hreq ▸ hr1]

/-- Every nonempty open set in `CrowdedFilterSpace F` (with $F$ free) meets some rational fiber. -/
lemma supp_nonempty_of_isOpen (hF : F.IsFree) {U : Set (CrowdedFilterSpace F)} (hUo : IsOpen U)
    (hUne : U.Nonempty) : (supp U).Nonempty := by
  obtain ⟨x, hxU⟩ := hUne
  rcases eq_pt_or_exists_of x with rfl | ⟨s, q, rfl⟩
  · obtain ⟨A, hAF, hAU⟩ := hUo.2 hxU
    obtain ⟨s, hs⟩ := @Filter.nonempty_of_mem _ F hF.neBot _ hAF
    exact ⟨s, 0, hAU s hs 0⟩
  · exact ⟨s, q, hxU⟩

end Topology

section InvariantPreservation

variable {S : Type u} {F : Filter S}

private lemma isCoinitial_iff_supp_localPiBase (hF : F.IsFree)
    {ℬ : Set (Set (CrowdedFilterSpace F))} :
    IsLocalPiBaseAt (pt : CrowdedFilterSpace F) ℬ ↔
      (∀ B ∈ ℬ, IsOpen B ∧ B.Nonempty) ∧ PaperLib.Filter.IsCoinitial F (supp '' ℬ) := by
  rw [isLocalPiBaseAt_iff]
  refine ⟨fun ⟨hopen, hcov⟩ ↦ ⟨hopen, ⟨?_, fun A hAF ↦ ?_⟩⟩, fun ⟨hopen, _, hco⟩ ↦ ⟨hopen, ?_⟩⟩
  · rintro _ ⟨B, hBℬ, rfl⟩
    exact supp_nonempty_of_isOpen hF (hopen B hBℬ).1 (hopen B hBℬ).2
  · obtain ⟨B, hBℬ, hBsub⟩ := hcov (nbhd A) ((isOpen_nbhd hAF).mem_nhds (pt_mem_nbhd A))
    exact ⟨supp B, ⟨B, hBℬ, rfl⟩, fun s ⟨q, hq⟩ ↦ of_mem_nbhd_iff.mp (hBsub hq)⟩
  · intro U hU
    obtain ⟨V, hVU, hVo, hptV⟩ := mem_nhds_iff.mp hU
    obtain ⟨A, hAF, hAV⟩ := hVo.2 hptV
    obtain ⟨_, ⟨B, hBℬ, rfl⟩, hBsub⟩ := hco A hAF
    refine ⟨B, hBℬ, fun x hxB ↦ hVU ?_⟩
    rcases eq_pt_or_exists_of x with rfl | ⟨s, q, rfl⟩
    · exact hptV
    · exact hAV s (hBsub ⟨q, hxB⟩) q

private lemma isLinked_supp_of_isOpen (hF : F.IsFree)
    {ℬ : Set (Set (CrowdedFilterSpace F))} (hopen : ∀ B ∈ ℬ, IsOpen B)
    (hlink : PaperLib.Set.IsLinked ℬ) :
    PaperLib.Set.IsLinked (supp '' ℬ) := by
  rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩
  obtain ⟨s, q, hq⟩ :=
    supp_nonempty_of_isOpen hF ((hopen B₁ hB₁).inter (hopen B₂ hB₂)) (hlink B₁ hB₁ B₂ hB₂)
  exact ⟨s, ⟨q, hq.1⟩, ⟨q, hq.2⟩⟩

private lemma isRLinked_supp_of_isOpen (hF : F.IsFree) {r : ℕ}
    {ℬ : Set (Set (CrowdedFilterSpace F))} (hopen : ∀ B ∈ ℬ, IsOpen B)
    (hr : PaperLib.Set.IsRLinked r ℬ) :
    PaperLib.Set.IsRLinked r (supp '' ℬ) := by
  classical
  intro G hGsub hGne hGc
  have hex : ∀ A : G, ∃ B ∈ ℬ, supp B = A.1 := fun A ↦ hGsub A.2
  choose g hgℬ hg_eq using hex
  let Bfam : Finset (Set (CrowdedFilterSpace F)) := G.attach.image g
  have hBsub : (Bfam : Set (Set (CrowdedFilterSpace F))) ⊆ ℬ := by
    rintro _ hB
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨A, -, rfl⟩
    exact hgℬ A
  have hBne : Bfam.Nonempty := by
    rcases hGne with ⟨A, hA⟩
    exact ⟨g ⟨A, hA⟩, Finset.mem_image_of_mem g (Finset.mem_attach G ⟨A, hA⟩)⟩
  have hBc : Bfam.card ≤ r := Finset.card_image_le.trans (by simpa using hGc)
  have hopen_inter : IsOpen (⋂ B ∈ Bfam, B) :=
    isOpen_biInter_finset fun B hB ↦ hopen B (hBsub hB)
  obtain ⟨s, q, hsq⟩ := supp_nonempty_of_isOpen hF hopen_inter (hr Bfam hBsub hBne hBc)
  refine ⟨s, Set.mem_iInter₂.mpr fun A hAG ↦ ?_⟩
  have hsp : supp (g ⟨A, hAG⟩) = A := hg_eq ⟨A, hAG⟩
  rw [← hsp]
  exact ⟨q, Set.mem_iInter₂.mp hsq (g ⟨A, hAG⟩)
    (Finset.mem_image_of_mem g (Finset.mem_attach G ⟨A, hAG⟩))⟩

private lemma isCentered_supp_of_isOpen (hF : F.IsFree)
    {ℬ : Set (Set (CrowdedFilterSpace F))} (hopen : ∀ B ∈ ℬ, IsOpen B)
    (hcent : PaperLib.Set.IsCentered ℬ) :
    PaperLib.Set.IsCentered (supp '' ℬ) := fun G hGsub hGne ↦
  isRLinked_supp_of_isOpen hF hopen (PaperLib.Set.IsCentered.isRLinked hcent G.card)
    G hGsub hGne le_rfl

private lemma isLocalPiBaseAt_liftSet_of_isCoinitial {𝒞 : Set (Set S)}
    (h𝒞 : PaperLib.Filter.IsCoinitial F 𝒞) :
    IsLocalPiBaseAt (pt : CrowdedFilterSpace F)
      ((liftSet : Set S → Set (CrowdedFilterSpace F)) '' 𝒞) := by
  refine isLocalPiBaseAt_iff.mpr ⟨?_, fun U hU ↦ ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨s, hs⟩ := h𝒞.1 A hA
    exact ⟨isOpen_liftSet A, ⟨of s 0, of_mem_liftSet_iff.mpr hs⟩⟩
  · obtain ⟨V, hVU, hVo, hptV⟩ := mem_nhds_iff.mp hU
    obtain ⟨A₀, hA₀F, hA₀V⟩ := hVo.2 hptV
    obtain ⟨A, hA𝒞, hAA₀⟩ := h𝒞.2 A₀ hA₀F
    refine ⟨liftSet A, ⟨A, hA𝒞, rfl⟩, fun x hx ↦ hVU ?_⟩
    rcases hx with ⟨s, hsA, q, rfl⟩
    exact hA₀V s (hAA₀ hsA) q

private lemma isLinked_liftSet_image {𝒞 : Set (Set S)} (hlink : PaperLib.Set.IsLinked 𝒞) :
    PaperLib.Set.IsLinked ((liftSet : Set S → Set (CrowdedFilterSpace F)) '' 𝒞) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  obtain ⟨s, hsA, hsB⟩ := hlink A hA B hB
  exact ⟨of s 0, of_mem_liftSet_iff.mpr hsA, of_mem_liftSet_iff.mpr hsB⟩

private lemma isRLinked_liftSet_image {r : ℕ} {𝒞 : Set (Set S)}
    (hr : PaperLib.Set.IsRLinked r 𝒞) :
    PaperLib.Set.IsRLinked r ((liftSet : Set S → Set (CrowdedFilterSpace F)) '' 𝒞) := by
  classical
  intro G hGsub hGne hGc
  have hex : ∀ V : G, ∃ A ∈ 𝒞, liftSet A = V.1 := fun V ↦ hGsub V.2
  choose g hg𝒞 hg_eq using hex
  let G₀ : Finset (Set S) := G.attach.image g
  have hG₀sub : (G₀ : Set (Set S)) ⊆ 𝒞 := by
    rintro _ hA
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨V, -, rfl⟩
    exact hg𝒞 V
  have hG₀ne : G₀.Nonempty := by
    rcases hGne with ⟨V, hV⟩
    exact ⟨g ⟨V, hV⟩, Finset.mem_image_of_mem g (Finset.mem_attach G ⟨V, hV⟩)⟩
  obtain ⟨s, hs⟩ := hr G₀ hG₀sub hG₀ne (Finset.card_image_le.trans (by simpa using hGc))
  refine ⟨of s 0, Set.mem_iInter₂.mpr fun V hVG ↦ ?_⟩
  have hV : liftSet (g ⟨V, hVG⟩) = V := hg_eq ⟨V, hVG⟩
  rw [← hV]
  exact of_mem_liftSet_iff.mpr (Set.mem_iInter₂.mp hs (g ⟨V, hVG⟩)
    (Finset.mem_image_of_mem g (Finset.mem_attach G ⟨V, hVG⟩)))

private lemma isCentered_liftSet_image {𝒞 : Set (Set S)} (hcent : PaperLib.Set.IsCentered 𝒞) :
    PaperLib.Set.IsCentered ((liftSet : Set S → Set (CrowdedFilterSpace F)) '' 𝒞) :=
  fun G hGsub hGne ↦
  isRLinked_liftSet_image (PaperLib.Set.IsCentered.isRLinked hcent G.card) G hGsub hGne le_rfl

/-- `CrowdedFilterSpace F` preserves ordinary local $\pi$-character at `pt`. -/
theorem piCharacterAt_pt_eq (hF : F.IsFree) :
    piCharacterAt (pt : CrowdedFilterSpace F) = piCharacterAt (FilterSpace.pt (F := F)) := by
  rw [FilterSpace.piCharacterAt_pt_eq_sInf_isCoinitial hF]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, F.sets,
      have := hF.neBot; PaperLib.Filter.IsBaseFor.isCoinitial (PaperLib.Filter.isBaseFor_sets F),
      rfl⟩ ?_
    rintro _ ⟨𝒞, h𝒞, rfl⟩
    exact (piCharacterAt_le_of_isLocalPiBaseAt (isLocalPiBaseAt_liftSet_of_isCoinitial h𝒞)).trans
      (max_le_max_left _ mk_image_le)
  · obtain ⟨ℬ, hℬ, hcard⟩ := exists_isLocalPiBaseAt_piCharacterAt (pt : CrowdedFilterSpace F)
    rw [← hcard]
    have hco := (isCoinitial_iff_supp_localPiBase hF).mp hℬ |>.2
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨supp '' ℬ, hco, rfl⟩)
      (max_le_max_left _ mk_image_le)

/-- `CrowdedFilterSpace F` preserves linked local $\pi$-character at `pt`. -/
theorem linkedPiCharacterAt_pt_eq (hF : F.IsFree) :
    linkedPiCharacterAt (pt : CrowdedFilterSpace F) =
      linkedPiCharacterAt (FilterSpace.pt (F := F)) := by
  rw [FilterSpace.linkedPiCharacterAt_pt_eq_sInf_isCoinitial hF]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, F.sets,
      ⟨have := hF.neBot; PaperLib.Filter.IsBaseFor.isCoinitial (PaperLib.Filter.isBaseFor_sets F),
      fun _ hA _ hB ↦ @Filter.nonempty_of_mem _ F hF.neBot _ (Filter.inter_mem hA hB)⟩, rfl⟩ ?_
    rintro _ ⟨𝒞, ⟨h𝒞, hlink⟩, rfl⟩
    exact (linkedPiCharacterAt_le_of_isLocalPiBaseAt (isLocalPiBaseAt_liftSet_of_isCoinitial h𝒞)
      (isLinked_liftSet_image hlink)).trans (max_le_max_left _ mk_image_le)
  · obtain ⟨ℬ, hℬ, hlink, hcard⟩ :=
      exists_isLocalPiBaseAt_linkedPiCharacterAt (pt : CrowdedFilterSpace F)
    rw [← hcard]
    have hco := (isCoinitial_iff_supp_localPiBase hF).mp hℬ |>.2
    have htr := isLinked_supp_of_isOpen hF (fun B hB ↦ hℬ.isOpen hB) hlink
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨supp '' ℬ, ⟨hco, htr⟩, rfl⟩)
      (max_le_max_left _ mk_image_le)

/-- `CrowdedFilterSpace F` preserves centered local $\pi$-character at `pt`. -/
theorem centeredPiCharacterAt_pt_eq (hF : F.IsFree) :
    centeredPiCharacterAt (pt : CrowdedFilterSpace F) =
      centeredPiCharacterAt (FilterSpace.pt (F := F)) := by
  rw [FilterSpace.centeredPiCharacterAt_pt_eq_sInf_isCoinitial hF]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, F.sets,
      ⟨have := hF.neBot; PaperLib.Filter.IsBaseFor.isCoinitial (PaperLib.Filter.isBaseFor_sets F),
      fun G hG _ ↦ @Filter.nonempty_of_mem _ F hF.neBot _
        ((Filter.biInter_finset_mem G).mpr fun _ hA ↦ hG hA)⟩, rfl⟩ ?_
    rintro _ ⟨𝒞, ⟨h𝒞, hcent⟩, rfl⟩
    exact (centeredPiCharacterAt_le_of_isLocalPiBaseAt (isLocalPiBaseAt_liftSet_of_isCoinitial h𝒞)
      (isCentered_liftSet_image hcent)).trans (max_le_max_left _ mk_image_le)
  · obtain ⟨ℬ, hℬ, hcent, hcard⟩ :=
      exists_isLocalPiBaseAt_centeredPiCharacterAt (pt : CrowdedFilterSpace F)
    rw [← hcard]
    have hco := (isCoinitial_iff_supp_localPiBase hF).mp hℬ |>.2
    have htr := isCentered_supp_of_isOpen hF (fun B hB ↦ hℬ.isOpen hB) hcent
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨supp '' ℬ, ⟨hco, htr⟩, rfl⟩)
      (max_le_max_left _ mk_image_le)

/-- `CrowdedFilterSpace F` preserves existence of a decreasing local $\pi$-base at `pt`. -/
theorem hasDecreasingLocalPiBaseAt_pt_iff (hF : F.IsFree) :
    HasDecreasingLocalPiBaseAt (pt : CrowdedFilterSpace F) ↔
      HasDecreasingLocalPiBaseAt (FilterSpace.pt (F := F)) := by
  rw [hasDecreasingLocalPiBaseAt_iff, FilterSpace.hasDecreasingLocalPiBaseAt_pt_iff_isCoinitial hF]
  refine ⟨fun ⟨ℬ, hℬ, hchain⟩ ↦ ⟨supp '' ℬ,
    (isCoinitial_iff_supp_localPiBase hF).mp hℬ |>.2,
    hchain.image_of_map_rel _ _ _ fun _ _ h ↦ supp_mono h⟩,
    fun ⟨𝒞, h𝒞, hchain⟩ ↦ ⟨_, isLocalPiBaseAt_liftSet_of_isCoinitial h𝒞,
      hchain.image_of_map_rel _ _ _ fun _ _ h ↦ liftSet_mono h⟩⟩

/-- `CrowdedFilterSpace F` preserves decreasing local $\pi$-character at `pt`. -/
theorem decreasingPiCharacterAt_pt_eq (hF : F.IsFree)
    (hdec : HasDecreasingLocalPiBaseAt (FilterSpace.pt (F := F))) :
    decreasingPiCharacterAt (pt : CrowdedFilterSpace F) =
      decreasingPiCharacterAt (FilterSpace.pt (F := F)) := by
  have hdecC : HasDecreasingLocalPiBaseAt (pt : CrowdedFilterSpace F) :=
    (hasDecreasingLocalPiBaseAt_pt_iff hF).mpr hdec
  rw [FilterSpace.decreasingPiCharacterAt_pt_eq_sInf_isCoinitial hF hdec]
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒞₀, h𝒞₀, hch₀⟩ :=
      (FilterSpace.hasDecreasingLocalPiBaseAt_pt_iff_isCoinitial hF).mp hdec
    refine le_csInf ⟨_, 𝒞₀, ⟨h𝒞₀, hch₀⟩, rfl⟩ ?_
    rintro _ ⟨𝒞, ⟨h𝒞, hchain⟩, rfl⟩
    exact (decreasingPiCharacterAt_le_of_isLocalPiBaseAt (isLocalPiBaseAt_liftSet_of_isCoinitial h𝒞)
      (hchain.image_of_map_rel _ _ _ fun _ _ h ↦ liftSet_mono h)).trans
      (max_le_max_left _ mk_image_le)
  · obtain ⟨ℬ, hℬ, hchain, hcard⟩ := exists_isLocalPiBaseAt_decreasingPiCharacterAt hdecC
    rw [← hcard]
    have hco := (isCoinitial_iff_supp_localPiBase hF).mp hℬ |>.2
    have htr := hchain.image_of_map_rel _ _ _ fun _ _ h ↦ supp_mono h
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨supp '' ℬ, ⟨hco, htr⟩, rfl⟩)
      (max_le_max_left _ mk_image_le)

/-- `CrowdedFilterSpace F` preserves $r$-linked local $\pi$-bases of cardinality at most $\nu$ at
`pt`. -/
theorem exists_rLinked_localPiBaseAt_pt_iff (hF : F.IsFree) (r : ℕ) (ν : Cardinal.{u}) :
    (∃ ℬ : Set (Set (CrowdedFilterSpace F)), IsLocalPiBaseAt (pt : CrowdedFilterSpace F) ℬ ∧
      #ℬ ≤ ν ∧ PaperLib.Set.IsRLinked r ℬ) ↔
    (∃ ℬ : Set (Set (FilterSpace F)), IsLocalPiBaseAt (FilterSpace.pt (F := F)) ℬ ∧
      #ℬ ≤ ν ∧ PaperLib.Set.IsRLinked r ℬ) := by
  rw [FilterSpace.exists_rLinked_localPiBaseAt_pt_iff_isCoinitial hF r ν]
  refine ⟨fun ⟨ℬ, hℬ, hcard, hr⟩ ↦ ⟨supp '' ℬ,
    (isCoinitial_iff_supp_localPiBase hF).mp hℬ |>.2, mk_image_le.trans hcard,
    isRLinked_supp_of_isOpen hF (fun B hB ↦ hℬ.isOpen hB) hr⟩,
    fun ⟨𝒞, h𝒞, hcard, hr⟩ ↦ ⟨_, isLocalPiBaseAt_liftSet_of_isCoinitial h𝒞,
      mk_image_le.trans hcard, isRLinked_liftSet_image hr⟩⟩

/-- At every point `of s q` inside a rational fiber, `CrowdedFilterSpace F` admits a decreasing
local $\pi$-base and has all four local $\pi$-characters equal to $\aleph_0$. -/
theorem piCharactersAt_of (s : S) (q : ℚ) :
    HasDecreasingLocalPiBaseAt (of s q : CrowdedFilterSpace F) ∧
      piCharacterAt (of s q : CrowdedFilterSpace F) = Cardinal.aleph0 ∧
      linkedPiCharacterAt (of s q : CrowdedFilterSpace F) = Cardinal.aleph0 ∧
      centeredPiCharacterAt (of s q : CrowdedFilterSpace F) = Cardinal.aleph0 ∧
      decreasingPiCharacterAt (of s q : CrowdedFilterSpace F) = Cardinal.aleph0 := by
  let B : ℕ → Set (CrowdedFilterSpace F) := fun n ↦
    liftRatSet s (Metric.ball q (1 / ((n : ℝ) + 1)))
  let ℬ : Set (Set (CrowdedFilterSpace F)) := Set.range B
  have hℬ : IsLocalPiBaseAt (of s q : CrowdedFilterSpace F) ℬ := by
    refine isLocalPiBaseAt_iff.mpr ⟨?_, fun U hU ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩
      refine ⟨isOpen_liftRatSet s Metric.isOpen_ball,
        ⟨of s q, q, Metric.mem_ball_self (by positivity), rfl⟩⟩
    · obtain ⟨V, hVU, hVo, hsqV⟩ := mem_nhds_iff.mp hU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hVo.1 s) q hsqV
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨B n, Set.mem_range_self n, fun x hx ↦ hVU ?_⟩
      rcases hx with ⟨r, hr_ball, rfl⟩
      exact hball (Metric.ball_subset_ball hn.le hr_ball)
  have hchain : IsChain (· ⊆ ·) ℬ := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    rcases le_total m n with hmn | hnm
    · right
      rintro x ⟨r, hr, rfl⟩
      exact ⟨r, Metric.ball_subset_ball (by gcongr) hr, rfl⟩
    · left
      rintro x ⟨r, hr, rfl⟩
      exact ⟨r, Metric.ball_subset_ball (by gcongr) hr, rfl⟩
  have hdec : HasDecreasingLocalPiBaseAt (of s q : CrowdedFilterSpace F) :=
    hasDecreasingLocalPiBaseAt_iff.mpr ⟨ℬ, hℬ, hchain⟩
  have hcard : #ℬ ≤ Cardinal.aleph0 := by
    have hle : Cardinal.lift.{0, u} #ℬ ≤ Cardinal.lift.{u, 0} #ℕ := Cardinal.mk_range_le_lift
    rw [Cardinal.lift_id', Cardinal.mk_nat, Cardinal.lift_aleph0] at hle
    exact hle
  have h4 : decreasingPiCharacterAt (of s q : CrowdedFilterSpace F) = Cardinal.aleph0 :=
    (decreasingPiCharacterAt_le_card hℬ hchain le_rfl hcard).antisymm
      (aleph0_le_decreasingPiCharacterAt hdec)
  have h3 : centeredPiCharacterAt (of s q : CrowdedFilterSpace F) = Cardinal.aleph0 :=
    ((centeredPiCharacterAt_le_decreasingPiCharacterAt hdec).trans_eq h4).antisymm
      (aleph0_le_centeredPiCharacterAt _)
  have h2 : linkedPiCharacterAt (of s q : CrowdedFilterSpace F) = Cardinal.aleph0 :=
    ((linkedPiCharacterAt_le_centeredPiCharacterAt _).trans_eq h3).antisymm
      (aleph0_le_linkedPiCharacterAt _)
  have h1 : piCharacterAt (of s q : CrowdedFilterSpace F) = Cardinal.aleph0 :=
    ((piCharacterAt_le_linkedPiCharacterAt _).trans_eq h2).antisymm
      (aleph0_le_piCharacterAt _)
  exact ⟨hdec, h1, h2, h3, h4⟩

end InvariantPreservation

end CrowdedFilterSpace

end PaperLib.TopologicalSpace
