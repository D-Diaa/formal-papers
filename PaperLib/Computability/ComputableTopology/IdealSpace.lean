module

public import PaperLib.Computability.ComputableAnalysis.Continuity
public import PaperLib.Topology.Sets.LowerPowerspace
public import Mathlib.Computability.RE
public import Mathlib.Computability.RecursiveIn

import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.RecursiveIn

/-!
# Ideal Spaces of Transitive Relations, Admissible Representations, and $\Pi^0_2$-Subspaces

This module develops ideal spaces of transitive relations on $\mathbb{N}$ (without reflexivity),
their admissible enumeration representations, oracle-relativized Type-2 computability, c.e. open
sets, and de Brecht's effective $\Pi^0_2$-subspace theorem.

## Main declarations

- `Computability.TransitiveIdeal`, `Computability.basicOpen`,
  `Computability.isTopologicalBasis_basicOpen`: rounded ideals of a transitive relation on `ℕ` and
  their quasi-Polish ideal topology.
- `Computability.idealRep`, `Computability.isContinuous_idealRep`,
  `Computability.finalTopology_idealRep`, `Computability.isAdmissibleFor_idealRep`,
  `Computability.isAdmissibleRep_idealRep`, `Computability.isContinuous_subtype_idealRep`,
  `Computability.finalTopology_subtype_idealRep`, `Computability.isAdmissibleFor_subtype_idealRep`,
  `Computability.isAdmissibleRep_subtype_idealRep`: enumeration representation and subspace
  admissibility.
- `Computability.IsType2ComputableIn`, `Computability.IsComputableMapIn`,
  `Computability.isType2Continuous_iff_exists_isType2ComputableIn`,
  `Computability.isContinuousMap_iff_exists_isComputableMapIn`: oracle Type-2 computability and
  characterization of Type-2 continuity.
- `Computability.IsCEOpen`, `Computability.IsCEOpenSeq`, `Computability.IsPi02Subset`,
  `Computability.ComputableHomeomorph`,
  `Computability.exists_computableHomeomorph_of_isPi02Subset`: c.e. open sets, effective $\Pi^0_2$
  subsets, computable homeomorphisms, and de Brecht's effective $\Pi^0_2$-subspace theorem.
-/

public section

open Filter Function Set TopologicalSpace Topology Weihrauch

namespace Weihrauch.Representation
section SubspaceAdmissibility
variable {X : Type*} [TopologicalSpace X]

/-- Restricting a continuous representation `ρ` to `{x : X // P x}` is continuous. -/
theorem IsContinuous.subtype {ρ : Representation X} (hρ : ρ.IsContinuous) (P : X → Prop) :
    (ρ.subtype P).IsContinuous := by
  rw [isContinuous_iff]
  have hdom : ∀ u : (ρ.subtype P).dom, u.1 ∈ ρ.dom := fun u ↦
    ((ρ.isName_subtype_iff P).mp ((ρ.subtype P).isName_restrictDom u)).mem_dom
  have heq : Subtype.val ∘ (ρ.subtype P).restrictDom =
      ρ.restrictDom ∘ fun u : (ρ.subtype P).dom ↦ ⟨u.1, hdom u⟩ := funext fun u ↦
    (((ρ.isName_subtype_iff P).mp ((ρ.subtype P).isName_restrictDom u)).eval_eq (hdom u)).symm
  exact IsInducing.subtypeVal.continuous_iff.mpr
    (heq ▸ ((ρ.isContinuous_iff).mp hρ).comp (continuous_subtype_val.subtype_mk hdom))

/-- Restricting an admissible representation `ρ` to `{x : X // P x}` is admissible. -/
theorem IsAdmissibleFor.subtype {ρ : Representation X} (hρ : ρ.IsAdmissibleFor) (P : X → Prop) :
    (ρ.subtype P).IsAdmissibleFor := by
  rcases (ρ.isAdmissibleFor_iff).mp hρ with ⟨hρ_cont, hρ_adm⟩
  refine ((ρ.subtype P).isAdmissibleFor_iff).mpr ⟨hρ_cont.subtype P, fun σ hσ ↦ ?_⟩
  let g : σ.dom → X := Subtype.val ∘ σ.restrictDom
  have hτ : (coprodLeft σ.dom g ρ).IsContinuous :=
    isContinuous_coprodLeft (continuous_subtype_val.comp ((σ.isContinuous_iff).mp hσ)) hρ_cont
  rcases (translates_iff_exists (coprodLeft σ.dom g ρ) ρ).mp (hρ_adm _ hτ) with
    ⟨G, hG_cont, hG_name⟩
  refine (translates_iff_exists σ (ρ.subtype P)).mpr ⟨fun u ↦ G (prependNat 0 u),
    hG_cont.comp (continuous_prependNat 0).continuousOn fun u hu ↦
      (isName_coprodLeft_prependNat_zero σ.dom g ρ hu).mem_dom, fun u y hu ↦ ?_⟩
  have hu_dom : u ∈ σ.dom := hu.mem_dom
  exact (ρ.isName_subtype_iff P).mpr (hG_name (prependNat 0 u) y.1
    ((congrArg Subtype.val (hu.eval_eq hu_dom)) ▸
      isName_coprodLeft_prependNat_zero σ.dom g ρ hu_dom))

end SubspaceAdmissibility
end Weihrauch.Representation

namespace Computability

/-! ### 1. Ideal spaces of transitive relations on `ℕ` -/

/-- A rounded **ideal** of a transitive relation `r` on `ℕ` (without assuming reflexivity):
a nonempty downward-closed upward-directed subset `carrier ⊆ ℕ`. -/
structure TransitiveIdeal (r : ℕ → ℕ → Prop) [IsTrans ℕ r] where
  /-- Underlying subset of `ℕ`. -/
  carrier : Set ℕ
  /-- Every ideal is nonempty. -/
  nonempty : carrier.Nonempty
  /-- Downward closure under `r`. -/
  lower : ∀ ⦃a b : ℕ⦄, a ∈ carrier → r b a → b ∈ carrier
  /-- Upward directedness under `r`. -/
  directed : ∀ ⦃a b : ℕ⦄, a ∈ carrier → b ∈ carrier → ∃ c ∈ carrier, r a c ∧ r b c

namespace TransitiveIdeal
section
variable {r : ℕ → ℕ → Prop} [IsTrans ℕ r]

/-- `SetLike` instance identifying `TransitiveIdeal r` with its carrier in `Set ℕ`. -/
instance instSetLike : SetLike (TransitiveIdeal r) ℕ where
  coe I := I.carrier; coe_injective I₁ I₂ h := by cases I₁; cases I₂; congr

@[simp, grind =] theorem mem_carrier {I : TransitiveIdeal r} {a : ℕ} : a ∈ I.carrier ↔ a ∈ I :=
  Iff.rfl

@[simp, grind =] theorem coe_mk (s : Set ℕ) (hne : s.Nonempty)
    (hlow : ∀ ⦃a b : ℕ⦄, a ∈ s → r b a → b ∈ s)
    (hdir : ∀ ⦃a b : ℕ⦄, a ∈ s → b ∈ s → ∃ c ∈ s, r a c ∧ r b c) :
    ((⟨s, hne, hlow, hdir⟩ : TransitiveIdeal r) : Set ℕ) = s := by rfl

@[simp, grind =] theorem mem_mk {s : Set ℕ} {hne : s.Nonempty}
    {hlow : ∀ ⦃a b : ℕ⦄, a ∈ s → r b a → b ∈ s}
    {hdir : ∀ ⦃a b : ℕ⦄, a ∈ s → b ∈ s → ∃ c ∈ s, r a c ∧ r b c} {a : ℕ} :
    a ∈ (⟨s, hne, hlow, hdir⟩ : TransitiveIdeal r) ↔ a ∈ s := Iff.rfl

@[ext] theorem ext {I₁ I₂ : TransitiveIdeal r} (h : ∀ a : ℕ, a ∈ I₁ ↔ a ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

/-- Roundedness: every element of `I` admits an `r`-successor in `I`. -/
theorem exists_rel_of_mem (I : TransitiveIdeal r) {a : ℕ} (ha : a ∈ I) : ∃ c ∈ I, r a c := by
  obtain ⟨c, hc, hrac, -⟩ := I.directed ha ha; exact ⟨c, hc, hrac⟩

/-- Every finite subset of a `TransitiveIdeal r` admits a common `r`-upper bound in `I`. -/
theorem exists_upper_bound_finset (I : TransitiveIdeal r) {F : Finset ℕ}
    (hF : (F : Set ℕ) ⊆ I) : ∃ c ∈ I, ∀ a ∈ F, r a c := by
  classical
  induction F using Finset.induction with
  | empty => obtain ⟨c, hc⟩ := I.nonempty; exact ⟨c, hc, by simp⟩
  | insert x G _ ih =>
    obtain ⟨c₁, hc₁, hG⟩ := ih fun a ha ↦ hF (Finset.mem_insert_of_mem ha)
    obtain ⟨c₂, hc₂, hxc₂, hc₁c₂⟩ := I.directed (hF (Finset.mem_insert_self x G)) hc₁
    exact ⟨c₂, hc₂, (Finset.forall_mem_insert x G fun a ↦ r a c₂).mpr
      ⟨hxc₂, fun a ha ↦ IsTrans.trans a c₁ c₂ (hG a ha) hc₁c₂⟩⟩
end
end TransitiveIdeal

/-- Basic open set `{I : TransitiveIdeal r | a ∈ I}`. -/
def basicOpen (r : ℕ → ℕ → Prop) [IsTrans ℕ r] (a : ℕ) : Set (TransitiveIdeal r) := {I | a ∈ I}

theorem basicOpen_def (r : ℕ → ℕ → Prop) [IsTrans ℕ r] (a : ℕ) :
    basicOpen r a = {I : TransitiveIdeal r | a ∈ I} := by rfl

@[simp, grind =] theorem mem_basicOpen_iff {r : ℕ → ℕ → Prop} [IsTrans ℕ r] {a : ℕ}
    {I : TransitiveIdeal r} : I ∈ basicOpen r a ↔ a ∈ I := Iff.rfl

/-- Ideal topology on `TransitiveIdeal r` generated by `Set.range (basicOpen r)`. -/
instance TransitiveIdeal.instTopologicalSpace (r : ℕ → ℕ → Prop) [IsTrans ℕ r] :
    TopologicalSpace (TransitiveIdeal r) := TopologicalSpace.generateFrom (Set.range (basicOpen r))

/-- Every `basicOpen r a` is open in `TransitiveIdeal r`. -/
theorem isOpen_basicOpen (r : ℕ → ℕ → Prop) [IsTrans ℕ r] (a : ℕ) : IsOpen (basicOpen r a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

/-- `Set.range (basicOpen r)` is a topological basis of `TransitiveIdeal r` (without reflexivity).
-/
theorem isTopologicalBasis_basicOpen (r : ℕ → ℕ → Prop) [IsTrans ℕ r] :
    IsTopologicalBasis (Set.range (basicOpen r)) where
  exists_subset_inter := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ I ⟨ha, hb⟩; obtain ⟨c, hc, hrac, hrbc⟩ := I.directed ha hb
    exact ⟨basicOpen r c, ⟨c, rfl⟩, hc, fun J hJc ↦ ⟨J.lower hJc hrac, J.lower hJc hrbc⟩⟩
  sUnion_eq := sUnion_eq_univ_iff.mpr fun I ↦ by
    obtain ⟨a, ha⟩ := I.nonempty; exact ⟨basicOpen r a, ⟨a, rfl⟩, ha⟩
  eq_generateFrom := rfl

/-- `TransitiveIdeal r` is $T_0$. -/
instance TransitiveIdeal.instT0Space (r : ℕ → ℕ → Prop) [IsTrans ℕ r] :
    T0Space (TransitiveIdeal r) :=
  ⟨fun _ _ h ↦ TransitiveIdeal.ext fun a ↦ h.mem_open_iff (isOpen_basicOpen r a)⟩

/-- `TransitiveIdeal r` is second-countable. -/
instance TransitiveIdeal.instSecondCountableTopology (r : ℕ → ℕ → Prop) [IsTrans ℕ r] :
    SecondCountableTopology (TransitiveIdeal r) :=
  ⟨⟨Set.range (basicOpen r), countable_range _, rfl⟩⟩

/-- `TransitiveIdeal r` is quasi-Polish via `sierpinskiEval (basicOpen r)`. -/
instance TransitiveIdeal.instIsQuasiPolishSpace (r : ℕ → ℕ → Prop) [IsTrans ℕ r] :
    IsQuasiPolishSpace (TransitiveIdeal r) := by
  have hc : ∀ a : ℕ, IsOpen {z : ℕ → Prop | z a} := fun a ↦ continuous_Prop.mp (continuous_apply a)
  have hlow : IsPi0Two (⋂ p : ℕ × ℕ, {z : ℕ → Prop | r p.2 p.1 → z p.1 → z p.2}) :=
    IsPi0Two.iInter_countable fun p ↦ by
      by_cases hp : r p.2 p.1
      · exact (show {z : ℕ → Prop | r p.2 p.1 → z p.1 → z p.2} = ({z | z p.1} ⇨ {z | z p.2}) by
          ext z; simp [hp]) ▸ IsPi0Two.himp_of_isOpen (hc p.1) (hc p.2)
      · exact (show {z : ℕ → Prop | r p.2 p.1 → z p.1 → z p.2} = Set.univ by
          ext z; simp [hp]) ▸ isOpen_univ.isPi0Two
  have hdir : IsPi0Two (⋂ p : ℕ × ℕ, ({z : ℕ → Prop | z p.1} ∩ {z | z p.2}) ⇨
      ⋃ (c : ℕ) (_ : r p.1 c ∧ r p.2 c), {z | z c}) := IsPi0Two.iInter_countable fun p ↦
    IsPi0Two.himp_of_isOpen ((hc p.1).inter (hc p.2))
      (isOpen_iUnion fun c ↦ isOpen_iUnion fun _ ↦ hc c)
  have hrange : Set.range (sierpinskiEval (basicOpen r)) =
      ((⋃ a : ℕ, {z : ℕ → Prop | z a}) ∩ ⋂ p : ℕ × ℕ, {z | r p.2 p.1 → z p.1 → z p.2}) ∩
        ⋂ p : ℕ × ℕ, ({z | z p.1} ∩ {z | z p.2}) ⇨
          ⋃ (c : ℕ) (_ : r p.1 c ∧ r p.2 c), {z | z c} := by
    ext z; simp only [mem_range, mem_inter_iff, mem_iUnion, mem_iInter, mem_himp_iff, mem_ofPred_eq,
      funext_iff, sierpinskiEval_apply, mem_basicOpen_iff, eq_iff_iff]
    refine ⟨fun ⟨I, hI⟩ ↦ ⟨⟨let ⟨a, ha⟩ := I.nonempty; ⟨a, (hI a).mp ha⟩,
      fun ⟨a, b⟩ hrba hza ↦ (hI b).mp (I.lower ((hI a).mpr hza) hrba)⟩, fun ⟨a, b⟩ ⟨hza, hzb⟩ ↦
        let ⟨c, hc', hrac, hrbc⟩ := I.directed ((hI a).mpr hza) ((hI b).mpr hzb)
        ⟨c, ⟨hrac, hrbc⟩, (hI c).mp hc'⟩⟩, fun ⟨⟨⟨a₀, ha₀⟩, hl⟩, hd⟩ ↦
      ⟨⟨{a | z a}, ⟨a₀, ha₀⟩, fun a b ha hrba ↦ hl (a, b) hrba ha, fun a b ha hb ↦
        let ⟨c, ⟨hrac, hrbc⟩, hzc⟩ := hd (a, b) ⟨ha, hb⟩; ⟨c, hzc, hrac, hrbc⟩⟩, fun _ ↦ Iff.rfl⟩⟩
  exact ⟨⟨sierpinskiEval (basicOpen r), isEmbedding_sierpinskiEval (isTopologicalBasis_basicOpen r),
    hrange ▸ ((isOpen_iUnion hc).isPi0Two.inter hlow).inter hdir⟩⟩

/-! ### 2. Admissible enumeration representation `idealRep` -/

section IdealRepresentation

/-- Enumeration representation of `TransitiveIdeal r`: `p` names `I` iff `Set.range p = I`. -/
def idealRep (r : ℕ → ℕ → Prop) [IsTrans ℕ r] : Representation (TransitiveIdeal r) where
  toPFun p := ⟨(∀ ⦃a b : ℕ⦄, a ∈ Set.range p → r b a → b ∈ Set.range p) ∧
      ∀ ⦃a b : ℕ⦄, a ∈ Set.range p → b ∈ Set.range p → ∃ c ∈ Set.range p, r a c ∧ r b c,
    fun h ↦ ⟨Set.range p, range_nonempty p, h.1, h.2⟩⟩
  surjective I := by
    obtain ⟨p, hp⟩ := (Set.to_countable (I : Set ℕ)).exists_eq_range I.nonempty
    exact ⟨p, ⟨by rw [← hp]; exact I.lower, by rw [← hp]; exact I.directed⟩,
      SetLike.coe_injective hp.symm⟩

theorem idealRep_apply_def (r : ℕ → ℕ → Prop) [IsTrans ℕ r] (p : ℕ → ℕ) : idealRep r p =
    ⟨(∀ ⦃a b : ℕ⦄, a ∈ Set.range p → r b a → b ∈ Set.range p) ∧
        ∀ ⦃a b : ℕ⦄, a ∈ Set.range p → b ∈ Set.range p → ∃ c ∈ Set.range p, r a c ∧ r b c,
      fun h ↦ ⟨Set.range p, range_nonempty p, h.1, h.2⟩⟩ := by rfl

@[simp, grind =] theorem mem_idealRep_iff {r : ℕ → ℕ → Prop} [IsTrans ℕ r] {p : ℕ → ℕ}
    {I : TransitiveIdeal r} : I ∈ idealRep r p ↔ Set.range p = (I : Set ℕ) := by
  rw [idealRep_apply_def, Part.mem_mk_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun hp ↦ ⟨⟨?_, ?_⟩, SetLike.coe_injective hp⟩⟩
  · rw [hp]; exact I.lower
  · rw [hp]; exact I.directed

@[simp, grind =] theorem isName_idealRep_iff {r : ℕ → ℕ → Prop} [IsTrans ℕ r] {p : ℕ → ℕ}
    {I : TransitiveIdeal r} : (idealRep r).IsName p I ↔ Set.range p = (I : Set ℕ) :=
  ((idealRep r).isName_iff_mem).trans mem_idealRep_iff

theorem idealRep_dom (r : ℕ → ℕ → Prop) [IsTrans ℕ r] :
    (idealRep r).dom = {p : ℕ → ℕ | ∃ I : TransitiveIdeal r, Set.range p = (I : Set ℕ)} := by
  ext p; simp

@[simp, grind =] theorem coe_eval_idealRep {r : ℕ → ℕ → Prop} [IsTrans ℕ r] {p : ℕ → ℕ}
    (hp : p ∈ (idealRep r).dom) : (((idealRep r).eval p hp : TransitiveIdeal r) : Set ℕ) =
      Set.range p :=
  (isName_idealRep_iff.mp ((idealRep r).isName_eval hp)).symm

@[grind =] theorem coe_restrictDom_idealRep {r : ℕ → ℕ → Prop} [IsTrans ℕ r]
    (u : (idealRep r).dom) :
    (((idealRep r).restrictDom u : TransitiveIdeal r) : Set ℕ) = Set.range u.1 :=
  coe_eval_idealRep u.2

private lemma exists_cylinder_idealRep_name {r : ℕ → ℕ → Prop} [IsTrans ℕ r] (p : ℕ → ℕ) (n : ℕ)
    (J : TransitiveIdeal r) (hJ : ∀ i < n, p i ∈ J) :
    ∃ p' ∈ PiNat.cylinder p n, Set.range p' = (J : Set ℕ) := by
  obtain ⟨e, he⟩ := (Set.to_countable (J : Set ℕ)).exists_eq_range J.nonempty
  let p' : ℕ → ℕ := fun k ↦ if k < n then p k else e (k - n)
  refine ⟨p', PiNat.mem_cylinder_iff.mpr fun i hi ↦ by simp [p', hi], Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨k, rfl⟩; by_cases hk : k < n
    · simpa [p', hk] using hJ k hk
    · simp only [p', hk, ↓reduceIte]; rw [he]; exact mem_range_self _
  · rw [he]; rintro _ ⟨m, rfl⟩; exact ⟨n + m, by simp [p']⟩

/-- The enumeration representation `idealRep r` is continuous. -/
theorem isContinuous_idealRep (r : ℕ → ℕ → Prop) [IsTrans ℕ r] : (idealRep r).IsContinuous := by
  rw [(idealRep r).isContinuous_iff, continuous_generateFrom_iff]; rintro _ ⟨a, rfl⟩
  have hpre : (idealRep r).restrictDom ⁻¹' basicOpen r a =
      ⋃ n : ℕ, ((fun p : ℕ → ℕ ↦ p n) ∘ Subtype.val) ⁻¹' ({a} : Set ℕ) := by
    ext u; have hcoe := coe_restrictDom_idealRep u
    simp only [mem_preimage, mem_basicOpen_iff, ← SetLike.mem_coe, hcoe, mem_range, mem_iUnion,
      Function.comp_apply, mem_singleton_iff]
  exact hpre ▸ isOpen_iUnion fun n ↦
    (isOpen_discrete ({a} : Set ℕ)).preimage ((continuous_apply n).comp continuous_subtype_val)

private lemma isOpen_of_isOpen_restrictDom {r : ℕ → ℕ → Prop} [IsTrans ℕ r] {X : Type*}
    [TopologicalSpace X] {f : X → TransitiveIdeal r} (hf : IsInducing f) {δ : Representation X}
    (hδ : ∀ p x, δ.IsName p x ↔ Set.range p = (f x : Set ℕ)) {U : Set X}
    (hU : IsOpen (δ.restrictDom ⁻¹' U)) : IsOpen U := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨W, hWo, hWpre⟩ := isOpen_induced_iff.mp hU; obtain ⟨p, hp⟩ := δ.exists_isName x
  have hpU : δ.restrictDom ⟨p, hp.mem_dom⟩ ∈ U := by
    rwa [δ.restrictDom_apply, hp.eval_eq hp.mem_dom]
  obtain ⟨n, hn⟩ :=
    exists_cylinder_subset_of_isOpen hWo ((Set.ext_iff.mp hWpre ⟨p, hp.mem_dom⟩).mpr hpU)
  refine ⟨⋂ i : Fin n, f ⁻¹' basicOpen r (p i), fun y hy ↦ ?_,
    isOpen_iInter_of_finite fun i : Fin n ↦ (isOpen_basicOpen r (p i)).preimage hf.continuous, ?_⟩
  · obtain ⟨p', hp'cyl, hp'range⟩ := exists_cylinder_idealRep_name p n (f y) fun i hi ↦
      (mem_iInter.mp hy ⟨i, hi⟩ : p i ∈ f y)
    have hp'name : δ.IsName p' y := (hδ p' y).mpr hp'range
    have hp'U : δ.restrictDom ⟨p', hp'name.mem_dom⟩ ∈ U :=
      (Set.ext_iff.mp hWpre ⟨p', hp'name.mem_dom⟩).mp (hn hp'cyl)
    rwa [δ.restrictDom_apply, hp'name.eval_eq hp'name.mem_dom] at hp'U
  · simp only [mem_iInter, mem_preimage, mem_basicOpen_iff, ← SetLike.mem_coe, ← (hδ p x).mp hp]
    exact fun i ↦ mem_range_self i.1

/-- The final topology of `idealRep r` equals the ideal topology on `TransitiveIdeal r`. -/
theorem finalTopology_idealRep (r : ℕ → ℕ → Prop) [IsTrans ℕ r] :
    (idealRep r).finalTopology = TransitiveIdeal.instTopologicalSpace r := by
  ext U; rw [(idealRep r).isOpen_finalTopology_iff]
  exact ⟨isOpen_of_isOpen_restrictDom IsInducing.id fun _ _ ↦ isName_idealRep_iff,
    fun hU ↦ hU.preimage (((idealRep r).isContinuous_iff).mp (isContinuous_idealRep r))⟩

private def idealForces {r : ℕ → ℕ → Prop} [IsTrans ℕ r] (σ : Representation (TransitiveIdeal r))
    (w : List ℕ) (a : ℕ) : Prop := ∀ v : σ.dom, v.1 ∈ PiNat.wordCylinder w → a ∈ σ.restrictDom v

private noncomputable def idealTranslator {r : ℕ → ℕ → Prop} [IsTrans ℕ r]
    (σ : Representation (TransitiveIdeal r)) : List ℕ → List ℕ :=
  List.reverseRec [] fun w x prev ↦ prev ++ (List.range (w.length + 1)).filter fun a ↦
    @decide (idealForces σ (w ++ [x]) a) (Classical.propDecidable _)

private lemma exists_idealForces_prefixWord {r : ℕ → ℕ → Prop} [IsTrans ℕ r]
    {σ : Representation (TransitiveIdeal r)} (hσ : σ.IsContinuous) (u : σ.dom) {a : ℕ}
    (ha : a ∈ σ.restrictDom u) : ∃ m : ℕ, idealForces σ (prefixWord u.1 m) a := by
  obtain ⟨W, hWo, hWpre⟩ := isOpen_induced_iff.mp
    ((isOpen_basicOpen r a).preimage ((σ.isContinuous_iff).mp hσ))
  obtain ⟨m, hm⟩ := exists_cylinder_subset_of_isOpen hWo ((Set.ext_iff.mp hWpre u).mpr ha)
  refine ⟨m, fun v hv ↦ ?_⟩
  have hpre : prefixWord u.1 m <+: prefixWord v.1 m := by
    simpa using mem_wordCylinder_iff_isPrefix_prefixWord.mp hv
  exact (Set.ext_iff.mp hWpre v).mp
    (hm (prefixWord_eq_iff_cylinder.mp (hpre.eq_of_length_le (by simp))))

private lemma mem_restrictDom_of_mem_idealTranslator {r : ℕ → ℕ → Prop} [IsTrans ℕ r]
    {σ : Representation (TransitiveIdeal r)} (u : σ.dom) :
    ∀ {n b : ℕ}, b ∈ idealTranslator σ (prefixWord u.1 n) → b ∈ σ.restrictDom u
  | 0, _, hb => by simp [idealTranslator] at hb
  | n + 1, b, hb => by
    rw [prefixWord_succ, idealTranslator, List.reverseRec_concat] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact mem_restrictDom_of_mem_idealTranslator u hb
    · rw [List.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _),
        ← prefixWord_succ] at hb
      exact hb.2 u (mem_wordCylinder_iff_isPrefix_prefixWord.mpr (by simp))

/-- `idealRep r` is an admissible representation for `TransitiveIdeal r`. -/
theorem isAdmissibleFor_idealRep (r : ℕ → ℕ → Prop) [IsTrans ℕ r] :
    (idealRep r).IsAdmissibleFor := by
  refine ((idealRep r).isAdmissibleFor_iff).mpr ⟨isContinuous_idealRep r, fun σ hσ ↦ ?_⟩
  have hmono : IsPrefixMonotone (idealTranslator σ) := by
    rw [isPrefixMonotone_iff]; rintro u _ ⟨t, rfl⟩; induction t using List.reverseRecOn with
    | nil => simp
    | append_singleton t x ih =>
      dsimp only [idealTranslator] at ih ⊢; rw [← List.append_assoc, List.reverseRec_concat]
      exact ih.trans (List.prefix_append _ _)
  have hstep : ∀ (u : σ.dom) {m a n : ℕ}, idealForces σ (prefixWord u.1 m) a → m ≤ n + 1 →
      a ≤ n → a ∈ (List.range ((prefixWord u.1 n).length + 1)).filter fun b ↦
        @decide (idealForces σ (prefixWord u.1 n ++ [u.1 n]) b) (Classical.propDecidable _) :=
    fun u m a n hm hmn han ↦ by
      rw [List.mem_filter, List.mem_range, length_prefixWord,
        @decide_eq_true_iff _ (Classical.propDecidable _), ← prefixWord_succ]
      exact ⟨Nat.lt_succ_of_le han, fun v hv ↦
        hm v ((prefixWord_isPrefix_iff.mpr hmn).wordCylinder_subset hv)⟩
  have hdom : ∀ u : σ.dom, (evalWordMachine (idealTranslator σ) u.1).Dom := fun u ↦ by
    obtain ⟨a₀, ha₀⟩ := (σ.restrictDom u).nonempty
    obtain ⟨m₀, hm₀⟩ := exists_idealForces_prefixWord hσ u ha₀
    have hgrow : ∀ k : ℕ, k ≤ (idealTranslator σ (prefixWord u.1 (max m₀ a₀ + k))).length := by
      intro k; induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hpos : 1 ≤ ((List.range ((prefixWord u.1 (max m₀ a₀ + k)).length + 1)).filter fun b ↦
            @decide (idealForces σ (prefixWord u.1 (max m₀ a₀ + k) ++ [u.1 (max m₀ a₀ + k)]) b)
              (Classical.propDecidable _)).length :=
          List.length_pos_of_mem (hstep u hm₀ ((le_max_left m₀ a₀).trans (by omega))
            ((le_max_right m₀ a₀).trans (by omega)))
        have hlen : (idealTranslator σ (prefixWord u.1 (max m₀ a₀ + k + 1))).length =
            (idealTranslator σ (prefixWord u.1 (max m₀ a₀ + k))).length +
              ((List.range ((prefixWord u.1 (max m₀ a₀ + k)).length + 1)).filter fun b ↦
                @decide (idealForces σ (prefixWord u.1 (max m₀ a₀ + k) ++
                  [u.1 (max m₀ a₀ + k)]) b) (Classical.propDecidable _)).length := by
          rw [prefixWord_succ, idealTranslator, List.reverseRec_concat, List.length_append]; rfl
        rw [show max m₀ a₀ + (k + 1) = max m₀ a₀ + k + 1 by omega, hlen]; omega
    exact hmono.evalWordMachine_dom_iff.mpr fun k ↦
      ⟨max m₀ a₀ + (k + 1), Nat.lt_of_succ_le (hgrow (k + 1))⟩
  let G : σ.dom → ℕ → ℕ := fun u ↦ (evalWordMachine (idealTranslator σ) u.1).get (hdom u)
  classical
  let F : (ℕ → ℕ) → (ℕ → ℕ) := fun w ↦ if hw : w ∈ σ.dom then G ⟨w, hw⟩ else fun _ ↦ 0
  refine (Representation.translates_iff_exists σ (idealRep r)).mpr ⟨F,
    continuousOn_iff_continuous_domRestrict.mpr
      ((show σ.dom.domRestrict F = G from funext fun u ↦ dite_eq_left u.2) ▸
        hmono.continuous_evalWordMachine.comp (continuous_subtype_val.subtype_mk hdom)),
    fun w I hw ↦ ?_⟩
  have hw_dom : w ∈ σ.dom := hw.mem_dom
  have hI : σ.restrictDom ⟨w, hw_dom⟩ = I := by rw [σ.restrictDom_apply, hw.eval_eq hw_dom]
  rw [isName_idealRep_iff]; dsimp only [F]; rw [dite_eq_left hw_dom, ← hI]; ext a; constructor
  · rintro ⟨i, rfl⟩; obtain ⟨n, hn⟩ := hmono.evalWordMachine_dom_iff.mp (hdom ⟨w, hw_dom⟩) i
    rw [show G ⟨w, hw_dom⟩ i = _ from hmono.evalWordMachine_get_apply (hdom := hdom ⟨w, hw_dom⟩) hn]
    exact mem_restrictDom_of_mem_idealTranslator ⟨w, hw_dom⟩ (List.getElem_mem hn)
  · intro ha; obtain ⟨m, hm⟩ := exists_idealForces_prefixWord hσ ⟨w, hw_dom⟩ ha
    have hmem : a ∈ idealTranslator σ (prefixWord w (max m a + 1)) := by
      rw [prefixWord_succ, idealTranslator, List.reverseRec_concat]
      exact List.mem_append_right _ (hstep ⟨w, hw_dom⟩ hm ((le_max_left m a).trans (Nat.le_succ _))
        (le_max_right m a))
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨i, (hmono.evalWordMachine_get_apply (hdom := hdom ⟨w, hw_dom⟩) hi).trans hget⟩

/-- `idealRep r` is an admissible representation (`Weihrauch.Representation.IsAdmissibleRep`). -/
theorem isAdmissibleRep_idealRep (r : ℕ → ℕ → Prop) [IsTrans ℕ r] :
    (idealRep r).IsAdmissibleRep := by
  rw [(idealRep r).isAdmissibleRep_iff, finalTopology_idealRep]; exact isAdmissibleFor_idealRep r

/-- `(idealRep r).subtype (· ∈ S)` is continuous on any subspace `S : Set (TransitiveIdeal r)`. -/
theorem isContinuous_subtype_idealRep (r : ℕ → ℕ → Prop) [IsTrans ℕ r]
    (S : Set (TransitiveIdeal r)) : ((idealRep r).subtype (· ∈ S)).IsContinuous :=
  (isContinuous_idealRep r).subtype (· ∈ S)

/-- The final topology of `(idealRep r).subtype (· ∈ S)` equals the subspace topology on `S`. -/
theorem finalTopology_subtype_idealRep (r : ℕ → ℕ → Prop) [IsTrans ℕ r]
    (S : Set (TransitiveIdeal r)) :
    ((idealRep r).subtype (· ∈ S)).finalTopology = instTopologicalSpaceSubtype := by
  let δS : Representation S := (idealRep r).subtype (· ∈ S)
  ext U; rw [δS.isOpen_finalTopology_iff]
  exact ⟨isOpen_of_isOpen_restrictDom IsInducing.subtypeVal fun p x ↦
      ((idealRep r).isName_subtype_iff (· ∈ S)).trans isName_idealRep_iff,
    fun hU ↦ hU.preimage ((δS.isContinuous_iff).mp (isContinuous_subtype_idealRep r S))⟩

/-- `(idealRep r).subtype (· ∈ S)` is admissible for the subspace topology on `S`. -/
theorem isAdmissibleFor_subtype_idealRep (r : ℕ → ℕ → Prop) [IsTrans ℕ r]
    (S : Set (TransitiveIdeal r)) : ((idealRep r).subtype (· ∈ S)).IsAdmissibleFor :=
  (isAdmissibleFor_idealRep r).subtype (· ∈ S)

/-- `(idealRep r).subtype (· ∈ S)` is an admissible representation (`IsAdmissibleRep`). -/
theorem isAdmissibleRep_subtype_idealRep (r : ℕ → ℕ → Prop) [IsTrans ℕ r]
    (S : Set (TransitiveIdeal r)) : ((idealRep r).subtype (· ∈ S)).IsAdmissibleRep := by
  rw [((idealRep r).subtype (· ∈ S)).isAdmissibleRep_iff, finalTopology_subtype_idealRep]
  exact isAdmissibleFor_subtype_idealRep r S

end IdealRepresentation

/-! ### 3. Oracle Type-2 computability and topological continuity -/

section OracleType2

/-- Type-2 computability of a partial stream operator `F` relative to a total oracle `O : ℕ → ℕ`. -/
def IsType2ComputableIn (O : ℕ → ℕ) (F : (ℕ → ℕ) →. (ℕ → ℕ)) : Prop :=
  ∃ φ : List ℕ → List ℕ, ComputableIn {(O : ℕ →. ℕ)} φ ∧ IsPrefixMonotone φ ∧ F = evalWordMachine φ

theorem isType2ComputableIn_def (O : ℕ → ℕ) (F : (ℕ → ℕ) →. (ℕ → ℕ)) :
    IsType2ComputableIn O F = ∃ φ : List ℕ → List ℕ,
      ComputableIn {(O : ℕ →. ℕ)} φ ∧ IsPrefixMonotone φ ∧ F = evalWordMachine φ := by rfl

theorem isType2ComputableIn_iff {O : ℕ → ℕ} {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    IsType2ComputableIn O F ↔ ∃ φ : List ℕ → List ℕ,
      ComputableIn {(O : ℕ →. ℕ)} φ ∧ IsPrefixMonotone φ ∧ F = evalWordMachine φ := Iff.rfl

/-- Unrelativized Type-2 computability implies oracle Type-2 computability in any oracle `O`. -/
theorem IsType2Computable.isType2ComputableIn {F : (ℕ → ℕ) →. (ℕ → ℕ)} (hF : IsType2Computable F)
    (O : ℕ → ℕ) : IsType2ComputableIn O F :=
  let ⟨φ, hc, hφ, heq⟩ := isType2Computable_iff.mp hF
  ⟨φ, hc.computableIn, hφ, heq⟩

/-- Every oracle Type-2 computable operator is Type-2 continuous. -/
theorem IsType2ComputableIn.isType2Continuous {O : ℕ → ℕ} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : IsType2ComputableIn O F) : IsType2Continuous F :=
  let ⟨φ, _, hφ, heq⟩ := hF
  isType2Continuous_iff.mpr ⟨φ, hφ, heq⟩

/-- Type-2 computability relative to a computable oracle `O` implies Type-2 computability. -/
theorem IsType2ComputableIn.isType2Computable_of_computable {O : ℕ → ℕ} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hO : Computable O) (hF : IsType2ComputableIn O F) : IsType2Computable F :=
  let ⟨φ, hc, hφ, heq⟩ := hF
  isType2Computable_iff.mpr
    ⟨φ, hc.partrec_of_oracle fun _ hg ↦ (Set.mem_singleton_iff.mp hg) ▸ hO.partrec, hφ, heq⟩

/-- The partial identity on Baire space is Type-2 computable in any oracle `O`. -/
theorem IsType2ComputableIn.id (O : ℕ → ℕ) : IsType2ComputableIn O (PFun.id (ℕ → ℕ)) :=
  IsType2Computable.id.isType2ComputableIn O

/-- Oracle Type-2 computable operators are closed under Kleisli composition. -/
theorem IsType2ComputableIn.comp {O : ℕ → ℕ} {F₂ F₁ : (ℕ → ℕ) →. (ℕ → ℕ)}
    (h₂ : IsType2ComputableIn O F₂) (h₁ : IsType2ComputableIn O F₁) :
    IsType2ComputableIn O (fun p ↦ (F₁ p).bind F₂) := by
  obtain ⟨φ₂, hc₂, hφ₂, rfl⟩ := h₂; obtain ⟨φ₁, hc₁, hφ₁, rfl⟩ := h₁
  exact ⟨φ₂ ∘ φ₁, hc₂.comp hc₁, hφ₂.comp hφ₁, (hφ₁.evalWordMachine_comp hφ₂).symm⟩

/-- A constant stream map whose value is computable in `{O}` is Type-2 computable in `O`. -/
theorem IsType2ComputableIn.const {O : ℕ → ℕ} {q₀ : ℕ → ℕ}
    (hq₀ : ComputableIn {(O : ℕ →. ℕ)} q₀) :
    IsType2ComputableIn O (fun _ : ℕ → ℕ ↦ Part.some q₀) := by
  have hf : ComputableIn₂ {(O : ℕ →. ℕ)} (fun (_ : Unit) k ↦ q₀ k) := hq₀.comp ComputableIn.snd
  have hseg : ComputableIn {(O : ℕ →. ℕ)} (fun p : Unit × ℕ ↦ (List.range p.2).map q₀) :=
    ComputableIn₂.list_range_map hf
  let φ : List ℕ → List ℕ := fun w ↦ (List.range w.length).map q₀
  have hφ_mono : IsPrefixMonotone φ := isPrefixMonotone_iff.mpr fun u v huv ↦ by
    rw [List.prefix_iff_eq_take]; dsimp only [φ]
    rw [List.length_map, List.length_range, ← List.map_take, List.take_range,
      min_eq_left huv.length_le]
  refine ⟨φ, hseg.comp (ComputableIn.pair (ComputableIn.const ()) Primrec.list_length.computableIn),
    hφ_mono, PFun.ext fun p q ↦ ?_⟩
  rw [Part.mem_some_iff, hφ_mono.mem_evalWordMachine_iff_exists_getElem?, funext_iff]
  refine ⟨fun hq k ↦ ⟨k + 1, by simp [φ, hq k]⟩, fun hall k ↦ ?_⟩
  obtain ⟨n, hn⟩ := hall k; obtain ⟨hk, hval⟩ := List.getElem?_eq_some_iff.mp hn
  simp only [φ, List.length_map, List.length_range, length_prefixWord] at hk
  simpa [φ, hk] using hval.symm

/-- A partial operator on Baire space is Type-2 continuous iff it is Type-2 computable relative to
some total oracle `O : ℕ → ℕ`. -/
theorem isType2Continuous_iff_exists_isType2ComputableIn {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    IsType2Continuous F ↔ ∃ O : ℕ → ℕ, IsType2ComputableIn O F := by
  refine ⟨fun hF ↦ ?_, fun ⟨O, hF⟩ ↦ hF.isType2Continuous⟩
  obtain ⟨φ, hφ, rfl⟩ := isType2Continuous_iff.mp hF
  let O : ℕ → ℕ := fun n ↦ ((Encodable.decode (α := List ℕ) n).map φ).elim 0 Encodable.encode
  have hO : ComputableIn {(O : ℕ →. ℕ)} O := RecursiveIn.oracle (O : ℕ →. ℕ) (Set.mem_singleton _)
  have hdec : ComputableIn {(O : ℕ →. ℕ)}
      (fun m : ℕ ↦ (Encodable.decode (α := List ℕ) m).getD []) :=
    (Primrec.option_getD.comp Primrec.decode (Primrec.const ([] : List ℕ))).computableIn
  have hcomp : ComputableIn {(O : ℕ →. ℕ)}
      (fun w : List ℕ ↦ (Encodable.decode (α := List ℕ) (O (Encodable.encode w))).getD []) :=
    hdec.comp (hO.comp Primrec.encode.computableIn)
  have hφ_eq : (fun w ↦ (Encodable.decode (α := List ℕ) (O (Encodable.encode w))).getD []) = φ :=
    funext fun w ↦ by
      dsimp only [O]; rw [Encodable.encodek, Option.map_some, Option.elim_some, Encodable.encodek,
        Option.getD_some]
  exact ⟨O, φ, hφ_eq ▸ hcomp, hφ, rfl⟩

/-- Represented computability of `f : X →. Y` relative to a total oracle `O : ℕ → ℕ`. -/
def IsComputableMapIn {X Y : Type*} (O : ℕ → ℕ) (δX : Representation X) (δY : Representation Y)
    (f : X →. Y) : Prop :=
  ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2ComputableIn O F ∧ IsRealizer δX δY f F

theorem isComputableMapIn_def {X Y : Type*} (O : ℕ → ℕ) (δX : Representation X)
    (δY : Representation Y) (f : X →. Y) : IsComputableMapIn O δX δY f =
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2ComputableIn O F ∧ IsRealizer δX δY f F := by rfl

theorem isComputableMapIn_iff {X Y : Type*} {O : ℕ → ℕ}
    {δX : Representation X} {δY : Representation Y} {f : X →. Y} :
    IsComputableMapIn O δX δY f ↔
      ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2ComputableIn O F ∧ IsRealizer δX δY f F := Iff.rfl

/-- Every `(δX, δY)`-computable map is computable in any oracle `O`. -/
theorem IsComputableMap.isComputableMapIn {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {f : X →. Y} (hf : IsComputableMap δX δY f) (O : ℕ → ℕ) :
    IsComputableMapIn O δX δY f :=
  let ⟨F, hF, hreal⟩ := isComputableMap_iff.mp hf
  ⟨F, hF.isType2ComputableIn O, hreal⟩

/-- Every oracle-computable partial map is represented continuous. -/
theorem IsComputableMapIn.isContinuousMap {X Y : Type*} {O : ℕ → ℕ} {δX : Representation X}
    {δY : Representation Y} {f : X →. Y} (hf : IsComputableMapIn O δX δY f) :
    IsContinuousMap δX δY f :=
  let ⟨F, hF, hreal⟩ := hf
  isContinuousMap_iff.mpr ⟨F, hF.isType2Continuous, hreal⟩

/-- Map computability relative to a computable oracle `O` implies map computability. -/
theorem IsComputableMapIn.isComputableMap_of_computable {X Y : Type*} {O : ℕ → ℕ}
    {δX : Representation X} {δY : Representation Y} {f : X →. Y}
    (hO : Computable O) (hf : IsComputableMapIn O δX δY f) : IsComputableMap δX δY f :=
  let ⟨F, hF, hreal⟩ := hf
  isComputableMap_iff.mpr ⟨F, hF.isType2Computable_of_computable hO, hreal⟩

/-- `PFun.id X` is computable in any oracle `O`. -/
theorem IsComputableMapIn.id {X : Type*} (O : ℕ → ℕ) (δ : Representation X) :
    IsComputableMapIn O δ δ (PFun.id X) := (IsComputableMap.id δ).isComputableMapIn O

/-- A constant map whose target has a `δY`-name computable in `{O}` is computable in `O`. -/
theorem IsComputableMapIn.const {X Y : Type*} {O : ℕ → ℕ} (δX : Representation X)
    {δY : Representation Y} {y₀ : Y}
    (hy₀ : ∃ q₀ : ℕ → ℕ, ComputableIn {(O : ℕ →. ℕ)} q₀ ∧ y₀ ∈ δY q₀) :
    IsComputableMapIn O δX δY ((fun _ : X ↦ y₀) : X →. Y) :=
  let ⟨q₀, hq₀, hyq₀⟩ := hy₀
  ⟨fun _ ↦ Part.some q₀, IsType2ComputableIn.const hq₀,
    isRealizer_lift_iff.mpr fun _ _ _ ↦ ⟨q₀, Part.mem_some q₀, hyq₀⟩⟩

/-- Oracle-computable partial maps are closed under `PFun.comp`. -/
theorem IsComputableMapIn.comp {X Y Z : Type*} {O : ℕ → ℕ} {δX : Representation X}
    {δY : Representation Y} {δZ : Representation Z} {g : Y →. Z} {f : X →. Y}
    (hg : IsComputableMapIn O δY δZ g) (hf : IsComputableMapIn O δX δY f) :
    IsComputableMapIn O δX δZ (g.comp f) :=
  let ⟨G, hG, hrG⟩ := hg
  let ⟨F, hF, hrF⟩ := hf
  ⟨fun p ↦ (F p).bind G, hG.comp hF, hrG.comp hrF⟩

/-- Oracle-computable total maps are closed under function composition. -/
theorem IsComputableMapIn.comp_total {X Y Z : Type*} {O : ℕ → ℕ} {δX : Representation X}
    {δY : Representation Y} {δZ : Representation Z} {g : Y → Z} {f : X → Y}
    (hg : IsComputableMapIn O δY δZ (g : Y →. Z)) (hf : IsComputableMapIn O δX δY (f : X →. Y)) :
    IsComputableMapIn O δX δZ ((g ∘ f : X → Z) : X →. Z) := by
  rw [PFun.coe_comp g f]; exact hg.comp hf

/-- A partial map is `(δX, δY)`-continuous iff it is `(δX, δY)`-computable relative to some total
oracle `O : ℕ → ℕ`. -/
theorem isContinuousMap_iff_exists_isComputableMapIn {X Y : Type*}
    {δX : Representation X} {δY : Representation Y} {f : X →. Y} :
    IsContinuousMap δX δY f ↔ ∃ O : ℕ → ℕ, IsComputableMapIn O δX δY f := by
  rw [isContinuousMap_iff]
  simp_rw [isType2Continuous_iff_exists_isType2ComputableIn, isComputableMapIn_iff]
  exact ⟨fun ⟨F, ⟨O, hF⟩, hreal⟩ ↦ ⟨O, F, hF, hreal⟩, fun ⟨O, F, hF, hreal⟩ ↦ ⟨F, ⟨O, hF⟩, hreal⟩⟩

/-- Every `(δX, δY)`-continuous total map from `δX.finalTopology` into a continuous representation
is topologically continuous. -/
theorem IsContinuousMap.continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {δX : Representation X} {δY : Representation Y} (hX : ‹TopologicalSpace X› = δX.finalTopology)
    (hY : δY.IsContinuous) {f : X → Y} (hf : IsContinuousMap δX δY (f : X →. Y)) :
    Continuous f := by
  obtain ⟨G, hG, hreal⟩ := (isContinuousMap_lift_iff_subspace_continuous δX δY f).mp hf
  have heq : f ∘ δX.restrictDom = δY.restrictDom ∘ G := funext fun u ↦
    (((δY.isName_iff_mem).mpr (hreal u (δX.isName_restrictDom u))).eval_eq (G u).2).symm
  rw [hX, δX.continuous_finalTopology_iff, heq]; exact ((δY.isContinuous_iff).mp hY).comp hG

/-- Every `(δX, δY)`-computable total map from `δX.finalTopology` into a continuous representation
is topologically continuous. -/
theorem IsComputableMap.continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {δX : Representation X} {δY : Representation Y} (hX : ‹TopologicalSpace X› = δX.finalTopology)
    (hY : δY.IsContinuous) {f : X → Y} (hf : IsComputableMap δX δY (f : X →. Y)) : Continuous f :=
  hf.isContinuousMap.continuous hX hY

end OracleType2

/-! ### 4. Computable homeomorphisms, c.e. open sets, and effective $\Pi^0_2$-subspaces -/

section ComputableHomeomorph

/-- A computable homeomorphism between represented topological spaces `(X, δX)` and `(Y, δY)`. -/
structure ComputableHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (δX : Representation X) (δY : Representation Y) where
  /-- Underlying topological homeomorphism `X ≃ₜ Y`. -/
  toHomeomorph : X ≃ₜ Y
  /-- Forward map is `(δX, δY)`-computable. -/
  isComputableMap_toFun : IsComputableMap δX δY ((toHomeomorph : X → Y) : X →. Y)
  /-- Inverse map is `(δY, δX)`-computable. -/
  isComputableMap_invFun : IsComputableMap δY δX ((toHomeomorph.symm : Y → X) : Y →. X)

namespace ComputableHomeomorph
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {δX : Representation X} {δY : Representation Y} {δZ : Representation Z}

/-- `EquivLike` instance on `ComputableHomeomorph δX δY`. -/
instance instEquivLike : EquivLike (ComputableHomeomorph δX δY) X Y where
  coe e := e.toHomeomorph; inv e := e.toHomeomorph.symm
  left_inv e := e.toHomeomorph.left_inv; right_inv e := e.toHomeomorph.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

@[simp, grind =] theorem coe_toHomeomorph (e : ComputableHomeomorph δX δY) :
    (e.toHomeomorph : X → Y) = e := by rfl

@[ext] theorem ext {e₁ e₂ : ComputableHomeomorph δX δY} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Identity computable homeomorphism on `(X, δX)`. -/
@[refl] def refl (δX : Representation X) : ComputableHomeomorph δX δX :=
  ⟨Homeomorph.refl X, IsComputableMap.id δX, IsComputableMap.id δX⟩

@[simp, grind =] theorem refl_apply (δX : Representation X) (x : X) : refl δX x = x := by rfl

/-- Inverse of a computable homeomorphism. -/
@[symm] def symm (e : ComputableHomeomorph δX δY) : ComputableHomeomorph δY δX :=
  ⟨e.toHomeomorph.symm, e.isComputableMap_invFun, e.isComputableMap_toFun⟩

@[simp, grind =] theorem symm_apply_apply (e : ComputableHomeomorph δX δY) (x : X) :
    e.symm (e x) = x := e.toHomeomorph.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : ComputableHomeomorph δX δY) (y : Y) :
    e (e.symm y) = y := e.toHomeomorph.apply_symm_apply y

@[simp, grind =] theorem coe_toHomeomorph_symm (e : ComputableHomeomorph δX δY) :
    (e.toHomeomorph.symm : Y → X) = e.symm := by rfl

/-- Composition of computable homeomorphisms. -/
def trans (e₁ : ComputableHomeomorph δX δY) (e₂ : ComputableHomeomorph δY δZ) :
    ComputableHomeomorph δX δZ :=
  ⟨e₁.toHomeomorph.trans e₂.toHomeomorph,
    e₂.isComputableMap_toFun.comp_total e₁.isComputableMap_toFun,
    e₁.isComputableMap_invFun.comp_total e₂.isComputableMap_invFun⟩

@[simp, grind =] theorem trans_apply (e₁ : ComputableHomeomorph δX δY)
    (e₂ : ComputableHomeomorph δY δZ) (x : X) : e₁.trans e₂ x = e₂ (e₁ x) := by rfl

/-- Construct a `ComputableHomeomorph` from a bijection `e : X ≃ Y` whose forward and inverse maps
are computable, when `X` and `Y` carry `δX.finalTopology` and `δY.finalTopology`. -/
def ofEquiv (hX : ‹TopologicalSpace X› = δX.finalTopology)
    (hY : ‹TopologicalSpace Y› = δY.finalTopology) (e : X ≃ Y)
    (hf : IsComputableMap δX δY ((e : X → Y) : X →. Y))
    (hg : IsComputableMap δY δX ((e.symm : Y → X) : Y →. X)) : ComputableHomeomorph δX δY :=
  ⟨{ toEquiv := e, continuous_toFun := hf.continuous hX (hY ▸ δY.isContinuous_finalTopology),
     continuous_invFun := hg.continuous hY (hX ▸ δX.isContinuous_finalTopology) }, hf, hg⟩

@[simp, grind =] theorem ofEquiv_apply (hX : ‹TopologicalSpace X› = δX.finalTopology)
    (hY : ‹TopologicalSpace Y› = δY.finalTopology) (e : X ≃ Y)
    (hf : IsComputableMap δX δY ((e : X → Y) : X →. Y))
    (hg : IsComputableMap δY δX ((e.symm : Y → X) : Y →. X)) (x : X) :
    ofEquiv hX hY e hf hg x = e x := by rfl

end ComputableHomeomorph
end ComputableHomeomorph

section EffectivePointclasses

private lemma rePred_comp' {α β : Type*} [Primcodable α] [Primcodable β]
    {R : β → Prop} (hR : REPred R) {f : α → β} (hf : Computable f) :
    REPred fun a ↦ R (f a) := PaperLib.REPred.preimage hf hR

/-- Computably enumerable open subset `U` of `X : Set (TransitiveIdeal r)`. -/
def IsCEOpen (r : ℕ → ℕ → Prop) [IsTrans ℕ r] (X : Set (TransitiveIdeal r)) (U : Set X) : Prop :=
  ∃ W : Set ℕ, REPred (· ∈ W) ∧ U = {x : X | ∃ a ∈ W, a ∈ x.1}

theorem isCEOpen_def (r : ℕ → ℕ → Prop) [IsTrans ℕ r] (X : Set (TransitiveIdeal r)) (U : Set X) :
    IsCEOpen r X U = ∃ W : Set ℕ, REPred (· ∈ W) ∧ U = {x : X | ∃ a ∈ W, a ∈ x.1} := by rfl

theorem isCEOpen_iff {r : ℕ → ℕ → Prop} [IsTrans ℕ r]
    {X : Set (TransitiveIdeal r)} {U : Set X} :
    IsCEOpen r X U ↔ ∃ W : Set ℕ, REPred (· ∈ W) ∧ U = {x : X | ∃ a ∈ W, a ∈ x.1} := Iff.rfl

/-- Every c.e. open subset of `X : Set (TransitiveIdeal r)` is topologically open. -/
theorem IsCEOpen.isOpen {r : ℕ → ℕ → Prop} [IsTrans ℕ r] {X : Set (TransitiveIdeal r)}
    {U : Set X} (hU : IsCEOpen r X U) : IsOpen U := by
  obtain ⟨W, -, rfl⟩ := hU
  rw [show {x : X | ∃ a ∈ W, a ∈ x.1} = ⋃ a ∈ W, Subtype.val ⁻¹' basicOpen r a by ext x; simp]
  exact isOpen_biUnion fun a _ ↦ (isOpen_basicOpen r a).preimage continuous_subtype_val

/-- The empty subset is c.e. open. -/
theorem IsCEOpen.empty (r : ℕ → ℕ → Prop) [IsTrans ℕ r] (X : Set (TransitiveIdeal r)) :
    IsCEOpen r X ∅ := ⟨∅, PaperLib.REPred.empty, by ext x; simp⟩

/-- The whole subspace `Set.univ : Set X` is c.e. open. -/
theorem IsCEOpen.univ (r : ℕ → ℕ → Prop) [IsTrans ℕ r] (X : Set (TransitiveIdeal r)) :
    IsCEOpen r X Set.univ := ⟨Set.univ, PaperLib.REPred.univ, Set.ext fun x ↦ by
  obtain ⟨a, ha⟩ := x.1.nonempty
  simp only [mem_univ, mem_ofPred_eq, true_and, true_iff]; exact ⟨a, ha⟩⟩

/-- Restricted basic open sets are c.e. open. -/
theorem IsCEOpen.preimage_basicOpen (r : ℕ → ℕ → Prop) [IsTrans ℕ r]
    (X : Set (TransitiveIdeal r)) (a : ℕ) : IsCEOpen r X (Subtype.val ⁻¹' basicOpen r a) :=
  ⟨{a}, PaperLib.REPred.finite (Set.finite_singleton a), by ext x; simp⟩

/-- Binary union of c.e. open subsets is c.e. open. -/
theorem IsCEOpen.union {r : ℕ → ℕ → Prop} [IsTrans ℕ r] {X : Set (TransitiveIdeal r)}
    {U₁ U₂ : Set X} (h₁ : IsCEOpen r X U₁) (h₂ : IsCEOpen r X U₂) : IsCEOpen r X (U₁ ∪ U₂) := by
  obtain ⟨W₁, hW₁, rfl⟩ := h₁; obtain ⟨W₂, hW₂, rfl⟩ := h₂
  refine ⟨W₁ ∪ W₂, hW₁.or hW₂, Set.ext fun x ↦ ?_⟩; simp only [mem_union, mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨a, ha, hx⟩ ↦ ⟨a, Or.inl ha, hx⟩)
      (fun ⟨a, ha, hx⟩ ↦ ⟨a, Or.inr ha, hx⟩),
    fun ⟨a, ha, hx⟩ ↦ ha.elim (fun h ↦ Or.inl ⟨a, h, hx⟩) (fun h ↦ Or.inr ⟨a, h, hx⟩)⟩

/-- Binary intersection of c.e. open subsets is c.e. open when `r` is c.e. -/
theorem IsCEOpen.inter {r : ℕ → ℕ → Prop} [IsTrans ℕ r]
    (hr : REPred (fun p : ℕ × ℕ ↦ r p.1 p.2)) {X : Set (TransitiveIdeal r)}
    {U₁ U₂ : Set X} (h₁ : IsCEOpen r X U₁) (h₂ : IsCEOpen r X U₂) : IsCEOpen r X (U₁ ∩ U₂) := by
  obtain ⟨W₁, hW₁, rfl⟩ := h₁; obtain ⟨W₂, hW₂, rfl⟩ := h₂
  let W : Set ℕ := {c : ℕ | ∃ p : ℕ × ℕ, (p.1 ∈ W₁ ∧ p.2 ∈ W₂) ∧ r p.1 c ∧ r p.2 c}
  have hW : REPred (· ∈ W) := PaperLib.REPred.exists_primcodable
    (((PaperLib.REPred.preimage (Computable.fst.comp Computable.snd) hW₁).and
      (PaperLib.REPred.preimage (Computable.snd.comp Computable.snd) hW₂)).and
      ((rePred_comp' hr ((Computable.fst.comp Computable.snd).pair Computable.fst)).and
        (rePred_comp' hr ((Computable.snd.comp Computable.snd).pair Computable.fst))))
  refine ⟨W, hW, Set.ext fun x ↦ ?_⟩; simp only [mem_inter_iff, mem_ofPred_eq, W]
  exact ⟨fun ⟨⟨a₁, ha₁, hx₁⟩, ⟨a₂, ha₂, hx₂⟩⟩ ↦
      let ⟨c, hxc, hr₁, hr₂⟩ := x.1.directed hx₁ hx₂; ⟨c, ⟨(a₁, a₂), ⟨ha₁, ha₂⟩, hr₁, hr₂⟩, hxc⟩,
    fun ⟨c, ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, hr₁, hr₂⟩, hxc⟩ ↦
      ⟨⟨a₁, ha₁, x.1.lower hxc hr₁⟩, ⟨a₂, ha₂, x.1.lower hxc hr₂⟩⟩⟩

/-- Uniformly c.e. sequence of open subsets of `X : Set (TransitiveIdeal r)`. -/
def IsCEOpenSeq (r : ℕ → ℕ → Prop) [IsTrans ℕ r] (X : Set (TransitiveIdeal r))
    (U : ℕ → Set X) : Prop :=
  ∃ R : ℕ × ℕ → Prop, REPred R ∧ ∀ n, U n = {x : X | ∃ a, R (n, a) ∧ a ∈ x.1}

theorem isCEOpenSeq_def (r : ℕ → ℕ → Prop) [IsTrans ℕ r] (X : Set (TransitiveIdeal r))
    (U : ℕ → Set X) : IsCEOpenSeq r X U =
      ∃ R : ℕ × ℕ → Prop, REPred R ∧ ∀ n, U n = {x : X | ∃ a, R (n, a) ∧ a ∈ x.1} := by rfl

theorem isCEOpenSeq_iff {r : ℕ → ℕ → Prop} [IsTrans ℕ r]
    {X : Set (TransitiveIdeal r)} {U : ℕ → Set X} : IsCEOpenSeq r X U ↔
      ∃ R : ℕ × ℕ → Prop, REPred R ∧ ∀ n, U n = {x : X | ∃ a, R (n, a) ∧ a ∈ x.1} := Iff.rfl

/-- Every term of a uniformly c.e. open sequence is c.e. open. -/
theorem IsCEOpenSeq.isCEOpen {r : ℕ → ℕ → Prop} [IsTrans ℕ r] {X : Set (TransitiveIdeal r)}
    {U : ℕ → Set X} (hU : IsCEOpenSeq r X U) (n : ℕ) : IsCEOpen r X (U n) := by
  obtain ⟨R, hR, hUn⟩ := hU
  exact ⟨{a | R (n, a)}, (rePred_comp' hR ((Computable.const n).pair Computable.id)).of_eq
    fun _ ↦ Iff.rfl, hUn n⟩

/-- Every term of a uniformly c.e. open sequence is topologically open. -/
theorem IsCEOpenSeq.isOpen {r : ℕ → ℕ → Prop} [IsTrans ℕ r] {X : Set (TransitiveIdeal r)}
    {U : ℕ → Set X} (hU : IsCEOpenSeq r X U) (n : ℕ) : IsOpen (U n) := (hU.isCEOpen n).isOpen

/-- Any constant sequence of a c.e. open subset is a uniformly c.e. open sequence. -/
theorem IsCEOpen.isCEOpenSeq_const {r : ℕ → ℕ → Prop} [IsTrans ℕ r] {X : Set (TransitiveIdeal r)}
    {U : Set X} (hU : IsCEOpen r X U) : IsCEOpenSeq r X (fun _ ↦ U) := by
  obtain ⟨W, hW, rfl⟩ := hU
  exact ⟨fun p ↦ p.2 ∈ W, PaperLib.REPred.preimage Computable.snd hW, fun _ ↦ rfl⟩

/-- Effective $\Pi^0_2$ subset of `X : Set (TransitiveIdeal r)`. -/
def IsPi02Subset (r : ℕ → ℕ → Prop) [IsTrans ℕ r] (X : Set (TransitiveIdeal r))
    (S : Set X) : Prop :=
  ∃ U V : ℕ → Set X, IsCEOpenSeq r X U ∧ IsCEOpenSeq r X V ∧ S = {x : X | ∀ i, x ∈ U i → x ∈ V i}

theorem isPi02Subset_def (r : ℕ → ℕ → Prop) [IsTrans ℕ r] (X : Set (TransitiveIdeal r))
    (S : Set X) : IsPi02Subset r X S = ∃ U V : ℕ → Set X, IsCEOpenSeq r X U ∧ IsCEOpenSeq r X V ∧
      S = {x : X | ∀ i, x ∈ U i → x ∈ V i} := by rfl

theorem isPi02Subset_iff {r : ℕ → ℕ → Prop} [IsTrans ℕ r]
    {X : Set (TransitiveIdeal r)} {S : Set X} : IsPi02Subset r X S ↔
      ∃ U V : ℕ → Set X, IsCEOpenSeq r X U ∧ IsCEOpenSeq r X V ∧
        S = {x : X | ∀ i, x ∈ U i → x ∈ V i} := Iff.rfl

/-- Every effective $\Pi^0_2$ subset is boldface $\boldsymbol{\Pi}^0_2$ (`IsPi0Two`). -/
theorem IsPi02Subset.isPi0Two {r : ℕ → ℕ → Prop} [IsTrans ℕ r] {X : Set (TransitiveIdeal r)}
    {S : Set X} (hS : IsPi02Subset r X S) : IsPi0Two S := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hS
  exact isPi0Two_iff.mpr ⟨U, V, hU.isOpen, hV.isOpen, by ext x; simp⟩

/-- Every c.e. open subset is effective $\Pi^0_2$. -/
theorem IsCEOpen.isPi02Subset {r : ℕ → ℕ → Prop} [IsTrans ℕ r] {X : Set (TransitiveIdeal r)}
    {U : Set X} (hU : IsCEOpen r X U) : IsPi02Subset r X U :=
  ⟨fun _ ↦ Set.univ, fun _ ↦ U, (IsCEOpen.univ r X).isCEOpenSeq_const, hU.isCEOpenSeq_const,
    by ext x; simp⟩

/-- The complement of any c.e. open subset is effective $\Pi^0_2$. -/
theorem IsCEOpen.isPi02Subset_compl {r : ℕ → ℕ → Prop} [IsTrans ℕ r] {X : Set (TransitiveIdeal r)}
    {U : Set X} (hU : IsCEOpen r X U) : IsPi02Subset r X Uᶜ :=
  ⟨fun _ ↦ U, fun _ ↦ ∅, hU.isCEOpenSeq_const, (IsCEOpen.empty r X).isCEOpenSeq_const,
    by ext x; simp⟩

/-- Characterization of effective $\Pi^0_2$ subsets of `TransitiveIdeal r`. -/
theorem isPi02Subset_univ_iff {r : ℕ → ℕ → Prop} [IsTrans ℕ r] {S : Set (TransitiveIdeal r)} :
    IsPi02Subset r Set.univ (Subtype.val ⁻¹' S) ↔
      ∃ RU RV : ℕ × ℕ → Prop, REPred RU ∧ REPred RV ∧
        S = {I : TransitiveIdeal r | ∀ i, (∃ a ∈ I, RU (i, a)) → ∃ b ∈ I, RV (i, b)} := by
  refine ⟨fun ⟨U, V, ⟨RU, hRU, hU⟩, ⟨RV, hRV, hV⟩, hS⟩ ↦ ⟨RU, RV, hRU, hRV, Set.ext fun I ↦ by
      simpa [hU, hV, and_comm] using Set.ext_iff.mp hS ⟨I, trivial⟩⟩,
    fun ⟨RU, RV, hRU, hRV, hS⟩ ↦
      ⟨fun i ↦ {x | ∃ a, RU (i, a) ∧ a ∈ x.1}, fun i ↦ {x | ∃ b, RV (i, b) ∧ b ∈ x.1},
        ⟨RU, hRU, fun _ ↦ rfl⟩, ⟨RV, hRV, fun _ ↦ rfl⟩, by ext x; simp [hS, and_comm]⟩⟩

end EffectivePointclasses

/-! ### 5. Effective $\Pi^0_2$-subspace theorem (de Brecht 2020, Theorem 3) -/

section EffectivePi02Subspace

private def decodeFinset (n : ℕ) : Finset ℕ := Finset.equivBitIndices n.unpair.1

private def decodeBound (n : ℕ) : ℕ := n.unpair.2

private def encodeFinsetBound (F : Finset ℕ) (k : ℕ) : ℕ :=
  Nat.pair (Finset.equivBitIndices.symm F) k

@[simp] private lemma decodeFinset_encodeFinsetBound (F : Finset ℕ) (k : ℕ) :
    decodeFinset (encodeFinsetBound F k) = F := by simp [decodeFinset, encodeFinsetBound]

@[simp] private lemma decodeBound_encodeFinsetBound (F : Finset ℕ) (k : ℕ) :
    decodeBound (encodeFinsetBound F k) = k := by simp [decodeBound, encodeFinsetBound]

private lemma decodeFinset_nonempty_iff {n : ℕ} : (decodeFinset n).Nonempty ↔ 0 < n.unpair.1 := by
  rw [Finset.nonempty_iff_ne_empty, decodeFinset, ne_eq, ← Finset.equivBitIndices.eq_symm_apply]
  have hemp : Finset.equivBitIndices.symm ∅ = 0 := by simp [Finset.equivBitIndices_symm_apply]
  rw [hemp]; omega

private lemma mem_decodeFinset_iff_bitIndices {n x : ℕ} :
    x ∈ decodeFinset n ↔ x ∈ n.unpair.1.bitIndices := by simp [decodeFinset]

private lemma exists_natPair_domStage_code {R : ℕ × ℕ → Prop} (hR : REPred R) :
    ∃ c : Nat.Partrec.Code, ∀ x y : ℕ, R (x, y) ↔ ∃ t : ℕ, Nat.pair x y ∈ c.domStage t := by
  obtain ⟨c, hc⟩ :=
    TauCeti.Enumeration.rePred_iff_exists_code.mp (rePred_comp' hR Primrec.unpair.to_comp)
  refine ⟨c, fun x y ↦ ?_⟩; have hxy := hc (Nat.pair x y); rw [Nat.unpair_pair] at hxy
  exact hxy.trans c.exists_mem_domStage_iff.symm

private def pi02Rel (r : ℕ → ℕ → Prop) (cr cU : Nat.Partrec.Code) (RV : ℕ × ℕ → Prop)
    (n₁ n₂ : ℕ) : Prop :=
  (decodeFinset n₁).Nonempty ∧ decodeBound n₁ < decodeBound n₂ ∧ decodeFinset n₁ ⊆ decodeFinset n₂ ∧
    (∃ c ∈ decodeFinset n₂, ∀ a ∈ decodeFinset n₁, r a c) ∧
    (∀ x < decodeBound n₁, ∀ a ∈ decodeFinset n₁,
      Nat.pair x a ∈ cr.domStage (decodeBound n₁) → x ∈ decodeFinset n₂) ∧
    (∀ i < decodeBound n₁, ∀ x ∈ decodeFinset n₁,
      Nat.pair i x ∈ cU.domStage (decodeBound n₁) → ∃ b ∈ decodeFinset n₂, RV (i, b))

private lemma isTrans_pi02Rel (r : ℕ → ℕ → Prop) (cr cU : Nat.Partrec.Code) (RV : ℕ × ℕ → Prop) :
    IsTrans ℕ (pi02Rel r cr cU RV) := ⟨fun n₁ n₂ n₃ h₁₂ h₂₃ ↦ by
  rcases h₁₂ with ⟨hne₁, hk₁₂, hsub₁₂, -, hlow₁₂, hpi₁₂⟩
  rcases h₂₃ with ⟨-, hk₂₃, hsub₂₃, ⟨c₃, hc₃, hrc₃⟩, -, -⟩
  exact ⟨hne₁, hk₁₂.trans hk₂₃, hsub₁₂.trans hsub₂₃, ⟨c₃, hc₃, fun a ha ↦ hrc₃ a (hsub₁₂ ha)⟩,
    fun x hx a ha hdom ↦ hsub₂₃ (hlow₁₂ x hx a ha hdom),
    fun i hi x hx hdom ↦ let ⟨b, hb₂, hRVb⟩ := hpi₁₂ i hi x hx hdom; ⟨b, hsub₂₃ hb₂, hRVb⟩⟩⟩

private lemma primrecPred_domStage {α : Type*} [Primcodable α] (c : Nat.Partrec.Code)
    {x y s : α → ℕ} (hx : Primrec x) (hy : Primrec y) (hs : Primrec s) :
    PrimrecPred fun a ↦ Nat.pair (x a) (y a) ∈ c.domStage (s a) :=
  Nat.Partrec.Code.primrecRel_mem_domStage.comp ((Primrec.const c).pair hs)
    (Primrec₂.natPair.comp hx hy)

private lemma rePred_pi02Rel {r : ℕ → ℕ → Prop} (hr : REPred (fun p : ℕ × ℕ ↦ r p.1 p.2))
    (cr cU : Nat.Partrec.Code) {RV : ℕ × ℕ → Prop} (hRV : REPred RV) :
    REPred (fun p : ℕ × ℕ ↦ pi02Rel r cr cU RV p.1 p.2) := by
  let u₁ : ℕ × ℕ → ℕ := fun p ↦ p.1.unpair.1; let k₁ : ℕ × ℕ → ℕ := fun p ↦ p.1.unpair.2
  let u₂ : ℕ × ℕ → ℕ := fun p ↦ p.2.unpair.1; let k₂ : ℕ × ℕ → ℕ := fun p ↦ p.2.unpair.2
  have hu₁ : Primrec u₁ := Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have hk₁ : Primrec k₁ := Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have hu₂ : Primrec u₂ := Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hk₂ : Primrec k₂ := Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hl₁ : Computable (fun p : ℕ × ℕ ↦ (u₁ p).bitIndices) :=
    (Primrec.nat_bitIndices.comp hu₁).to_comp
  have hl₂ : Computable (fun p : ℕ × ℕ ↦ (u₂ p).bitIndices) :=
    (Primrec.nat_bitIndices.comp hu₂).to_comp
  have hC123 : REPred (fun p : ℕ × ℕ ↦ (decodeFinset p.1).Nonempty ∧
      decodeBound p.1 < decodeBound p.2 ∧ decodeFinset p.1 ⊆ decodeFinset p.2) := by
    have hp : PrimrecPred (fun p : ℕ × ℕ ↦ 0 < u₁ p ∧ k₁ p < k₂ p ∧ u₁ p &&& u₂ p = u₁ p) :=
      (Primrec.nat_lt.comp (Primrec.const 0) hu₁).and
        ((Primrec.nat_lt.comp hk₁ hk₂).and (Primrec.eq.comp (Primrec.nat_land.comp hu₁ hu₂) hu₁))
    refine hp.computablePred.to_re.of_eq fun p ↦ ?_
    have hsub : u₁ p &&& u₂ p = u₁ p ↔ decodeFinset p.1 ⊆ decodeFinset p.2 := by
      rw [Finset.subset_iff]; simp only [decodeFinset, Finset.equivBitIndices_apply,
        List.mem_toFinset, Nat.mem_bitIndices, u₁, u₂]
      rw [Nat.eq_iff_testBit_eq]; simp only [Nat.testBit_and]
      exact ⟨fun h x hx ↦ by have h' := h x; rw [hx, Bool.true_and] at h'; exact h',
        fun h x ↦ by cases hx : p.1.unpair.1.testBit x <;> simp [h, hx]⟩
    simp only [decodeFinset_nonempty_iff, hsub, decodeBound, u₁, k₁, k₂]
  have hC4 : REPred (fun p : ℕ × ℕ ↦ ∃ c ∈ decodeFinset p.2, ∀ a ∈ decodeFinset p.1, r a c) :=
    (PaperLib.REPred.exists_mem_list hl₂ (PaperLib.REPred.forall_mem_list (hl₁.comp Computable.fst)
      (rePred_comp' hr (show Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ (q.2, q.1.2) from
        Computable.snd.pair (Computable.snd.comp Computable.fst))))).of_eq fun p ↦ by
      simp [mem_decodeFinset_iff_bitIndices, u₁, u₂]
  let L : ℕ × ℕ → List (ℕ × ℕ) := fun p ↦
    (List.range (k₁ p)).flatMap fun i ↦ (u₁ p).bitIndices.map (i, ·)
  have hL : Computable L := (Primrec.list_flatMap (Primrec.list_range.comp hk₁)
    (Primrec.list_map (Primrec.nat_bitIndices.comp (hu₁.comp Primrec.fst))
      (Primrec₂.pair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to_comp
  have h5_body : REPred (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦
      Nat.pair q.2.1 q.2.2 ∈ cr.domStage (k₁ q.1) → (u₂ q.1).testBit q.2.1 = true) :=
    ((primrecPred_domStage cr (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
      (hk₁.comp Primrec.fst)).not.or (Primrec.eq.comp
        (Primrec.nat_testBit.comp (hu₂.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.const true))).computablePred.to_re.of_eq fun _ ↦ imp_iff_not_or.symm
  have hexV := PaperLib.REPred.exists_mem_list (hl₂.comp Computable.fst)
    (rePred_comp' hRV (show Computable fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ (q.1.2.1, q.2) from
      (Computable.fst.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))
  have h6_body : REPred (fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦
      Nat.pair q.2.1 q.2.2 ∈ cU.domStage (k₁ q.1) →
        ∃ b ∈ (u₂ q.1).bitIndices, RV (q.2.1, b)) :=
    (((primrecPred_domStage cU (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
      (hk₁.comp Primrec.fst)).computablePred.not.to_re).or hexV).of_eq fun _ ↦
      imp_iff_not_or.symm
  have hC56 : REPred (fun p : ℕ × ℕ ↦
      (∀ x < decodeBound p.1, ∀ a ∈ decodeFinset p.1,
        Nat.pair x a ∈ cr.domStage (decodeBound p.1) → x ∈ decodeFinset p.2) ∧
      (∀ i < decodeBound p.1, ∀ x ∈ decodeFinset p.1,
        Nat.pair i x ∈ cU.domStage (decodeBound p.1) → ∃ b ∈ decodeFinset p.2, RV (i, b))) := by
    refine (PaperLib.REPred.forall_mem_list hL (h5_body.and h6_body)).of_eq fun p ↦ ?_
    simp only [forall_and, L, List.mem_flatMap, List.mem_map, List.mem_range,
      mem_decodeFinset_iff_bitIndices, Nat.mem_bitIndices, decodeBound, u₁, u₂, k₁, Prod.forall,
      Prod.mk.injEq]
    refine and_congr ⟨fun h x hx a ha hd ↦ h x a ⟨x, hx, a, ha, rfl, rfl⟩ hd, ?_⟩
      ⟨fun h i hi x hx hd ↦ h i x ⟨i, hi, x, hx, rfl, rfl⟩ hd, ?_⟩
    · rintro h x a ⟨x', hx', a', ha', rfl, rfl⟩ hd; exact h x' hx' a' ha' hd
    · rintro h i x ⟨i', hi', x', hx', rfl, rfl⟩ hd; exact h i' hi' x' hx' hd
  exact ((hC123.and hC4).and hC56).of_eq fun _ ↦ by simp only [pi02Rel, and_assoc]

private def pi02FwdIdeal {r : ℕ → ℕ → Prop} [IsTrans ℕ r]
    {cr cU : Nat.Partrec.Code} {RV : ℕ × ℕ → Prop}
    (hcr : ∀ x y, r x y ↔ ∃ t, Nat.pair x y ∈ cr.domStage t)
    {RU : ℕ × ℕ → Prop} (hcU : ∀ i x, RU (i, x) ↔ ∃ t, Nat.pair i x ∈ cU.domStage t)
    (I : TransitiveIdeal r) (hIS : ∀ i, (∃ a ∈ I, RU (i, a)) → ∃ b ∈ I, RV (i, b)) :
    @TransitiveIdeal (pi02Rel r cr cU RV) (isTrans_pi02Rel r cr cU RV) := by
  have htr : IsTrans ℕ (pi02Rel r cr cU RV) := isTrans_pi02Rel r cr cU RV
  refine ⟨{n : ℕ | (decodeFinset n).Nonempty ∧ (decodeFinset n : Set ℕ) ⊆ I}, ?_, ?_, ?_⟩
  · obtain ⟨a₀, ha₀⟩ := I.nonempty; exact ⟨encodeFinsetBound {a₀} 0, by simp, by simpa using ha₀⟩
  · rintro n₁ n₂ ⟨-, hsub₂⟩ ⟨hne₁, -, hsub₁₂, -, -, -⟩; exact ⟨hne₁, fun a ha ↦ hsub₂ (hsub₁₂ ha)⟩
  · rintro n₁ n₂ ⟨hne₁, hsub₁⟩ ⟨hne₂, hsub₂⟩
    classical
    let K := max (decodeBound n₁) (decodeBound n₂) + 1
    let F₁₂ := decodeFinset n₁ ∪ decodeFinset n₂
    have hF₁₂ : (F₁₂ : Set ℕ) ⊆ I := by rw [Finset.coe_union]; exact union_subset hsub₁ hsub₂
    obtain ⟨c₀, hc₀I, hrc₀⟩ := I.exists_upper_bound_finset hF₁₂
    let Xlow := (Finset.range K).filter fun x ↦ ∃ a ∈ F₁₂, Nat.pair x a ∈ cr.domStage K
    let Trig := (Finset.range K).filter fun i ↦ ∃ x ∈ F₁₂, Nat.pair i x ∈ cU.domStage K
    have hTrig : ∀ i ∈ Trig, ∃ b : ℕ, b ∈ I ∧ RV (i, b) := fun i hi ↦ by
      obtain ⟨-, x, hx, hd⟩ := Finset.mem_filter.mp hi
      exact hIS i ⟨x, hF₁₂ hx, (hcU i x).mpr ⟨K, hd⟩⟩
    let pickB : ℕ → ℕ := fun i ↦ if hi : i ∈ Trig then (hTrig i hi).choose else 0
    let F₃ : Finset ℕ := insert c₀ (F₁₂ ∪ Xlow ∪ Trig.image pickB)
    have hF₃_sub : (F₃ : Set ℕ) ⊆ I := fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hc₀I
      · rcases Finset.mem_union.mp hy with hy | hy
        · rcases Finset.mem_union.mp hy with hy | hy
          · exact hF₁₂ hy
          · obtain ⟨-, a, ha, hd⟩ := Finset.mem_filter.mp hy
            exact I.lower (hF₁₂ ha) ((hcr y a).mpr ⟨K, hd⟩)
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
          simp only [pickB, dite_eq_left hi]; exact (hTrig i hi).choose_spec.1
    have hrel : ∀ m : ℕ, (decodeFinset m).Nonempty → decodeFinset m ⊆ F₁₂ →
        decodeBound m < K → pi02Rel r cr cU RV m (encodeFinsetBound F₃ K) := fun m hne hmF hmk ↦
      ⟨hne, by simpa using hmk,
        fun a ha ↦ by simp only [decodeFinset_encodeFinsetBound, F₃, Finset.mem_insert,
          Finset.mem_union]; exact Or.inr (Or.inl (Or.inl (hmF ha))),
        ⟨c₀, by simp [F₃], fun a ha ↦ hrc₀ a (hmF ha)⟩,
        fun x hx a ha hd ↦ by
          simp only [decodeFinset_encodeFinsetBound, F₃, Finset.mem_insert, Finset.mem_union]
          exact Or.inr (Or.inl (Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (hx.trans hmk), a, hmF ha, cr.monotone_domStage hmk.le hd⟩))),
        fun i hi x hx hd ↦ by
          have hiT : i ∈ Trig := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (hi.trans hmk), x, hmF hx, cU.monotone_domStage hmk.le hd⟩
          refine ⟨pickB i, ?_,
            by simp only [pickB, dite_eq_left hiT]; exact (hTrig i hiT).choose_spec.2⟩
          simp only [decodeFinset_encodeFinsetBound, F₃, Finset.mem_insert, Finset.mem_union]
          exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨i, hiT, rfl⟩))⟩
    exact ⟨encodeFinsetBound F₃ K,
      ⟨by rw [decodeFinset_encodeFinsetBound]; exact Finset.insert_nonempty c₀ _,
        by simpa using hF₃_sub⟩,
      hrel n₁ hne₁ Finset.subset_union_left (Nat.lt_succ_of_le (le_max_left _ _)),
      hrel n₂ hne₂ Finset.subset_union_right (Nat.lt_succ_of_le (le_max_right _ _))⟩

private lemma pi02Rel_climb_step {r : ℕ → ℕ → Prop} {cr cU : Nat.Partrec.Code} {RV : ℕ × ℕ → Prop}
    (J : @TransitiveIdeal (pi02Rel r cr cU RV) (isTrans_pi02Rel r cr cU RV)) {n₀ : ℕ}
    (hn₀ : n₀ ∈ J) : ∀ M : ℕ, ∃ n₁ ∈ J, ∃ n₂ ∈ J,
      pi02Rel r cr cU RV n₀ n₁ ∧ pi02Rel r cr cU RV n₁ n₂ ∧ M ≤ decodeBound n₁ := by
  have htr : IsTrans ℕ (pi02Rel r cr cU RV) := isTrans_pi02Rel r cr cU RV
  have hclimb : ∀ M : ℕ, ∃ n ∈ J, pi02Rel r cr cU RV n₀ n ∧ M ≤ decodeBound n := by
    intro M; induction M with
    | zero => obtain ⟨n, hn, hrn⟩ := J.exists_rel_of_mem hn₀; exact ⟨n, hn, hrn, Nat.zero_le _⟩
    | succ M ih =>
      obtain ⟨n₁, hn₁, hr₁, hM⟩ := ih; obtain ⟨n₂, hn₂, hr₂⟩ := J.exists_rel_of_mem hn₁
      exact ⟨n₂, hn₂, IsTrans.trans n₀ n₁ n₂ hr₁ hr₂, Nat.succ_le_of_lt (hM.trans_lt hr₂.2.1)⟩
  intro M; obtain ⟨n₁, hn₁, hr₁, hM⟩ := hclimb M; obtain ⟨n₂, hn₂, hr₂⟩ := J.exists_rel_of_mem hn₁
  exact ⟨n₁, hn₁, n₂, hn₂, hr₁, hr₂, hM⟩

private def pi02InvIdeal {r : ℕ → ℕ → Prop} [IsTrans ℕ r]
    {cr cU : Nat.Partrec.Code} {RV : ℕ × ℕ → Prop}
    (hcr : ∀ x y, r x y ↔ ∃ t, Nat.pair x y ∈ cr.domStage t)
    (J : @TransitiveIdeal (pi02Rel r cr cU RV) (isTrans_pi02Rel r cr cU RV)) :
    TransitiveIdeal r := by
  have htr : IsTrans ℕ (pi02Rel r cr cU RV) := isTrans_pi02Rel r cr cU RV
  refine ⟨{a : ℕ | ∃ n ∈ J, a ∈ decodeFinset n}, ?_, ?_, ?_⟩
  · obtain ⟨n₀, hn₀⟩ := J.nonempty; obtain ⟨_, -, hr₀₁⟩ := J.exists_rel_of_mem hn₀
    obtain ⟨a₀, ha₀⟩ := hr₀₁.1; exact ⟨a₀, n₀, hn₀, ha₀⟩
  · rintro a x ⟨n₀, hn₀, ha⟩ hrxa; obtain ⟨t, ht⟩ := (hcr x a).mp hrxa
    obtain ⟨n₁, -, n₂, hn₂, hr₀₁, hr₁₂, hle⟩ := pi02Rel_climb_step J hn₀ (max x t + 1)
    exact ⟨n₂, hn₂, hr₁₂.2.2.2.2.1 x ((le_max_left x t).trans_lt (Nat.lt_of_succ_le hle)) a
      (hr₀₁.2.2.1 ha) (cr.monotone_domStage ((le_max_right x t).trans (Nat.le_of_succ_le hle)) ht)⟩
  · rintro a₁ a₂ ⟨n₁, hn₁, ha₁⟩ ⟨n₂, hn₂, ha₂⟩
    obtain ⟨n₃, hn₃, hr₁₃, hr₂₃⟩ := J.directed hn₁ hn₂
    obtain ⟨n₄, hn₄, hr₃₄⟩ := J.exists_rel_of_mem hn₃; obtain ⟨c, hc₄, hrc⟩ := hr₃₄.2.2.2.1
    exact ⟨c, ⟨n₄, hn₄, hc₄⟩, hrc a₁ (hr₁₃.2.2.1 ha₁), hrc a₂ (hr₂₃.2.2.1 ha₂)⟩

private lemma pi02InvIdeal_mem_S {r : ℕ → ℕ → Prop} [IsTrans ℕ r]
    {cr cU : Nat.Partrec.Code} {RV : ℕ × ℕ → Prop}
    (hcr : ∀ x y, r x y ↔ ∃ t, Nat.pair x y ∈ cr.domStage t)
    {RU : ℕ × ℕ → Prop} (hcU : ∀ i x, RU (i, x) ↔ ∃ t, Nat.pair i x ∈ cU.domStage t)
    (J : @TransitiveIdeal (pi02Rel r cr cU RV) (isTrans_pi02Rel r cr cU RV)) :
    ∀ i, (∃ x ∈ pi02InvIdeal hcr J, RU (i, x)) → ∃ b ∈ pi02InvIdeal hcr J, RV (i, b) := by
  rintro i ⟨x, ⟨n₀, hn₀, hx₀⟩, hRUx⟩; obtain ⟨t, ht⟩ := (hcU i x).mp hRUx
  obtain ⟨n₁, -, n₂, hn₂, hr₀₁, hr₁₂, hle⟩ := pi02Rel_climb_step J hn₀ (max i t + 1)
  obtain ⟨b, hb₂, hRVb⟩ := hr₁₂.2.2.2.2.2 i ((le_max_left i t).trans_lt (Nat.lt_of_succ_le hle))
    x (hr₀₁.2.2.1 hx₀) (cU.monotone_domStage ((le_max_right i t).trans (Nat.le_of_succ_le hle)) ht)
  exact ⟨b, ⟨n₂, hn₂, hb₂⟩, hRVb⟩

private lemma pi02Fwd_pi02Inv {r : ℕ → ℕ → Prop} [IsTrans ℕ r]
    {cr cU : Nat.Partrec.Code} {RV : ℕ × ℕ → Prop}
    (hcr : ∀ x y, r x y ↔ ∃ t, Nat.pair x y ∈ cr.domStage t)
    {RU : ℕ × ℕ → Prop} (hcU : ∀ i x, RU (i, x) ↔ ∃ t, Nat.pair i x ∈ cU.domStage t)
    (J : @TransitiveIdeal (pi02Rel r cr cU RV) (isTrans_pi02Rel r cr cU RV)) :
    pi02FwdIdeal hcr hcU (pi02InvIdeal hcr J) (pi02InvIdeal_mem_S hcr hcU J) = J := by
  have htr : IsTrans ℕ (pi02Rel r cr cU RV) := isTrans_pi02Rel r cr cU RV
  apply TransitiveIdeal.ext; intro n
  change ((decodeFinset n).Nonempty ∧
    (decodeFinset n : Set ℕ) ⊆ {a : ℕ | ∃ m ∈ J, a ∈ decodeFinset m}) ↔ n ∈ J
  refine ⟨fun ⟨hne, hsub⟩ ↦ ?_, fun hn ↦ ?_⟩
  · have hfin_cov : ∀ G : Finset ℕ, (G : Set ℕ) ⊆ {a : ℕ | ∃ m ∈ J, a ∈ decodeFinset m} →
        ∃ m ∈ J, G ⊆ decodeFinset m := by
      classical
      intro G; induction G using Finset.induction with
      | empty => intro _; obtain ⟨m₀, hm₀⟩ := J.nonempty; exact ⟨m₀, hm₀, Finset.empty_subset _⟩
      | insert a G _ ih =>
        intro hG; obtain ⟨m₁, hm₁, ha₁⟩ := hG (Finset.mem_insert_self a G)
        obtain ⟨m₂, hm₂, hG₂⟩ := ih fun x hx ↦ hG (Finset.mem_insert_of_mem hx)
        obtain ⟨m₃, hm₃, hr₁₃, hr₂₃⟩ := J.directed hm₁ hm₂
        exact ⟨m₃, hm₃, Finset.insert_subset (hr₁₃.2.2.1 ha₁) (hG₂.trans hr₂₃.2.2.1)⟩
    obtain ⟨n₀, hn₀, hsub₀⟩ := hfin_cov (decodeFinset n) hsub
    obtain ⟨n₁, -, n₂, hn₂, hr₀₁, hr₁₂, hle⟩ := pi02Rel_climb_step J hn₀ (decodeBound n)
    have hsub₁ : decodeFinset n ⊆ decodeFinset n₁ := hsub₀.trans hr₀₁.2.2.1
    rcases hr₁₂ with ⟨-, hk₁₂, hsub₁₂, ⟨c, hc, hrc⟩, hlow, hpi⟩
    exact J.lower hn₂ ⟨hne, hle.trans_lt hk₁₂, hsub₁.trans hsub₁₂,
      ⟨c, hc, fun a ha ↦ hrc a (hsub₁ ha)⟩,
      fun x hx a ha hd ↦ hlow x (hx.trans_le hle) a (hsub₁ ha) (cr.monotone_domStage hle hd),
      fun i hi x hx hd ↦ hpi i (hi.trans_le hle) x (hsub₁ hx) (cU.monotone_domStage hle hd)⟩
  · obtain ⟨_, -, hrm⟩ := J.exists_rel_of_mem hn; exact ⟨hrm.1, fun a ha ↦ ⟨n, hn, ha⟩⟩

private def pi02FwdStream (p : ℕ → ℕ) (m : ℕ) : ℕ :=
  encodeFinsetBound (((m.unpair.1 + 1).bitIndices.map p).toFinset) m.unpair.2

private lemma isType2Computable_pi02FwdStream :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (pi02FwdStream p)) := by
  let out : List ℕ → ℕ → ℕ := fun w m ↦
    encodeFinsetBound (((m.unpair.1 + 1).bitIndices.map fun j ↦ w.getD j 0).toFinset) m.unpair.2
  have hmap : Primrec fun q : List ℕ × ℕ ↦ (q.2.unpair.1 + 1).bitIndices.map fun j ↦ q.1.getD j 0 :=
    Primrec.list_map
      (Primrec.nat_bitIndices.comp
        (Primrec.succ.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))))
      ((Primrec.list_getD (0 : ℕ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine IsType2Computable.of_req_out
    ((Primrec.succ.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).to₂.to_comp)
    ((Primrec₂.natPair.comp (Primrec.equivBitIndices_symm_toFinset.comp hmap)
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).to₂.to_comp)
    (fun _ _ _ _ _ ↦ rfl) (fun u v m huv hle ↦ ?_) (fun p m ↦ ⟨m.unpair.1 + 1, le_rfl, ?_⟩)
  · have hcongr : ((m.unpair.1 + 1).bitIndices.map fun j ↦ v.getD j 0) =
        ((m.unpair.1 + 1).bitIndices.map fun j ↦ u.getD j 0) :=
      List.map_congr_left fun j hj ↦ by
        have hju : j < u.length := (List.mem_range.mp
          (List.mem_of_mem_filter (Nat.bitIndices_eq_filter_range _ ▸ hj))).trans_le hle
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hju, List.getElem?_eq_getElem (hju.trans_le huv.length_le)]
        simp [huv.getElem hju]
    dsimp only [out]; rw [hcongr]
  · have hcongr : ((m.unpair.1 + 1).bitIndices.map fun j ↦
        (prefixWord p (m.unpair.1 + 1)).getD j 0) = (m.unpair.1 + 1).bitIndices.map p :=
      List.map_congr_left fun j hj ↦ getD_prefixWord p
        (List.mem_range.mp (List.mem_of_mem_filter (Nat.bitIndices_eq_filter_range _ ▸ hj))) 0
    dsimp only [out, pi02FwdStream]; rw [hcongr]; rfl

private lemma range_pi02FwdStream (p : ℕ → ℕ) :
    Set.range (pi02FwdStream p) =
      {n : ℕ | (decodeFinset n).Nonempty ∧ (decodeFinset n : Set ℕ) ⊆ Set.range p} := by
  ext n; constructor
  · rintro ⟨m, rfl⟩; dsimp only [pi02FwdStream]; rw [mem_ofPred_eq, decodeFinset_encodeFinsetBound]
    have hne : (m.unpair.1 + 1).bitIndices ≠ [] := fun hemp ↦ by
      have h0 : m.unpair.1 + 1 = 0 :=
        (Nat.leastBitIndex_eq_none_iff _).mp (by rw [Nat.leastBitIndex_def, hemp]; rfl)
      omega
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne
    refine ⟨⟨p j, Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, hj, rfl⟩))⟩, ?_⟩
    intro a ha; obtain ⟨k, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_coe.mp ha))
    exact mem_range_self k
  · rintro ⟨hne, hsub⟩; classical
    let idx : ℕ → ℕ := fun a ↦ if ha : a ∈ Set.range p then ha.choose else 0
    have hidx : ∀ a ∈ decodeFinset n, p (idx a) = a := fun a ha ↦ by
      have hap : a ∈ Set.range p := hsub ha
      dsimp only [idx]; rw [dite_eq_left hap]; exact hap.choose_spec
    let J : Finset ℕ := (decodeFinset n).image idx
    let u : ℕ := Finset.equivBitIndices.symm J
    have hu_pos : 0 < u := by
      by_contra h0; have hu0 : u = 0 := by omega
      have hJempty : J = ∅ := by
        simpa [u, hu0] using (Finset.equivBitIndices.apply_symm_apply J).symm
      exact (hne.image idx).ne_empty hJempty
    have hfin : (u.bitIndices.map p).toFinset = decodeFinset n := by
      ext x; simp only [List.mem_toFinset, List.mem_map]
      have hmem : ∀ a, a ∈ u.bitIndices ↔ a ∈ J := fun a ↦ by simp [u]
      refine ⟨fun ⟨a, ha, hpa⟩ ↦ ?_, fun hx ↦ ⟨idx x, (hmem _).mpr
        (Finset.mem_image.mpr ⟨x, hx, rfl⟩), hidx x hx⟩⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ((hmem a).mp ha)
      rw [hidx y hy] at hpa; rwa [← hpa]
    refine ⟨Nat.pair (u - 1) (decodeBound n), ?_⟩
    have hu1 : u - 1 + 1 = u := by omega
    dsimp only [pi02FwdStream]; rw [Nat.unpair_pair, hu1, hfin, encodeFinsetBound, decodeBound,
      decodeFinset, Finset.equivBitIndices.symm_apply_apply, Nat.pair_unpair]

private def pi02InvWordMachine (w : List ℕ) : List ℕ := w.flatMap fun n ↦ n.unpair.1.bitIndices

/-- **Effective $\Pi^0_2$-subspace theorem** (de Brecht 2020, Theorem 3): if `r` is a c.e.
transitive relation on `ℕ` and `S : Set (TransitiveIdeal r)` is an effective $\Pi^0_2$ subset of
`TransitiveIdeal r`, then there exists a c.e. transitive relation `r'` on `ℕ` and a
`ComputableHomeomorph` between `(S, (idealRep r).subtype (· ∈ S))` and
`(TransitiveIdeal r', idealRep r')`. -/
theorem exists_computableHomeomorph_of_isPi02Subset {r : ℕ → ℕ → Prop} [IsTrans ℕ r]
    (hr : REPred (fun p : ℕ × ℕ ↦ r p.1 p.2)) {S : Set (TransitiveIdeal r)}
    (hS : IsPi02Subset r Set.univ (Subtype.val ⁻¹' S)) :
    ∃ (r' : ℕ → ℕ → Prop) (_ : IsTrans ℕ r'), REPred (fun p : ℕ × ℕ ↦ r' p.1 p.2) ∧
      Nonempty (ComputableHomeomorph ((idealRep r).subtype (· ∈ S)) (idealRep r')) := by
  obtain ⟨RU, RV, hRU, hRV, hSeq⟩ := isPi02Subset_univ_iff.mp hS
  obtain ⟨cr, hcr⟩ := exists_natPair_domStage_code hr
  obtain ⟨cU, hcU⟩ := exists_natPair_domStage_code hRU
  let r' : ℕ → ℕ → Prop := pi02Rel r cr cU RV
  have htr' : IsTrans ℕ r' := isTrans_pi02Rel r cr cU RV
  have hr' : REPred (fun p : ℕ × ℕ ↦ r' p.1 p.2) := rePred_pi02Rel hr cr cU hRV
  have hmemS : ∀ x : S, ∀ i, (∃ a ∈ x.1, RU (i, a)) → ∃ b ∈ x.1, RV (i, b) := fun x ↦ hSeq ▸ x.2
  let e : S ≃ TransitiveIdeal r' :=
    { toFun := fun x ↦ pi02FwdIdeal hcr hcU x.1 (hmemS x)
      invFun := fun J ↦ ⟨pi02InvIdeal hcr J, hSeq.symm ▸ pi02InvIdeal_mem_S hcr hcU J⟩
      left_inv := fun x ↦ Subtype.ext (TransitiveIdeal.ext fun a ↦ by
        change (∃ n, ((decodeFinset n).Nonempty ∧ (decodeFinset n : Set ℕ) ⊆ x.1) ∧
          a ∈ decodeFinset n) ↔ a ∈ x.1
        exact ⟨fun ⟨_, ⟨_, hsub⟩, ha⟩ ↦ hsub ha,
          fun ha ↦ ⟨encodeFinsetBound {a} 0, ⟨by simp, by simpa using ha⟩, by simp⟩⟩)
      right_inv := pi02Fwd_pi02Inv hcr hcU }
  have hcomp_fwd : IsComputableMap ((idealRep r).subtype (· ∈ S)) (idealRep r')
      ((e : S → TransitiveIdeal r') : S →. TransitiveIdeal r') :=
    isComputableMap_iff.mpr ⟨fun p ↦ Part.some (pi02FwdStream p), isType2Computable_pi02FwdStream,
      isRealizer_lift_iff.mpr fun p x hxp ↦ ⟨pi02FwdStream p, Part.mem_some _, by
        rw [mem_idealRep_iff, range_pi02FwdStream,
          mem_idealRep_iff.mp (Representation.mem_subtype_iff.mp hxp)]; rfl⟩⟩
  have hcomp_inv : IsComputableMap (idealRep r') ((idealRep r).subtype (· ∈ S))
      ((e.symm : TransitiveIdeal r' → S) : TransitiveIdeal r' →. S) := by
    have hmono : IsPrefixMonotone pi02InvWordMachine := isPrefixMonotone_iff.mpr (by
      rintro u _ ⟨t, rfl⟩
      simp only [pi02InvWordMachine, List.flatMap_append]; exact List.prefix_append _ _)
    have hcomp_wm : Computable pi02InvWordMachine := (Primrec.list_flatMap Primrec.id
      (Primrec.nat_bitIndices.comp
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).to₂).to_comp
    refine isComputableMap_iff.mpr ⟨evalWordMachine pi02InvWordMachine,
      isType2Computable_iff.mpr ⟨pi02InvWordMachine, hcomp_wm, hmono, rfl⟩,
      isRealizer_lift_iff.mpr fun q J hJq ↦ ?_⟩
    have hqJ : Set.range q = (J : Set ℕ) := mem_idealRep_iff.mp hJq
    have hdom : (evalWordMachine pi02InvWordMachine q).Dom := by
      have hgrow : ∀ n : ℕ, n ≤ (pi02InvWordMachine (prefixWord q n)).length := fun n ↦ by
        induction n with
        | zero => exact Nat.zero_le _
        | succ n ih =>
          obtain ⟨_, -, hrqn⟩ := J.exists_rel_of_mem (hqJ ▸ mem_range_self n)
          obtain ⟨a, ha⟩ := hrqn.1
          have hpos := List.length_pos_of_mem (mem_decodeFinset_iff_bitIndices.mp ha)
          rw [prefixWord_succ, pi02InvWordMachine, List.flatMap_append, List.length_append]
          change (pi02InvWordMachine (prefixWord q n)).length +
            (List.flatMap (fun m ↦ m.unpair.1.bitIndices) [q n]).length ≥ n + 1
          rw [List.flatMap_singleton]; omega
      exact hmono.evalWordMachine_dom_iff.mpr fun k ↦ ⟨k + 1, Nat.lt_of_succ_le (hgrow (k + 1))⟩
    refine ⟨(evalWordMachine pi02InvWordMachine q).get hdom, Part.get_mem hdom, ?_⟩
    rw [Representation.mem_subtype_iff, mem_idealRep_iff]; ext a
    change a ∈ Set.range ((evalWordMachine pi02InvWordMachine q).get hdom) ↔
      ∃ n ∈ J, a ∈ decodeFinset n
    constructor
    · rintro ⟨k, rfl⟩; obtain ⟨n, hn⟩ := hmono.evalWordMachine_dom_iff.mp hdom k
      rw [hmono.evalWordMachine_get_apply hn]
      have hmem_elem : (pi02InvWordMachine (prefixWord q n))[k] ∈
          pi02InvWordMachine (prefixWord q n) := List.getElem_mem hn
      simp only [pi02InvWordMachine, List.mem_flatMap,
        ← mem_decodeFinset_iff_bitIndices] at hmem_elem
      obtain ⟨m, hm_pre, ha_m⟩ := hmem_elem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm_pre
      rw [getElem_prefixWord] at ha_m
      exact ⟨q i, show q i ∈ (J : Set ℕ) from hqJ ▸ mem_range_self i, ha_m⟩
    · rintro ⟨n, hnJ, han⟩
      have hn_rng : n ∈ Set.range q := by simpa [hqJ] using hnJ
      obtain ⟨i, rfl⟩ := hn_rng
      have hmem_inv : a ∈ pi02InvWordMachine (prefixWord q (i + 1)) := by
        rw [pi02InvWordMachine, List.mem_flatMap]
        exact ⟨q i, by simp [prefixWord_succ], mem_decodeFinset_iff_bitIndices.mp han⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem_inv
      exact ⟨k, (hmono.evalWordMachine_get_apply hk).trans hget⟩
  exact ⟨r', htr', hr', ⟨ComputableHomeomorph.ofEquiv
    (finalTopology_subtype_idealRep r S).symm (finalTopology_idealRep r').symm
    e hcomp_fwd hcomp_inv⟩⟩

end EffectivePi02Subspace

/-! ### 6. Non-vacuity and separation witnesses -/

section Witnesses

/-- Initial-segment ideal `{x : ℕ | x ≤ n}` in `TransitiveIdeal (· ≤ ·)`. -/
def idealIic (n : ℕ) : TransitiveIdeal (· ≤ ·) where
  carrier := {x : ℕ | x ≤ n}; nonempty := ⟨0, Nat.zero_le n⟩
  lower _ _ ha hba := hba.trans ha
  directed a b ha hb :=
    ⟨max a b, show max a b ≤ n from max_le ha hb, le_max_left a b, le_max_right a b⟩

/-- Universal ideal `Set.univ` in `TransitiveIdeal (· ≤ ·)`. -/
def idealUnivLe : TransitiveIdeal (· ≤ ·) where
  carrier := Set.univ; nonempty := ⟨0, trivial⟩; lower _ _ _ _ := trivial
  directed a b _ _ := ⟨max a b, trivial, le_max_left a b, le_max_right a b⟩

/-- `TransitiveIdeal (· ≤ ·)` is nontrivial, separated by `idealIic 0` and `idealUnivLe`. -/
instance instNontrivialTransitiveIdealLe : Nontrivial (TransitiveIdeal (· ≤ ·)) :=
  ⟨⟨idealIic 0, idealUnivLe, fun h ↦ by
    have hmem : (1 : ℕ) ∈ idealIic 0 := h.symm ▸ (trivial : (1 : ℕ) ∈ idealUnivLe)
    exact absurd (show (1 : ℕ) ≤ 0 from hmem) (by omega)⟩⟩

/-- Singleton ideal `{n}` in `TransitiveIdeal (· = ·)`. -/
def idealSingletonEq (n : ℕ) : TransitiveIdeal (· = ·) where
  carrier := {n}; nonempty := ⟨n, rfl⟩
  lower _ _ ha hba := hba.trans ha; directed _ _ ha hb := ⟨n, rfl, ha, hb⟩

/-- `TransitiveIdeal (· = ·)` is nontrivial. -/
instance instNontrivialTransitiveIdealEq : Nontrivial (TransitiveIdeal (· = ·)) :=
  ⟨⟨idealSingletonEq 0, idealSingletonEq 1, fun h ↦ by
    have hmem : (0 : ℕ) ∈ idealSingletonEq 1 := h ▸ (rfl : (0 : ℕ) ∈ idealSingletonEq 0)
    exact Nat.zero_ne_one (show (0 : ℕ) = 1 from hmem)⟩⟩

/-- Universal ideal `Set.univ` in `TransitiveIdeal (· < ·)`. -/
def idealUnivLt : TransitiveIdeal (· < ·) where
  carrier := Set.univ; nonempty := ⟨0, trivial⟩; lower _ _ _ _ := trivial
  directed a b _ _ := ⟨max a b + 1, trivial, Nat.lt_succ_of_le (le_max_left a b),
    Nat.lt_succ_of_le (le_max_right a b)⟩

/-- `TransitiveIdeal (· < ·)` has a unique ideal (`Set.univ`). -/
theorem subsingleton_transitiveIdeal_lt : Subsingleton (TransitiveIdeal (· < ·)) :=
  ⟨fun I J ↦ TransitiveIdeal.ext fun a ↦ by
    have huniv : ∀ K : TransitiveIdeal (· < ·), a ∈ K := fun K ↦ by
      obtain ⟨b, hb⟩ := K.nonempty
      suffices hge : ∀ k : ℕ, ∃ c ∈ K, k ≤ c by
        obtain ⟨c, hc, hle⟩ := hge (a + 1)
        exact K.lower hc (Nat.lt_of_lt_of_le (Nat.lt_succ_self a) hle)
      intro k; induction k with
      | zero => exact ⟨b, hb, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨c, hc, hkc⟩ := ih; obtain ⟨d, hd, hcd⟩ := K.exists_rel_of_mem hc
        exact ⟨d, hd, Nat.succ_le_of_lt (lt_of_le_of_lt hkc hcd)⟩
    exact ⟨fun _ ↦ huniv J, fun _ ↦ huniv I⟩⟩

/-- Positive irreflexive `[Nontrivial]` witness: `fun a b ↦ a < b ∧ a % 2 = b % 2` is irreflexive
and transitive, yet its ideal space is `[Nontrivial]`. -/
theorem exists_irrefl_nontrivial_transitiveIdeal :
    ∃ (r : ℕ → ℕ → Prop) (_ : IsTrans ℕ r), Std.Irrefl r ∧ Nontrivial (TransitiveIdeal r) := by
  let r : ℕ → ℕ → Prop := fun a b ↦ a < b ∧ a % 2 = b % 2
  have htr : IsTrans ℕ r := ⟨fun _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩⟩
  let mkParity (k : ℕ) (hk : k < 2) : TransitiveIdeal r :=
    { carrier := {x | x % 2 = k}, nonempty := ⟨k, Nat.mod_eq_of_lt hk⟩
      lower := fun _ _ ha hba ↦ hba.2.trans ha
      directed := fun a b ha hb ↦ by
        have ha' : a % 2 = k := ha; have hb' : b % 2 = k := hb
        rcases le_total a b with hab | hba
        · exact ⟨b + 2, show (b + 2) % 2 = k by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        · exact ⟨a + 2, show (a + 2) % 2 = k by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ }
  refine ⟨r, htr, ⟨fun a h ↦ Nat.lt_irrefl a h.1⟩, ⟨⟨mkParity 0 (by decide), mkParity 1 (by decide),
    fun h ↦ by
      have h0 : (0 : ℕ) ∈ mkParity 1 (by decide) := h ▸ (rfl : (0 : ℕ) ∈ mkParity 0 (by decide))
      have h0' : (0 : ℕ) % 2 = 1 := h0; omega⟩⟩⟩

/-- Positive witness on `[Nontrivial]` `TransitiveIdeal (· ≤ ·)`: `{idealUnivLe}` is effective
$\Pi^0_2$ yet not open. -/
theorem isPi02Subset_and_not_isOpen_singleton_idealUnivLe :
    IsPi02Subset (· ≤ ·) Set.univ
        (Subtype.val ⁻¹' ({idealUnivLe} : Set (TransitiveIdeal (· ≤ ·)))) ∧
      ¬ IsOpen ({idealUnivLe} : Set (TransitiveIdeal (· ≤ ·))) := by
  refine ⟨isPi02Subset_univ_iff.mpr ⟨fun _ ↦ True, fun p ↦ p.2 = p.1, PaperLib.REPred.true,
      (Primrec.eq.comp Primrec.snd Primrec.fst).computablePred.to_re, ?_⟩, fun hopen ↦ ?_⟩
  · ext I; simp only [mem_singleton_iff, mem_ofPred_eq, TransitiveIdeal.ext_iff]
    refine ⟨fun h i _ ↦ ⟨i, (h i).mpr trivial, rfl⟩, fun h i ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩⟩
    obtain ⟨a₀, ha₀⟩ := I.nonempty; obtain ⟨b, hbI, rfl⟩ := h i ⟨a₀, ha₀, trivial⟩; exact hbI
  · obtain ⟨_, ⟨a, rfl⟩, -, ha_sub⟩ :=
      (isTopologicalBasis_basicOpen (· ≤ ·)).exists_subset_of_mem_open (rfl : idealUnivLe ∈ _) hopen
    have heq : idealIic a = idealUnivLe := ha_sub (show a ∈ idealIic a from show a ≤ a from le_rfl)
    have hsucc : a + 1 ∈ idealIic a := heq.symm ▸ (trivial : a + 1 ∈ idealUnivLe)
    exact absurd (show a + 1 ≤ a from hsucc) (by omega)

/-- Positive `[Nontrivial]` witness applying `exists_computableHomeomorph_of_isPi02Subset`: on
`TransitiveIdeal (· ≤ ·)`, `S = {I | 1 ∈ I → 2 ∈ I}` is effective $\Pi^0_2$, nontrivial, neither
open nor closed, and computably homeomorphic to `TransitiveIdeal r'` for a c.e. transitive
relation `r'`. -/
theorem exists_nontrivial_computableHomeomorph_pi02Subset :
    let S : Set (TransitiveIdeal (· ≤ ·)) := {I | 1 ∈ I → 2 ∈ I}
    Nontrivial S ∧ ¬ IsOpen S ∧ ¬ IsClosed S ∧
      ∃ (r' : ℕ → ℕ → Prop) (_ : IsTrans ℕ r'), REPred (fun p : ℕ × ℕ ↦ r' p.1 p.2) ∧
        Nonempty (ComputableHomeomorph ((idealRep (· ≤ ·)).subtype (· ∈ S)) (idealRep r')) := by
  intro S
  have hi0 : idealIic 0 ∈ S := fun h1 ↦ absurd (show (1 : ℕ) ≤ 0 from h1) (by omega)
  have hu : idealUnivLe ∈ S := fun _ ↦ trivial
  have hpi : IsPi02Subset (· ≤ ·) Set.univ (Subtype.val ⁻¹' S) := by
    refine isPi02Subset_univ_iff.mpr ⟨fun p ↦ p.2 = 1, fun p ↦ p.2 = 2,
      (Primrec.eq.comp Primrec.snd (Primrec.const 1)).computablePred.to_re,
      (Primrec.eq.comp Primrec.snd (Primrec.const 2)).computablePred.to_re, ?_⟩
    ext I; simp only [S, mem_ofPred_eq]
    refine ⟨fun h _ ⟨a, ha, ha1⟩ ↦ ⟨2, h ((show a = 1 from ha1) ▸ ha), rfl⟩, fun h h1 ↦ ?_⟩
    obtain ⟨b, hb, rfl⟩ := h 0 ⟨1, h1, rfl⟩; exact hb
  have hle_re : REPred (fun p : ℕ × ℕ ↦ p.1 ≤ p.2) :=
    (Primrec.nat_le.comp Primrec.fst Primrec.snd).computablePred.to_re
  refine ⟨⟨⟨⟨idealIic 0, hi0⟩, ⟨idealUnivLe, hu⟩, fun h ↦ ?_⟩⟩,
    fun hopen ↦ ?_, fun hclosed ↦ ?_, exists_computableHomeomorph_of_isPi02Subset hle_re hpi⟩
  · have heq : idealIic 0 = idealUnivLe := congrArg Subtype.val h
    have h1 : (1 : ℕ) ∈ idealIic 0 := heq.symm ▸ (trivial : (1 : ℕ) ∈ idealUnivLe)
    exact absurd (show (1 : ℕ) ≤ 0 from h1) (by omega)
  · obtain ⟨_, ⟨a, rfl⟩, ha₀, ha_sub⟩ :=
      (isTopologicalBasis_basicOpen (· ≤ ·)).exists_subset_of_mem_open hi0 hopen
    have ha0 : a = 0 := by have hle : a ≤ 0 := ha₀; omega
    have h1mem : idealIic 1 ∈ basicOpen (· ≤ ·) a := show a ≤ 1 from ha0 ▸ Nat.zero_le 1
    have h2 : (2 : ℕ) ∈ idealIic 1 := ha_sub h1mem (show (1 : ℕ) ≤ 1 from le_rfl)
    exact absurd (show (2 : ℕ) ≤ 1 from h2) (by omega)
  · obtain ⟨_, ⟨a, rfl⟩, ha₁, ha_sub⟩ :=
      (isTopologicalBasis_basicOpen (· ≤ ·)).exists_subset_of_mem_open
        (show idealIic 1 ∈ Sᶜ from fun h ↦ absurd
          (show (2 : ℕ) ≤ 1 from h (show (1 : ℕ) ∈ idealIic 1 from show (1 : ℕ) ≤ 1 from le_rfl))
          (by omega))
        hclosed.isOpen_compl
    exact ha_sub (show idealUnivLe ∈ basicOpen (· ≤ ·) a from trivial) hu

/-- Negative witness on `[Nontrivial]` `TransitiveIdeal (· = ·)`: the halting-complement open set
is topologically open yet not `IsCEOpen`. -/
theorem exists_isOpen_and_not_isCEOpen :
    ∃ U : Set (Set.univ : Set (TransitiveIdeal (· = ·))),
      IsOpen U ∧ ¬ IsCEOpen (· = ·) Set.univ U := by
  let U : Set (Set.univ : Set (TransitiveIdeal (· = ·))) :=
    {x | ∀ n ∈ x.1, n ∉ Nat.Partrec.diagonalHaltingSet}
  have huniq : ∀ I : TransitiveIdeal (· = ·), ∃ n : ℕ, I = idealSingletonEq n := fun I ↦ by
    obtain ⟨n, hn⟩ := I.nonempty
    exact ⟨n, TransitiveIdeal.ext fun m ↦ ⟨fun hm ↦ by
      obtain ⟨_, -, h1, h2⟩ := I.directed hm hn; exact h1.trans h2.symm, fun hm ↦ hm ▸ hn⟩⟩
  refine ⟨U, isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_, fun ⟨W, hW, hUeq⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := huniq x.1
    refine ⟨Subtype.val ⁻¹' basicOpen (· = ·) n, fun y hy ↦ ?_,
      (isOpen_basicOpen (· = ·) n).preimage continuous_subtype_val,
      show x.1 ∈ basicOpen (· = ·) n by rw [hn]; rfl⟩
    obtain ⟨m, hm⟩ := huniq y.1
    have hnm : n = m := by have hm' : n ∈ idealSingletonEq m := hm ▸ hy; exact hm'
    exact Subtype.ext (hm.trans (hnm ▸ hn.symm)) ▸ hx
  · apply PaperLib.Nat.Partrec.not_rePred_compl_diagonalHaltingSet
    refine hW.of_eq fun n ↦ ?_
    have hmem := Set.ext_iff.mp hUeq ⟨idealSingletonEq n, trivial⟩
    simp only [U, mem_ofPred_eq] at hmem
    refine ⟨fun hW' ↦ (hmem.mpr ⟨n, hW', rfl⟩) n rfl, fun hdiag ↦ ?_⟩
    obtain ⟨a, haW, ha_eq⟩ := hmem.mp fun m hm ↦ (show m = n from hm) ▸ hdiag
    exact (show a = n from ha_eq) ▸ haW

/-- Negative witness on `[Nontrivial]` `TransitiveIdeal (· = ·)`: there exists an `IsPi0Two`
subset that is not effective `IsPi02Subset`. -/
theorem exists_isPi0Two_and_not_isPi02Subset :
    ∃ S : Set (Set.univ : Set (TransitiveIdeal (· = ·))),
      IsPi0Two S ∧ ¬ IsPi02Subset (· = ·) Set.univ S := by
  let diag : Set ℕ := {k : ℕ |
    let cU := Denumerable.ofNat Nat.Partrec.Code k.unpair.1
    let cV := Denumerable.ofNat Nat.Partrec.Code k.unpair.2
    ¬ ∀ i : ℕ, (cU.eval (Nat.pair i k)).Dom → (cV.eval (Nat.pair i k)).Dom}
  let S : Set (Set.univ : Set (TransitiveIdeal (· = ·))) := {x | ∃ k ∈ diag, k ∈ x.1}
  have hS_open : IsOpen S := by
    rw [show S = ⋃ k ∈ diag, Subtype.val ⁻¹' basicOpen (· = ·) k by ext x; simp [S]]
    exact isOpen_biUnion fun k _ ↦ (isOpen_basicOpen (· = ·) k).preimage continuous_subtype_val
  refine ⟨S, hS_open.isPi0Two, fun hpi ↦ ?_⟩
  have hpre : Subtype.val ⁻¹' (Subtype.val '' S) = S := Subtype.val_injective.preimage_image S
  obtain ⟨RU, RV, hRU, hRV, hSeq⟩ := isPi02Subset_univ_iff.mp (hpre.symm ▸ hpi)
  obtain ⟨cU, hcU⟩ :=
    TauCeti.Enumeration.rePred_iff_exists_code.mp (rePred_comp' hRU Primrec.unpair.to_comp)
  obtain ⟨cV, hcV⟩ :=
    TauCeti.Enumeration.rePred_iff_exists_code.mp (rePred_comp' hRV Primrec.unpair.to_comp)
  let k : ℕ := Nat.pair (Encodable.encode cU) (Encodable.encode cV)
  have hk_mem : idealSingletonEq k ∈ Subtype.val '' S ↔ k ∈ diag := by
    simp only [mem_image, Subtype.exists, mem_univ, exists_true_left]
    refine ⟨fun ⟨x, ⟨m, hm, hmx⟩, hxk⟩ ↦ ?_, fun hk ↦ ⟨idealSingletonEq k, ⟨k, hk, rfl⟩, rfl⟩⟩
    have hmk : m ∈ idealSingletonEq k := hxk ▸ hmx
    exact (show m = k from hmk) ▸ hm
  have hk_pi : idealSingletonEq k ∈ Subtype.val '' S ↔
      ∀ i : ℕ, (cU.eval (Nat.pair i k)).Dom → (cV.eval (Nat.pair i k)).Dom := by
    rw [hSeq]; simp only [mem_ofPred_eq]
    refine forall_congr' fun i ↦ imp_congr ?_ ?_
    · constructor
      · rintro ⟨a, ha, hRUa⟩; have ha' : a = k := ha; rw [ha'] at hRUa
        exact (hcU (Nat.pair i k)).mp (by simpa using hRUa)
      · intro hdom; exact ⟨k, rfl, by simpa using (hcU (Nat.pair i k)).mpr hdom⟩
    · constructor
      · rintro ⟨b, hb, hRVb⟩; have hb' : b = k := hb; rw [hb'] at hRVb
        exact (hcV (Nat.pair i k)).mp (by simpa using hRVb)
      · intro hdom; exact ⟨k, rfl, by simpa using (hcV (Nat.pair i k)).mpr hdom⟩
  have hk_diag : k ∈ diag ↔
      ¬ ∀ i : ℕ, (cU.eval (Nat.pair i k)).Dom → (cV.eval (Nat.pair i k)).Dom := by simp [diag, k]
  exact not_iff_self (hk_diag.symm.trans (hk_mem.symm.trans hk_pi))

/-- Separation witness for `IsType2ComputableIn`: there exists a total Baire-space operator and an
oracle `O : ℕ → ℕ` such that the operator is Type-2 computable in `O` yet not unrelativized Type-2
computable. -/
theorem exists_isType2ComputableIn_and_not_isType2Computable :
    ∃ (O : ℕ → ℕ) (F : (ℕ → ℕ) →. (ℕ → ℕ)),
      IsType2ComputableIn O F ∧ ¬ IsType2Computable F := by
  obtain ⟨f, hcont, hncomp⟩ := exists_total_isType2Continuous_and_not_isType2Computable
  obtain ⟨O, hO⟩ := isType2Continuous_iff_exists_isType2ComputableIn.mp hcont
  exact ⟨O, f, hO, hncomp⟩

end Witnesses

end Computability
