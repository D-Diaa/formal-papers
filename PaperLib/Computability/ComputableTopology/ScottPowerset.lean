module

public import PaperLib.Computability.ComputableAnalysis.Continuity
public import PaperLib.Computability.Halting.Completeness
public import PaperLib.Topology.Sets.LowerPowerspace
public import Mathlib.Topology.Order.ScottTopology

import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.RE

/-!
# Sierpiński Space and Scott-Topologized Countable Powersets

Computable topology and Type-2 representations for Sierpiński space (`Prop` with
`sierpinskiSpace`) and Scott-topologized countable powersets `Topology.WithScott (Set ℕ)` and
`Topology.WithScott (Set (ℕ × ℕ))`.

## Main declarations
- `Computability.sierpinskiRep`, `Computability.isContinuous_sierpinskiRep`,
  `Computability.finalTopology_sierpinskiRep`, `Computability.isAdmissibleFor_sierpinskiRep`,
  `Computability.isAdmissibleRep_sierpinskiRep`,
  `Computability.isComputablePoint_sierpinskiRep_iff`,
  `Computability.isComputableMap_natRep_sierpinskiRep_iff`.
- `TopologicalSpace.scottFinsetCylinder`,
  `TopologicalSpace.isTopologicalBasis_range_scottFinsetCylinder`,
  `TopologicalSpace.withScottSetNatHomeomorphSierpinskiCube`,
  `TopologicalSpace.instIsQuasiPolishSpaceWithScottSetNat`,
  `TopologicalSpace.t0Space_withScott_set_nat`,
  `TopologicalSpace.secondCountableTopology_withScott_set_nat`,
  `TopologicalSpace.scottSetProdNatHomeomorph`,
  `TopologicalSpace.instIsQuasiPolishSpaceWithScottSetProdNat`.
- `Computability.scottSetNatRep`, `Computability.scottSetProdNatRep`, and their continuity, final
  topology, admissibility, computable-point `REPred`, and computable homeomorphism theorems.
- `Computability.isComputableMap_mem_scottSetNat`,
  `Computability.isComputableMap_union_scottSetNat`,
  `Computability.isComputableMap_union_scottSetProdNat`,
  `Computability.isComputableMap_relComp_scottSetProdNat`,
  `Computability.isComputableMap_slice_scottSetProdNat`.
-/

public section
open Filter Function Set Topology

namespace Computability
open Weihrauch

private lemma continuous_of_cylinder_eq {f : (ℕ → ℕ) → ℕ → ℕ} (bound : ℕ → ℕ)
    (hf : ∀ (u v : ℕ → ℕ) (m : ℕ),
      PiNat.cylinder v (bound m) = PiNat.cylinder u (bound m) → f u m = f v m) : Continuous f := by
  refine continuous_pi fun m ↦ continuous_iff_continuousAt.mpr fun u ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [(PiNat.isOpen_cylinder _ u (bound m)).mem_nhds
    (PiNat.self_mem_cylinder u (bound m))] with v hv
  exact hf u v m (PiNat.mem_cylinder_iff_eq.mp hv)

/-- Canonical total representation of Sierpiński space `Prop`: `p : ℕ → ℕ` names `True` iff
`∃ n, p n ≠ 0` and `False` iff `∀ n, p n = 0`. -/
def sierpinskiRep : Representation Prop where
  toPFun p := Part.some (∃ n : ℕ, p n ≠ 0)
  surjective P := by
    by_cases hP : P
    · exact ⟨fun _ ↦ 1, Part.mem_some_iff.mpr (propext ⟨fun _ ↦ ⟨0, one_ne_zero⟩, fun _ ↦ hP⟩)⟩
    · exact ⟨fun _ ↦ 0, Part.mem_some_iff.mpr
        (propext ⟨fun h ↦ (hP h).elim, fun ⟨_, hn⟩ ↦ (hn rfl).elim⟩)⟩

/-- Evaluating `sierpinskiRep` at `p` yields `Part.some (∃ n, p n ≠ 0)`. -/
theorem sierpinskiRep_apply_def (p : ℕ → ℕ) : sierpinskiRep p = Part.some (∃ n, p n ≠ 0) := by rfl

@[simp, grind =] theorem sierpinskiRep_dom : sierpinskiRep.dom = Set.univ := by rfl

@[simp, grind =] theorem isName_sierpinskiRep_iff {p : ℕ → ℕ} {P : Prop} :
    sierpinskiRep.IsName p P ↔ (P ↔ ∃ n : ℕ, p n ≠ 0) := by
  rw [sierpinskiRep.isName_iff_mem, sierpinskiRep_apply_def, Part.mem_some_iff, eq_iff_iff]

@[simp, grind =] theorem mem_sierpinskiRep_iff {p : ℕ → ℕ} {P : Prop} :
    P ∈ sierpinskiRep p ↔ (P ↔ ∃ n : ℕ, p n ≠ 0) :=
  (sierpinskiRep.isName_iff_mem).symm.trans isName_sierpinskiRep_iff

@[grind =] theorem isName_sierpinskiRep_true_iff {p : ℕ → ℕ} :
    sierpinskiRep.IsName p True ↔ ∃ n : ℕ, p n ≠ 0 := by simp

@[grind =] theorem isName_sierpinskiRep_false_iff {p : ℕ → ℕ} :
    sierpinskiRep.IsName p False ↔ ∀ n : ℕ, p n = 0 := by simp

@[grind =] theorem mem_sierpinskiRep_true_iff {p : ℕ → ℕ} :
    True ∈ sierpinskiRep p ↔ ∃ n : ℕ, p n ≠ 0 := by simp

@[grind =] theorem mem_sierpinskiRep_false_iff {p : ℕ → ℕ} :
    False ∈ sierpinskiRep p ↔ ∀ n : ℕ, p n = 0 := by simp

private lemma restrictDom_sierpinskiRep (u : sierpinskiRep.dom) :
    sierpinskiRep.restrictDom u = (∃ n : ℕ, u.1 n ≠ 0) :=
  propext (isName_sierpinskiRep_iff.mp (sierpinskiRep.isName_restrictDom u))

/-- `sierpinskiRep` is continuous with respect to `sierpinskiSpace` on `Prop`. -/
theorem isContinuous_sierpinskiRep : sierpinskiRep.IsContinuous := by
  rw [sierpinskiRep.isContinuous_iff, (funext restrictDom_sierpinskiRep :
    sierpinskiRep.restrictDom = (fun p : ℕ → ℕ ↦ ∃ n : ℕ, p n ≠ 0) ∘ Subtype.val)]
  refine Continuous.comp (continuous_Prop.mpr ?_) continuous_subtype_val
  exact (show {p : ℕ → ℕ | ∃ n : ℕ, p n ≠ 0} =
      ⋃ n : ℕ, (fun p : ℕ → ℕ ↦ p n) ⁻¹' ({0}ᶜ : Set ℕ) by ext p; simp) ▸
    isOpen_iUnion fun n ↦ (isOpen_discrete ({0}ᶜ : Set ℕ)).preimage (continuous_apply n)

/-- The coinduced final topology of `sierpinskiRep` equals `sierpinskiSpace`. -/
theorem finalTopology_sierpinskiRep : sierpinskiRep.finalTopology = sierpinskiSpace := by
  ext U; rw [sierpinskiRep.isOpen_finalTopology_iff]
  refine ⟨fun hU ↦ ?_, fun hU ↦ hU.preimage isContinuous_sierpinskiRep⟩
  by_cases hF : False ∈ U
  · obtain ⟨V, hVopen, hVpre⟩ := isOpen_induced_iff.mp hU
    obtain ⟨N, hN⟩ := exists_prefix_cylinder_subset_of_isOpen hVopen (by
      change (⟨fun _ ↦ 0, trivial⟩ : sierpinskiRep.dom) ∈ Subtype.val ⁻¹' V
      rw [hVpre, mem_preimage, restrictDom_sierpinskiRep]; simpa using hF)
    let v : ℕ → ℕ := Function.update (fun _ ↦ 0) N 1
    have hT : True ∈ U := (by rw [restrictDom_sierpinskiRep, eq_iff_iff]; exact ⟨fun _ ↦ trivial,
      fun _ ↦ ⟨N, by simp [v]⟩⟩ : sierpinskiRep.restrictDom ⟨v, trivial⟩ = True) ▸
      ((Set.ext_iff.mp hVpre ⟨v, trivial⟩).mp (hN fun k hk ↦ by simp [v, Nat.ne_of_lt hk]))
    exact (eq_univ_of_forall fun P ↦ by
      by_cases hP : P <;> [rwa [eq_true hP]; rwa [eq_false hP]]) ▸ isOpen_univ
  · by_cases hT : True ∈ U
    · exact (Subset.antisymm (fun P hPU ↦ mem_singleton_iff.mpr (by
        by_cases hP : P <;> [exact eq_true hP; exact (hF (eq_false hP ▸ hPU)).elim]))
        (singleton_subset_iff.mpr hT)) ▸ isOpen_singleton_true
    · exact (eq_empty_of_forall_notMem fun P hPU ↦ by
        by_cases hP : P <;> [exact hT (eq_true hP ▸ hPU); exact hF (eq_false hP ▸ hPU)]) ▸
        isOpen_empty

/-- `sierpinskiRep` is admissible for Sierpiński space `Prop`. -/
theorem isAdmissibleFor_sierpinskiRep : sierpinskiRep.IsAdmissibleFor := by
  refine (Representation.isAdmissibleFor_iff sierpinskiRep).mpr
    ⟨isContinuous_sierpinskiRep, fun σ hσ ↦ (Representation.translates_iff_exists _ _).mpr ?_⟩
  obtain ⟨W, hWopen, hWpre⟩ :=
    isOpen_induced_iff.mp (isOpen_singleton_true.preimage (σ.isContinuous_iff.mp hσ))
  classical
  let F : (ℕ → ℕ) → (ℕ → ℕ) := fun u k ↦ if PiNat.cylinder u k ⊆ W then 1 else 0
  refine ⟨F, (continuous_of_cylinder_eq (fun k ↦ k)
      fun u v k h ↦ by dsimp only [F]; rw [h]).continuousOn,
    fun u P hu ↦ isName_sierpinskiRep_iff.mpr ?_⟩
  rw [← (by simpa [Representation.restrictDom_apply, hu.eval_eq hu.mem_dom] using
    (Set.ext_iff.mp hWpre ⟨u, hu.mem_dom⟩) : u ∈ W ↔ P)]
  refine ⟨fun h ↦ let ⟨k, hk⟩ := exists_cylinder_subset_of_isOpen hWopen h; ⟨k, by simp [F, hk]⟩,
    fun ⟨k, hk⟩ ↦ ?_⟩
  by_cases hsub : PiNat.cylinder u k ⊆ W
  · exact hsub (PiNat.self_mem_cylinder u k)
  · simp [F, hsub] at hk

/-- `sierpinskiRep` is an admissible representation with respect to its final topology. -/
theorem isAdmissibleRep_sierpinskiRep : sierpinskiRep.IsAdmissibleRep :=
  (Representation.isAdmissibleRep_iff sierpinskiRep).mpr
    (finalTopology_sierpinskiRep ▸ isAdmissibleFor_sierpinskiRep)

/-- `True` is a computable point of `sierpinskiRep`. -/
theorem isComputablePoint_sierpinskiRep_true : sierpinskiRep.IsComputablePoint True :=
  Representation.isComputablePoint_iff.mpr ⟨fun _ ↦ 1, Computable.const 1, by simp⟩

/-- `False` is a computable point of `sierpinskiRep`. -/
theorem isComputablePoint_sierpinskiRep_false : sierpinskiRep.IsComputablePoint False :=
  Representation.isComputablePoint_iff.mpr ⟨fun _ ↦ 0, Computable.const 0, by simp⟩

/-- Every point of `Prop` is computable with respect to `sierpinskiRep`. -/
theorem isComputablePoint_sierpinskiRep (P : Prop) : sierpinskiRep.IsComputablePoint P := by
  by_cases hP : P <;> [exact (eq_true hP).symm ▸ isComputablePoint_sierpinskiRep_true;
    exact (eq_false hP).symm ▸ isComputablePoint_sierpinskiRep_false]

/-- Characterization of computable points of `sierpinskiRep` via computable witness streams. -/
theorem isComputablePoint_sierpinskiRep_iff {P : Prop} : sierpinskiRep.IsComputablePoint P ↔
    ∃ p : ℕ → ℕ, Computable p ∧ (P ↔ ∃ n : ℕ, p n ≠ 0) := by simp

/-- A predicate `Q : ℕ → Prop` is `(natRep, sierpinskiRep)`-computable iff `REPred Q`. -/
theorem isComputableMap_natRep_sierpinskiRep_iff {Q : ℕ → Prop} :
    IsComputableMap Representation.natRep sierpinskiRep ((Q : ℕ → Prop) : ℕ →. Prop) ↔
      REPred Q := by
  rw [isComputableMap_natRep_iff]
  refine ⟨fun ⟨ψ, hψ, hmem⟩ ↦ (ComputablePred.rePred_exists (p := fun k n ↦ ψ k n ≠ 0)
      ((Primrec.eq.decide.to_comp.comp hψ (Computable.const 0)).computablePred.of_eq
        fun _ ↦ by simp).not).of_eq fun k ↦ (mem_sierpinskiRep_iff.mp (hmem k)).symm,
    fun hQ ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Nat.Partrec.Code.rePred_iff_exists_domSet (W := {k : ℕ | Q k})).mp hQ
  let ψ : ℕ → ℕ → ℕ := fun k s ↦ bif (Nat.Partrec.Code.evaln s c k).isSome then 1 else 0
  refine ⟨ψ, ((Primrec.cond (Nat.Partrec.Code.primrec₂_evaln_isSome.comp
      ((Primrec.const c).pair Primrec.snd) Primrec.fst)
      (Primrec.const 1) (Primrec.const 0)).to_comp).to₂, fun k ↦ mem_sierpinskiRep_iff.mpr ?_⟩
  have hck : Q k ↔ ∃ s : ℕ, (Nat.Partrec.Code.evaln s c k).isSome = true := by
    rw [← (by simp [hc] : k ∈ c.domSet ↔ Q k), Nat.Partrec.Code.mem_domSet,
      Encodable.encode_nat, Nat.Partrec.Code.eval_eq_rfindOpt]
    simp [Nat.rfindOpt_dom, Option.isSome_iff_exists]
  exact hck.trans ⟨fun ⟨s, hs⟩ ↦ ⟨s, by simp [ψ, hs]⟩, fun ⟨s, hs⟩ ↦ ⟨s, by
    cases hsome : (Nat.Partrec.Code.evaln s c k).isSome <;> simp [ψ, hsome] at hs ⊢⟩⟩
end Computability

namespace TopologicalSpace
/-- Basic Scott-open cylinder `{S | ↑F ⊆ ofScott S}` on `Topology.WithScott (Set ℕ)`. -/
def scottFinsetCylinder (F : Finset ℕ) : Set (WithScott (Set ℕ)) :=
  {S | (F : Set ℕ) ⊆ WithScott.ofScott S}

/-- Definitional unfolding of `TopologicalSpace.scottFinsetCylinder`. -/
theorem scottFinsetCylinder_def (F : Finset ℕ) :
    scottFinsetCylinder F = {S | (F : Set ℕ) ⊆ WithScott.ofScott S} := by rfl

@[simp, grind =] theorem mem_scottFinsetCylinder {F : Finset ℕ} {S : WithScott (Set ℕ)} :
    S ∈ scottFinsetCylinder F ↔ (F : Set ℕ) ⊆ WithScott.ofScott S := Iff.rfl

@[simp, grind =] theorem scottFinsetCylinder_empty :
    scottFinsetCylinder ∅ = (Set.univ : Set (WithScott (Set ℕ))) := by ext S; simp

@[simp, grind =] theorem scottFinsetCylinder_union (F₁ F₂ : Finset ℕ) :
    scottFinsetCylinder (F₁ ∪ F₂) = scottFinsetCylinder F₁ ∩ scottFinsetCylinder F₂ := by
  ext S; simp [Finset.coe_union, union_subset_iff]

private lemma isOpen_mem_ofScott (a : ℕ) :
    IsOpen {S : WithScott (Set ℕ) | a ∈ WithScott.ofScott S} := by
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ), dirSupInaccOn_univ]
  refine ⟨fun _ _ hle ha ↦ hle ha, fun D _ _ U hlub haU ↦ ?_⟩
  by_contra hne
  exact (hlub.2 fun d hd x hxd hx_eq ↦ hne ⟨d, hd, hx_eq ▸ hxd⟩ :
    U ≤ WithScott.toScott ({a}ᶜ : Set ℕ)) haU rfl

/-- Every finite-set cylinder `scottFinsetCylinder F` is open in `Topology.WithScott (Set ℕ)`. -/
theorem isOpen_scottFinsetCylinder (F : Finset ℕ) : IsOpen (scottFinsetCylinder F) :=
  (show scottFinsetCylinder F = ⋂ a ∈ F, {S : WithScott (Set ℕ) | a ∈ WithScott.ofScott S} by
      ext S; simp [subset_def]) ▸ isOpen_biInter_finset fun a _ ↦ isOpen_mem_ofScott a

/-- `Set.range scottFinsetCylinder` forms a topological basis of `Topology.WithScott (Set ℕ)`. -/
theorem isTopologicalBasis_range_scottFinsetCylinder :
    IsTopologicalBasis (Set.range scottFinsetCylinder) := by
  refine isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨F, rfl⟩; exact isOpen_scottFinsetCylinder F) fun S W hSW hWopen ↦ ?_
  have hWboth := (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hWopen
  let D : Set (WithScott (Set ℕ)) :=
    {T | ∃ F : Finset ℕ, (F : Set ℕ) ⊆ WithScott.ofScott S ∧ T = WithScott.toScott (F : Set ℕ)}
  obtain ⟨_, ⟨F, hFS, rfl⟩, hFW⟩ := (dirSupInaccOn_univ.mp hWboth.2)
    (⟨WithScott.toScott (∅ : Set ℕ), ∅, by simp, by simp⟩ : D.Nonempty) (by
      rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
      exact ⟨WithScott.toScott ((F₁ ∪ F₂ : Finset ℕ) : Set ℕ), ⟨F₁ ∪ F₂,
        by simp [Finset.coe_union, hF₁, hF₂], rfl⟩,
        Finset.coe_subset.mpr Finset.subset_union_left,
        Finset.coe_subset.mpr Finset.subset_union_right⟩)
    ⟨by rintro _ ⟨F, hF, rfl⟩; exact hF, fun B hB ↦ by
      change WithScott.ofScott S ⊆ WithScott.ofScott B; exact fun a haS ↦
        hB ⟨{a}, by simpa using haS, rfl⟩ (Finset.mem_coe.mpr (Finset.mem_singleton_self a))⟩ hSW
  exact ⟨scottFinsetCylinder F, ⟨F, rfl⟩, hFS, fun _ hS' ↦ hWboth.1 hS' hFW⟩

/-- Canonical homeomorphism between `Topology.WithScott (Set ℕ)` and `ℕ → Prop`. -/
def withScottSetNatHomeomorphSierpinskiCube : WithScott (Set ℕ) ≃ₜ (ℕ → Prop) where
  toFun S n := n ∈ WithScott.ofScott S
  invFun z := WithScott.toScott {n : ℕ | z n}
  left_inv S := by simp
  right_inv z := by ext n; simp
  continuous_toFun := continuous_pi fun n ↦ continuous_Prop.mpr (isOpen_mem_ofScott n)
  continuous_invFun := by
    rw [isTopologicalBasis_range_scottFinsetCylinder.eq_generateFrom, continuous_generateFrom_iff]
    rintro _ ⟨F, rfl⟩
    exact (show (fun z : ℕ → Prop ↦ WithScott.toScott {n : ℕ | z n}) ⁻¹'
        scottFinsetCylinder F = sierpinskiCylinder F by
      ext z; simp [sierpinskiCylinder_def, subset_def]) ▸ isOpen_sierpinskiCylinder F

@[simp, grind =] theorem withScottSetNatHomeomorphSierpinskiCube_apply
    (S : WithScott (Set ℕ)) (n : ℕ) :
    withScottSetNatHomeomorphSierpinskiCube S n ↔ n ∈ WithScott.ofScott S := Iff.rfl

@[simp, grind =] theorem withScottSetNatHomeomorphSierpinskiCube_symm_apply (z : ℕ → Prop) :
    withScottSetNatHomeomorphSierpinskiCube.symm z = WithScott.toScott {n : ℕ | z n} := by rfl

/-- `Topology.WithScott (Set ℕ)` is a quasi-Polish space. -/
instance instIsQuasiPolishSpaceWithScottSetNat : IsQuasiPolishSpace (WithScott (Set ℕ)) :=
  IsQuasiPolishSpace.of_isEmbedding withScottSetNatHomeomorphSierpinskiCube.isEmbedding (by
    rw [withScottSetNatHomeomorphSierpinskiCube.surjective.range_eq]; exact isOpen_univ.isPi0Two)

/-- `Topology.WithScott (Set ℕ)` is a $T_0$ topological space. -/
theorem t0Space_withScott_set_nat : T0Space (WithScott (Set ℕ)) := inferInstance

/-- `Topology.WithScott (Set ℕ)` is second-countable. -/
theorem secondCountableTopology_withScott_set_nat :
    SecondCountableTopology (WithScott (Set ℕ)) := inferInstance

private lemma continuous_withScott_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) :
    Continuous (fun x : WithScott P ↦ WithScott.toScott (e (WithScott.ofScott x))) := by
  rw [← IsScott.scottContinuousOn_iff_continuous (D := Set.univ) (fun _ _ _ ↦ trivial)]
  intro d _ _ _ a hlub
  refine ⟨by rintro _ ⟨x, hxd, rfl⟩; exact e.monotone (hlub.1 hxd), fun b hb ↦ ?_⟩
  change e (WithScott.ofScott a) ≤ WithScott.ofScott b
  rw [← e.le_symm_apply]; exact hlub.2 fun x hxd ↦ e.le_symm_apply.mpr (hb ⟨x, hxd, rfl⟩)

private def scottSetProdNatOrderIso : Set (ℕ × ℕ) ≃o Set ℕ where
  toFun R := {k : ℕ | Nat.unpair k ∈ R}
  invFun S := {q : ℕ × ℕ | Nat.pair q.1 q.2 ∈ S}
  left_inv R := by ext ⟨a, b⟩; simp [Nat.unpair_pair]
  right_inv S := by ext k; simp [Nat.pair_unpair]
  map_rel_iff' := @fun _ _ ↦ ⟨fun h q hq ↦ (by
    simpa [Nat.unpair_pair] using @h (Nat.pair q.1 q.2) (by simpa [Nat.unpair_pair] using hq)),
    fun h _ hk ↦ h hk⟩

/-- Homeomorphism `Topology.WithScott (Set (ℕ × ℕ)) ≃ₜ Topology.WithScott (Set ℕ)` induced by
Cantor pairing `Nat.pair` / `Nat.unpair`. -/
def scottSetProdNatHomeomorph : WithScott (Set (ℕ × ℕ)) ≃ₜ WithScott (Set ℕ) where
  toFun R := WithScott.toScott {k : ℕ | Nat.unpair k ∈ WithScott.ofScott R}
  invFun S := WithScott.toScott {q : ℕ × ℕ | Nat.pair q.1 q.2 ∈ WithScott.ofScott S}
  left_inv R := WithScott.ofScott_inj.mp (by ext ⟨a, b⟩; simp [Nat.unpair_pair])
  right_inv S := WithScott.ofScott_inj.mp (by ext k; simp [Nat.pair_unpair])
  continuous_toFun := continuous_withScott_of_orderIso scottSetProdNatOrderIso
  continuous_invFun := continuous_withScott_of_orderIso scottSetProdNatOrderIso.symm

@[simp, grind =] theorem scottSetProdNatHomeomorph_apply (R : WithScott (Set (ℕ × ℕ))) :
    scottSetProdNatHomeomorph R =
      WithScott.toScott {k : ℕ | Nat.unpair k ∈ WithScott.ofScott R} := by rfl

@[simp, grind =] theorem scottSetProdNatHomeomorph_symm_apply (S : WithScott (Set ℕ)) :
    scottSetProdNatHomeomorph.symm S =
      WithScott.toScott {q : ℕ × ℕ | Nat.pair q.1 q.2 ∈ WithScott.ofScott S} := by rfl

@[grind =] theorem mem_ofScott_scottSetProdNatHomeomorph_iff {R : WithScott (Set (ℕ × ℕ))}
    {k : ℕ} :
    k ∈ WithScott.ofScott (scottSetProdNatHomeomorph R) ↔ Nat.unpair k ∈ WithScott.ofScott R :=
  Iff.rfl

@[grind =] theorem mem_ofScott_scottSetProdNatHomeomorph_symm_iff
    {S : WithScott (Set ℕ)} {q : ℕ × ℕ} :
    q ∈ WithScott.ofScott (scottSetProdNatHomeomorph.symm S) ↔
      Nat.pair q.1 q.2 ∈ WithScott.ofScott S := Iff.rfl

/-- `Topology.WithScott (Set (ℕ × ℕ))` is a quasi-Polish space. -/
instance instIsQuasiPolishSpaceWithScottSetProdNat : IsQuasiPolishSpace (WithScott (Set (ℕ × ℕ))) :=
  IsQuasiPolishSpace.of_isEmbedding scottSetProdNatHomeomorph.isEmbedding
    (by rw [scottSetProdNatHomeomorph.surjective.range_eq]; exact isOpen_univ.isPi0Two)

end TopologicalSpace

namespace Computability

open TopologicalSpace Weihrauch

/-- Canonical positive enumeration representation of `Topology.WithScott (Set ℕ)`: `p : ℕ → ℕ`
names `S` iff `Topology.WithScott.ofScott S = {a : ℕ | ∃ n : ℕ, p n = a + 1}`. -/
def scottSetNatRep : Representation (WithScott (Set ℕ)) where
  toPFun p := Part.some (WithScott.toScott {a : ℕ | ∃ n : ℕ, p n = a + 1})
  surjective S := by
    classical
    refine ⟨fun n : ℕ ↦ if n ∈ WithScott.ofScott S then n + 1 else 0,
      Part.mem_some_iff.mpr (WithScott.ofScott_inj.mp ?_)⟩
    ext a; simp only [WithScott.ofScott_toScott, mem_ofPred_eq]
    refine ⟨fun ha ↦ ⟨a, by simp [ha]⟩, fun ⟨n, hn⟩ ↦ ?_⟩
    by_cases hnS : n ∈ WithScott.ofScott S
    · simp only [hnS, ↓reduceIte, Nat.add_right_cancel_iff] at hn; exact hn ▸ hnS
    · simp [hnS] at hn

/-- Evaluating `scottSetNatRep` at `p` decodes `{a : ℕ | ∃ n, p n = a + 1}`. -/
theorem scottSetNatRep_apply_def (p : ℕ → ℕ) :
    scottSetNatRep p = Part.some (WithScott.toScott {a : ℕ | ∃ n : ℕ, p n = a + 1}) := by rfl

/-- Every element of `Topology.WithScott (Set ℕ)` admits a `scottSetNatRep`-name. -/
theorem surjective_scottSetNatRep (S : WithScott (Set ℕ)) :
    ∃ p : ℕ → ℕ, S ∈ scottSetNatRep p := scottSetNatRep.surjective S

@[simp, grind =] theorem scottSetNatRep_dom : scottSetNatRep.dom = Set.univ := by rfl

@[simp, grind =] theorem isName_scottSetNatRep_iff {p : ℕ → ℕ} {S : WithScott (Set ℕ)} :
    scottSetNatRep.IsName p S ↔ WithScott.ofScott S = {a : ℕ | ∃ n : ℕ, p n = a + 1} := by
  rw [scottSetNatRep.isName_iff_mem, scottSetNatRep_apply_def, Part.mem_some_iff,
    ← WithScott.ofScott_inj, WithScott.ofScott_toScott]

@[simp, grind =] theorem mem_scottSetNatRep_iff {p : ℕ → ℕ} {S : WithScott (Set ℕ)} :
    S ∈ scottSetNatRep p ↔ WithScott.ofScott S = {a : ℕ | ∃ n : ℕ, p n = a + 1} :=
  (scottSetNatRep.isName_iff_mem).symm.trans isName_scottSetNatRep_iff

/-- `scottSetNatRep` is continuous into `Topology.WithScott (Set ℕ)`. -/
theorem isContinuous_scottSetNatRep : scottSetNatRep.IsContinuous := by
  rw [scottSetNatRep.isContinuous_iff, (funext fun u ↦ WithScott.ofScott_inj.mp
      (isName_scottSetNatRep_iff.mp (scottSetNatRep.isName_restrictDom u)) :
    scottSetNatRep.restrictDom =
      (fun p : ℕ → ℕ ↦ WithScott.toScott {a : ℕ | ∃ n : ℕ, p n = a + 1}) ∘ Subtype.val)]
  refine Continuous.comp ?_ continuous_subtype_val
  rw [isTopologicalBasis_range_scottFinsetCylinder.eq_generateFrom, continuous_generateFrom_iff]
  rintro _ ⟨F, rfl⟩
  exact (show (fun p : ℕ → ℕ ↦ WithScott.toScott {a : ℕ | ∃ n : ℕ, p n = a + 1}) ⁻¹'
      scottFinsetCylinder F = ⋂ a ∈ F, ⋃ n : ℕ, (fun p : ℕ → ℕ ↦ p n) ⁻¹' ({a + 1} : Set ℕ) by
    ext p; simp [subset_def]) ▸ isOpen_biInter_finset fun a _ ↦
      isOpen_iUnion fun n ↦ (isOpen_discrete ({a + 1} : Set ℕ)).preimage (continuous_apply n)

/-- The coinduced final topology of `scottSetNatRep` equals the Scott topology on `Set ℕ`. -/
theorem finalTopology_scottSetNatRep :
    scottSetNatRep.finalTopology = (inferInstance : TopologicalSpace (WithScott (Set ℕ))) := by
  ext U; rw [scottSetNatRep.isOpen_finalTopology_iff]
  refine ⟨fun hU ↦ ?_, fun hU ↦ hU.preimage isContinuous_scottSetNatRep⟩
  rw [isTopologicalBasis_range_scottFinsetCylinder.isOpen_iff]
  intro S hSU
  obtain ⟨V, hVopen, hVpre⟩ := isOpen_induced_iff.mp hU
  obtain ⟨p, hpS⟩ := scottSetNatRep.exists_isName S
  obtain ⟨N, hN⟩ := exists_cylinder_subset_of_isOpen hVopen ((Set.ext_iff.mp hVpre ⟨p, trivial⟩).mpr
    (by simpa [hpS.eval_eq trivial] using hSU))
  let F : Finset ℕ := ((Finset.range N).filter fun i ↦ p i ≠ 0).image fun i ↦ p i - 1
  have hmemF : ∀ a : ℕ, a ∈ F ↔ ∃ i < N, p i = a + 1 := fun a ↦ by
    simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨i, ⟨hi, _⟩, _⟩ ↦ ⟨i, hi, by omega⟩,
      fun ⟨i, hi, _⟩ ↦ ⟨i, ⟨hi, by omega⟩, by omega⟩⟩
  refine ⟨scottFinsetCylinder F, ⟨F, rfl⟩, fun a haF ↦ (isName_scottSetNatRep_iff.mp hpS) ▸
      let ⟨i, _, hpi⟩ := (hmemF a).mp haF; ⟨i, hpi⟩, fun S' hS' ↦ ?_⟩
  obtain ⟨q, hqS'⟩ := scottSetNatRep.exists_isName S'
  have hq_set := isName_scottSetNatRep_iff.mp hqS'
  let r : ℕ → ℕ := fun k ↦ if k < N then p k else q (k - N)
  have hr_name : scottSetNatRep.IsName r S' := by
    rw [isName_scottSetNatRep_iff, hq_set]; ext a; simp only [mem_ofPred_eq]
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨N + m, by simp [r, hm]⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    by_cases hkN : k < N
    · simp only [r, hkN, ↓reduceIte] at hk
      have haS' : a ∈ WithScott.ofScott S' :=
        hS' (Finset.mem_coe.mpr ((hmemF a).mpr ⟨k, hkN, hk⟩))
      rwa [hq_set] at haS'
    · simp only [r, hkN, ↓reduceIte] at hk; exact ⟨k - N, hk⟩
  have hrU : scottSetNatRep.restrictDom ⟨r, trivial⟩ ∈ U :=
    (Set.ext_iff.mp hVpre ⟨r, trivial⟩).mp (hN fun k hk ↦ by simp [r, hk])
  rwa [Representation.restrictDom_apply, hr_name.eval_eq trivial] at hrU

/-- `scottSetNatRep` is admissible for `Topology.WithScott (Set ℕ)`. -/
theorem isAdmissibleFor_scottSetNatRep : scottSetNatRep.IsAdmissibleFor := by
  refine (Representation.isAdmissibleFor_iff scottSetNatRep).mpr
    ⟨isContinuous_scottSetNatRep, fun σ hσ ↦ (Representation.translates_iff_exists _ _).mpr ?_⟩
  choose W hWopen hWpre using fun a : ℕ ↦
    isOpen_induced_iff.mp ((isOpen_scottFinsetCylinder {a}).preimage (σ.isContinuous_iff.mp hσ))
  classical
  let F : (ℕ → ℕ) → (ℕ → ℕ) := fun u m ↦
    if PiNat.cylinder u (Nat.unpair m).2 ⊆ W (Nat.unpair m).1 then (Nat.unpair m).1 + 1 else 0
  refine ⟨F, (continuous_of_cylinder_eq (fun m ↦ (Nat.unpair m).2)
      fun u v m h ↦ by simp only [F, h]).continuousOn,
    fun u S hu ↦ isName_scottSetNatRep_iff.mpr ?_⟩
  ext a
  rw [(by simpa [Representation.restrictDom_apply, hu.eval_eq hu.mem_dom] using
    (Set.ext_iff.mp (hWpre a) ⟨u, hu.mem_dom⟩).symm : a ∈ WithScott.ofScott S ↔ u ∈ W a)]
  simp only [mem_ofPred_eq]
  refine ⟨fun huWa ↦ let ⟨k, hk⟩ := exists_cylinder_subset_of_isOpen (hWopen a) huWa;
      ⟨Nat.pair a k, by simp [F, hk]⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  by_cases hsub : PiNat.cylinder u (Nat.unpair m).2 ⊆ W (Nat.unpair m).1
  · simp only [F, hsub, ↓reduceIte, Nat.add_right_cancel_iff] at hm
    exact hm ▸ hsub (PiNat.self_mem_cylinder u (Nat.unpair m).2)
  · simp [F, hsub] at hm

/-- `scottSetNatRep` is an admissible representation with respect to its final topology. -/
theorem isAdmissibleRep_scottSetNatRep : scottSetNatRep.IsAdmissibleRep :=
  (Representation.isAdmissibleRep_iff scottSetNatRep).mpr
    (finalTopology_scottSetNatRep ▸ isAdmissibleFor_scottSetNatRep)

/-- Exact computable-point characterization for `scottSetNatRep`: `S` is `scottSetNatRep`-computable
iff membership in `Topology.WithScott.ofScott S` is computably enumerable (`REPred`). -/
theorem isComputablePoint_scottSetNatRep_iff {S : WithScott (Set ℕ)} :
    scottSetNatRep.IsComputablePoint S ↔ REPred (· ∈ WithScott.ofScott S) := by
  rw [Representation.isComputablePoint_iff]
  refine ⟨fun ⟨p, hp, hSp⟩ ↦ (ComputablePred.rePred_exists (p := fun a n ↦ p n = a + 1)
      ((Primrec.eq.decide.to_comp.comp (hp.comp Computable.snd)
        (Computable.succ.comp Computable.fst)).computablePred.of_eq fun _ ↦ by simp)).of_eq
      fun a ↦ by simp [mem_scottSetNatRep_iff.mp hSp], fun hre ↦ ?_⟩
  rcases PaperLib.rePred_iff_eq_empty_or_exists_computable_range.mp hre with
    hemp | ⟨g, hg, hrange⟩
  · exact ⟨fun _ ↦ 0, Computable.const 0, mem_scottSetNatRep_iff.mpr (by simp [hemp])⟩
  · exact ⟨fun n ↦ g n + 1, Computable.succ.comp hg,
      mem_scottSetNatRep_iff.mpr (by rw [← hrange]; ext a; simp)⟩

/-- Canonical positive enumeration representation of `Topology.WithScott (Set (ℕ × ℕ))`:
`p : ℕ → ℕ` names `R` iff
`Topology.WithScott.ofScott R = {q : ℕ × ℕ | ∃ n : ℕ, p n = Nat.pair q.1 q.2 + 1}`. -/
def scottSetProdNatRep : Representation (WithScott (Set (ℕ × ℕ))) where
  toPFun p := Part.some (WithScott.toScott {q : ℕ × ℕ | ∃ n : ℕ, p n = Nat.pair q.1 q.2 + 1})
  surjective R := by
    obtain ⟨p, hp⟩ := scottSetNatRep.surjective (scottSetProdNatHomeomorph R)
    refine ⟨p, Part.mem_some_iff.mpr (WithScott.ofScott_inj.mp ?_)⟩
    have hp' := mem_scottSetNatRep_iff.mp hp
    rw [scottSetProdNatHomeomorph_apply, WithScott.ofScott_toScott] at hp'
    ext ⟨a, b⟩; simpa [Nat.unpair_pair] using Set.ext_iff.mp hp' (Nat.pair a b)

/-- Evaluating `scottSetProdNatRep` at `p` decodes
`{q : ℕ × ℕ | ∃ n, p n = Nat.pair q.1 q.2 + 1}`. -/
theorem scottSetProdNatRep_apply_def (p : ℕ → ℕ) : scottSetProdNatRep p =
    Part.some (WithScott.toScott {q : ℕ × ℕ | ∃ n : ℕ, p n = Nat.pair q.1 q.2 + 1}) := by rfl

/-- Every element of `Topology.WithScott (Set (ℕ × ℕ))` admits a `scottSetProdNatRep`-name. -/
theorem surjective_scottSetProdNatRep (R : WithScott (Set (ℕ × ℕ))) :
    ∃ p : ℕ → ℕ, R ∈ scottSetProdNatRep p := scottSetProdNatRep.surjective R

@[simp, grind =] theorem scottSetProdNatRep_dom : scottSetProdNatRep.dom = Set.univ := by rfl

@[simp, grind =] theorem isName_scottSetProdNatRep_iff {p : ℕ → ℕ}
    {R : WithScott (Set (ℕ × ℕ))} : scottSetProdNatRep.IsName p R ↔
      WithScott.ofScott R = {q : ℕ × ℕ | ∃ n : ℕ, p n = Nat.pair q.1 q.2 + 1} := by
  rw [scottSetProdNatRep.isName_iff_mem, scottSetProdNatRep_apply_def, Part.mem_some_iff,
    ← WithScott.ofScott_inj, WithScott.ofScott_toScott]

@[simp, grind =] theorem mem_scottSetProdNatRep_iff {p : ℕ → ℕ}
    {R : WithScott (Set (ℕ × ℕ))} : R ∈ scottSetProdNatRep p ↔
      WithScott.ofScott R = {q : ℕ × ℕ | ∃ n : ℕ, p n = Nat.pair q.1 q.2 + 1} :=
  (scottSetProdNatRep.isName_iff_mem).symm.trans isName_scottSetProdNatRep_iff

/-- A stream `p` names `R` under `scottSetProdNatRep` iff `p` names
`scottSetProdNatHomeomorph R` under `scottSetNatRep`. -/
theorem isName_scottSetProdNatRep_iff_scottSetNatRep {p : ℕ → ℕ}
    {R : WithScott (Set (ℕ × ℕ))} :
    scottSetProdNatRep.IsName p R ↔ scottSetNatRep.IsName p (scottSetProdNatHomeomorph R) := by
  rw [isName_scottSetProdNatRep_iff, isName_scottSetNatRep_iff, scottSetProdNatHomeomorph_apply,
    WithScott.ofScott_toScott]
  exact ⟨fun h ↦ Set.ext fun k ↦ by simpa [Nat.pair_unpair] using Set.ext_iff.mp h (Nat.unpair k),
    fun h ↦ Set.ext fun ⟨a, b⟩ ↦ by simpa [Nat.unpair_pair] using Set.ext_iff.mp h (Nat.pair a b)⟩

private lemma restrictDom_scottSetProdNatRep :
    scottSetProdNatRep.restrictDom = fun u : scottSetProdNatRep.dom ↦
      scottSetProdNatHomeomorph.symm (scottSetNatRep.restrictDom ⟨u.1, trivial⟩) := funext fun u ↦
  (congrArg scottSetProdNatHomeomorph.symm ((isName_scottSetProdNatRep_iff_scottSetNatRep.mp
    (scottSetProdNatRep.isName_restrictDom u)).eval_eq trivial)).trans
    (scottSetProdNatHomeomorph.symm_apply_apply _)

/-- `scottSetProdNatHomeomorph` is `(scottSetProdNatRep, scottSetNatRep)`-computable. -/
theorem isComputableMap_scottSetProdNatHomeomorph :
    IsComputableMap scottSetProdNatRep scottSetNatRep
      ((scottSetProdNatHomeomorph : WithScott (Set (ℕ × ℕ)) → WithScott (Set ℕ)) :
        WithScott (Set (ℕ × ℕ)) →. WithScott (Set ℕ)) :=
  isComputableMap_iff.mpr ⟨PFun.id (ℕ → ℕ), IsType2Computable.id,
    isRealizer_lift_iff.mpr fun p _ hRp ↦ ⟨p, Part.mem_some p, (scottSetNatRep.isName_iff_mem).mp
      (isName_scottSetProdNatRep_iff_scottSetNatRep.mp
        ((scottSetProdNatRep.isName_iff_mem).mpr hRp))⟩⟩

/-- `scottSetProdNatHomeomorph.symm` is `(scottSetNatRep, scottSetProdNatRep)`-computable. -/
theorem isComputableMap_scottSetProdNatHomeomorph_symm :
    IsComputableMap scottSetNatRep scottSetProdNatRep
      ((scottSetProdNatHomeomorph.symm : WithScott (Set ℕ) → WithScott (Set (ℕ × ℕ))) :
        WithScott (Set ℕ) →. WithScott (Set (ℕ × ℕ))) := by
  refine isComputableMap_iff.mpr ⟨PFun.id (ℕ → ℕ), IsType2Computable.id,
    isRealizer_lift_iff.mpr fun p _ hSp ↦ ⟨p, Part.mem_some p, ?_⟩⟩
  refine (scottSetProdNatRep.isName_iff_mem).mp
    (isName_scottSetProdNatRep_iff_scottSetNatRep.mpr ?_)
  rw [scottSetProdNatHomeomorph.apply_symm_apply]; exact (scottSetNatRep.isName_iff_mem).mpr hSp

/-- `scottSetProdNatRep` is continuous into `Topology.WithScott (Set (ℕ × ℕ))`. -/
theorem isContinuous_scottSetProdNatRep : scottSetProdNatRep.IsContinuous := by
  rw [scottSetProdNatRep.isContinuous_iff, restrictDom_scottSetProdNatRep]
  exact scottSetProdNatHomeomorph.symm.continuous.comp
    (isContinuous_scottSetNatRep.comp (continuous_subtype_val.subtype_mk fun _ ↦ trivial))

/-- Final topology of `scottSetProdNatRep` equals the Scott topology on `Set (ℕ × ℕ)`. -/
theorem finalTopology_scottSetProdNatRep : scottSetProdNatRep.finalTopology =
    (inferInstance : TopologicalSpace (WithScott (Set (ℕ × ℕ)))) := by
  ext U; rw [scottSetProdNatRep.isOpen_finalTopology_iff]
  refine ⟨fun hU ↦ ?_, fun hU ↦ hU.preimage isContinuous_scottSetProdNatRep⟩
  have hopen_nat : @IsOpen (WithScott (Set ℕ)) scottSetNatRep.finalTopology
      (scottSetProdNatHomeomorph.symm ⁻¹' U) := by
    rw [scottSetNatRep.isOpen_finalTopology_iff, (show scottSetNatRep.restrictDom ⁻¹'
      (scottSetProdNatHomeomorph.symm ⁻¹' U) =
      (fun u : scottSetNatRep.dom ↦ (⟨u.1, trivial⟩ : scottSetProdNatRep.dom)) ⁻¹'
        (scottSetProdNatRep.restrictDom ⁻¹' U) by ext u; simp [restrictDom_scottSetProdNatRep])]
    exact hU.preimage (continuous_subtype_val.subtype_mk fun _ ↦ trivial)
  rw [finalTopology_scottSetNatRep] at hopen_nat
  exact (show U = scottSetProdNatHomeomorph ⁻¹' (scottSetProdNatHomeomorph.symm ⁻¹' U) by
    ext R; simp) ▸ hopen_nat.preimage scottSetProdNatHomeomorph.continuous

/-- `scottSetProdNatRep` is admissible for `Topology.WithScott (Set (ℕ × ℕ))`. -/
theorem isAdmissibleFor_scottSetProdNatRep : scottSetProdNatRep.IsAdmissibleFor := by
  refine (Representation.isAdmissibleFor_iff scottSetProdNatRep).mpr
    ⟨isContinuous_scottSetProdNatRep, fun σ hσ ↦ ?_⟩
  let σ' : Representation (WithScott (Set ℕ)) := Representation.ofDom σ.dom
    (scottSetProdNatHomeomorph ∘ σ.restrictDom)
    (scottSetProdNatHomeomorph.surjective.comp σ.surjective_restrictDom)
  have hσ' : σ'.IsContinuous := by
    rw [σ'.isContinuous_iff, Representation.restrictDom_ofDom]
    exact scottSetProdNatHomeomorph.continuous.comp (σ.isContinuous_iff.mp hσ)
  obtain ⟨F, hFcont, hFname⟩ :=
    (Representation.translates_iff_exists σ' scottSetNatRep).mp
      (isAdmissibleFor_scottSetNatRep.2 σ' hσ')
  exact (Representation.translates_iff_exists σ scottSetProdNatRep).mpr ⟨F, hFcont, fun u R hu ↦
    isName_scottSetProdNatRep_iff_scottSetNatRep.mpr (hFname u (scottSetProdNatHomeomorph R)
      ((Representation.isName_ofDom_iff _ _ _).mpr ⟨hu.mem_dom, congrArg
        scottSetProdNatHomeomorph (hu.eval_eq hu.mem_dom)⟩))⟩

/-- `scottSetProdNatRep` is an admissible representation with respect to its final topology. -/
theorem isAdmissibleRep_scottSetProdNatRep : scottSetProdNatRep.IsAdmissibleRep :=
  (Representation.isAdmissibleRep_iff scottSetProdNatRep).mpr
    (finalTopology_scottSetProdNatRep ▸ isAdmissibleFor_scottSetProdNatRep)

/-- Exact computable-point characterization for `scottSetProdNatRep`: `R` is
`scottSetProdNatRep`-computable iff `(· ∈ Topology.WithScott.ofScott R)` is `REPred`. -/
theorem isComputablePoint_scottSetProdNatRep_iff {R : WithScott (Set (ℕ × ℕ))} :
    scottSetProdNatRep.IsComputablePoint R ↔
      REPred (fun q : ℕ × ℕ ↦ q ∈ WithScott.ofScott R) := by
  rw [(⟨isComputableMap_scottSetProdNatHomeomorph.isComputablePoint_apply, fun h ↦ by
      have h' := isComputableMap_scottSetProdNatHomeomorph_symm.isComputablePoint_apply h
      rwa [scottSetProdNatHomeomorph.symm_apply_apply] at h'⟩ :
    scottSetProdNatRep.IsComputablePoint R ↔
      scottSetNatRep.IsComputablePoint (scottSetProdNatHomeomorph R)),
    isComputablePoint_scottSetNatRep_iff]
  exact ⟨fun hre ↦ (PaperLib.REPred.preimage Primrec₂.natPair.to_comp hre).of_eq fun ⟨a, b⟩ ↦ by
      simp [Nat.unpair_pair],
    fun hre ↦ (PaperLib.REPred.preimage Primrec.unpair.to_comp hre).of_eq fun _ ↦ Iff.rfl⟩

private lemma isType2Computable_binary_lookup {idx₁ idx₂ : ℕ → ℕ} {combine : ℕ → ℕ → ℕ}
    (h₁ : Computable idx₁) (h₂ : Computable idx₂) (hc : Computable₂ combine) :
    IsType2Computable (fun w : ℕ → ℕ ↦ Part.some fun k ↦ combine (w (idx₁ k)) (w (idx₂ k))) := by
  let step : List ℕ → ℕ → Option ℕ := fun u k ↦
    (u[idx₁ k]?).bind fun x ↦ (u[idx₂ k]?).map fun y ↦ combine x y
  have hcomp : Computable₂ step := (Computable.option_bind
    (Computable.list_getElem?.comp Computable.fst (h₁.comp Computable.snd)) (Computable.option_map
      ((Computable.list_getElem?.comp Computable.fst (h₂.comp Computable.snd)).comp Computable.fst)
      (hc.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂).to₂).to₂
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv k z hz ↦ by
    simp only [step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hz ⊢
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact ⟨x, isPrefixConsistent_iff.mp (isPrefixConsistent_getElem?_comp idx₁) huv hx,
      y, isPrefixConsistent_iff.mp (isPrefixConsistent_getElem?_comp idx₂) huv hy, rfl⟩
  refine IsType2Computable.of_step hcomp hcons fun w q ↦ ?_
  rw [Part.mem_some_iff, funext_iff]
  refine ⟨fun hq k ↦ ⟨max (idx₁ k) (idx₂ k) + 1, ?_⟩, fun hall k ↦ ?_⟩
  · have hlt₁ : idx₁ k < (prefixWord w (max (idx₁ k) (idx₂ k) + 1)).length := by
      rw [length_prefixWord]; omega
    have hlt₂ : idx₂ k < (prefixWord w (max (idx₁ k) (idx₂ k) + 1)).length := by
      rw [length_prefixWord]; omega
    rw [hq k]; simp only [step, List.getElem?_eq_getElem hlt₁, List.getElem?_eq_getElem hlt₂,
      getElem_prefixWord, Option.bind_some, Option.map_some]
  · obtain ⟨n, hn⟩ := hall k
    simp only [step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨_, hx, _, hy, hqk⟩ := hn; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hy; simpa using hqk.symm

private lemma mem_interleave_positive_iff (w : ℕ → ℕ) (a : ℕ) :
    (∃ n, w (2 * n) = a) ∨ (∃ n, w (2 * n + 1) = a) ↔ ∃ m, w m = a := by
  refine ⟨fun h ↦ h.elim (fun ⟨n, hn⟩ ↦ ⟨2 * n, hn⟩) (fun ⟨n, hn⟩ ↦ ⟨2 * n + 1, hn⟩),
    fun ⟨m, hm⟩ ↦ ?_⟩
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩ <;> [exact Or.inl ⟨n, hm⟩; exact Or.inr ⟨n, hm⟩]

private lemma computable_two_mul : Computable fun k : ℕ ↦ 2 * k :=
  Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id

private lemma primrec_unpair_pred_fst : Primrec fun p : ℕ × ℕ ↦ Nat.unpair (p.1 - 1) :=
  Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))

private lemma primrec_unpair_pred_snd : Primrec fun p : ℕ × ℕ ↦ Nat.unpair (p.2 - 1) :=
  Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))

/-- Set membership `(S, a) ↦ (a ∈ ofScott S)` is computable via `scottSetNatRep.prod natRep`. -/
theorem isComputableMap_mem_scottSetNat :
    IsComputableMap (scottSetNatRep.prod Representation.natRep) sierpinskiRep
      ((fun p : WithScott (Set ℕ) × ℕ ↦ p.2 ∈ WithScott.ofScott p.1) : _ →. _) := by
  let comb : ℕ → ℕ → ℕ := fun x a ↦ if x = a + 1 then 1 else 0
  have hcomb : Computable₂ comb := ((Primrec.ite (Primrec.eq.comp Primrec.fst
    (Primrec.succ.comp Primrec.snd)) (Primrec.const 1) (Primrec.const 0)).to_comp).to₂
  refine isComputableMap_iff.mpr ⟨_, isType2Computable_binary_lookup computable_two_mul
    (Computable.const 1) hcomb, isRealizer_lift_iff.mpr fun w ⟨S, a⟩ hw ↦ ⟨_, Part.mem_some _, ?_⟩⟩
  obtain ⟨hS, ha⟩ := Representation.mem_prod_iff.mp hw
  rw [mem_sierpinskiRep_iff, mem_scottSetNatRep_iff.mp hS, Representation.mem_natRep_iff.mp ha]
  simp [comb]

/-- Binary union `(S, T) ↦ S ∪ T` on `WithScott (Set ℕ)` is `scottSetNatRep`-computable. -/
theorem isComputableMap_union_scottSetNat :
    IsComputableMap (scottSetNatRep.prod scottSetNatRep) scottSetNatRep
      ((fun ST : WithScott (Set ℕ) × WithScott (Set ℕ) ↦ (WithScott.toScott
        (WithScott.ofScott ST.1 ∪ WithScott.ofScott ST.2) : WithScott (Set ℕ))) : _ →. _) := by
  refine isComputableMap_iff.mpr ⟨PFun.id (ℕ → ℕ), IsType2Computable.id,
    isRealizer_lift_iff.mpr fun w ⟨S, T⟩ hw ↦ ⟨w, Part.mem_some w, ?_⟩⟩
  obtain ⟨hS, hT⟩ := Representation.mem_prod_iff.mp hw
  rw [mem_scottSetNatRep_iff, WithScott.ofScott_toScott,
    mem_scottSetNatRep_iff.mp hS, mem_scottSetNatRep_iff.mp hT]
  ext a; simpa [evenSubseq_apply, oddSubseq_apply] using mem_interleave_positive_iff w (a + 1)

/-- Binary union `(R₁, R₂) ↦ R₁ ∪ R₂` on `Topology.WithScott (Set (ℕ × ℕ))` is computable on
`scottSetProdNatRep.prod scottSetProdNatRep → scottSetProdNatRep`. -/
theorem isComputableMap_union_scottSetProdNat :
    IsComputableMap (scottSetProdNatRep.prod scottSetProdNatRep) scottSetProdNatRep
      ((fun RR : WithScott (Set (ℕ × ℕ)) × WithScott (Set (ℕ × ℕ)) ↦
        (WithScott.toScott (WithScott.ofScott RR.1 ∪ WithScott.ofScott RR.2) :
          WithScott (Set (ℕ × ℕ)))) : _ →. _) := by
  refine isComputableMap_iff.mpr ⟨PFun.id (ℕ → ℕ), IsType2Computable.id,
    isRealizer_lift_iff.mpr fun w ⟨R₁, R₂⟩ hw ↦ ⟨w, Part.mem_some w, ?_⟩⟩
  obtain ⟨h₁, h₂⟩ := Representation.mem_prod_iff.mp hw
  rw [mem_scottSetProdNatRep_iff, WithScott.ofScott_toScott,
    mem_scottSetProdNatRep_iff.mp h₁, mem_scottSetProdNatRep_iff.mp h₂]
  ext q; simpa [evenSubseq_apply, oddSubseq_apply] using
    mem_interleave_positive_iff w (Nat.pair q.1 q.2 + 1)

/-- Relational composition `(G', G) ↦ {(a, c) | ∃ b, (a, b) ∈ G ∧ (b, c) ∈ G'}` is computable on
`scottSetProdNatRep.prod scottSetProdNatRep → scottSetProdNatRep`. -/
theorem isComputableMap_relComp_scottSetProdNat :
    IsComputableMap (scottSetProdNatRep.prod scottSetProdNatRep) scottSetProdNatRep
      ((fun GG : WithScott (Set (ℕ × ℕ)) × WithScott (Set (ℕ × ℕ)) ↦
        (WithScott.toScott {(a, c) : ℕ × ℕ | ∃ b : ℕ, (a, b) ∈ WithScott.ofScott GG.2 ∧
          (b, c) ∈ WithScott.ofScott GG.1} : WithScott (Set (ℕ × ℕ)))) : _ →. _) := by
  have hidx₁ : Computable fun k : ℕ ↦ 2 * (Nat.unpair k).2 + 1 := Computable.succ.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.snd.comp Computable.unpair))
  have hidx₂ : Computable fun k : ℕ ↦ 2 * (Nat.unpair k).1 :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.fst.comp Computable.unpair)
  let comb : ℕ → ℕ → ℕ := fun x y ↦
    if x ≠ 0 ∧ y ≠ 0 ∧ (Nat.unpair (x - 1)).2 = (Nat.unpair (y - 1)).1 then
      Nat.pair (Nat.unpair (x - 1)).1 (Nat.unpair (y - 1)).2 + 1 else 0
  have hcomb : Computable₂ comb := (Primrec.ite ((Primrec.eq.comp Primrec.fst
    (Primrec.const 0)).not.and ((Primrec.eq.comp Primrec.snd (Primrec.const 0)).not.and
      (Primrec.eq.comp (Primrec.snd.comp primrec_unpair_pred_fst)
        (Primrec.fst.comp primrec_unpair_pred_snd))))
    (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.fst.comp primrec_unpair_pred_fst)
      (Primrec.snd.comp primrec_unpair_pred_snd))) (Primrec.const 0)).to_comp.to₂
  refine isComputableMap_iff.mpr ⟨_, isType2Computable_binary_lookup hidx₁ hidx₂ hcomb,
    isRealizer_lift_iff.mpr fun w ⟨G', G⟩ hw ↦ ⟨_, Part.mem_some _, ?_⟩⟩
  obtain ⟨hG', hG⟩ := Representation.mem_prod_iff.mp hw
  rw [mem_scottSetProdNatRep_iff, WithScott.ofScott_toScott,
    mem_scottSetProdNatRep_iff.mp hG', mem_scottSetProdNatRep_iff.mp hG]
  ext ⟨a, c⟩; simp only [mem_ofPred_eq, evenSubseq_apply, oddSubseq_apply]
  refine ⟨fun ⟨b, ⟨j, hj⟩, ⟨i, hi⟩⟩ ↦
      ⟨Nat.pair i j, by simp [comb, Nat.unpair_pair, hj, hi]⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  dsimp only [comb] at hk; split_ifs at hk with hcnd
  have hpair := congrArg Nat.unpair (Nat.succ.inj hk)
  rw [Nat.unpair_pair, Nat.unpair_pair] at hpair
  exact ⟨(Nat.unpair (w (2 * (Nat.unpair k).2 + 1) - 1)).2,
    ⟨(Nat.unpair k).2, by rw [← (Prod.mk.inj hpair).1, Nat.pair_unpair]; omega⟩,
    ⟨(Nat.unpair k).1, by rw [hcnd.2.2, ← (Prod.mk.inj hpair).2, Nat.pair_unpair]; omega⟩⟩

/-- Fiber slicing `(R, n) ↦ {m | (n, m) ∈ R}` is computable from `scottSetProdNatRep.prod natRep`
to `scottSetNatRep`. -/
theorem isComputableMap_slice_scottSetProdNat :
    IsComputableMap (scottSetProdNatRep.prod Representation.natRep) scottSetNatRep
      ((fun p : WithScott (Set (ℕ × ℕ)) × ℕ ↦ (WithScott.toScott {m : ℕ |
        (p.2, m) ∈ WithScott.ofScott p.1} : WithScott (Set ℕ))) : _ →. _) := by
  let comb : ℕ → ℕ → ℕ := fun x n ↦
    if x ≠ 0 ∧ (Nat.unpair (x - 1)).1 = n then (Nat.unpair (x - 1)).2 + 1 else 0
  have hcomb : Computable₂ comb := (Primrec.ite ((Primrec.eq.comp Primrec.fst
    (Primrec.const 0)).not.and (Primrec.eq.comp (Primrec.fst.comp primrec_unpair_pred_fst)
    Primrec.snd)) (Primrec.succ.comp (Primrec.snd.comp primrec_unpair_pred_fst))
    (Primrec.const 0)).to_comp.to₂
  refine isComputableMap_iff.mpr ⟨_, isType2Computable_binary_lookup computable_two_mul
    (Computable.const 1) hcomb, isRealizer_lift_iff.mpr fun w ⟨R, n⟩ hw ↦ ⟨_, Part.mem_some _, ?_⟩⟩
  obtain ⟨hR, hn⟩ := Representation.mem_prod_iff.mp hw
  rw [mem_scottSetNatRep_iff, WithScott.ofScott_toScott,
    mem_scottSetProdNatRep_iff.mp hR, Representation.mem_natRep_iff.mp hn]
  ext m; simp only [mem_ofPred_eq, evenSubseq_apply, oddSubseq_apply]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simp [comb, hk, Nat.unpair_pair]⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  dsimp only [comb] at hk; split_ifs at hk with hcnd
  exact ⟨k, by rw [← hcnd.2, ← Nat.succ.inj hk, Nat.pair_unpair]; omega⟩

/-- `∅ : Set ℕ` is a computable point of `scottSetNatRep`. -/
theorem isComputablePoint_scottSetNatRep_empty :
    scottSetNatRep.IsComputablePoint (WithScott.toScott (∅ : Set ℕ)) :=
  isComputablePoint_scottSetNatRep_iff.mpr PaperLib.REPred.empty

/-- `Nat.Partrec.diagonalHaltingSet` is a computable point of `scottSetNatRep`. -/
theorem isComputablePoint_scottSetNatRep_diagonalHaltingSet :
    scottSetNatRep.IsComputablePoint (WithScott.toScott Nat.Partrec.diagonalHaltingSet) :=
  isComputablePoint_scottSetNatRep_iff.mpr PaperLib.Nat.Partrec.rePred_mem_diagonalHaltingSet

/-- `Nat.Partrec.diagonalHaltingSetᶜ` is not a computable point of `scottSetNatRep`. -/
theorem not_isComputablePoint_scottSetNatRep_compl_diagonalHaltingSet :
    ¬ scottSetNatRep.IsComputablePoint (WithScott.toScott Nat.Partrec.diagonalHaltingSetᶜ) :=
  fun h ↦ PaperLib.Nat.Partrec.not_rePred_compl_diagonalHaltingSet
    (isComputablePoint_scottSetNatRep_iff.mp h)

/-- Non-membership in `diagonalHaltingSet` is not `(natRep, sierpinskiRep)`-computable. -/
theorem not_isComputableMap_natRep_sierpinskiRep_compl_diagonalHaltingSet :
    ¬ IsComputableMap Representation.natRep sierpinskiRep
        ((fun k : ℕ ↦ k ∈ Nat.Partrec.diagonalHaltingSetᶜ) : ℕ →. Prop) :=
  fun h ↦ PaperLib.Nat.Partrec.not_rePred_compl_diagonalHaltingSet
    (isComputableMap_natRep_sierpinskiRep_iff.mp h)

/-- `∅ : Set (ℕ × ℕ)` is a computable point of `scottSetProdNatRep`. -/
theorem isComputablePoint_scottSetProdNatRep_empty :
    scottSetProdNatRep.IsComputablePoint (WithScott.toScott (∅ : Set (ℕ × ℕ))) :=
  isComputablePoint_scottSetProdNatRep_iff.mpr PaperLib.REPred.empty

/-- There exists a relation in `Topology.WithScott (Set (ℕ × ℕ))` that is not
`scottSetProdNatRep`-computable. -/
theorem exists_not_isComputablePoint_scottSetProdNatRep :
    ∃ R : WithScott (Set (ℕ × ℕ)), ¬ scottSetProdNatRep.IsComputablePoint R :=
  ⟨scottSetProdNatHomeomorph.symm (WithScott.toScott Nat.Partrec.diagonalHaltingSetᶜ), fun h ↦
    not_isComputablePoint_scottSetNatRep_compl_diagonalHaltingSet <| by
      have h' := isComputableMap_scottSetProdNatHomeomorph.isComputablePoint_apply h
      rwa [scottSetProdNatHomeomorph.apply_symm_apply] at h'⟩
end Computability
