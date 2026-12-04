module

public import PaperLib.RepresentationTheory.BurnsideRing.BurnsideModule
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import TauCeti.RepresentationTheory.RepresentationRing.Induction

import PaperLib.RepresentationTheory.RepresentationRing.Augmentation
import PaperLib.RepresentationTheory.RepresentationRing.Mackey
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.RepresentationTheory.CharacterTable.Galois
import TauCeti.RepresentationTheory.CharacterTable.Table
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Cyclic Orbit Types and Artin's Induction Basis for Rational Representation Rings

This module partitions the orbit types $\Phi(\Gamma)$ of a group $\Gamma$ into cyclic and
non-cyclic orbit types, constructs the cyclic evaluation map on $R_{\mathbb{Q}}(\Gamma)$, proves
that $R_{\mathbb{Q}}(\Gamma)$ is a free finite-rank $\mathbb{Z}$-module for finite $\Gamma$,
establishes Artin's induction basis theorem for $\mathbb{Q} \otimes_{\mathbb{Z}}
R_{\mathbb{Q}}(\Gamma)$ via $\mathrm{Ind}_C^\Gamma(1_C)$ over $(C) \in \Phi_{\mathrm{cyc}}(\Gamma)$,
and deduces $\mathrm{rank}_{\mathbb{Z}}(R_{\mathbb{Q}}(\Gamma)) = |\Phi_{\mathrm{cyc}}(\Gamma)|$
with Klein four-group witnesses.

## Main declarations

- `OrbitType.IsCyclicOrbitType`, `OrbitType.CyclicOrbitType`, `OrbitType.NonCyclicOrbitType`,
  `OrbitType.card_cyclicOrbitType_add_nonCyclicOrbitType`: cyclic/non-cyclic orbit types and
  partition identity.
- `OrbitType.equivSubgroup`, `OrbitType.cyclicOrbitTypeEquiv`, `OrbitType.nonCyclicOrbitTypeEquiv`,
  `OrbitType.card_orbitType_eq_card_subgroup`,
  `OrbitType.card_cyclicOrbitType_eq_card_cyclicSubgroup`,
  `OrbitType.card_nonCyclicOrbitType_eq_card_nonCyclicSubgroup`: commutative-group identifications.
- `TauCeti.repRingCyclicEval`, `TauCeti.repRingCyclicEval_injective`,
  `TauCeti.instModuleFiniteIntRepRingRat`, `TauCeti.instIsTorsionFreeIntRepRingRat`,
  `TauCeti.instModuleFreeIntRepRingRat`: cyclic evaluation and free finite-rank
  $\mathbb{Z}$-module structure on `TauCeti.repRing ℚ Γ`.
- `TauCeti.artinGenerator`, `TauCeti.artinGenerator_mk`, `TauCeti.repRingCyclicEval_artinGenerator`,
  `TauCeti.repRingCyclicEvalRat`, `TauCeti.repRingCyclicEvalEquiv`, `TauCeti.artinCyclicBasis`,
  `TauCeti.finrank_repRing_rat`, `TauCeti.finrank_repRing_rat_of_commGroup`,
  `TauCeti.finrank_repRing_rat_kleinFour`, `TauCeti.not_isCyclic_kleinFour`,
  `TauCeti.card_nonCyclicOrbitType_kleinFour_pos`: Artin's basis, rank formula, and witnesses.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped Pointwise TensorProduct

namespace OrbitType

section CyclicOrbitTypes

/-- Predicate asserting that an orbit type $o = (H) \in \Phi(\Gamma)$ is represented by a cyclic
subgroup. -/
def IsCyclicOrbitType {Γ : Type*} [Group Γ] (o : OrbitType Γ) : Prop := IsCyclic o.out

/-- Definitional unfolding of `OrbitType.IsCyclicOrbitType`. -/
lemma isCyclicOrbitType_def {Γ : Type*} [Group Γ] (o : OrbitType Γ) :
    IsCyclicOrbitType o = IsCyclic o.out := rfl

/-- Characterization of `OrbitType.IsCyclicOrbitType` in terms of `IsCyclic o.out`. -/
lemma isCyclicOrbitType_iff {Γ : Type*} [Group Γ] {o : OrbitType Γ} :
    IsCyclicOrbitType o ↔ IsCyclic o.out := Iff.rfl

/-- An orbit type $(H)$ is cyclic if and only if $H$ is a cyclic subgroup. -/
@[simp, grind =]
theorem isCyclicOrbitType_mk_iff {Γ : Type*} [Group Γ] (H : Subgroup Γ) :
    IsCyclicOrbitType (mk H) ↔ IsCyclic H := by
  rcases Subgroup.isConjugate_iff.mp (mk_eq_mk_iff.mp (mk_out (mk H))) with ⟨g, hg⟩
  let e : (mk H).out ≃* H :=
    (Subgroup.equivSMul (MulAut.conj g) (mk H).out).trans (MulEquiv.subgroupCongr hg)
  rw [isCyclicOrbitType_iff]
  exact ⟨fun _ ↦ isCyclic_of_surjective e.toMonoidHom e.surjective,
    fun _ ↦ isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- The bottom orbit type $\bot = (\{1\})$ is cyclic. -/
@[simp]
theorem isCyclicOrbitType_bot {Γ : Type*} [Group Γ] : IsCyclicOrbitType (⊥ : OrbitType Γ) := by
  rw [bot_def, isCyclicOrbitType_mk_iff]; infer_instance

/-- Every orbit type of a cyclic group is cyclic. -/
theorem isCyclicOrbitType_of_isCyclic {Γ : Type*} [Group Γ] [IsCyclic Γ] (o : OrbitType Γ) :
    IsCyclicOrbitType o := by
  rw [isCyclicOrbitType_iff]; infer_instance

/-- The subtype of cyclic orbit types $\Phi_{\mathrm{cyc}}(\Gamma) \subseteq \Phi(\Gamma)$. -/
abbrev CyclicOrbitType (Γ : Type*) [Group Γ] := {o : OrbitType Γ // o.IsCyclicOrbitType}

/-- The subtype of non-cyclic orbit types $\Phi(\Gamma) \setminus \Phi_{\mathrm{cyc}}(\Gamma)$.
-/
abbrev NonCyclicOrbitType (Γ : Type*) [Group Γ] := {o : OrbitType Γ // ¬ o.IsCyclicOrbitType}

/-- For a finite group $\Gamma$, cyclic and non-cyclic orbit types partition $\Phi(\Gamma)$. -/
theorem card_cyclicOrbitType_add_nonCyclicOrbitType (Γ : Type*) [Group Γ] [Finite Γ] :
    Nat.card (CyclicOrbitType Γ) + Nat.card (NonCyclicOrbitType Γ) = Nat.card (OrbitType Γ) := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (fun o : OrbitType Γ ↦ o.IsCyclicOrbitType))

end CyclicOrbitTypes

section CommutativeGroup

private lemma conj_smul_eq_self {G : Type*} [CommGroup G] (g : G) (H : Subgroup G) :
    MulAut.conj g • H = H := by
  ext x
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, by simp [MulAut.smul_def, MulAut.conj_apply]⟩⟩
  have heq : y = x := by simpa [MulAut.smul_def, MulAut.conj_apply] using hyx
  exact heq ▸ hy

/-- For a commutative group $G$, orbit types are canonically order-isomorphic to subgroups of $G$
via $(H) \mapsto H$. -/
def equivSubgroup (G : Type*) [CommGroup G] : OrbitType G ≃o Subgroup G where
  toFun := Quotient.lift (s := Subgroup.conjSetoid G) id fun _ _ h ↦ by
    rcases Subgroup.isConjugate_iff.mp h with ⟨_, hg⟩
    simpa [conj_smul_eq_self] using hg
  invFun := mk
  left_inv := ind fun _ ↦ rfl
  right_inv _ := rfl
  map_rel_iff' := fun {o₁ o₂} ↦ by
    induction o₁ using ind with | h H₁ =>
    induction o₂ using ind with | h H₂ =>
      change H₁ ≤ H₂ ↔ mk H₁ ≤ mk H₂
      rw [mk_le_mk_iff, ← Subgroup.isSubconjugate_iff, Subgroup.isSubconjugate_iff]
      exact ⟨fun h ↦ ⟨1, by simpa using h⟩, fun ⟨_, hg⟩ ↦ by simpa [conj_smul_eq_self] using hg⟩

/-- Unfolding lemma for `OrbitType.equivSubgroup`. -/
lemma equivSubgroup_def (G : Type*) [CommGroup G] :
    equivSubgroup G = {
      toFun := Quotient.lift (s := Subgroup.conjSetoid G) id fun _ _ h ↦ by
        rcases Subgroup.isConjugate_iff.mp h with ⟨_, hg⟩
        simpa [conj_smul_eq_self] using hg
      invFun := mk
      left_inv := ind fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {o₁ o₂} ↦ by
        induction o₁ using ind with | h H₁ =>
        induction o₂ using ind with | h H₂ =>
          change H₁ ≤ H₂ ↔ mk H₁ ≤ mk H₂
          rw [mk_le_mk_iff, ← Subgroup.isSubconjugate_iff, Subgroup.isSubconjugate_iff]
          exact ⟨fun h ↦ ⟨1, by simpa using h⟩,
            fun ⟨_, hg⟩ ↦ by simpa [conj_smul_eq_self] using hg⟩ } := rfl

/-- Evaluating `OrbitType.equivSubgroup` on `OrbitType.mk H` returns $H$. -/
@[simp, grind =]
lemma equivSubgroup_apply_mk {G : Type*} [CommGroup G] (H : Subgroup G) :
    equivSubgroup G (mk H) = H := rfl

/-- Applying the inverse of `OrbitType.equivSubgroup` to $H \le G$ returns `OrbitType.mk H`. -/
@[simp, grind =]
lemma equivSubgroup_symm_apply {G : Type*} [CommGroup G] (H : Subgroup G) :
    (equivSubgroup G).symm H = mk H := rfl

/-- In a commutative group, an orbit type $o$ is cyclic if and only if `equivSubgroup G o` is
cyclic. -/
lemma isCyclicOrbitType_iff_isCyclic_equivSubgroup {G : Type*} [CommGroup G] (o : OrbitType G) :
    o.IsCyclicOrbitType ↔ IsCyclic (equivSubgroup G o) := by
  induction o using ind with | h H => rw [equivSubgroup_apply_mk, isCyclicOrbitType_mk_iff]

/-- For a commutative group $G$, `OrbitType.CyclicOrbitType G` is equivalent to the subtype of
cyclic subgroups of $G$. -/
def cyclicOrbitTypeEquiv (G : Type*) [CommGroup G] :
    CyclicOrbitType G ≃ {H : Subgroup G // IsCyclic H} where
  toFun c := ⟨equivSubgroup G c.1, (isCyclicOrbitType_iff_isCyclic_equivSubgroup c.1).mp c.2⟩
  invFun H := ⟨mk H.1, (isCyclicOrbitType_mk_iff H.1).mpr H.2⟩
  left_inv c := Subtype.ext ((equivSubgroup G).symm_apply_apply c.1)
  right_inv _ := Subtype.ext rfl

/-- Unfolding lemma for `OrbitType.cyclicOrbitTypeEquiv`. -/
lemma cyclicOrbitTypeEquiv_def (G : Type*) [CommGroup G] :
    cyclicOrbitTypeEquiv G = {
      toFun := fun c ↦
        ⟨equivSubgroup G c.1, (isCyclicOrbitType_iff_isCyclic_equivSubgroup c.1).mp c.2⟩
      invFun := fun H ↦ ⟨mk H.1, (isCyclicOrbitType_mk_iff H.1).mpr H.2⟩
      left_inv := fun c ↦ Subtype.ext ((equivSubgroup G).symm_apply_apply c.1)
      right_inv := fun _ ↦ Subtype.ext rfl } := rfl

/-- Underlying subgroup of `OrbitType.cyclicOrbitTypeEquiv G c` is `OrbitType.equivSubgroup G c.1`.
-/
@[simp, grind =]
lemma coe_cyclicOrbitTypeEquiv_apply {G : Type*} [CommGroup G] (c : CyclicOrbitType G) :
    (cyclicOrbitTypeEquiv G c : Subgroup G) = equivSubgroup G c.1 := rfl

/-- Applying the inverse of `OrbitType.cyclicOrbitTypeEquiv` sends a cyclic subgroup $H$ to
`OrbitType.mk H`. -/
@[simp, grind =]
lemma cyclicOrbitTypeEquiv_symm_apply {G : Type*} [CommGroup G]
    (H : {H : Subgroup G // IsCyclic H}) :
    (cyclicOrbitTypeEquiv G).symm H = ⟨mk H.1, (isCyclicOrbitType_mk_iff H.1).mpr H.2⟩ := rfl

/-- For a commutative group $G$, `OrbitType.NonCyclicOrbitType G` is equivalent to the subtype of
non-cyclic subgroups of $G$. -/
def nonCyclicOrbitTypeEquiv (G : Type*) [CommGroup G] :
    NonCyclicOrbitType G ≃ {H : Subgroup G // ¬ IsCyclic H} where
  toFun c := ⟨equivSubgroup G c.1, mt (isCyclicOrbitType_iff_isCyclic_equivSubgroup c.1).mpr c.2⟩
  invFun H := ⟨mk H.1, mt (isCyclicOrbitType_mk_iff H.1).mp H.2⟩
  left_inv c := Subtype.ext ((equivSubgroup G).symm_apply_apply c.1)
  right_inv _ := Subtype.ext rfl

/-- Unfolding lemma for `OrbitType.nonCyclicOrbitTypeEquiv`. -/
lemma nonCyclicOrbitTypeEquiv_def (G : Type*) [CommGroup G] :
    nonCyclicOrbitTypeEquiv G = {
      toFun := fun c ↦
        ⟨equivSubgroup G c.1, mt (isCyclicOrbitType_iff_isCyclic_equivSubgroup c.1).mpr c.2⟩
      invFun := fun H ↦ ⟨mk H.1, mt (isCyclicOrbitType_mk_iff H.1).mp H.2⟩
      left_inv := fun c ↦ Subtype.ext ((equivSubgroup G).symm_apply_apply c.1)
      right_inv := fun _ ↦ Subtype.ext rfl } := rfl

/-- Underlying subgroup of `OrbitType.nonCyclicOrbitTypeEquiv G c` is
`OrbitType.equivSubgroup G c.1`. -/
@[simp, grind =]
lemma coe_nonCyclicOrbitTypeEquiv_apply {G : Type*} [CommGroup G] (c : NonCyclicOrbitType G) :
    (nonCyclicOrbitTypeEquiv G c : Subgroup G) = equivSubgroup G c.1 := rfl

/-- Applying the inverse of `OrbitType.nonCyclicOrbitTypeEquiv` sends a non-cyclic subgroup $H$
to `OrbitType.mk H`. -/
@[simp, grind =]
lemma nonCyclicOrbitTypeEquiv_symm_apply {G : Type*} [CommGroup G]
    (H : {H : Subgroup G // ¬ IsCyclic H}) :
    (nonCyclicOrbitTypeEquiv G).symm H = ⟨mk H.1, mt (isCyclicOrbitType_mk_iff H.1).mp H.2⟩ := rfl

/-- For a commutative group $G$, $|\Phi(G)| = |\mathrm{Subgroup}\,G|$. -/
theorem card_orbitType_eq_card_subgroup (G : Type*) [CommGroup G] :
    Nat.card (OrbitType G) = Nat.card (Subgroup G) :=
  Nat.card_congr (equivSubgroup G).toEquiv

/-- For a commutative group $G$, $|\Phi_{\mathrm{cyc}}(G)|$ equals the number of cyclic
subgroups of $G$. -/
theorem card_cyclicOrbitType_eq_card_cyclicSubgroup (G : Type*) [CommGroup G] :
    Nat.card (CyclicOrbitType G) = Nat.card {H : Subgroup G // IsCyclic H} :=
  Nat.card_congr (cyclicOrbitTypeEquiv G)

/-- For a commutative group $G$, $|\Phi(G) \setminus \Phi_{\mathrm{cyc}}(G)|$ equals the number
of non-cyclic subgroups of $G$. -/
theorem card_nonCyclicOrbitType_eq_card_nonCyclicSubgroup (G : Type*) [CommGroup G] :
    Nat.card (NonCyclicOrbitType G) = Nat.card {H : Subgroup G // ¬ IsCyclic H} :=
  Nat.card_congr (nonCyclicOrbitTypeEquiv G)

end CommutativeGroup

end OrbitType

namespace BurnsideRing

open TauCeti

section CyclicEvaluationAndFreeModule

private lemma mulAut_conj_smul_zpowers {Γ : Type*} [Group Γ] (s g : Γ) :
    MulAut.conj s • Subgroup.zpowers g = Subgroup.zpowers (s * g * s⁻¹) := by
  ext y
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.mem_zpowers_iff.mpr
      ⟨k, by rw [← hxy, MulAut.smul_def, MulAut.conj_apply, conj_zpow]⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ⟨g ^ k, Subgroup.zpow_mem _ (Subgroup.mem_zpowers g) k,
      by rw [MulAut.smul_def, MulAut.conj_apply, conj_zpow]⟩

/-- For a finite group $\Gamma$, the rational virtual character of any $x \in
R_{\mathbb{Q}}(\Gamma)$ takes equal values on elements generating the same cyclic subgroup. -/
theorem repRingCharacter_eq_of_zpowers_eq {Γ : Type*} [Group Γ] [Finite Γ] (x : repRing ℚ Γ)
    {g₁ g₂ : Γ} (h : Subgroup.zpowers g₁ = Subgroup.zpowers g₂) :
    repRingCharacter ℚ Γ x g₁ = repRingCharacter ℚ Γ x g₂ := by
  induction x using SplitK0.induction_on with
  | zero => simp
  | of V => rw [repRingCharacter_of]; exact FDRep.character_eq_of_zpowers_eq V h
  | add a b ha hb => simp [ha, hb]
  | neg a ha => simp [ha]

/-- For a finite group $\Gamma$, the rational virtual character of any $x \in
R_{\mathbb{Q}}(\Gamma)$ is constant on fibers of $g \mapsto (\langle g \rangle) \in
\Phi_{\mathrm{cyc}}(\Gamma)$. -/
theorem repRingCharacter_eq_of_orbitType_zpowers_eq {Γ : Type*} [Group Γ] [Finite Γ]
    (x : repRing ℚ Γ) {g₁ g₂ : Γ}
    (h : OrbitType.mk (Subgroup.zpowers g₁) = OrbitType.mk (Subgroup.zpowers g₂)) :
    repRingCharacter ℚ Γ x g₁ = repRingCharacter ℚ Γ x g₂ := by
  rcases Subgroup.isConjugate_iff.mp (OrbitType.mk_eq_mk_iff.mp h) with ⟨s, hs⟩
  rw [mulAut_conj_smul_zpowers] at hs
  rw [← repRingCharacter_conj x g₁ s]
  exact repRingCharacter_eq_of_zpowers_eq x hs

private lemma exists_zpowers_eq_out {Γ : Type*} [Group Γ] (c : OrbitType.CyclicOrbitType Γ) :
    ∃ g : Γ, Subgroup.zpowers g = c.1.out :=
  (Subgroup.isCyclic_iff_exists_zpowers_eq c.1.out).mp c.2

/-- Evaluation of rational virtual representations on cyclic orbit types, descending
`TauCeti.repRingCharacter ℚ Γ` to `OrbitType.CyclicOrbitType Γ → ℚ`. -/
noncomputable def repRingCyclicEval (Γ : Type*) [Group Γ] :
    repRing ℚ Γ →+ (OrbitType.CyclicOrbitType Γ → ℚ) where
  toFun x c := repRingCharacter ℚ Γ x
    ((Subgroup.isCyclic_iff_exists_zpowers_eq c.1.out).mp c.2).choose
  map_zero' := by ext c; simp
  map_add' x y := by ext c; simp

/-- Unfolding lemma for `BurnsideRing.repRingCyclicEval`. -/
lemma repRingCyclicEval_def (Γ : Type*) [Group Γ] (x : repRing ℚ Γ)
    (c : OrbitType.CyclicOrbitType Γ) :
    repRingCyclicEval Γ x c =
      repRingCharacter ℚ Γ x ((Subgroup.isCyclic_iff_exists_zpowers_eq c.1.out).mp c.2).choose :=
  rfl

/-- Evaluating `BurnsideRing.repRingCyclicEval` at any cyclic orbit type represented by
$\langle g \rangle$ recovers `TauCeti.repRingCharacter ℚ Γ x g`. -/
theorem repRingCyclicEval_apply_of_mk_zpowers_eq {Γ : Type*} [Group Γ] [Finite Γ]
    (x : repRing ℚ Γ) {c : OrbitType.CyclicOrbitType Γ} {g : Γ}
    (hg : OrbitType.mk (Subgroup.zpowers g) = c.1) :
    repRingCyclicEval Γ x c = repRingCharacter ℚ Γ x g := by
  rw [repRingCyclicEval_def]
  refine repRingCharacter_eq_of_orbitType_zpowers_eq x ?_
  rw [((Subgroup.isCyclic_iff_exists_zpowers_eq c.1.out).mp c.2).choose_spec, OrbitType.mk_out, hg]

/-- Evaluating `BurnsideRing.repRingCyclicEval` on the cyclic orbit type of $\langle g \rangle$
returns `TauCeti.repRingCharacter ℚ Γ x g`. -/
@[simp, grind =]
theorem repRingCyclicEval_apply_mk {Γ : Type*} [Group Γ] [Finite Γ] (x : repRing ℚ Γ)
    (g : Γ) (hg : (OrbitType.mk (Subgroup.zpowers g)).IsCyclicOrbitType) :
    repRingCyclicEval Γ x ⟨OrbitType.mk (Subgroup.zpowers g), hg⟩ = repRingCharacter ℚ Γ x g :=
  repRingCyclicEval_apply_of_mk_zpowers_eq x rfl

/-- For a finite group $\Gamma$, `BurnsideRing.repRingCyclicEval Γ` is injective. -/
theorem repRingCyclicEval_injective (Γ : Type*) [Group Γ] [Finite Γ] :
    Function.Injective (repRingCyclicEval Γ) := by
  intro x y hxy
  refine repRingCharacter_injective (funext fun g ↦ ?_)
  have hg : (OrbitType.mk (Subgroup.zpowers g)).IsCyclicOrbitType :=
    (OrbitType.isCyclicOrbitType_mk_iff _).mpr inferInstance
  simpa using congrFun hxy ⟨OrbitType.mk (Subgroup.zpowers g), hg⟩

/-- For a finite group $\Gamma$, $R_{\mathbb{Q}}(\Gamma)$ is finitely generated as a
$\mathbb{Z}$-module. -/
scoped instance instModuleFiniteIntRepRingRat (Γ : Type*) [Group Γ] [Finite Γ] :
    Module.Finite ℤ (repRing ℚ Γ) := by
  let K := AlgebraicClosure ℚ
  let _ : Invertible (Nat.card Γ : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let V : Submodule ℤ (Γ → K) := Submodule.span ℤ (Set.range (irreducibleCharacter (G := Γ) K))
  have hV_eq : (virtualCharacters K Γ).toIntSubmodule = V := by
    rw [virtualCharacters_eq_closure_irreducibleCharacters, ← range_irreducibleCharacter,
      AddSubgroup.toIntSubmodule_closure]
  let φ : repRing ℚ Γ →ₗ[ℤ] (Γ → K) :=
    ((repRingCharacter K Γ).toAddMonoidHom.comp
      (repRingBaseChange (k := ℚ) K).toAddMonoidHom).toIntLinearMap
  have hφ_inj : Function.Injective φ :=
    (repRingCharacter_injective (k := K) (G := Γ)).comp
      (repRingBaseChange_injective (k := ℚ) K (G := Γ))
  let ψ : repRing ℚ Γ →ₗ[ℤ] V := φ.codRestrict V fun x ↦ by
    rw [← hV_eq]
    exact repRingCharacter_mem_virtualCharacters (repRingBaseChange (k := ℚ) K x)
  let _ : IsNoetherian ℤ V := isNoetherian_span_of_finite ℤ (Set.finite_range _)
  exact Module.Finite.of_injective ψ fun _ _ hxy ↦ hφ_inj (congrArg Subtype.val hxy)

/-- For a finite group $\Gamma$, $R_{\mathbb{Q}}(\Gamma)$ is torsion-free as a
$\mathbb{Z}$-module. -/
scoped instance instIsTorsionFreeIntRepRingRat (Γ : Type*) [Group Γ] [Finite Γ] :
    Module.IsTorsionFree ℤ (repRing ℚ Γ) :=
  have : Module.IsTorsionFree ℤ (OrbitType.CyclicOrbitType Γ → ℚ) :=
    Module.IsTorsionFree.comap (Int.castRingHom ℚ)
      (fun _ hr ↦ isRegular_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hr.ne_zero))
      (fun r m ↦ Int.cast_smul_eq_zsmul ℚ r m)
  (repRingCyclicEval_injective Γ).moduleIsTorsionFree (repRingCyclicEval Γ) fun r m ↦
    map_zsmul (repRingCyclicEval Γ) r m

/-- For a finite group $\Gamma$, $R_{\mathbb{Q}}(\Gamma)$ is a free $\mathbb{Z}$-module. -/
scoped instance instModuleFreeIntRepRingRat (Γ : Type*) [Group Γ] [Finite Γ] :
    Module.Free ℤ (repRing ℚ Γ) :=
  Module.free_of_finite_type_torsion_free'

end CyclicEvaluationAndFreeModule

section ArtinBasisAndRank

/-- The Artin induction generator $\mathrm{Ind}_C^\Gamma(1_C) \in R_{\mathbb{Q}}(\Gamma)$
attached to a cyclic orbit type $c = (C) \in \Phi_{\mathrm{cyc}}(\Gamma)$. -/
noncomputable def artinGenerator {Γ : Type*} [Group Γ] [Finite Γ]
    (c : OrbitType.CyclicOrbitType Γ) : repRing ℚ Γ :=
  repRingInd ℚ c.1.out 1

/-- Unfolding lemma for `BurnsideRing.artinGenerator`. -/
lemma artinGenerator_def {Γ : Type*} [Group Γ] [Finite Γ] (c : OrbitType.CyclicOrbitType Γ) :
    artinGenerator c = repRingInd ℚ c.1.out 1 := rfl

/-- `BurnsideRing.artinGenerator` is independent of the choice of subgroup representative
$C \in c.1$. -/
theorem artinGenerator_eq_repRingInd_of_mk_eq {Γ : Type*} [Group Γ] [Finite Γ]
    {c : OrbitType.CyclicOrbitType Γ} {C : Subgroup Γ} (hC : OrbitType.mk C = c.1) :
    artinGenerator c = repRingInd ℚ C 1 := by
  rcases Subgroup.isConjugate_iff.mp
    (OrbitType.mk_eq_mk_iff.mp (hC.trans (OrbitType.mk_out c.1).symm)) with ⟨s, hs⟩
  rw [artinGenerator_def, ← repRingInd_conj (k := ℚ) s C (1 : repRing ℚ C), RingHom.map_one]
  have hcongr := repRingInd_congr (k := ℚ) hs (1 : repRing ℚ c.1.out)
  rw [RingHom.map_one] at hcongr
  exact hcongr.symm

/-- Evaluating `BurnsideRing.artinGenerator` on `OrbitType.mk C` for a cyclic subgroup
$C \le \Gamma$ yields $\mathrm{Ind}_C^\Gamma(1_C)$. -/
@[simp]
theorem artinGenerator_mk {Γ : Type*} [Group Γ] [Finite Γ] (C : Subgroup Γ) [IsCyclic C] :
    artinGenerator ⟨OrbitType.mk C, (OrbitType.isCyclicOrbitType_mk_iff C).mpr inferInstance⟩ =
      repRingInd ℚ C 1 :=
  artinGenerator_eq_repRingInd_of_mk_eq rfl

/-- Evaluating `BurnsideRing.repRingCyclicEval Γ (BurnsideRing.artinGenerator c)` at $d$ gives the
Burnside mark $\Phi_d((c)) = n(d, c) \cdot |W(c)|$ cast to $\mathbb{Q}$. -/
theorem repRingCyclicEval_artinGenerator {Γ : Type*} [Group Γ] [Finite Γ]
    (c d : OrbitType.CyclicOrbitType Γ) :
    repRingCyclicEval Γ (artinGenerator c) d =
      (BurnsideRing.mark d.1 (BurnsideRing.basis c.1) : ℚ) := by
  obtain ⟨g, hg⟩ := exists_zpowers_eq_out d
  have hmk : OrbitType.mk (Subgroup.zpowers g) = d.1 := by rw [hg, OrbitType.mk_out]
  rw [repRingCyclicEval_apply_of_mk_zpowers_eq _ hmk, artinGenerator_def, SplitK0.one_def,
    repRingInd_of, repRingCharacter_of, character_indFDRep]
  have hunit : (𝟙_ (FDRep ℚ c.1.out)).ρ = Representation.trivial ℚ c.1.out ℚ :=
    MonoidHom.ext fun g' ↦ FDRep.tensorUnit_ρ g'
  rw [hunit, char_ind_trivial]
  have hequiv : {q : Γ ⧸ c.1.out // g • q = q} ≃
      MulAction.fixedPointsSet (Subgroup.zpowers g) (Γ ⧸ c.1.out) :=
    Equiv.subtypeEquivRight fun q ↦ by
      rw [MulAction.mem_fixedPointsSet_iff]
      exact ⟨fun h k hk ↦ by
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
        exact MulAction.mem_fixedBy_zpow h j, fun h ↦ h g (Subgroup.mem_zpowers g)⟩
  rw [Nat.card_congr hequiv,
    MulAction.card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard,
    hmk, OrbitType.mk_out, BurnsideRing.mark_basis]
  push_cast
  rfl

/-- $\mathbb{Q}$-linear lift of `BurnsideRing.repRingCyclicEval Γ` to
$\mathbb{Q} \otimes_{\mathbb{Z}} R_{\mathbb{Q}}(\Gamma) \to_{\mathbb{Q}}
(\Phi_{\mathrm{cyc}}(\Gamma) \to \mathbb{Q})$. -/
noncomputable def repRingCyclicEvalRat (Γ : Type*) [Group Γ] :
    (ℚ ⊗[ℤ] repRing ℚ Γ) →ₗ[ℚ] (OrbitType.CyclicOrbitType Γ → ℚ) :=
  (repRingCyclicEval Γ).toIntLinearMap.liftBaseChange ℚ

/-- Unfolding lemma for `BurnsideRing.repRingCyclicEvalRat`. -/
lemma repRingCyclicEvalRat_def (Γ : Type*) [Group Γ] :
    repRingCyclicEvalRat Γ = (repRingCyclicEval Γ).toIntLinearMap.liftBaseChange ℚ := rfl

/-- Evaluating `BurnsideRing.repRingCyclicEvalRat` on a pure tensor $q \otimes x$ scales
`BurnsideRing.repRingCyclicEval Γ x` by $q$. -/
@[simp, grind =]
lemma repRingCyclicEvalRat_tmul (Γ : Type*) [Group Γ] (q : ℚ) (x : repRing ℚ Γ) :
    repRingCyclicEvalRat Γ (q ⊗ₜ[ℤ] x) = q • repRingCyclicEval Γ x := rfl

private lemma exists_pos_nat_nsmul_eq_one_tmul {M : Type*} [AddCommGroup M] [Module ℤ M]
    (z : ℚ ⊗[ℤ] M) :
    ∃ (n : ℕ) (m : M), 0 < n ∧ (n : ℤ) • z = (1 : ℚ) ⊗ₜ[ℤ] m := by
  have tmul_zsmul_nat (a : ℚ) (n : ℕ) (y : M) :
      a ⊗ₜ[ℤ] ((n : ℤ) • y) = (n : ℤ) • (a ⊗ₜ[ℤ] y) := by
    induction n with
    | zero => simp
    | succ n _ => simp [Nat.cast_add, add_zsmul, TensorProduct.tmul_add]
  have tmul_zsmul (a : ℚ) (r : ℤ) (y : M) : a ⊗ₜ[ℤ] (r • y) = r • (a ⊗ₜ[ℤ] y) := by
    rcases Int.eq_nat_or_neg r with ⟨k, rfl | rfl⟩
    · exact tmul_zsmul_nat a k y
    · rw [neg_zsmul, neg_zsmul, TensorProduct.tmul_neg, tmul_zsmul_nat]
  induction z using TensorProduct.inductionOn with
  | tmul q m =>
    refine ⟨q.den, q.num • m, q.den_pos, ?_⟩
    rw [TensorProduct.smul_tmul', zsmul_eq_mul, Int.cast_natCast, mul_comm (q.den : ℚ) q,
      Rat.mul_den_eq_num, ← Int.smul_one_eq_cast, ← TensorProduct.smul_tmul', tmul_zsmul]
  | add x y hx hy =>
    obtain ⟨n₁, m₁, hn₁, h₁⟩ := hx
    obtain ⟨n₂, m₂, hn₂, h₂⟩ := hy
    refine ⟨n₁ * n₂, (n₂ : ℤ) • m₁ + (n₁ : ℤ) • m₂, Nat.mul_pos hn₁ hn₂, ?_⟩
    rw [Nat.cast_mul, smul_add, mul_comm (n₁ : ℤ) (n₂ : ℤ), mul_smul, h₁,
      mul_comm (n₂ : ℤ) (n₁ : ℤ), mul_smul, h₂, TensorProduct.tmul_add, tmul_zsmul, tmul_zsmul]

/-- The $\mathbb{Q}$-linear cyclic evaluation map `BurnsideRing.repRingCyclicEvalRat Γ` is
injective. -/
theorem repRingCyclicEvalRat_injective (Γ : Type*) [Group Γ] [Finite Γ] :
    Function.Injective (repRingCyclicEvalRat Γ) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, m, hn, hnm⟩ := exists_pos_nat_nsmul_eq_one_tmul z
  have hzero : repRingCyclicEval Γ m = 0 := by
    have h1 := congrArg ((n : ℤ) • ·) hz
    rwa [smul_zero, ← map_zsmul, hnm, repRingCyclicEvalRat_tmul, one_smul] at h1
  have hm0 : m = 0 := repRingCyclicEval_injective Γ (hzero.trans (map_zero _).symm)
  rw [hm0, TensorProduct.tmul_zero, ← Int.cast_smul_eq_zsmul ℚ] at hnm
  exact (smul_eq_zero.mp hnm).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- The evaluations of `BurnsideRing.artinGenerator c` under `BurnsideRing.repRingCyclicEval Γ` are
$\mathbb{Q}$-linearly independent in $\Phi_{\mathrm{cyc}}(\Gamma) \to \mathbb{Q}$. -/
theorem linearIndependent_repRingCyclicEval_artinGenerator (Γ : Type*) [Group Γ] [Finite Γ] :
    LinearIndependent ℚ
      (fun c : OrbitType.CyclicOrbitType Γ ↦ repRingCyclicEval Γ (artinGenerator c)) := by
  classical
  let _ : Fintype (OrbitType.CyclicOrbitType Γ) := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  intro a ha
  suffices ∀ n : ℕ, ∀ d : OrbitType.CyclicOrbitType Γ, Nat.card Γ - d.1.card = n → a d = 0 from
    fun d ↦ this _ d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d hd
    have hsum := congrFun ha d
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      repRingCyclicEval_artinGenerator, BurnsideRing.mark_basis] at hsum
    push_cast at hsum
    have hdiag : a d * ((OrbitType.subconjugateCount d.1 d.1 : ℚ) * (d.1.weylCard : ℚ)) = 0 := by
      rw [← hsum, eq_comm]
      refine Finset.sum_eq_single d (fun c _ hcd ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ d) hnot)
      by_cases hle : d.1 ≤ c.1
      · have hlt : d.1 < c.1 := lt_of_le_of_ne hle (fun heq ↦ hcd (Subtype.ext heq.symm))
        have hless : Nat.card Γ - c.1.card < n := by
          have := OrbitType.card_lt_of_lt hlt
          have := OrbitType.card_le_card_group c.1
          omega
        rw [ih _ hless c rfl, zero_mul]
      · rw [OrbitType.subconjugateCount_eq_zero_of_not_le hle, Nat.cast_zero, zero_mul, mul_zero]
    rw [OrbitType.subconjugateCount_self, Nat.cast_one, one_mul, mul_eq_zero] at hdiag
    exact hdiag.resolve_right (Nat.cast_ne_zero.mpr (OrbitType.weylCard_pos d.1).ne')

/-- The evaluations of `BurnsideRing.artinGenerator c` span $\Phi_{\mathrm{cyc}}(\Gamma) \to
\mathbb{Q}$ over $\mathbb{Q}$. -/
theorem span_repRingCyclicEval_artinGenerator_eq_top (Γ : Type*) [Group Γ] [Finite Γ] :
    Submodule.span ℚ (Set.range (fun c : OrbitType.CyclicOrbitType Γ ↦
      repRingCyclicEval Γ (artinGenerator c))) = ⊤ := by
  classical
  let _ : Fintype (OrbitType.CyclicOrbitType Γ) := Fintype.ofFinite _
  exact (linearIndependent_repRingCyclicEval_artinGenerator Γ).span_eq_top_of_card_eq_finrank'
    (Module.finrank_fintype_fun_eq_card ℚ).symm

/-- The $\mathbb{Q}$-linear isomorphism
$\mathbb{Q} \otimes_{\mathbb{Z}} R_{\mathbb{Q}}(\Gamma) \simeq_{\mathbb{Q}}
(\Phi_{\mathrm{cyc}}(\Gamma) \to \mathbb{Q})$ induced by `BurnsideRing.repRingCyclicEvalRat`. -/
noncomputable def repRingCyclicEvalEquiv (Γ : Type*) [Group Γ] [Finite Γ] :
    (ℚ ⊗[ℤ] repRing ℚ Γ) ≃ₗ[ℚ] (OrbitType.CyclicOrbitType Γ → ℚ) :=
  LinearEquiv.ofBijective (repRingCyclicEvalRat Γ)
    ⟨repRingCyclicEvalRat_injective Γ, by
      rw [← LinearMap.range_eq_top, eq_top_iff,
        ← span_repRingCyclicEval_artinGenerator_eq_top Γ, Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      exact ⟨(1 : ℚ) ⊗ₜ[ℤ] artinGenerator c, by simp⟩⟩

/-- Unfolding lemma for `BurnsideRing.repRingCyclicEvalEquiv`. -/
lemma repRingCyclicEvalEquiv_def (Γ : Type*) [Group Γ] [Finite Γ] :
    (repRingCyclicEvalEquiv Γ : (ℚ ⊗[ℤ] repRing ℚ Γ) →ₗ[ℚ] (OrbitType.CyclicOrbitType Γ → ℚ)) =
      repRingCyclicEvalRat Γ := rfl

/-- Applying `BurnsideRing.repRingCyclicEvalEquiv` agrees with `BurnsideRing.repRingCyclicEvalRat`.
-/
@[simp, grind =]
lemma repRingCyclicEvalEquiv_apply (Γ : Type*) [Group Γ] [Finite Γ] (z : ℚ ⊗[ℤ] repRing ℚ Γ) :
    repRingCyclicEvalEquiv Γ z = repRingCyclicEvalRat Γ z := rfl

/-- **Artin's Induction Basis Theorem**: the elements $1 \otimes \mathrm{Ind}_C^\Gamma(1_C)$
indexed by cyclic orbit types $(C) \in \Phi_{\mathrm{cyc}}(\Gamma)$ form a $\mathbb{Q}$-basis
of $\mathbb{Q} \otimes_{\mathbb{Z}} R_{\mathbb{Q}}(\Gamma)$. -/
noncomputable def artinCyclicBasis (Γ : Type*) [Group Γ] [Finite Γ] :
    Module.Basis (OrbitType.CyclicOrbitType Γ) ℚ (ℚ ⊗[ℤ] repRing ℚ Γ) :=
  Module.Basis.mk
    (v := fun c : OrbitType.CyclicOrbitType Γ ↦ (1 : ℚ) ⊗ₜ[ℤ] artinGenerator c)
    (LinearIndependent.of_comp (repRingCyclicEvalRat Γ) <| by
      simpa [Function.comp_def, repRingCyclicEvalRat_tmul, one_smul] using
        linearIndependent_repRingCyclicEval_artinGenerator Γ)
    (by
      have hmap : Submodule.map (repRingCyclicEvalRat Γ)
          (Submodule.span ℚ (Set.range (fun c : OrbitType.CyclicOrbitType Γ ↦
            (1 : ℚ) ⊗ₜ[ℤ] artinGenerator c))) = ⊤ := by
        rw [Submodule.map_span, ← Set.range_comp]
        simpa [Function.comp_def] using span_repRingCyclicEval_artinGenerator_eq_top Γ
      have htop : Submodule.span ℚ (Set.range (fun c : OrbitType.CyclicOrbitType Γ ↦
          (1 : ℚ) ⊗ₜ[ℤ] artinGenerator c)) = ⊤ := by
        refine Submodule.map_injective_of_injective (repRingCyclicEvalRat_injective Γ) ?_
        rw [hmap, Submodule.map_top, eq_comm, LinearMap.range_eq_top]
        exact (repRingCyclicEvalEquiv Γ).surjective
      exact htop.ge)

/-- Evaluating `BurnsideRing.artinCyclicBasis Γ` on $c \in \Phi_{\mathrm{cyc}}(\Gamma)$ yields
$1 \otimes \mathrm{Ind}_{C}^\Gamma(1_C)$. -/
@[simp, grind =]
theorem artinCyclicBasis_apply {Γ : Type*} [Group Γ] [Finite Γ]
    (c : OrbitType.CyclicOrbitType Γ) :
    artinCyclicBasis Γ c = (1 : ℚ) ⊗ₜ[ℤ] artinGenerator c := by
  rw [artinCyclicBasis, Module.Basis.coe_mk]

/-- **Rank formula for the rational representation ring**: for any finite group $\Gamma$, the
$\mathbb{Z}$-rank of $R_{\mathbb{Q}}(\Gamma)$ equals $|\Phi_{\mathrm{cyc}}(\Gamma)|$. -/
@[simp]
theorem finrank_repRing_rat (Γ : Type*) [Group Γ] [Finite Γ] :
    Module.finrank ℤ (repRing ℚ Γ) = Nat.card (OrbitType.CyclicOrbitType Γ) := by
  rw [← Module.finrank_baseChange (R := ℚ) (S := ℤ) (M' := repRing ℚ Γ),
    Module.finrank_eq_nat_card_basis (artinCyclicBasis Γ)]

/-- For a finite commutative group $G$, the $\mathbb{Z}$-rank of $R_{\mathbb{Q}}(G)$ equals the
number of cyclic subgroups of $G$. -/
theorem finrank_repRing_rat_of_commGroup (G : Type*) [CommGroup G] [Finite G] :
    Module.finrank ℤ (repRing ℚ G) = Nat.card {H : Subgroup G // IsCyclic H} := by
  rw [finrank_repRing_rat, OrbitType.card_cyclicOrbitType_eq_card_cyclicSubgroup]

end ArtinBasisAndRank

section Witnesses

private lemma kleinFour_sq_eq_one (g : Multiplicative (ZMod 2 × ZMod 2)) : g ^ 2 = 1 := by
  obtain ⟨p, rfl⟩ : ∃ p : ZMod 2 × ZMod 2, Multiplicative.ofAdd p = g := ⟨g.toAdd, rfl⟩
  have hp2 : 2 • p = 0 := by ext <;> simp [two_smul, CharTwo.add_self_eq_zero]
  rw [← ofAdd_nsmul, hp2, ofAdd_zero]

private lemma kleinFour_mem_zpowers_iff (g x : Multiplicative (ZMod 2 × ZMod 2)) :
    x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [← hk]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← two_mul, zpow_mul]; simp [kleinFour_sq_eq_one]
    · right; rw [zpow_add, zpow_mul]; simp [kleinFour_sq_eq_one]
  · exact hx.elim (fun h ↦ h ▸ Subgroup.one_mem _) (fun h ↦ h ▸ Subgroup.mem_zpowers _)

/-- Concrete witness on the Klein four-group $V_4 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}
\times \mathbb{Z}/2\mathbb{Z})$: $R_{\mathbb{Q}}(V_4)$ has $\mathbb{Z}$-rank $4$. -/
theorem finrank_repRing_rat_kleinFour :
    Module.finrank ℤ (repRing ℚ (Multiplicative (ZMod 2 × ZMod 2))) = 4 := by
  rw [finrank_repRing_rat_of_commGroup]
  have heq : Function.Bijective (fun g : Multiplicative (ZMod 2 × ZMod 2) ↦
      (⟨Subgroup.zpowers g, inferInstance⟩ :
        {H : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) // IsCyclic H})) := by
    refine ⟨fun g₁ g₂ h ↦ ?_, fun ⟨H, hH⟩ ↦ ?_⟩
    · have hsub : Subgroup.zpowers g₁ = Subgroup.zpowers g₂ := congrArg Subtype.val h
      have h1 := (kleinFour_mem_zpowers_iff g₂ g₁).mp (hsub ▸ Subgroup.mem_zpowers g₁)
      have h2 := (kleinFour_mem_zpowers_iff g₁ g₂).mp (hsub.symm ▸ Subgroup.mem_zpowers g₂)
      rcases h1 with rfl | rfl
      · rcases h2 with h2 | h2 <;> exact h2.symm
      · rfl
    · obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq H).mp hH
      exact ⟨g, Subtype.ext hg⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ heq), Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, Fintype.card_prod, ZMod.card]

/-- The Klein four-group $V_4 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z})$ is not cyclic. -/
theorem not_isCyclic_kleinFour : ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) := by
  intro hcyc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have h1 := (kleinFour_mem_zpowers_iff g _).mp (hg (Multiplicative.ofAdd (1, 0)))
  have h2 := (kleinFour_mem_zpowers_iff g _).mp (hg (Multiplicative.ofAdd (0, 1)))
  rcases h1 with h1 | rfl <;> rcases h2 with h2 | h2
  · exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg (fun x ↦ x.toAdd.1) h1)
  · exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg (fun x ↦ x.toAdd.1) h1)
  · exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg (fun x ↦ x.toAdd.2) h2)
  · exact (by decide : (0 : ZMod 2) ≠ 1) (congrArg (fun x ↦ x.toAdd.1) h2)

/-- The Klein four-group $V_4$ admits a non-cyclic orbit type, so
$|\Phi(V_4) \setminus \Phi_{\mathrm{cyc}}(V_4)| > 0$. -/
theorem card_nonCyclicOrbitType_kleinFour_pos :
    0 < Nat.card (OrbitType.NonCyclicOrbitType (Multiplicative (ZMod 2 × ZMod 2))) := by
  have hnon :
      ¬ (OrbitType.mk (⊤ : Subgroup (Multiplicative (ZMod 2 × ZMod 2)))).IsCyclicOrbitType := by
    rw [OrbitType.isCyclicOrbitType_mk_iff]
    intro _
    exact not_isCyclic_kleinFour
      (isCyclic_of_surjective Subgroup.topEquiv.toMonoidHom Subgroup.topEquiv.surjective)
  exact Nat.card_pos_iff.mpr
    ⟨⟨OrbitType.mk (⊤ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))), hnon⟩, inferInstance⟩

end Witnesses

end BurnsideRing
