module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Quasirandom Groups

This module defines Gowers' notion of a $d$-quasirandom group: a group `G` in which every
non-trivial finite-dimensional complex representation has dimension at least `d`.

We develop the basic API for `Group.IsQuasirandom`:
* universe-polymorphic dimension bounds `Group.IsQuasirandom.le_finrank` and characterization
  `Group.isQuasirandom_iff_forall_finrank` over arbitrary finite-dimensional complex vector spaces;
* monotonicity in `d`, universal $0$- and $1$-quasirandomness, trivial-group quasirandomness,
  and invariance under group isomorphisms (`MulEquiv.isQuasirandom_iff`);
* for finite groups, equivalence with lower bounds on all non-trivial irreducible representations
  (`Group.isQuasirandom_iff_forall_isIrreducible`) and on all non-trivial unitary irreducible
  models (`Group.isQuasirandom_iff_forall_irrepModel`), proved via orthogonal irreducible
  decomposition;
* positive and negative criteria for $2$-quasirandomness: every non-abelian simple group is
  $2$-quasirandom (`Group.isQuasirandom_two_of_isSimpleGroup`), whereas any group admitting a
  non-trivial multiplicative homomorphism to `ℂˣ` (such as `Equiv.Perm (Fin 3)` via `sign`) is not
  $2$-quasirandom.

## Main declarations

* `Group.IsQuasirandom`: $d$-quasirandomness predicate on a group `G`.
* `Group.isQuasirandom_def`: definitional equivalence.
* `Group.IsQuasirandom.le_finrank`, `Group.isQuasirandom_iff_forall_finrank`: universe-polymorphic
  dimension lower bounds.
* `Group.isQuasirandom_iff_forall_isIrreducible`, `Group.isQuasirandom_iff_forall_irrepModel`,
  `Group.IsQuasirandom.le_dim_irrepModel`: irreducible and unitary-model characterizations for
  finite groups.
* `Group.isQuasirandom_two_of_isSimpleGroup`, `Group.not_isQuasirandom_two_perm_fin_three`:
  non-abelian simple groups are $2$-quasirandom while `Equiv.Perm (Fin 3)` is not.
-/

public section

open scoped InnerProductSpace

namespace Group

/-- A group `G` is **`d`-quasirandom** (Gowers, 2008) if every non-trivial finite-dimensional
complex representation of `G` has dimension at least `d`. -/
def IsQuasirandom (G : Type*) [Group G] (d : ℕ) : Prop :=
  ∀ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)), ¬ ρ.IsTrivial → d ≤ n

section Basic

variable {G : Type*} [Group G]

/-- Definitional unfolding of `Group.IsQuasirandom`. -/
lemma isQuasirandom_def {d : ℕ} :
    IsQuasirandom G d ↔
      ∀ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)), ¬ ρ.IsTrivial → d ≤ n :=
  Iff.rfl

private def conjRep {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (ρ : Representation ℂ G V) :
    Representation ℂ G W where
  toFun g := e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
  map_one' := by
    ext w
    simp
  map_mul' g h := by
    ext w
    simp

private lemma conjRep_isTrivial_iff {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (ρ : Representation ℂ G V) :
    (conjRep e ρ).IsTrivial ↔ ρ.IsTrivial := by
  constructor <;> intro h
  · refine ⟨fun g ↦ ?_⟩
    ext v
    have hv := LinearMap.congr_fun (h.out g) (e v)
    simp only [conjRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearEquiv.symm_apply_apply, LinearMap.id_coe, id_eq] at hv
    exact e.injective hv
  · refine ⟨fun g ↦ ?_⟩
    ext w
    simp [conjRep, h.out g]

private lemma conjRep_isIrreducible_iff {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (ρ : Representation ℂ G V) :
    (conjRep e ρ).IsIrreducible ↔ ρ.IsIrreducible := by
  constructor <;> intro h
  · exact Representation.isIrreducible_of_linearEquiv e.symm
      (fun g w ↦ by simp [conjRep]) h
  · exact Representation.isIrreducible_of_linearEquiv e
      (fun g v ↦ by simp [conjRep]) h

/-- If `G` is `d`-quasirandom, then every non-trivial finite-dimensional complex representation
of `G` in any universe has dimension at least `d`. -/
theorem IsQuasirandom.le_finrank {d : ℕ} (h : IsQuasirandom G d)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} (hρ : ¬ ρ.IsTrivial) :
    d ≤ Module.finrank ℂ V := by
  let e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    (Module.finBasis ℂ V).equivFun
  have htriv : ¬ (conjRep e ρ).IsTrivial := by
    rwa [conjRep_isTrivial_iff]
  exact h (Module.finrank ℂ V) (conjRep e ρ) htriv

/-- `Group.IsQuasirandom G d` is equivalent to every non-trivial finite-dimensional complex
representation on a space in any fixed universe `v` having dimension at least `d`. -/
theorem isQuasirandom_iff_forall_finrank {d : ℕ} :
    IsQuasirandom G d ↔
      ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), ¬ ρ.IsTrivial → d ≤ Module.finrank ℂ V := by
  constructor
  · intro h V _ _ _ ρ hρ
    exact h.le_finrank hρ
  · intro h n ρ hρ
    let e : (Fin n → ℂ) ≃ₗ[ℂ] ULift.{_, 0} (Fin n → ℂ) :=
      { toFun := ULift.up
        invFun := ULift.down
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have htriv : ¬ (conjRep e ρ).IsTrivial := by
      rwa [conjRep_isTrivial_iff]
    have hle := h (ULift (Fin n → ℂ)) (conjRep e ρ) htriv
    simpa [e.symm.finrank_eq] using hle

/-- Every group is `0`-quasirandom. -/
theorem isQuasirandom_zero : IsQuasirandom G 0 :=
  fun _ _ _ ↦ Nat.zero_le _

/-- Every group is `1`-quasirandom, since a non-trivial representation has a nonzero carrier. -/
theorem isQuasirandom_one : IsQuasirandom G 1 := by
  intro n ρ hρ
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  apply hρ
  exact ⟨fun g ↦ LinearMap.ext fun x ↦ Subsingleton.elim _ _⟩

/-- Monotonicity of quasirandomness in the dimension parameter `d`. -/
theorem IsQuasirandom.mono {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (h : IsQuasirandom G d₂) :
    IsQuasirandom G d₁ :=
  fun n ρ hρ ↦ hle.trans (h n ρ hρ)

/-- Every subsingleton (trivial) group is `d`-quasirandom for all `d`. -/
theorem isQuasirandom_of_subsingleton [Subsingleton G] (d : ℕ) : IsQuasirandom G d := by
  intro n ρ hρ
  exfalso
  apply hρ
  refine ⟨fun g ↦ ?_⟩
  rw [Subsingleton.elim g 1, map_one]
  rfl

end Basic

end Group

namespace MulEquiv

/-- Quasirandomness is invariant under group isomorphism. -/
theorem isQuasirandom_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) {d : ℕ} :
    Group.IsQuasirandom G d ↔ Group.IsQuasirandom H d := by
  constructor
  · intro hG n ρ hρ
    refine hG n (ρ.comp e.toMonoidHom) fun htriv ↦ hρ ⟨fun h ↦ ?_⟩
    have := htriv.out (e.symm h)
    simpa using this
  · intro hH n ρ hρ
    refine hH n (ρ.comp e.symm.toMonoidHom) fun htriv ↦ hρ ⟨fun g ↦ ?_⟩
    have := htriv.out (e g)
    simpa using this

end MulEquiv

namespace Group

section Finite

variable {G : Type*} [Group G] [Finite G]

private noncomputable def toContRepEuclidean {n : ℕ} (ρ : Representation ℂ G (Fin n → ℂ)) :
    ContRepresentation ℂ G (EuclideanSpace ℂ (Fin n)) :=
  let e : (Fin n → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℂ).symm.toLinearEquiv
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ (conjRep e ρ g).toContinuousLinearMap
      map_one' := by
        ext x i
        simp
      map_mul' := fun g h ↦ by
        ext x i
        simp }

omit [Finite G] in
private lemma toContRepEuclidean_not_isTrivial {n : ℕ} {ρ : Representation ℂ G (Fin n → ℂ)}
    (hρ : ¬ ρ.IsTrivial) : ¬ (toContRepEuclidean ρ).toRepresentation.IsTrivial := by
  let e : (Fin n → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℂ).symm.toLinearEquiv
  intro htriv
  apply hρ
  refine ⟨fun g ↦ LinearMap.ext fun x ↦ ?_⟩
  have hg := LinearMap.congr_fun (htriv.out g) (e x)
  have h1 : (toContRepEuclidean ρ) g (e x) = e (ρ g x) := by
    change e (ρ g (e.symm (e x))) = e (ρ g x)
    rw [e.symm_apply_apply]
  change (toContRepEuclidean ρ) g (e x) = e x at hg
  rw [h1] at hg
  exact e.injective hg

omit [Finite G] in
private lemma exists_nontrivial_subrep_of_isInternal
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (hρ : ¬ ρ.IsTrivial) {m : ℕ} {U : Fin m → Subrepresentation ρ}
    (hint : DirectSum.IsInternal (fun i ↦ (U i).toSubmodule)) :
    ∃ i : Fin m, ¬ (U i).toRepresentation.IsTrivial := by
  by_contra hall
  push Not at hall
  apply hρ
  refine ⟨fun g ↦ ?_⟩
  ext v
  have hmem : v ∈ ⨆ i, (U i).toSubmodule := by
    rw [hint.submodule_iSup_eq_top]
    trivial
  induction hmem using Submodule.iSup_induction' with
  | mem i x hx =>
    have htriv := (hall i).out g
    exact Subrepresentation.toRepresentation_apply_coe.mp (LinearMap.congr_fun htriv ⟨x, hx⟩)
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]

/-- A finite group `G` is `d`-quasirandom if and only if every non-trivial irreducible
finite-dimensional complex representation of `G` has dimension at least `d`. -/
theorem isQuasirandom_iff_forall_isIrreducible {d : ℕ} :
    IsQuasirandom G d ↔
      ∀ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)),
        ρ.IsIrreducible → ¬ ρ.IsTrivial → d ≤ n := by
  classical
  constructor
  · intro h n ρ _ hρ
    exact h n ρ hρ
  · intro hirr n ρ hρ
    let π := toContRepEuclidean ρ
    obtain ⟨e, m, U, _, hUirr, -, hint, -⟩ :=
      _root_.ContRepresentation.exists_orthogonal_irreducible_decomposition_of_finite π
    obtain ⟨i, hi⟩ := exists_nontrivial_subrep_of_isInternal
      (toContRepEuclidean_not_isTrivial hρ) hint
    set k := Module.finrank ℂ (U i).toSubmodule
    let b := Module.finBasis ℂ (U i).toSubmodule
    let σ : Representation ℂ G (Fin k → ℂ) := conjRep b.equivFun (U i).toRepresentation
    have hσ_irr : σ.IsIrreducible :=
      (conjRep_isIrreducible_iff b.equivFun (U i).toRepresentation).mpr (hUirr i)
    have hσ_triv : ¬ σ.IsTrivial := by
      rwa [conjRep_isTrivial_iff]
    have hdk : d ≤ k := hirr k σ hσ_irr hσ_triv
    have hkn : k ≤ n := by
      simpa [k] using Submodule.finrank_le (U i).toSubmodule
    exact hdk.trans hkn

private noncomputable def modelOfUnitSubrep [TopologicalSpace G] [DiscreteTopology G]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {π : ContRepresentation ℂ G V} (hunit : ContRepresentation.IsUnitary π)
    (W : Subrepresentation π.toRepresentation) (hWirr : W.toRepresentation.IsIrreducible) :
    TauCeti.IrrepModel ℂ G := by
  let _ : CompleteSpace W.toSubmodule := FiniteDimensional.completeSpace ℂ W.toSubmodule
  let b := stdOrthonormalBasis ℂ W.toSubmodule
  let e : W.toSubmodule ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W.toSubmodule)) :=
    b.equiv (EuclideanSpace.basisFun (Fin (Module.finrank ℂ W.toSubmodule)) ℂ) (Equiv.refl _)
  let hW : ∀ g, ∀ v ∈ W.toSubmodule, π g v ∈ W.toSubmodule :=
    fun g _ hv ↦ W.apply_mem_toSubmodule g hv
  let πW := ContRepresentation.subrepresentation π W.toSubmodule hW
  let π' := ContinuousLinearEquiv.congr e.toContinuousLinearEquiv πW
  refine
    { dim := Module.finrank ℂ W.toSubmodule
      rep := π'
      continuous_rep := continuous_of_discreteTopology
      isUnitary := (hunit.subrepresentation hW).congr e
      isIrreducible := ?_ }
  refine ContinuousLinearEquiv.isIrreducible_congr e.toContinuousLinearEquiv ?_
  rw [Subrepresentation.toRepresentation_subrepresentation_toSubmodule]
  exact hWirr

/-- A finite group `G` (equipped with the discrete topology) is `d`-quasirandom if and only if
every non-trivial unitary irreducible model `m : TauCeti.IrrepModel ℂ G` has `d ≤ m.dim`. -/
theorem isQuasirandom_iff_forall_irrepModel [TopologicalSpace G] [DiscreteTopology G] {d : ℕ} :
    IsQuasirandom G d ↔
      ∀ m : TauCeti.IrrepModel ℂ G, ¬ m.rep.toRepresentation.IsTrivial → d ≤ m.dim := by
  classical
  constructor
  · intro h m hm
    have hle := h.le_finrank hm
    simpa [finrank_euclideanSpace_fin] using hle
  · intro hmod n ρ hρ
    let π := toContRepEuclidean ρ
    obtain ⟨e, m, U, he_unit, hUirr, -, hint, -⟩ :=
      _root_.ContRepresentation.exists_orthogonal_irreducible_decomposition_of_finite π
    obtain ⟨i, hi⟩ := exists_nontrivial_subrep_of_isInternal
      (toContRepEuclidean_not_isTrivial hρ) hint
    let π₁ := ContinuousLinearEquiv.congr e π
    let W₁ : Subrepresentation π₁.toRepresentation :=
      { toSubmodule := (U i).toSubmodule.map e.toLinearMap
        apply_mem_toSubmodule := by
          rintro g _ ⟨v, hv, rfl⟩
          refine ⟨π g v, (U i).apply_mem_toSubmodule g hv, ?_⟩
          change e (π g v) = π₁ g (e v)
          simp [π₁] }
    let eW : (U i).toSubmodule ≃ₗ[ℂ] W₁.toSubmodule :=
      e.toLinearEquiv.submoduleMap (U i).toSubmodule
    have hW₁_irr : W₁.toRepresentation.IsIrreducible := by
      refine Representation.isIrreducible_of_linearEquiv eW
        (fun g ⟨v, hv⟩ ↦ Subtype.ext ?_) (hUirr i)
      change e (π g v) = (π₁ g) (e v)
      simp [π₁]
    have hW₁_triv : ¬ W₁.toRepresentation.IsTrivial := by
      intro htriv
      apply hi
      refine ⟨fun g ↦ LinearMap.ext fun ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
      have hgv := Subtype.ext_iff.mp (LinearMap.congr_fun (htriv.out g) ⟨e v, ⟨v, hv, rfl⟩⟩)
      change (π₁ g) (e v) = e v at hgv
      rw [ContinuousLinearEquiv.congr_apply, e.symm_apply_apply] at hgv
      exact e.injective hgv
    let M := modelOfUnitSubrep he_unit W₁ hW₁_irr
    have hM_triv : ¬ M.rep.toRepresentation.IsTrivial := by
      intro htriv
      apply hW₁_triv
      refine ⟨fun g ↦ LinearMap.ext fun ⟨w, hw⟩ ↦ Subtype.ext ?_⟩
      let b := stdOrthonormalBasis ℂ W₁.toSubmodule
      let eiso :=
        b.equiv (EuclideanSpace.basisFun (Fin (Module.finrank ℂ W₁.toSubmodule)) ℂ) (Equiv.refl _)
      have hgm := LinearMap.congr_fun (htriv.out g) (eiso ⟨w, hw⟩)
      have hact : M.rep g (eiso ⟨w, hw⟩) = eiso ((W₁.toRepresentation g) ⟨w, hw⟩) := by
        change ContinuousLinearEquiv.congr eiso.toContinuousLinearEquiv
          (ContRepresentation.subrepresentation π₁ W₁.toSubmodule _) g
          (eiso.toContinuousLinearEquiv ⟨w, hw⟩) = _
        rw [ContinuousLinearEquiv.congr_apply, ContinuousLinearEquiv.symm_apply_apply]
        exact congrArg eiso (Subtype.ext (ContRepresentation.coe_subrepresentation_apply g ⟨w, hw⟩))
      change M.rep g (eiso ⟨w, hw⟩) = eiso ⟨w, hw⟩ at hgm
      rw [hact] at hgm
      exact Subtype.ext_iff.mp (eiso.injective hgm)
    have hdM : d ≤ M.dim := hmod M hM_triv
    have hdim : M.dim ≤ n := by
      change Module.finrank ℂ W₁.toSubmodule ≤ n
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le W₁.toSubmodule
    exact hdM.trans hdim

/-- On a `d`-quasirandom finite discrete group, every non-trivial `IrrepModel ℂ G` has
dimension at least `d`. -/
theorem IsQuasirandom.le_dim_irrepModel [TopologicalSpace G] [DiscreteTopology G] {d : ℕ}
    (h : IsQuasirandom G d) {m : TauCeti.IrrepModel ℂ G}
    (hm : ¬ m.rep.toRepresentation.IsTrivial) : d ≤ m.dim :=
  isQuasirandom_iff_forall_irrepModel.mp h m hm

end Finite

section TwoQuasirandom

/-- Every non-abelian simple group is `2`-quasirandom: any `1`-dimensional representation has
commutative image, hence is either trivial or faithful (making the group abelian). -/
theorem isQuasirandom_two_of_isSimpleGroup {G : Type*} [Group G] [IsSimpleGroup G]
    (hnc : ∃ x y : G, x * y ≠ y * x) : IsQuasirandom G 2 := by
  intro n ρ hρ
  by_contra hn
  have hnle : n ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hnle with rfl | rfl
  · exact hρ ⟨fun g ↦ LinearMap.ext fun x ↦ Subsingleton.elim _ _⟩
  · let χ : G →* ℂˣ :=
      { toFun := fun g ↦
          { val := ρ g (fun _ ↦ 1) 0
            inv := ρ g⁻¹ (fun _ ↦ 1) 0
            val_inv := by
              have h1 : ρ g (ρ g⁻¹ (fun _ ↦ 1)) = fun _ ↦ 1 := by simp
              have h2 : ρ g⁻¹ (fun _ ↦ 1) = (ρ g⁻¹ (fun _ ↦ 1) 0) • (fun _ ↦ 1) := by
                ext i; fin_cases i; simp
              have h3 := congrFun h1 0
              rw [h2, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm] at h3
              exact h3
            inv_val := by
              have h1 : ρ g⁻¹ (ρ g (fun _ ↦ 1)) = fun _ ↦ 1 := by simp
              have h2 : ρ g (fun _ ↦ 1) = (ρ g (fun _ ↦ 1) 0) • (fun _ ↦ 1) := by
                ext i; fin_cases i; simp
              have h3 := congrFun h1 0
              rw [h2, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm] at h3
              exact h3 }
        map_one' := Units.ext (by simp)
        map_mul' := fun g h ↦ Units.ext (by
          have hh : ρ h (fun _ ↦ 1) = (ρ h (fun _ ↦ 1) 0) • (fun _ ↦ 1) := by
            ext i; fin_cases i; simp
          change ρ (g * h) (fun _ ↦ 1) 0 = ρ g (fun _ ↦ 1) 0 * ρ h (fun _ ↦ 1) 0
          rw [map_mul, mul_apply_eq_comp, hh, map_smul]
          simp [Pi.smul_apply, smul_eq_mul, mul_comm]) }
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal χ.ker with hbot | htop
    · obtain ⟨x, y, hxy⟩ := hnc
      apply hxy
      apply χ.ker_eq_bot_iff.mp hbot
      rw [map_mul, map_mul, mul_comm]
    · apply hρ
      refine ⟨fun g ↦ LinearMap.ext fun x ↦ funext fun i ↦ ?_⟩
      fin_cases i
      have hx : x = (x 0) • (fun _ : Fin 1 ↦ (1 : ℂ)) := by
        ext j; fin_cases j; simp
      have hg : g ∈ χ.ker := htop ▸ Subgroup.mem_top g
      have hχg : (χ g : ℂ) = 1 := congrArg Units.val (χ.mem_ker.mp hg)
      conv_lhs => rw [hx, map_smul]
      simp only [Pi.smul_apply, smul_eq_mul, LinearMap.id_coe, id_eq]
      change x 0 * (χ g : ℂ) = x 0
      rw [hχg, mul_one]

/-- Any group admitting a non-trivial multiplicative homomorphism to `ℂˣ` has a non-trivial
`1`-dimensional representation, hence is not `2`-quasirandom. -/
theorem not_isQuasirandom_two_of_exists_mulHom_units {G : Type*} [Group G]
    (h : ∃ φ : G →* ℂˣ, φ ≠ 1) : ¬ IsQuasirandom G 2 := by
  obtain ⟨φ, hφ⟩ := h
  intro hq
  let ρ : Representation ℂ G (Fin 1 → ℂ) :=
    { toFun := fun g ↦ (φ g : ℂ) • LinearMap.id
      map_one' := LinearMap.ext fun x ↦ by simp
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun x ↦ by
        rw [mul_apply_eq_comp]
        simp only [LinearMap.smul_apply, LinearMap.id_apply, map_mul, Units.val_mul, smul_smul] }
  have htriv : ¬ ρ.IsTrivial := by
    intro ht
    apply hφ
    ext g
    have hg := congrFun (LinearMap.congr_fun (ht.out g) (fun _ ↦ 1)) 0
    simpa [ρ] using hg
  have h2 := hq 1 ρ htriv
  omega

/-- The symmetric group `Equiv.Perm (Fin 3)` is not `2`-quasirandom, witnessed by its sign
character. -/
theorem not_isQuasirandom_two_perm_fin_three : ¬ IsQuasirandom (Equiv.Perm (Fin 3)) 2 := by
  apply not_isQuasirandom_two_of_exists_mulHom_units
  refine ⟨{ toFun := fun σ ↦ Units.mk0 ((Equiv.Perm.sign σ : ℤ) : ℂ) (by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h])
            map_one' := Units.ext (by simp)
            map_mul' := fun σ τ ↦ Units.ext (by simp) }, ?_⟩
  intro h1
  have hswap := congrArg Units.val (DFunLike.congr_fun h1 (Equiv.swap (0 : Fin 3) 1))
  simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at hswap
  norm_num at hswap

end TwoQuasirandom

end Group
