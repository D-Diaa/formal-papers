module

public import PaperLib.Dynamics.Flow.EquivariantPeriodic.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Equivariant Periodic Solutions: Coupled-Cell Networks and Graph Automorphisms

This module formalizes coupled-cell network ODEs, their coordinate-permutation representations,
graph automorphism subgroups, equivariance, regularity (`ContDiff` and `LocallyLipschitz`), and
coordinate descriptions of fixed-point subspaces and singular sets, formalized under standard
Lean axioms.

## Main declarations

* `PaperLib.Dynamics.cellPermRep`: left linear permutation representation of `Equiv.Perm (Fin n)` on
  `Fin n → E` by `(cellPermRep E n σ x) i = x (σ⁻¹ i)`.
* `PaperLib.Dynamics.norm_cellPermRep_apply`, `PaperLib.Dynamics.isometry_cellPermRep`: norm
  invariance and isometry for coordinate permutations on `Fin n → E`.
* `PaperLib.Dynamics.IsGraphAut`, `PaperLib.Dynamics.isGraphAut_iff_map`,
  `PaperLib.Dynamics.graphAutSubgroup`: directed coupling graph automorphisms and their subgroup in
  `Equiv.Perm (Fin n)`.
* `PaperLib.Dynamics.coupledCellField`: the coupled-cell network vector field $F_{\mathcal{N}, f, h,
  \theta}(x)_i = f(x_i, \theta_i) + \sum_{j \in \mathcal{N}(i)} h(x_j, x_i)$.
* `PaperLib.Dynamics.isEquivariant_coupledCellField_hom`,
  `PaperLib.Dynamics.isEquivariant_coupledCellField`: equivariance of `coupledCellField` under graph
  automorphisms preserving the parameter vector.
* `PaperLib.Dynamics.contDiff_coupledCellField`,
  `PaperLib.Dynamics.locallyLipschitz_coupledCellField`,
  `PaperLib.Dynamics.locallyLipschitz_coupledCellField_of_contDiff`: $C^m$ and local Lipschitz
  regularity for `coupledCellField`.
* `PaperLib.Dynamics.mem_fixedSubspace_cellPermRep_iff`,
  `PaperLib.Dynamics.mem_fixedSubspaceSet_cellPermRep_iff`,
  `PaperLib.Dynamics.mem_singularSet_cellPermRep_iff`, `PaperLib.Dynamics.finrank_cellPermRep_eq`:
  coordinate characterizations of $\mathrm{Fix}(K)$ and singular sets, and ambient dimension `n *
  finrank ℝ E`.
-/

public section

namespace PaperLib.Dynamics

section PermutationRepresentation

/-- Left linear representation of `Equiv.Perm (Fin n)` on `Fin n → E` by coordinate permutation:
`(cellPermRep E n σ x) i = x (σ⁻¹ i)`. -/
def cellPermRep (E : Type*) [AddCommGroup E] [Module ℝ E] (n : ℕ) :
    Representation ℝ (Equiv.Perm (Fin n)) (Fin n → E) where
  toFun σ :=
    { toFun x i := x (σ⁻¹ i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    ext x i
    rfl
  map_mul' σ τ := by
    ext x i
    simp [mul_inv_rev, Equiv.Perm.mul_apply]

/-- Definitional expansion of `cellPermRep`. -/
theorem cellPermRep_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → E) :
    cellPermRep E n σ x = fun i ↦ x (σ⁻¹ i) := by
  rfl

/-- Coordinate evaluation of `cellPermRep`. -/
@[simp, grind =]
theorem cellPermRep_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → E) (i : Fin n) :
    cellPermRep E n σ x i = x (σ⁻¹ i) := by
  rfl

/-- Every coordinate permutation preserves the product sup-norm on `Fin n → E`. -/
@[simp]
theorem norm_cellPermRep_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → E) :
    ‖cellPermRep E n σ x‖ = ‖x‖ := by
  change ‖x ∘ ⇑σ⁻¹‖ = ‖x‖
  exact σ⁻¹.surjective.pi_norm_comp x

/-- Every permutation `σ : Equiv.Perm (Fin n)` acts on `Fin n → E` as a linear isometry. -/
theorem isometry_cellPermRep {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    Isometry (cellPermRep E n σ) :=
  AddMonoidHomClass.isometry_of_norm (cellPermRep E n σ) fun x ↦ norm_cellPermRep_apply σ x

/-- Characterization of vectors fixed by `cellPermRep E n σ` in terms of `σ⁻¹`. -/
theorem cellPermRep_eq_self_inv_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → E) :
    cellPermRep E n σ x = x ↔ ∀ i : Fin n, x (σ⁻¹ i) = x i := by
  exact funext_iff

/-- Characterization of vectors fixed by `cellPermRep E n σ` in terms of `σ`. -/
theorem cellPermRep_eq_self_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → E) :
    cellPermRep E n σ x = x ↔ ∀ i : Fin n, x (σ i) = x i := by
  rw [cellPermRep_eq_self_inv_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · simpa using (h (σ i)).symm
  · simpa using (h (σ⁻¹ i)).symm

end PermutationRepresentation

section GraphAutomorphism

/-- Predicate asserting that `σ : Equiv.Perm (Fin n)` is a graph automorphism of the neighborhood
map `N : Fin n → Finset (Fin n)`. -/
def IsGraphAut {n : ℕ} (N : Fin n → Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j ∈ N i ↔ σ j ∈ N (σ i)

/-- Definitional expansion of `IsGraphAut`. -/
theorem isGraphAut_def {n : ℕ} (N : Fin n → Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    IsGraphAut N σ ↔ ∀ i j : Fin n, j ∈ N i ↔ σ j ∈ N (σ i) :=
  Iff.rfl

/-- Characterization of `IsGraphAut`. -/
@[grind =]
theorem isGraphAut_iff {n : ℕ} (N : Fin n → Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    IsGraphAut N σ ↔ ∀ i j : Fin n, j ∈ N i ↔ σ j ∈ N (σ i) :=
  Iff.rfl

/-- Image characterization of graph automorphisms: `σ` is a graph automorphism of `N` iff
`N (σ i) = (N i).map σ.toEmbedding` for every `i`. -/
theorem isGraphAut_iff_map {n : ℕ} (N : Fin n → Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    IsGraphAut N σ ↔ ∀ i : Fin n, N (σ i) = (N i).map σ.toEmbedding := by
  rw [isGraphAut_iff]
  constructor
  · intro h i
    ext k
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hk
      refine ⟨σ⁻¹ k, (h i (σ⁻¹ k)).mpr ?_, σ.apply_symm_apply k⟩
      simpa using hk
    · rintro ⟨j, hj, rfl⟩
      exact (h i j).mp hj
  · intro h i j
    constructor
    · intro hj
      rw [h i]
      exact Finset.mem_map.mpr ⟨j, hj, rfl⟩
    · intro hσj
      rw [h i, Finset.mem_map] at hσj
      rcases hσj with ⟨a, ha, haσ⟩
      exact (σ.injective haσ) ▸ ha

/-- The subgroup of `Equiv.Perm (Fin n)` consisting of all graph automorphisms of `N`. -/
def graphAutSubgroup {n : ℕ} (N : Fin n → Finset (Fin n)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | IsGraphAut N σ}
  one_mem' _ _ := Iff.rfl
  mul_mem' {σ τ} hσ hτ i j := by
    change IsGraphAut N σ at hσ
    change IsGraphAut N τ at hτ
    rw [isGraphAut_iff] at hσ hτ
    exact (hτ i j).trans (hσ (τ i) (τ j))
  inv_mem' {σ} hσ i j := by
    change IsGraphAut N σ at hσ
    rw [isGraphAut_iff] at hσ
    have h := hσ (σ⁻¹ i) (σ⁻¹ j)
    simpa [Equiv.Perm.inv_def] using h.symm

/-- Definitional expansion of `graphAutSubgroup`. -/
theorem graphAutSubgroup_def {n : ℕ} (N : Fin n → Finset (Fin n)) :
    (graphAutSubgroup N : Set (Equiv.Perm (Fin n))) = {σ | IsGraphAut N σ} := by
  rfl

/-- Membership characterization for `graphAutSubgroup` in terms of `IsGraphAut`. -/
theorem mem_graphAutSubgroup_iff_isGraphAut {n : ℕ} (N : Fin n → Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ graphAutSubgroup N ↔ IsGraphAut N σ := by
  exact Iff.rfl

/-- Coordinate membership characterization for `graphAutSubgroup`. -/
@[grind =]
theorem mem_graphAutSubgroup_iff {n : ℕ} (N : Fin n → Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    σ ∈ graphAutSubgroup N ↔ ∀ i j : Fin n, j ∈ N i ↔ σ j ∈ N (σ i) := by
  exact Iff.rfl

end GraphAutomorphism

section CoupledCellField

open scoped ENNReal

/-- The coupled-cell network vector field on `Fin n → E` induced by neighborhood map `N`,
internal vector field `f`, pairwise coupling `h`, and parameter vector `θ`. -/
def coupledCellField {n : ℕ} {E Θ : Type*} [AddCommMonoid E]
    (N : Fin n → Finset (Fin n)) (f : E → Θ → E) (h : E → E → E) (θ : Fin n → Θ)
    (x : Fin n → E) (i : Fin n) : E :=
  f (x i) (θ i) + ∑ j ∈ N i, h (x j) (x i)

/-- Definitional expansion of `coupledCellField`. -/
theorem coupledCellField_def {n : ℕ} {E Θ : Type*} [AddCommMonoid E]
    (N : Fin n → Finset (Fin n)) (f : E → Θ → E) (h : E → E → E) (θ : Fin n → Θ) :
    coupledCellField N f h θ = fun x i ↦ f (x i) (θ i) + ∑ j ∈ N i, h (x j) (x i) := by
  rfl

/-- Coordinate evaluation of `coupledCellField`. -/
@[simp, grind =]
theorem coupledCellField_apply {n : ℕ} {E Θ : Type*} [AddCommMonoid E]
    (N : Fin n → Finset (Fin n)) (f : E → Θ → E) (h : E → E → E) (θ : Fin n → Θ)
    (x : Fin n → E) (i : Fin n) :
    coupledCellField N f h θ x i = f (x i) (θ i) + ∑ j ∈ N i, h (x j) (x i) := by
  rfl

/-- A coupled-cell network vector field is equivariant under any group action into `Equiv.Perm`
whose elements are graph automorphisms of `N` preserving the node parameters `θ`. -/
theorem isEquivariant_coupledCellField_hom {n : ℕ} {E Θ G : Type*} [AddCommGroup E] [Module ℝ E]
    [Group G] (φ : G →* Equiv.Perm (Fin n)) (N : Fin n → Finset (Fin n))
    (f : E → Θ → E) (h : E → E → E) (θ : Fin n → Θ)
    (hN : ∀ g : G, IsGraphAut N (φ g)) (hθ : ∀ g : G, ∀ i : Fin n, θ (φ g i) = θ i) :
    IsRepEquivariant ((cellPermRep E n).comp φ) (coupledCellField N f h θ) := by
  rw [isRepEquivariant_iff]
  intro g x
  ext i
  simp only [MonoidHom.comp_apply, cellPermRep_apply, coupledCellField_apply]
  set k : Fin n := (φ g)⁻¹ i
  have hik : φ g k = i := (φ g).apply_symm_apply i
  have hθi : θ i = θ k := by rw [← hik, hθ g k]
  have hmap : N i = (N k).map (φ g).toEmbedding := by
    rw [← hik]
    exact (isGraphAut_iff_map N (φ g)).mp (hN g) k
  rw [hθi, hmap, Finset.sum_map]
  simp [k]

/-- A coupled-cell network vector field is equivariant under any subgroup `Γ ≤ graphAutSubgroup N`
preserving the node parameters `θ`. -/
theorem isEquivariant_coupledCellField {n : ℕ} {E Θ : Type*} [AddCommGroup E] [Module ℝ E]
    (N : Fin n → Finset (Fin n)) (f : E → Θ → E) (h : E → E → E) (θ : Fin n → Θ)
    {Γ : Subgroup (Equiv.Perm (Fin n))} (hΓ : Γ ≤ graphAutSubgroup N)
    (hθ : ∀ σ ∈ Γ, ∀ i : Fin n, θ (σ i) = θ i) :
    IsRepEquivariant ((cellPermRep E n).comp Γ.subtype) (coupledCellField N f h θ) :=
  isEquivariant_coupledCellField_hom Γ.subtype N f h θ
    (fun σ ↦ (mem_graphAutSubgroup_iff_isGraphAut N σ.1).mp (hΓ σ.2)) fun σ i ↦ hθ σ.1 σ.2 i

/-- If every internal vector field `f (·, θ i)` and the coupling `h` are `C^m`, then the induced
coupled-cell network vector field `coupledCellField N f h θ` is `C^m`. -/
theorem contDiff_coupledCellField {n : ℕ} {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} (N : Fin n → Finset (Fin n)) (f : E → Θ → E) (h : E → E → E)
    (θ : Fin n → Θ) (hf : ∀ i, ContDiff ℝ m (fun e ↦ f e (θ i)))
    (hh : ContDiff ℝ m (fun p : E × E ↦ h p.1 p.2)) :
    ContDiff ℝ m (coupledCellField N f h θ) := by
  rw [coupledCellField_def, contDiff_pi]
  intro i
  refine ContDiff.add ((hf i).comp (contDiff_apply ℝ (fun _ : Fin n ↦ E) i)) ?_
  refine ContDiff.sum fun j _ ↦ ?_
  exact hh.comp
    ((contDiff_apply ℝ (fun _ : Fin n ↦ E) j).prodMk (contDiff_apply ℝ (fun _ : Fin n ↦ E) i))

private lemma locallyLipschitz_pi {α ι : Type*} {F : ι → Type*}
    [PseudoEMetricSpace α] [Fintype ι] [∀ i, PseudoEMetricSpace (F i)]
    {Φ : α → ∀ i, F i} (hΦ : ∀ i, LocallyLipschitz (fun x ↦ Φ x i)) :
    LocallyLipschitz Φ := by
  intro x
  choose K t ht hL using fun i ↦ hΦ i x
  refine ⟨Finset.univ.sup K, ⋂ i, t i, Filter.iInter_mem.mpr ht, fun u hu v hv ↦ ?_⟩
  refine edist_pi_le_iff.mpr fun i ↦ ?_
  have h1 := hL i (Set.mem_iInter.mp hu i) (Set.mem_iInter.mp hv i)
  have hK : K i ≤ Finset.univ.sup K := Finset.le_sup (Finset.mem_univ i)
  calc
    edist (Φ u i) (Φ v i) ≤ (K i : ℝ≥0∞) * edist u v := h1
    _ ≤ ((Finset.univ.sup K : NNReal) : ℝ≥0∞) * edist u v := by gcongr

private lemma locallyLipschitz_finset_sum {α ι E : Type*}
    [PseudoEMetricSpace α] [SeminormedAddCommGroup E]
    {s : Finset ι} {g : ι → α → E} (hg : ∀ j ∈ s, LocallyLipschitz (g j)) :
    LocallyLipschitz (fun x ↦ ∑ j ∈ s, g j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using LocallyLipschitz.const (0 : E)
  | insert a s ha ih =>
    have ha' : LocallyLipschitz (g a) := hg a (Finset.mem_insert_self a s)
    have hs' : LocallyLipschitz (fun x ↦ ∑ j ∈ s, g j x) :=
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert ha] using ha'.add hs'

/-- If every internal vector field `f (·, θ i)` and the coupling `h` are locally Lipschitz, then
the induced coupled-cell network vector field `coupledCellField N f h θ` is locally Lipschitz. -/
theorem locallyLipschitz_coupledCellField {n : ℕ} {E Θ : Type*} [SeminormedAddCommGroup E]
    (N : Fin n → Finset (Fin n)) (f : E → Θ → E) (h : E → E → E) (θ : Fin n → Θ)
    (hf : ∀ i, LocallyLipschitz (fun e ↦ f e (θ i)))
    (hh : LocallyLipschitz (fun p : E × E ↦ h p.1 p.2)) :
    LocallyLipschitz (coupledCellField N f h θ) := by
  rw [coupledCellField_def]
  refine locallyLipschitz_pi fun i ↦ ?_
  refine ((hf i).comp (LipschitzWith.eval i).locallyLipschitz).add ?_
  refine locallyLipschitz_finset_sum fun j _ ↦ ?_
  have hpair : LocallyLipschitz (fun x : Fin n → E ↦ (x j, x i)) :=
    (LipschitzWith.eval j).locallyLipschitz.prodMk (LipschitzWith.eval i).locallyLipschitz
  exact hh.comp hpair

/-- If every internal vector field `f (·, θ i)` and the coupling `h` are `C^m` with `1 ≤ m`, then
the induced coupled-cell network vector field `coupledCellField N f h θ` is locally Lipschitz. -/
theorem locallyLipschitz_coupledCellField_of_contDiff {n : ℕ} {E Θ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : WithTop ℕ∞} (hm : 1 ≤ m)
    (N : Fin n → Finset (Fin n)) (f : E → Θ → E) (h : E → E → E) (θ : Fin n → Θ)
    (hf : ∀ i, ContDiff ℝ m (fun e ↦ f e (θ i)))
    (hh : ContDiff ℝ m (fun p : E × E ↦ h p.1 p.2)) :
    LocallyLipschitz (coupledCellField N f h θ) :=
  ((contDiff_coupledCellField N f h θ hf hh).of_le hm).locallyLipschitz

end CoupledCellField

section FixedAndSingularSets

/-- Coordinate characterization of `fixedSubspace` for a subgroup `Γ` of cell permutations
in terms of forward permutation action. -/
theorem mem_fixedSubspace_cellPermRep_iff {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Γ : Subgroup (Equiv.Perm (Fin n))) (K : Subgroup Γ) (x : Fin n → E) :
    x ∈ fixedSubspace ((cellPermRep E n).comp Γ.subtype) K ↔
      ∀ σ ∈ K, ∀ i : Fin n, x (σ.1 i) = x i := by
  rw [mem_fixedSubspace_iff]
  refine forall₂_congr fun σ _ ↦ ?_
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, cellPermRep_eq_self_iff]

/-- Coordinate characterization of `fixedSubspace` for a subgroup `Γ` of cell permutations
in terms of inverse permutation action. -/
theorem mem_fixedSubspace_cellPermRep_inv_iff {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Γ : Subgroup (Equiv.Perm (Fin n))) (K : Subgroup Γ) (x : Fin n → E) :
    x ∈ fixedSubspace ((cellPermRep E n).comp Γ.subtype) K ↔
      ∀ σ ∈ K, ∀ i : Fin n, x (σ.1⁻¹ i) = x i := by
  rw [mem_fixedSubspace_iff]
  refine forall₂_congr fun σ _ ↦ ?_
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, cellPermRep_eq_self_inv_iff]

/-- Coordinate characterization of `fixedSubspaceSet` for a subgroup `Γ` of cell permutations. -/
theorem mem_fixedSubspaceSet_cellPermRep_iff {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Γ : Subgroup (Equiv.Perm (Fin n))) (K : Subgroup Γ) (x : Fin n → E) :
    x ∈ fixedSubspaceSet ((cellPermRep E n).comp Γ.subtype) K ↔
      ∀ σ ∈ K, ∀ i : Fin n, x (σ.1 i) = x i := by
  rw [fixedSubspaceSet_def]
  exact mem_fixedSubspace_cellPermRep_iff Γ K x

/-- Coordinate characterization of `singularSet` for a subgroup `Γ` of cell permutations. -/
theorem mem_singularSet_cellPermRep_iff {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Γ : Subgroup (Equiv.Perm (Fin n))) (K : Subgroup Γ) (x : Fin n → E) :
    x ∈ singularSet ((cellPermRep E n).comp Γ.subtype) K ↔
      (∀ σ ∈ K, ∀ i : Fin n, x (σ.1 i) = x i) ∧ ∃ γ : Γ, γ ∉ K ∧ ∀ i : Fin n, x (γ.1 i) = x i := by
  rw [mem_singularSet_iff]
  refine and_congr (forall₂_congr fun σ _ ↦ ?_) (exists_congr fun γ ↦ and_congr_right fun _ ↦ ?_)
  · rw [MonoidHom.comp_apply, Subgroup.coe_subtype, cellPermRep_eq_self_iff]
  · rw [MonoidHom.comp_apply, Subgroup.coe_subtype, cellPermRep_eq_self_iff]

/-- The real dimension of the coupled-cell phase space `Fin n → E` equals `n * finrank ℝ E`. -/
theorem finrank_cellPermRep_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} :
    Module.finrank ℝ (Fin n → E) = n * Module.finrank ℝ E := by
  rw [Module.finrank, Module.finrank, rank_fun_eq_lift_mul, Cardinal.toNat_mul,
    Cardinal.toNat_natCast, Cardinal.toNat_lift, Fintype.card_fin]

end FixedAndSingularSets

end PaperLib.Dynamics
