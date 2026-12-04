module

public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSum

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Representation Decomposition for Unital $C^*$-Algebras

This module develops the structural representation theory of unital complex $C^*$-algebras on
complex Hilbert spaces: invariant subspaces and subrepresentations, cyclic sets and cyclic
submodules, infinite and finite inflations, intertwiners, unitary equivalence, containment,
disjointness, quasi-equivalence, the intertwiner characterization of disjointness via polar
decomposition, and the Mackey–Lebesgue decomposition theorem for separable representations.

## Main declarations

* `StarAlgHom.IsInvariant`, `StarAlgHom.subrep`, `StarAlgHom.IsCyclicSet`,
  `StarAlgHom.cyclicSubmodule`: invariant subspaces, subrepresentations, cyclic sets, and closed
  cyclic submodules.
* `StarAlgHom.inflation`, `StarAlgHom.finInflation`, `StarAlgHom.finInflation_repEquiv_inflation`:
  $\ell^2$-inflations and finite $\ell^2$-inflations of $\ast$-representations.
* `StarAlgHom.IsRepIntertwiner`, `StarAlgHom.RepEquiv`, `StarAlgHom.RepContained`,
  `StarAlgHom.RepDisjoint`, `StarAlgHom.QuasiEquiv`: bounded intertwiners, unitary equivalence,
  subrepresentation containment, disjointness, and quasi-equivalence.
* `StarAlgHom.repDisjoint_iff_forall_intertwiner_eq_zero`: two $\ast$-representations are
  disjoint if and only if every bounded intertwiner between them vanishes.
* `StarAlgHom.existsUnique_lebesgue_decomp`, `StarAlgHom.lebesgueSubspace`: the Mackey–Lebesgue
  decomposition of a separable $\ast$-representation relative to another representation, together
  with centrality of the associated orthogonal projection and a nontrivial witness.
-/

public section

open scoped ComplexOrder CStarAlgebra InnerProductSpace

namespace StarAlgHom

/-! ### 1. Subrepresentations and Cyclic Sets -/

section Subrepresentations

variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem isClosed_map_subtype {M : Submodule ℂ H}
    (K : Submodule ℂ M) [CompleteSpace K] :
    IsClosed ((K.map M.subtype : Submodule ℂ H) : Set H) := by
  have hrange : (K.map M.subtype : Set H) = Set.range (M.subtypeₗᵢ.comp K.subtypeₗᵢ) := by
    ext x
    simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_range]
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨⟨y, hy⟩, h⟩, fun ⟨y, h⟩ ↦ ⟨y.1, y.2, h⟩⟩
  rw [hrange]
  exact (M.subtypeₗᵢ.comp K.subtypeₗᵢ).isometry.isUniformInducing.isComplete_range.isClosed

/-- A linear subspace $M \subseteq H$ is **$\pi$-invariant** if $\pi(a) x \in M$ for all
$a \in A$ and $x \in M$. -/
def IsInvariant (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (M : Submodule ℂ H) : Prop :=
  π.toNonUnitalStarAlgHom.IsInvariantSubspace M

/-- Definitional unfolding of `StarAlgHom.IsInvariant`. -/
theorem isInvariant_def (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (M : Submodule ℂ H) :
    π.IsInvariant M = π.toNonUnitalStarAlgHom.IsInvariantSubspace M := by rfl

/-- Membership characterization of `StarAlgHom.IsInvariant`. -/
@[simp, grind =] theorem isInvariant_iff {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {M : Submodule ℂ H} :
    π.IsInvariant M ↔ ∀ a : A, ∀ x ∈ M, π a x ∈ M := by rfl

/-- Pointwise application form of `StarAlgHom.IsInvariant`. -/
theorem IsInvariant.apply {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {M : Submodule ℂ H}
    (hM : π.IsInvariant M) (a : A) {x : H} (hx : x ∈ M) : π a x ∈ M :=
  (isInvariant_iff.mp hM) a x hx

/-- The orthogonal complement of a $\pi$-invariant subspace is $\pi$-invariant. -/
theorem IsInvariant.orthogonal {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {M : Submodule ℂ H}
    (hM : π.IsInvariant M) : π.IsInvariant Mᗮ := by
  rw [isInvariant_iff]
  intro a x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  rw [(ContinuousLinearMap.adjoint_inner_left (π a) x y).symm]
  have hstar : (π a).adjoint = π (star a) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  rw [hstar]
  exact hx (π (star a) y) (hM.apply (star a) hy)

/-- The topological closure of a $\pi$-invariant subspace is $\pi$-invariant. -/
theorem IsInvariant.topologicalClosure {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {M : Submodule ℂ H}
    (hM : π.IsInvariant M) : π.IsInvariant M.topologicalClosure := by
  rw [isInvariant_iff]
  intro a x hx
  have hsub : π a '' (M : Set H) ⊆ (M : Set H) := by rintro _ ⟨y, hy, rfl⟩; exact hM.apply a hy
  exact closure_mono hsub (image_closure_subset_closure_image (π a).continuous ⟨x, hx, rfl⟩)

/-- The supremum of any family of $\pi$-invariant subspaces is $\pi$-invariant. -/
theorem IsInvariant.iSup {ι : Type*} {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {N : ι → Submodule ℂ H}
    (hN : ∀ i, π.IsInvariant (N i)) : π.IsInvariant (⨆ i, N i) := by
  rw [isInvariant_iff]
  intro a x hx
  have hmap : (⨆ i, N i).map (π a).toLinearMap ≤ ⨆ i, N i := by
    rw [Submodule.map_iSup]
    refine iSup_le fun i ↦ le_trans ?_ (le_iSup N i)
    rintro _ ⟨y, hy, rfl⟩; exact (hN i).apply a hy
  exact hmap ⟨x, hx, rfl⟩

/-- A subspace $M$ admitting an orthogonal projection is $\pi$-invariant if and only if its
orthogonal projection $P_M$ belongs to the commutant $\pi(A)'$. -/
theorem starProjection_mem_commutant_iff {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {M : Submodule ℂ H}
    [M.HasOrthogonalProjection] :
    M.starProjection ∈ π.toNonUnitalStarAlgHom.commutant ↔ π.IsInvariant M := by
  rw [NonUnitalStarAlgHom.mem_commutant_iff, isInvariant_iff]
  refine ⟨fun h a x hx ↦ ?_, fun h a ↦ ?_⟩
  · exact ((Submodule.isReducing_coe_iff_commute_starProjection (U := M) (A := π a)).mpr
      (h a)).mem_invtSubmodule hx
  · refine (Submodule.isReducing_coe_iff_commute_starProjection (U := M) (A := π a)).mp ?_
    rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
    refine ⟨fun x hx ↦ h a x hx, fun x hx ↦ ?_⟩
    have hstar : (π a).adjoint = π (star a) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    rw [hstar]; exact h (star a) x hx

/-- If $M$ is $\pi$-invariant and admits an orthogonal projection, then $P_M \in \pi(A)'$. -/
theorem IsInvariant.starProjection_mem_commutant {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {M : Submodule ℂ H}
    [M.HasOrthogonalProjection] (hM : π.IsInvariant M) :
    M.starProjection ∈ π.toNonUnitalStarAlgHom.commutant :=
  starProjection_mem_commutant_iff.mpr hM

/-- The subrepresentation of $\pi$ on a complete $\pi$-invariant subspace $M \subseteq H$. -/
noncomputable def subrep (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (M : Submodule ℂ H) [CompleteSpace M]
    (hM : π.IsInvariant M) : A →⋆ₐ[ℂ] (M →L[ℂ] M) where
  toFun a := (π a).restrict (fun _ hx ↦ hM.apply a hx)
  map_one' := by ext x; simp
  map_mul' a b := by ext x; change (π (a * b) x : H) = π a (π b x); simp [map_mul]
  map_zero' := by ext x; simp
  map_add' a b := by ext x; change (π (a + b) x : H) = π a x + π b x; simp [map_add]
  commutes' c := by
    ext x; change (π (algebraMap ℂ A c) x : H) = c • (x : H)
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    have hstar : (π a).adjoint = π (star a) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    change (π (star a)).restrict (fun _ hx ↦ hM.apply (star a) hx) =
      ((π a).restrict (fun _ hx ↦ hM.apply a hx)).adjoint
    rw [ContinuousLinearMap.adjoint_restrict (hA := fun _ hx ↦ hM.apply a hx)
      (hA' := fun _ hx ↦ hstar.symm ▸ hM.apply (star a) hx)]
    ext x; change π (star a) x = (π a).adjoint x; rw [hstar]

/-- Definitional unfolding of `StarAlgHom.subrep`. -/
theorem subrep_def (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (M : Submodule ℂ H) [CompleteSpace M]
    (hM : π.IsInvariant M) (a : A) :
    π.subrep M hM a = (π a).restrict (fun _ hx ↦ hM.apply a hx) := by rfl

/-- Coercion of `StarAlgHom.subrep` applied to a vector in $M$. -/
@[simp, grind =] theorem subrep_apply_coe (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (M : Submodule ℂ H)
    [CompleteSpace M] (hM : π.IsInvariant M) (a : A) (x : M) :
    (π.subrep M hM a x : H) = π a x := by rfl

/-- The orthogonal projection onto a complete $\pi$-invariant subspace intertwines $\pi$ with
`π.subrep M hM`. -/
theorem orthogonalProjectionOnto_comp_eq_subrep (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (M : Submodule ℂ H)
    [CompleteSpace M] (hM : π.IsInvariant M) (a : A) :
    M.orthogonalProjectionOnto.comp (π a) =
      (π.subrep M hM a).comp M.orthogonalProjectionOnto := by
  have hcomm := (NonUnitalStarAlgHom.mem_commutant_iff.mp hM.starProjection_mem_commutant) a
  ext x
  change (M.orthogonalProjectionOnto (π a x) : H) =
    (π.subrep M hM a (M.orthogonalProjectionOnto x) : H)
  rw [subrep_apply_coe, ← Submodule.starProjection_apply, ← Submodule.starProjection_apply]
  exact congrArg (fun T : H →L[ℂ] H ↦ T x) hcomm

/-- A subset $S \subseteq H$ is **cyclic** for $\pi$ if
$\mathrm{span}_{\mathbb{C}}(\bigcup_{a \in A} \pi(a)(S))$ is dense in $H$. -/
def IsCyclicSet (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : Set H) : Prop :=
  Dense (Submodule.span ℂ (⋃ a : A, π a '' S) : Set H)

/-- Definitional unfolding of `StarAlgHom.IsCyclicSet`. -/
theorem isCyclicSet_def (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : Set H) :
    π.IsCyclicSet S = Dense (Submodule.span ℂ (⋃ a : A, π a '' S) : Set H) := by rfl

/-- Characterization of `StarAlgHom.IsCyclicSet`. -/
@[simp, grind =] theorem isCyclicSet_iff {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {S : Set H} :
    π.IsCyclicSet S ↔ Dense (Submodule.span ℂ (⋃ a : A, π a '' S) : Set H) := by rfl

/-- The closed $\pi$-invariant subspace generated by a subset $S \subseteq H$. -/
noncomputable def cyclicSubmodule (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : Set H) : Submodule ℂ H :=
  (Submodule.span ℂ (⋃ a : A, π a '' S)).topologicalClosure

/-- Definitional unfolding of `StarAlgHom.cyclicSubmodule`. -/
theorem cyclicSubmodule_def (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : Set H) :
    π.cyclicSubmodule S = (Submodule.span ℂ (⋃ a : A, π a '' S)).topologicalClosure := by rfl

/-- `π.cyclicSubmodule S` is a closed subspace of $H$. -/
theorem cyclicSubmodule_isClosed (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : Set H) :
    IsClosed (π.cyclicSubmodule S : Set H) := by
  rw [cyclicSubmodule_def]; exact Submodule.isClosed_topologicalClosure _

/-- Every vector in $S$ lies in `π.cyclicSubmodule S`. -/
theorem subset_cyclicSubmodule (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : Set H) :
    S ⊆ (π.cyclicSubmodule S : Set H) := by
  rw [cyclicSubmodule_def]; intro x hx
  exact Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_iUnion.mpr ⟨1, x, hx, by simp⟩))

/-- `π.cyclicSubmodule S` is $\pi$-invariant. -/
theorem cyclicSubmodule_isInvariant (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : Set H) :
    π.IsInvariant (π.cyclicSubmodule S) := by
  rw [cyclicSubmodule_def]
  apply IsInvariant.topologicalClosure
  rw [isInvariant_iff]; intro a x hx
  refine Submodule.span_induction (p := fun y _ ↦ π a y ∈ Submodule.span ℂ (⋃ b : A, π b '' S))
    ?_ (by simp) (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
    (fun c _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hx
  rintro _ ⟨_, ⟨b, rfl⟩, y, hy, rfl⟩
  exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨a * b, y, hy, by simp [map_mul]⟩)

/-- A subset $S \subseteq H$ is cyclic for $\pi$ if and only if the only closed $\pi$-invariant
subspace containing $S$ is $\top$. -/
theorem isCyclicSet_iff_forall_invariant (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : Set H) :
    π.IsCyclicSet S ↔
      ∀ M : Submodule ℂ H, IsClosed (M : Set H) → π.IsInvariant M → S ⊆ (M : Set H) → M = ⊤ := by
  refine ⟨fun hS M hMc hMinv hSM ↦ ?_, fun h ↦ ?_⟩
  · have hspan : Submodule.span ℂ (⋃ a : A, π a '' S) ≤ M := by
      rw [Submodule.span_le]; rintro _ ⟨_, ⟨a, rfl⟩, x, hx, rfl⟩; exact hMinv.apply a (hSM hx)
    rw [eq_top_iff]; intro x _; change x ∈ (M : Set H); rw [← hMc.closure_eq]
    exact closure_mono hspan ((isCyclicSet_iff.mp hS) x)
  · have htop := h (π.cyclicSubmodule S) (π.cyclicSubmodule_isClosed S)
      (π.cyclicSubmodule_isInvariant S) (π.subset_cyclicSubmodule S)
    rw [isCyclicSet_iff, dense_iff_closure_eq]; rw [cyclicSubmodule_def] at htop
    exact congrArg (fun N : Submodule ℂ H ↦ (N : Set H)) htop

/-- The preimage of $S$ in `π.cyclicSubmodule S` is a cyclic set for the subrepresentation on
`π.cyclicSubmodule S`. -/
theorem isCyclicSet_subrep_cyclicSubmodule (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : Set H) :
    have := (π.cyclicSubmodule_isClosed S).completeSpace_coe
    (π.subrep (π.cyclicSubmodule S) (π.cyclicSubmodule_isInvariant S)).IsCyclicSet
      ((Subtype.val : π.cyclicSubmodule S → H) ⁻¹' S) := by
  have := (π.cyclicSubmodule_isClosed S).completeSpace_coe
  rw [isCyclicSet_iff_forall_invariant]
  intro K hKc hKinv hSK
  have : CompleteSpace K := hKc.completeSpace_coe
  let N : Submodule ℂ H := K.map (π.cyclicSubmodule S).subtype
  have hNc : IsClosed (N : Set H) := isClosed_map_subtype K
  have hNinv : π.IsInvariant N := by
    rw [isInvariant_iff]; rintro a _ ⟨x, hx, rfl⟩
    exact ⟨π.subrep (π.cyclicSubmodule S) (π.cyclicSubmodule_isInvariant S) a x,
      hKinv.apply a hx, rfl⟩
  have hSN : S ⊆ (N : Set H) := fun x hx ↦ ⟨⟨x, π.subset_cyclicSubmodule S hx⟩, hSK hx, rfl⟩
  have hle : π.cyclicSubmodule S ≤ N := by
    rw [cyclicSubmodule_def]
    have hspan : Submodule.span ℂ (⋃ a : A, π a '' S) ≤ N := by
      rw [Submodule.span_le]; rintro _ ⟨_, ⟨a, rfl⟩, x, hx, rfl⟩; exact hNinv.apply a (hSN hx)
    intro x hx; change x ∈ (N : Set H); rw [← hNc.closure_eq]; exact closure_mono hspan hx
  rw [eq_top_iff]; intro x _; obtain ⟨y, hy, hyx⟩ := hle x.2; exact (Subtype.ext hyx) ▸ hy

end Subrepresentations

/-! ### 2. Inflations -/

section Inflations

variable {A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The $\ell^2$-inflation (ampliation) of $\pi : A \to \mathcal{B}(H)$ indexed by a type $\iota$,
acting coordinatewise on $\ell^2(\iota, H)$. -/
noncomputable def inflation (ι : Type*) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    A →⋆ₐ[ℂ] (lp (fun _ : ι ↦ H) 2 →L[ℂ] lp (fun _ : ι ↦ H) 2) where
  toFun a := lp.ampliation ι 2 (π a)
  map_one' := by simp [lp.ampliation_one]
  map_mul' a b := by simp [map_mul, lp.ampliation_mul]
  map_zero' := by simp
  map_add' a b := by simp
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one, lp.ampliation_one]
  map_star' a := by rw [map_star, lp.star_ampliation]

/-- Definitional unfolding of `StarAlgHom.inflation`. -/
theorem inflation_def (ι : Type*) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A) :
    π.inflation ι a = lp.ampliation ι 2 (π a) := by rfl

/-- Coordinatewise action of `StarAlgHom.inflation`. -/
@[simp, grind =] theorem inflation_apply (ι : Type*) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A)
    (x : lp (fun _ : ι ↦ H) 2) (i : ι) :
    (π.inflation ι a x) i = π a (x i) := by
  rw [inflation_def]; exact lp.ampliation_apply_apply (π a) x i

private noncomputable def finDiagCLM (k : ℕ) (T : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin k ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ T (x i))
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
    ‖T‖ fun x ↦ by
      change ‖WithLp.toLp 2 (fun i : Fin k ↦ T (x i))‖ ≤ ‖T‖ * ‖x‖
      have hsq : ‖WithLp.toLp 2 (fun i : Fin k ↦ T (x i))‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : ‖T (x i)‖ ≤ ‖T‖ * ‖x i‖ := T.le_opNorm (x i)
        nlinarith [norm_nonneg (T (x i)), norm_nonneg T, norm_nonneg (x i)]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin k ↦ T (x i))),
        mul_nonneg (norm_nonneg T) (norm_nonneg x)]

/-- The finite $\ell^2$-inflation of $\pi : A \to \mathcal{B}(H)$ of multiplicity $k \in \mathbb{N}$
acting coordinatewise on `PiLp 2 (fun _ : Fin k ↦ H)`. -/
noncomputable def finInflation (k : ℕ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    A →⋆ₐ[ℂ] (PiLp 2 (fun _ : Fin k ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H)) where
  toFun a := finDiagCLM k (π a)
  map_one' := by ext x i; simp [finDiagCLM]
  map_mul' a b := by ext x i; simp [finDiagCLM, map_mul]
  map_zero' := by ext x i; simp [finDiagCLM]
  map_add' a b := by ext x i; simp [finDiagCLM, map_add]
  commutes' c := by ext x i; simp [finDiagCLM, Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    change finDiagCLM k (π (star a)) = (finDiagCLM k (π a)).adjoint
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_right ℂ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪π (star a) (y i), x i⟫_ℂ = ⟪y i, π a (x i)⟫_ℂ
    have hstar : (π a).adjoint = π (star a) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    rw [← hstar, ContinuousLinearMap.adjoint_inner_left]

/-- Definitional unfolding of `StarAlgHom.finInflation`. -/
theorem finInflation_def (k : ℕ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A)
    (x : PiLp 2 (fun _ : Fin k ↦ H)) :
    π.finInflation k a x = WithLp.toLp 2 (fun i ↦ π a (x i)) := by rfl

/-- Coordinatewise action of `StarAlgHom.finInflation`. -/
@[simp, grind =] theorem finInflation_apply (k : ℕ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A)
    (x : PiLp 2 (fun _ : Fin k ↦ H)) (i : Fin k) :
    (π.finInflation k a x) i = π a (x i) := by rfl

end Inflations

/-! ### 3. Intertwiners, Equivalence, Containment, Disjointness, and Quasi-Equivalence -/

section Relations

variable {A H H₁ H₂ H₃ : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]

/-- A bounded operator $T : H_1 \to H_2$ is an **intertwiner** from $\pi_1$ to $\pi_2$ if
$T \circ \pi_1(a) = \pi_2(a) \circ T$ for all $a \in A$. -/
def IsRepIntertwiner (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂))
    (T : H₁ →L[ℂ] H₂) : Prop :=
  ∀ a : A, T.comp (π₁ a) = (π₂ a).comp T

/-- Definitional unfolding of `StarAlgHom.IsRepIntertwiner`. -/
theorem isRepIntertwiner_def (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂))
    (T : H₁ →L[ℂ] H₂) :
    IsRepIntertwiner π₁ π₂ T = ∀ a : A, T.comp (π₁ a) = (π₂ a).comp T := by rfl

/-- Characterization of `StarAlgHom.IsRepIntertwiner`. -/
@[simp, grind =] theorem isRepIntertwiner_iff {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} {T : H₁ →L[ℂ] H₂} :
    IsRepIntertwiner π₁ π₂ T ↔ ∀ a : A, T.comp (π₁ a) = (π₂ a).comp T := by rfl

/-- Pointwise intertwining identity. -/
theorem IsRepIntertwiner.apply {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {T : H₁ →L[ℂ] H₂} (hT : IsRepIntertwiner π₁ π₂ T) (a : A) (x : H₁) :
    T (π₁ a x) = π₂ a (T x) :=
  congrArg (fun S : H₁ →L[ℂ] H₂ ↦ S x) ((isRepIntertwiner_iff.mp hT) a)

/-- Self-intertwiners of $\pi$ are precisely the elements of the commutant $\pi(A)'$. -/
theorem isRepIntertwiner_self_iff_mem_commutant {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {T : H →L[ℂ] H} :
    IsRepIntertwiner π π T ↔ T ∈ π.toNonUnitalStarAlgHom.commutant := by
  rw [isRepIntertwiner_iff, NonUnitalStarAlgHom.mem_commutant_iff]; rfl

/-- The zero operator intertwines any two representations. -/
theorem isRepIntertwiner_zero (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsRepIntertwiner π₁ π₂ 0 := by rw [isRepIntertwiner_iff]; intro a; simp

/-- The sum of two intertwiners is an intertwiner. -/
theorem IsRepIntertwiner.add {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {S T : H₁ →L[ℂ] H₂} (hS : IsRepIntertwiner π₁ π₂ S) (hT : IsRepIntertwiner π₁ π₂ T) :
    IsRepIntertwiner π₁ π₂ (S + T) := by
  rw [isRepIntertwiner_iff] at hS hT ⊢
  intro a; rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hS a, hT a]

/-- A scalar multiple of an intertwiner is an intertwiner. -/
theorem IsRepIntertwiner.smul {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {T : H₁ →L[ℂ] H₂} (c : ℂ) (hT : IsRepIntertwiner π₁ π₂ T) :
    IsRepIntertwiner π₁ π₂ (c • T) := by
  rw [isRepIntertwiner_iff] at hT ⊢
  intro a; rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hT a]

/-- The negation of an intertwiner is an intertwiner. -/
theorem IsRepIntertwiner.neg {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {T : H₁ →L[ℂ] H₂} (hT : IsRepIntertwiner π₁ π₂ T) :
    IsRepIntertwiner π₁ π₂ (-T) := by simpa using hT.smul (-1 : ℂ)

/-- The difference of two intertwiners is an intertwiner. -/
theorem IsRepIntertwiner.sub {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {S T : H₁ →L[ℂ] H₂} (hS : IsRepIntertwiner π₁ π₂ S) (hT : IsRepIntertwiner π₁ π₂ T) :
    IsRepIntertwiner π₁ π₂ (S - T) := by rw [sub_eq_add_neg]; exact hS.add hT.neg

/-- The composition of two intertwiners is an intertwiner. -/
theorem IsRepIntertwiner.comp {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {π₃ : A →⋆ₐ[ℂ] (H₃ →L[ℂ] H₃)} {T : H₂ →L[ℂ] H₃} {S : H₁ →L[ℂ] H₂}
    (hT : IsRepIntertwiner π₂ π₃ T) (hS : IsRepIntertwiner π₁ π₂ S) :
    IsRepIntertwiner π₁ π₃ (T.comp S) := by
  rw [isRepIntertwiner_iff] at hT hS ⊢
  intro a
  rw [ContinuousLinearMap.comp_assoc, hS a, ← ContinuousLinearMap.comp_assoc, hT a,
    ContinuousLinearMap.comp_assoc]

/-- The Hilbert-space adjoint of an intertwiner is an intertwiner in the reverse direction. -/
theorem IsRepIntertwiner.adjoint {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {T : H₁ →L[ℂ] H₂} (hT : IsRepIntertwiner π₁ π₂ T) :
    IsRepIntertwiner π₂ π₁ T.adjoint := by
  rw [isRepIntertwiner_iff] at hT ⊢
  intro a
  have h1 : (π₁ (star a)).adjoint = π₁ a := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_star]
  have h2 : (π₂ (star a)).adjoint = π₂ a := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_star]
  have hst := congrArg ContinuousLinearMap.adjoint (hT (star a))
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, h1, h2] at hst
  exact hst.symm

/-- If $T \in \pi(A)'$, then `CFC.sqrt T` lies in $\pi(A)'$. -/
theorem cfc_sqrt_mem_commutant {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {T : H →L[ℂ] H}
    (hT : T ∈ π.toNonUnitalStarAlgHom.commutant) :
    CFC.sqrt T ∈ π.toNonUnitalStarAlgHom.commutant := by
  rw [NonUnitalStarAlgHom.mem_commutant_iff] at hT ⊢
  intro a; rw [CFC.sqrt_eq_cfc]; exact (Commute.cfc_nnreal (hT a) NNReal.sqrt).eq

/-- If $T$ is a self-intertwiner of $\pi$, then `CFC.sqrt T` is a self-intertwiner of $\pi$. -/
theorem IsRepIntertwiner.cfc_sqrt {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {T : H →L[ℂ] H}
    (hT : IsRepIntertwiner π π T) : IsRepIntertwiner π π (CFC.sqrt T) :=
  isRepIntertwiner_self_iff_mem_commutant.mpr
    (cfc_sqrt_mem_commutant (isRepIntertwiner_self_iff_mem_commutant.mp hT))

/-- The range of an intertwiner from $\pi_1$ to $\pi_2$ is $\pi_2$-invariant. -/
theorem IsRepIntertwiner.isInvariant_range {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} {T : H₁ →L[ℂ] H₂} (hT : IsRepIntertwiner π₁ π₂ T) :
    π₂.IsInvariant T.range := by
  rw [isInvariant_iff]; rintro a _ ⟨x, rfl⟩; exact ⟨π₁ a x, hT.apply a x⟩

/-- The kernel of an intertwiner from $\pi_1$ to $\pi_2$ is $\pi_1$-invariant. -/
theorem IsRepIntertwiner.isInvariant_ker {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} {T : H₁ →L[ℂ] H₂} (hT : IsRepIntertwiner π₁ π₂ T) :
    π₁.IsInvariant T.ker := by
  rw [isInvariant_iff]; intro a x hx; change T (π₁ a x) = 0
  rw [hT.apply a x, show T x = 0 from hx, map_zero]

/-- Two $\ast$-representations are **unitarily equivalent** if there exists a unitary intertwiner
$U : H_1 \simeq_{\mathrm{li}} H_2$. -/
def RepEquiv (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ a : A, ∀ x : H₁, U (π₁ a x) = π₂ a (U x)

/-- Definitional unfolding of `StarAlgHom.RepEquiv`. -/
theorem repEquiv_def (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    RepEquiv π₁ π₂ = ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ a : A, ∀ x : H₁, U (π₁ a x) = π₂ a (U x) := by rfl

/-- Characterization of `StarAlgHom.RepEquiv`. -/
@[simp, grind =] theorem repEquiv_iff {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} :
    RepEquiv π₁ π₂ ↔ ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ a : A, ∀ x : H₁, U (π₁ a x) = π₂ a (U x) := by rfl

/-- Unitary equivalence of representations is reflexive. -/
theorem RepEquiv.refl (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : RepEquiv π π :=
  ⟨LinearIsometryEquiv.refl ℂ H, fun _ _ ↦ rfl⟩

/-- Unitary equivalence of representations is symmetric. -/
theorem RepEquiv.symm {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (h : RepEquiv π₁ π₂) : RepEquiv π₂ π₁ := by
  obtain ⟨U, hU⟩ := h
  refine ⟨U.symm, fun a y ↦ U.injective ?_⟩
  rw [U.apply_symm_apply, hU a (U.symm y), U.apply_symm_apply]

/-- Unitary equivalence of representations is transitive. -/
theorem RepEquiv.trans {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {π₃ : A →⋆ₐ[ℂ] (H₃ →L[ℂ] H₃)} (h₁₂ : RepEquiv π₁ π₂) (h₂₃ : RepEquiv π₂ π₃) :
    RepEquiv π₁ π₃ := by
  obtain ⟨U, hU⟩ := h₁₂; obtain ⟨V, hV⟩ := h₂₃
  exact ⟨U.trans V, fun a x ↦ by simp [hU a x, hV a (U x)]⟩

/-- Unitary equivalence is preserved by $\ell^2$-inflation. -/
theorem RepEquiv.inflation (ι : Type*) {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} (h : RepEquiv π₁ π₂) :
    RepEquiv (π₁.inflation ι) (π₂.inflation ι) := by
  obtain ⟨U, hU⟩ := h
  let f := lp.ampliation ι 2 U.toLinearIsometry.toContinuousLinearMap
  let g := lp.ampliation ι 2 U.symm.toLinearIsometry.toContinuousLinearMap
  have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : (‖f x‖ ^ 2 : ℝ) = RCLike.re ⟪f x, f x⟫_ℂ := (inner_self_eq_norm_sq _).symm
      have h2 : (‖x‖ ^ 2 : ℝ) = RCLike.re ⟪x, x⟫_ℂ := (inner_self_eq_norm_sq _).symm
      rw [h1, h2, lp.inner_eq_tsum, lp.inner_eq_tsum]
      congr 1; refine tsum_congr fun i ↦ ?_
      rw [show (f x) i = U (x i) from lp.ampliation_apply_apply _ x i]
      exact U.inner_map_map (x i) (x i)
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  let Φ : lp (fun _ : ι ↦ H₁) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ H₂) 2 :=
    { toFun := f, invFun := g,
      left_inv := fun x ↦ by ext i; simp [f, g, lp.ampliation_apply_apply],
      right_inv := fun y ↦ by ext i; simp [f, g, lp.ampliation_apply_apply],
      map_add' := f.map_add, map_smul' := f.map_smul, norm_map' := hnorm }
  refine ⟨Φ, fun a x ↦ ?_⟩
  ext i; simp only [inflation_apply]
  change (f (π₁.inflation ι a x)) i = π₂ a ((f x) i)
  rw [lp.ampliation_apply_apply, lp.ampliation_apply_apply, inflation_apply]
  exact hU a (x i)

/-- The finite inflation `π.finInflation k` is unitarily equivalent to `π.inflation (Fin k)`. -/
theorem finInflation_repEquiv_inflation (k : ℕ) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    RepEquiv (π.finInflation k) (π.inflation (Fin k)) := by
  let U : PiLp 2 (fun _ : Fin k ↦ H) ≃ₗᵢ[ℂ] lp (fun _ : Fin k ↦ H) 2 :=
    { toFun := fun x ↦ ⟨WithLp.ofLp x, memℓp_gen (Summable.of_finite)⟩
      invFun := fun y ↦ WithLp.toLp 2 (y : Fin k → H)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ by ext i; rfl
      map_add' := fun _ _ ↦ by ext i; rfl, map_smul' := fun _ _ ↦ by ext i; rfl
      norm_map' := fun x ↦ by
        let y : lp (fun _ : Fin k ↦ H) 2 := ⟨WithLp.ofLp x, memℓp_gen (Summable.of_finite)⟩
        change ‖y‖ = ‖x‖
        have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
          have h1 : (‖y‖ ^ 2 : ℝ) = RCLike.re ⟪y, y⟫_ℂ := (inner_self_eq_norm_sq y).symm
          have h2 : (‖x‖ ^ 2 : ℝ) = RCLike.re ⟪x, x⟫_ℂ := (inner_self_eq_norm_sq x).symm
          rw [h1, h2, lp.inner_eq_tsum, tsum_fintype, PiLp.inner_apply]
        nlinarith [norm_nonneg x, norm_nonneg y] }
  refine ⟨U, fun a x ↦ ?_⟩
  ext i
  change (π.finInflation k a x) i = (π.inflation (Fin k) a (U x)) i
  rw [finInflation_apply, inflation_apply]; rfl

private noncomputable def lpSingleLI {ι : Type*} (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DecidableEq ι] (i : ι) :
    E →ₗᵢ[ℂ] lp (fun _ : ι ↦ E) 2 where
  toFun x := lp.single (E := fun _ : ι ↦ E) 2 i x
  map_add' x y := by
    ext j
    simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext j
    simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' x := by
    change ‖lp.single (E := fun _ : ι ↦ E) 2 i x‖ = ‖x‖
    have hsq : ‖lp.single (E := fun _ : ι ↦ E) 2 i x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : (‖lp.single (E := fun _ : ι ↦ E) 2 i x‖ ^ 2 : ℝ) =
          RCLike.re ⟪lp.single (E := fun _ : ι ↦ E) 2 i x,
            lp.single (E := fun _ : ι ↦ E) 2 i x⟫_ℂ := (inner_self_eq_norm_sq _).symm
      have h2 : (‖x‖ ^ 2 : ℝ) = RCLike.re ⟪x, x⟫_ℂ := (inner_self_eq_norm_sq x).symm
      rw [h1, h2, lp.inner_single_left, lp.single_apply, Pi.single_eq_same]
    nlinarith [norm_nonneg (lp.single (E := fun _ : ι ↦ E) 2 i x), norm_nonneg x]

private theorem orthogonalFamily_lpSingleLI_comp {ι κ : Type*} (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DecidableEq κ] (f : ι ↪ κ) :
    OrthogonalFamily ℂ (fun _ : ι ↦ E) (fun i ↦ lpSingleLI E (f i)) := by
  intro i j hij x y
  change ⟪lp.single (E := fun _ : κ ↦ E) 2 (f i) x,
    lp.single (E := fun _ : κ ↦ E) 2 (f j) y⟫_ℂ = 0
  rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
  have hne : f i ≠ f j := fun h ↦ hij (f.injective h)
  simp [hne]

/-- A representation $\pi_1$ is **contained** in $\pi_2$ if $\pi_1$ is unitarily equivalent to a
subrepresentation of $\pi_2$ on some complete $\pi_2$-invariant subspace. -/
def RepContained (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∃ (M : Submodule ℂ H₂) (_ : CompleteSpace M) (hM : π₂.IsInvariant M),
    RepEquiv π₁ (π₂.subrep M hM)

/-- Definitional unfolding of `StarAlgHom.RepContained`. -/
theorem repContained_def (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    RepContained π₁ π₂ =
      ∃ (M : Submodule ℂ H₂) (_ : CompleteSpace M) (hM : π₂.IsInvariant M),
        RepEquiv π₁ (π₂.subrep M hM) := by rfl

/-- Characterization of `StarAlgHom.RepContained`. -/
@[simp, grind =] theorem repContained_iff {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} :
    RepContained π₁ π₂ ↔
      ∃ (M : Submodule ℂ H₂) (_ : CompleteSpace M) (hM : π₂.IsInvariant M),
        RepEquiv π₁ (π₂.subrep M hM) := by rfl

/-- A representation $\pi_1$ is contained in $\pi_2$ if and only if there exists an intertwining
linear isometry $V : H_1 \to_{\mathrm{li}} H_2$. -/
theorem repContained_iff_exists_linearIsometry {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} :
    RepContained π₁ π₂ ↔
      ∃ V : H₁ →ₗᵢ[ℂ] H₂, ∀ a : A, ∀ x : H₁, V (π₁ a x) = π₂ a (V x) := by
  constructor
  · rintro ⟨M, _, hM, U, hU⟩
    refine ⟨M.subtypeₗᵢ.comp U.toLinearIsometry, fun a x ↦ ?_⟩
    change (U (π₁ a x) : H₂) = π₂ a (U x); rw [hU a x, subrep_apply_coe]
  · rintro ⟨V, hV⟩
    let M : Submodule ℂ H₂ := LinearMap.range V.toLinearMap
    have hMc : IsClosed (M : Set H₂) := V.isometry.isUniformInducing.isComplete_range.isClosed
    have hMcomp : CompleteSpace M := hMc.completeSpace_coe
    have hMinv : π₂.IsInvariant M := by
      rw [isInvariant_iff]; rintro a _ ⟨x, rfl⟩; exact ⟨π₁ a x, hV a x⟩
    let U : H₁ ≃ₗᵢ[ℂ] M :=
      { LinearEquiv.ofInjective V.toLinearMap V.injective with norm_map' := V.norm_map }
    refine ⟨M, hMcomp, hMinv, U, fun a x ↦ Subtype.ext ?_⟩
    rw [subrep_apply_coe]; exact hV a x

/-- Containment of representations is reflexive. -/
theorem RepContained.refl (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : RepContained π π :=
  repContained_iff_exists_linearIsometry.mpr ⟨LinearIsometry.id, fun _ _ ↦ rfl⟩

/-- Containment of representations is transitive. -/
theorem RepContained.trans {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {π₃ : A →⋆ₐ[ℂ] (H₃ →L[ℂ] H₃)} (h₁₂ : RepContained π₁ π₂) (h₂₃ : RepContained π₂ π₃) :
    RepContained π₁ π₃ := by
  obtain ⟨V₁, hV₁⟩ := repContained_iff_exists_linearIsometry.mp h₁₂
  obtain ⟨V₂, hV₂⟩ := repContained_iff_exists_linearIsometry.mp h₂₃
  exact repContained_iff_exists_linearIsometry.mpr
    ⟨V₂.comp V₁, fun a x ↦ by simp [hV₁ a x, hV₂ a (V₁ x)]⟩

/-- Unitarily equivalent representations are mutually contained. -/
theorem RepContained.of_repEquiv {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (h : RepEquiv π₁ π₂) : RepContained π₁ π₂ := by
  obtain ⟨U, hU⟩ := h; exact repContained_iff_exists_linearIsometry.mpr ⟨U.toLinearIsometry, hU⟩

/-- Every subrepresentation of $\pi$ is contained in $\pi$. -/
theorem subrep_repContained (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (M : Submodule ℂ H) [CompleteSpace M]
    (hM : π.IsInvariant M) : RepContained (π.subrep M hM) π :=
  repContained_iff_exists_linearIsometry.mpr ⟨M.subtypeₗᵢ, fun _ _ ↦ rfl⟩

/-- For any nonempty index type $\iota$, $\pi$ is contained in `π.inflation ι`. -/
theorem repContained_inflation_of_nonempty (ι : Type*) [Nonempty ι]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : RepContained π (π.inflation ι) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine repContained_iff_exists_linearIsometry.mpr ⟨lpSingleLI H i₀, fun a x ↦ ?_⟩
  ext j
  change (lp.single (E := fun _ : ι ↦ H) 2 i₀ (π a x)) j =
    (π.inflation ι a (lp.single (E := fun _ : ι ↦ H) 2 i₀ x)) j
  rw [inflation_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

/-- Containment of representations is preserved by $\ell^2$-inflation. -/
theorem RepContained.inflation (ι : Type*) {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} (h : RepContained π₁ π₂) :
    RepContained (π₁.inflation ι) (π₂.inflation ι) := by
  obtain ⟨V, hV⟩ := repContained_iff_exists_linearIsometry.mp h
  let f := lp.ampliation ι 2 V.toContinuousLinearMap
  have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : (‖f x‖ ^ 2 : ℝ) = RCLike.re ⟪f x, f x⟫_ℂ := (inner_self_eq_norm_sq _).symm
      have h2 : (‖x‖ ^ 2 : ℝ) = RCLike.re ⟪x, x⟫_ℂ := (inner_self_eq_norm_sq _).symm
      rw [h1, h2, lp.inner_eq_tsum, lp.inner_eq_tsum]
      congr 1; refine tsum_congr fun i ↦ ?_
      rw [show (f x) i = V (x i) from lp.ampliation_apply_apply _ x i]
      exact V.inner_map_map (x i) (x i)
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  let W : lp (fun _ : ι ↦ H₁) 2 →ₗᵢ[ℂ] lp (fun _ : ι ↦ H₂) 2 :=
    { toLinearMap := f.toLinearMap, norm_map' := hnorm }
  refine repContained_iff_exists_linearIsometry.mpr ⟨W, fun a x ↦ ?_⟩
  ext i
  change (f (π₁.inflation ι a x)) i = (π₂.inflation ι a (f x)) i
  rw [inflation_apply, lp.ampliation_apply_apply, lp.ampliation_apply_apply, inflation_apply]
  exact hV a (x i)

/-- Reindexing an $\ell^2$-inflation along an injection gives containment. -/
theorem inflation_repContained_of_embedding {ι₁ ι₂ : Type*} (f : ι₁ ↪ ι₂)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    RepContained (π.inflation ι₁) (π.inflation ι₂) := by
  classical
  have hO := orthogonalFamily_lpSingleLI_comp H f
  refine repContained_iff_exists_linearIsometry.mpr ⟨hO.linearIsometry, fun a x ↦ ?_⟩
  have h1 := hO.hasSum_linearIsometry (π.inflation ι₁ a x)
  have h2 := (hO.hasSum_linearIsometry x).map (π.inflation ι₂ a).toLinearMap
    (π.inflation ι₂ a).continuous
  have heq : (fun i ↦ lpSingleLI H (f i) (π.inflation ι₁ a x i)) =
      (fun i ↦ π.inflation ι₂ a (lpSingleLI H (f i) (x i))) := by
    funext i; ext j
    rw [inflation_apply, inflation_apply]
    change (lp.single (E := fun _ : ι₂ ↦ H) 2 (f i) (π a (x i))) j =
      π a ((lp.single (E := fun _ : ι₂ ↦ H) 2 (f i) (x i)) j)
    rw [lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [heq] at h1; exact h1.unique h2

/-- Iterated $\ell^2$-inflation `((π.inflation ℕ).inflation ℕ)` is contained in `π.inflation ℕ`. -/
theorem inflation_inflation_nat_repContained (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    RepContained ((π.inflation ℕ).inflation ℕ) (π.inflation ℕ) := by
  classical
  let e : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
  let emb (n : ℕ) : ℕ ↪ ℕ := ⟨fun m ↦ e (n, m), fun m₁ m₂ h ↦ by simpa using e.injective h⟩
  let V (n : ℕ) : lp (fun _ : ℕ ↦ H) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ H) 2 :=
    (orthogonalFamily_lpSingleLI_comp H (emb n)).linearIsometry
  have hV_coord : ∀ n (y : lp (fun _ : ℕ ↦ H) 2) k,
      (V n y) k = if (e.symm k).1 = n then y (e.symm k).2 else 0 := by
    intro n y k
    have heval := ((orthogonalFamily_lpSingleLI_comp H (emb n)).hasSum_linearIsometry y).map
      (lp.evalCLM ℂ (fun _ : ℕ ↦ H) 2 k).toLinearMap
      (lp.evalCLM ℂ (fun _ : ℕ ↦ H) 2 k).continuous
    have hterm : (fun m ↦ lp.evalCLM ℂ (fun _ : ℕ ↦ H) 2 k (lpSingleLI H (emb n m) (y m))) =
        (fun m ↦ if k = e (n, m) then y m else 0) := by
      funext m
      change (lp.single (E := fun _ : ℕ ↦ H) 2 (e (n, m)) (y m)) k =
        if k = e (n, m) then y m else 0
      rw [lp.single_apply, Pi.single_apply]
    change HasSum (fun m ↦ lp.evalCLM ℂ (fun _ : ℕ ↦ H) 2 k (lpSingleLI H (emb n m) (y m)))
      ((V n y) k) at heval
    rw [hterm] at heval
    by_cases hkn : (e.symm k).1 = n
    · have htsum : HasSum (fun m ↦ if k = e (n, m) then y m else 0) (y (e.symm k).2) := by
        convert hasSum_ite_eq (e.symm k).2 (y (e.symm k).2) using 1
        ext m
        have hiff : k = e (n, m) ↔ m = (e.symm k).2 := by
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · exact congrArg Prod.snd (show (n, m) = e.symm k by rw [h, e.symm_apply_apply])
          · rw [h, ← hkn, Prod.mk.eta, e.apply_symm_apply]
        simp only [hiff]
        split_ifs with hm
        · rw [hm]
        · rfl
      simp [hkn, heval.unique htsum]
    · have hzero : (fun m ↦ if k = e (n, m) then y m else 0) = 0 := by
        ext m
        have hne : k ≠ e (n, m) := fun h ↦
          hkn (congrArg Prod.fst (show (n, m) = e.symm k by rw [h, e.symm_apply_apply])).symm
        simp [hne]
      rw [hzero] at heval
      simp [hkn, heval.unique hasSum_zero]
  have hO : OrthogonalFamily ℂ (fun _ : ℕ ↦ lp (fun _ : ℕ ↦ H) 2) V := by
    intro n₁ n₂ hne y₁ y₂
    rw [lp.inner_eq_tsum]
    have hzero : ∀ k, ⟪(V n₁ y₁) k, (V n₂ y₂) k⟫_ℂ = 0 := fun k ↦ by
      rw [hV_coord n₁, hV_coord n₂]
      split_ifs with h1 h2
      · exfalso; exact hne (h1.symm.trans h2)
      · simp
      · simp
      · simp
    simp [hzero]
  have hV_int : ∀ n a y, V n (π.inflation ℕ a y) = π.inflation ℕ a (V n y) := fun n a y ↦ by
    ext k; rw [inflation_apply, hV_coord n, hV_coord n]; split_ifs <;> simp
  refine repContained_iff_exists_linearIsometry.mpr ⟨hO.linearIsometry, fun a x ↦ ?_⟩
  have h1 := hO.hasSum_linearIsometry ((π.inflation ℕ).inflation ℕ a x)
  have h2 := (hO.hasSum_linearIsometry x).map (π.inflation ℕ a).toLinearMap
    (π.inflation ℕ a).continuous
  have heq : (fun n ↦ V n (((π.inflation ℕ).inflation ℕ a x) n)) =
      (fun n ↦ π.inflation ℕ a (V n (x n))) := by
    funext n; rw [inflation_apply, hV_int n]
  rw [heq] at h1; exact h1.unique h2

/-- Two $\ast$-representations are **disjoint** if no nonzero subrepresentation of $\pi_1$ is
unitarily equivalent to a subrepresentation of $\pi_2$. -/
def RepDisjoint (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∀ (M₁ : Submodule ℂ H₁) [CompleteSpace M₁] (hM₁ : π₁.IsInvariant M₁)
    (M₂ : Submodule ℂ H₂) [CompleteSpace M₂] (hM₂ : π₂.IsInvariant M₂),
    RepEquiv (π₁.subrep M₁ hM₁) (π₂.subrep M₂ hM₂) → M₁ = ⊥

/-- Definitional unfolding of `StarAlgHom.RepDisjoint`. -/
theorem repDisjoint_def (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    RepDisjoint π₁ π₂ =
      ∀ (M₁ : Submodule ℂ H₁) [CompleteSpace M₁] (hM₁ : π₁.IsInvariant M₁)
        (M₂ : Submodule ℂ H₂) [CompleteSpace M₂] (hM₂ : π₂.IsInvariant M₂),
        RepEquiv (π₁.subrep M₁ hM₁) (π₂.subrep M₂ hM₂) → M₁ = ⊥ := by rfl

/-- Characterization of `StarAlgHom.RepDisjoint`. -/
@[simp, grind =] theorem repDisjoint_iff {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} :
    RepDisjoint π₁ π₂ ↔
      ∀ (M₁ : Submodule ℂ H₁) [CompleteSpace M₁] (hM₁ : π₁.IsInvariant M₁)
        (M₂ : Submodule ℂ H₂) [CompleteSpace M₂] (hM₂ : π₂.IsInvariant M₂),
        RepEquiv (π₁.subrep M₁ hM₁) (π₂.subrep M₂ hM₂) → M₁ = ⊥ := by rfl

/-- Two $\ast$-representations are **quasi-equivalent** (in the countable-inflation sense) if
$\pi_1$ is contained in $\pi_2^{(\mathbb{N})}$ and $\pi_2$ is contained in
$\pi_1^{(\mathbb{N})}$. -/
def QuasiEquiv (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  RepContained π₁ (π₂.inflation ℕ) ∧ RepContained π₂ (π₁.inflation ℕ)

/-- Definitional unfolding of `StarAlgHom.QuasiEquiv`. -/
theorem quasiEquiv_def (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    QuasiEquiv π₁ π₂ =
      (RepContained π₁ (π₂.inflation ℕ) ∧ RepContained π₂ (π₁.inflation ℕ)) := by rfl

/-- Characterization of `StarAlgHom.QuasiEquiv`. -/
@[simp, grind =] theorem quasiEquiv_iff {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} :
    QuasiEquiv π₁ π₂ ↔
      RepContained π₁ (π₂.inflation ℕ) ∧ RepContained π₂ (π₁.inflation ℕ) := by rfl

/-- Quasi-equivalence of representations is reflexive. -/
theorem QuasiEquiv.refl (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : QuasiEquiv π π :=
  ⟨repContained_inflation_of_nonempty ℕ π, repContained_inflation_of_nonempty ℕ π⟩

/-- Quasi-equivalence of representations is symmetric. -/
theorem QuasiEquiv.symm {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (h : QuasiEquiv π₁ π₂) : QuasiEquiv π₂ π₁ := ⟨h.2, h.1⟩

/-- Quasi-equivalence of representations is transitive. -/
theorem QuasiEquiv.trans {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {π₃ : A →⋆ₐ[ℂ] (H₃ →L[ℂ] H₃)} (h₁₂ : QuasiEquiv π₁ π₂) (h₂₃ : QuasiEquiv π₂ π₃) :
    QuasiEquiv π₁ π₃ :=
  ⟨h₁₂.1.trans ((h₂₃.1.inflation ℕ).trans (inflation_inflation_nat_repContained π₃)),
   h₂₃.2.trans ((h₁₂.2.inflation ℕ).trans (inflation_inflation_nat_repContained π₁))⟩

end Relations

/-! ### 4. Intertwiner Characterization of Disjointness -/

section Disjointness

variable {A H₁ H₂ H₃ : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]

private theorem nonneg_adjoint_comp_self (T : H₁ →L[ℂ] H₂) :
    (0 : H₁ →L[ℂ] H₁) ≤ T.adjoint.comp T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪T.adjoint (T x), y⟫_ℂ = ⟪x, T.adjoint (T y)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  · change 0 ≤ RCLike.re ⟪T.adjoint (T x), x⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]; positivity

/-- Two $\ast$-representations $\pi_1, \pi_2$ are disjoint if and only if every bounded
intertwiner $T : H_1 \to H_2$ between them is zero. -/
theorem repDisjoint_iff_forall_intertwiner_eq_zero {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} :
    RepDisjoint π₁ π₂ ↔ ∀ T : H₁ →L[ℂ] H₂, IsRepIntertwiner π₁ π₂ T → T = 0 := by
  constructor
  · intro hdisj T hT
    let S : H₁ →L[ℂ] H₁ := T.adjoint.comp T
    have hS_nonneg : 0 ≤ S := nonneg_adjoint_comp_self T
    let P : H₁ →L[ℂ] H₁ := CFC.sqrt S
    have hP_sa : IsSelfAdjoint P := (CFC.sqrt_nonneg S).isSelfAdjoint
    have hP_sq : P * P = S := CFC.sqrt_mul_sqrt_self S hS_nonneg
    have hP_int : IsRepIntertwiner π₁ π₁ P := (hT.adjoint.comp hT).cfc_sqrt
    have hnorm : ∀ x : H₁, ‖P x‖ = ‖T x‖ := fun x ↦ by
      have hsq : ‖P x‖ ^ 2 = ‖T x‖ ^ 2 := by
        have h1 : (‖P x‖ ^ 2 : ℝ) = RCLike.re ⟪P x, P x⟫_ℂ := (inner_self_eq_norm_sq _).symm
        have h2 : (‖T x‖ ^ 2 : ℝ) = RCLike.re ⟪T x, T x⟫_ℂ := (inner_self_eq_norm_sq _).symm
        have hPa : P.adjoint = P := by rw [← ContinuousLinearMap.star_eq_adjoint]; exact hP_sa
        have hinner : ⟪P x, P x⟫_ℂ = ⟪T x, T x⟫_ℂ := by
          calc ⟪P x, P x⟫_ℂ
              = ⟪P.adjoint (P x), x⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left P x (P x)).symm
            _ = ⟪(P * P) x, x⟫_ℂ := by rw [hPa]; rfl
            _ = ⟪T.adjoint (T x), x⟫_ℂ := by rw [hP_sq]; rfl
            _ = ⟪T x, T x⟫_ℂ := ContinuousLinearMap.adjoint_inner_left T x (T x)
        rw [h1, h2, hinner]
      nlinarith [norm_nonneg (P x), norm_nonneg (T x)]
    let M₁ : Submodule ℂ H₁ := P.range.topologicalClosure
    let M₂ : Submodule ℂ H₂ := T.range.topologicalClosure
    have hM₁_comp : CompleteSpace M₁ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hM₂_comp : CompleteSpace M₂ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hM₁_inv : π₁.IsInvariant M₁ := hP_int.isInvariant_range.topologicalClosure
    have hM₂_inv : π₂.IsInvariant M₂ := hT.isInvariant_range.topologicalClosure
    have hwd : ∀ x₁ x₂ : H₁, P x₁ = P x₂ → T x₁ = T x₂ := fun x₁ x₂ h ↦ by
      have h0 : ‖T (x₁ - x₂)‖ = 0 := by rw [← hnorm, map_sub, h, sub_self, norm_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa [map_sub] using h0))
    let f₀ : P.range → M₂ := fun y ↦ ⟨T y.2.choose, Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩
    have hf₀_apply : ∀ x : H₁, f₀ ⟨P x, ⟨x, rfl⟩⟩ =
        ⟨T x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩ := fun x ↦
      Subtype.ext (hwd _ x (Exists.choose_spec (⟨x, rfl⟩ : P x ∈ P.range)))
    let V₀ : P.range →ₗᵢ[ℂ] M₂ :=
      { toFun := f₀
        map_add' := fun y₁ y₂ ↦ by
          obtain ⟨x₁, hx₁⟩ := LinearMap.mem_range.mp y₁.2
          obtain ⟨x₂, hx₂⟩ := LinearMap.mem_range.mp y₂.2
          have hy₁ : y₁ = ⟨P x₁, ⟨x₁, rfl⟩⟩ := Subtype.ext hx₁.symm
          have hy₂ : y₂ = ⟨P x₂, ⟨x₂, rfl⟩⟩ := Subtype.ext hx₂.symm
          have hy₁₂ : y₁ + y₂ = ⟨P (x₁ + x₂), ⟨x₁ + x₂, rfl⟩⟩ :=
            Subtype.ext (by simp [hy₁, hy₂, map_add])
          rw [hy₁₂, hy₁, hy₂, hf₀_apply, hf₀_apply, hf₀_apply]
          exact Subtype.ext (by simp [map_add])
        map_smul' := fun c y ↦ by
          obtain ⟨x, hx⟩ := LinearMap.mem_range.mp y.2
          have hy : y = ⟨P x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
          have hcy : c • y = ⟨P (c • x), ⟨c • x, rfl⟩⟩ :=
            Subtype.ext (by simp [hy, map_smul])
          rw [hcy, hy, hf₀_apply, hf₀_apply]
          exact Subtype.ext (by simp [map_smul])
        norm_map' := fun y ↦ by
          obtain ⟨x, hx⟩ := LinearMap.mem_range.mp y.2
          have hy : y = ⟨P x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
          change ‖f₀ y‖ = ‖y‖; rw [hy, hf₀_apply]; exact (hnorm x).symm }
    let eLI : P.range →ₗᵢ[ℂ] M₁ :=
      { toLinearMap := Submodule.inclusion (Submodule.le_topologicalClosure P.range)
        norm_map' := fun _ ↦ rfl }
    have he_dense : DenseRange eLI.toContinuousLinearMap := by
      rw [denseRange_iff_closure_range]; ext y; simp only [Set.mem_univ, iff_true]
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp y.2 ε hε
      exact ⟨⟨z, Submodule.le_topologicalClosure _ hz⟩, ⟨⟨z, hz⟩, rfl⟩, hdist⟩
    have he_ui : IsUniformInducing eLI.toContinuousLinearMap := eLI.isometry.isUniformInducing
    let Vclm : M₁ →L[ℂ] M₂ := V₀.toContinuousLinearMap.extend eLI.toContinuousLinearMap
    have hVclm_apply : ∀ x : H₁,
        Vclm ⟨P x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩ =
          ⟨T x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩ := fun x ↦ by
      have h := ContinuousLinearMap.extend_eq V₀.toContinuousLinearMap he_dense he_ui
        ⟨P x, ⟨x, rfl⟩⟩
      exact h.trans (hf₀_apply x)
    have hVclm_norm : ∀ y : M₁, ‖Vclm y‖ = ‖y‖ := by
      have htop : {y : M₁ | ‖Vclm y‖ = ‖y‖} = Set.univ := by
        rw [← Set.univ_subset_iff, ← he_dense.closure_eq]
        refine closure_minimal ?_ (isClosed_eq Vclm.continuous.norm continuous_norm)
        rintro _ ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
        change ‖Vclm ⟨P x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩‖ = ‖P x‖
        rw [hVclm_apply x]; exact (hnorm x).symm
      intro y; have : y ∈ {y : M₁ | ‖Vclm y‖ = ‖y‖} := by rw [htop]; trivial
      exact this
    let V : M₁ →ₗᵢ[ℂ] M₂ := { toLinearMap := Vclm.toLinearMap, norm_map' := hVclm_norm }
    have hV_surj : Function.Surjective V := by
      have hcl : IsClosed (Set.range V) := V.isometry.isUniformInducing.isComplete_range.isClosed
      have hdense : Dense (Set.range V) := by
        rw [Metric.dense_iff]; intro y r hr
        obtain ⟨_, ⟨x, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp y.2 r hr
        refine ⟨⟨T x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩, ?_,
          ⟨⟨P x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩, hVclm_apply x⟩⟩
        simpa [Metric.mem_ball, Subtype.dist_eq, dist_comm] using hdist
      have huniv : Set.range V = Set.univ := by rw [← hcl.closure_eq, hdense.closure_eq]
      intro y; have : y ∈ Set.range V := by rw [huniv]; trivial
      exact this
    let U : M₁ ≃ₗᵢ[ℂ] M₂ :=
      { LinearEquiv.ofBijective V.toLinearMap ⟨V.injective, hV_surj⟩ with norm_map' := V.norm_map }
    have hU_int : ∀ a : A, ∀ y : M₁, U (π₁.subrep M₁ hM₁_inv a y) =
        π₂.subrep M₂ hM₂_inv a (U y) := by
      intro a
      have htop : {y : M₁ | U (π₁.subrep M₁ hM₁_inv a y) =
          π₂.subrep M₂ hM₂_inv a (U y)} = Set.univ := by
        rw [← Set.univ_subset_iff, ← he_dense.closure_eq]
        refine closure_minimal ?_ (isClosed_eq
          (U.continuous.comp (π₁.subrep M₁ hM₁_inv a).continuous)
          ((π₂.subrep M₂ hM₂_inv a).continuous.comp U.continuous))
        rintro _ ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
        change Vclm (π₁.subrep M₁ hM₁_inv a ⟨P x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩) =
          π₂.subrep M₂ hM₂_inv a (Vclm ⟨P x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩)
        have harg : π₁.subrep M₁ hM₁_inv a ⟨P x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩ =
            ⟨P (π₁ a x), Submodule.le_topologicalClosure _ ⟨π₁ a x, rfl⟩⟩ :=
          Subtype.ext (by rw [subrep_apply_coe, ← hP_int.apply a x])
        rw [harg, hVclm_apply, hVclm_apply]
        apply Subtype.ext; change T (π₁ a x) = π₂ a (T x); exact hT.apply a x
      intro y
      have : y ∈ {y : M₁ | U (π₁.subrep M₁ hM₁_inv a y) = π₂.subrep M₂ hM₂_inv a (U y)} := by
        rw [htop]; trivial
      exact this
    have hbot : M₁ = ⊥ := hdisj M₁ hM₁_inv M₂ hM₂_inv ⟨U, hU_int⟩
    ext x
    have hPx : P x ∈ M₁ := Submodule.le_topologicalClosure _ ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hPx
    exact norm_eq_zero.mp (by rw [← hnorm x, hPx, norm_zero])
  · intro hall M₁ _ hM₁ M₂ _ hM₂ ⟨U, hU⟩
    let T : H₁ →L[ℂ] H₂ :=
      M₂.subtypeL.comp (U.toLinearIsometry.toContinuousLinearMap.comp M₁.orthogonalProjectionOnto)
    have hT : IsRepIntertwiner π₁ π₂ T := by
      rw [isRepIntertwiner_iff]; intro a; ext x
      change (U (M₁.orthogonalProjectionOnto (π₁ a x)) : H₂) =
        π₂ a (U (M₁.orthogonalProjectionOnto x) : H₂)
      have hproj := congrArg (fun S : H₁ →L[ℂ] M₁ ↦ S x)
        (orthogonalProjectionOnto_comp_eq_subrep π₁ M₁ hM₁ a)
      change M₁.orthogonalProjectionOnto (π₁ a x) =
        π₁.subrep M₁ hM₁ a (M₁.orthogonalProjectionOnto x) at hproj
      rw [hproj, hU a (M₁.orthogonalProjectionOnto x), subrep_apply_coe]
    have hT0 : T = 0 := hall T hT
    rw [eq_bot_iff]; intro x hx
    have h0 : T x = 0 := by rw [hT0]; rfl
    have hU0 : (U ⟨x, hx⟩ : H₂) = 0 := by
      simpa [T, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩] using h0
    have hsub0 : U ⟨x, hx⟩ = 0 := Subtype.ext hU0
    exact congrArg Subtype.val (U.injective (hsub0.trans U.map_zero.symm))

/-- Disjointness of representations is symmetric. -/
theorem RepDisjoint.symm {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (h : RepDisjoint π₁ π₂) : RepDisjoint π₂ π₁ := by
  rw [repDisjoint_iff_forall_intertwiner_eq_zero] at h ⊢; intro T hT
  have hadj : T.adjoint = 0 := h T.adjoint hT.adjoint
  rw [← ContinuousLinearMap.adjoint_adjoint T, hadj, map_zero]

/-- Disjointness passes to subrepresentations on the left. -/
theorem RepDisjoint.of_repContained_left {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} {π₃ : A →⋆ₐ[ℂ] (H₃ →L[ℂ] H₃)}
    (hcont : RepContained π₁ π₂) (hdisj : RepDisjoint π₂ π₃) : RepDisjoint π₁ π₃ := by
  obtain ⟨V, hV⟩ := repContained_iff_exists_linearIsometry.mp hcont
  have hV_int : IsRepIntertwiner π₁ π₂ V.toContinuousLinearMap := by
    rw [isRepIntertwiner_iff]; intro a; ext x; exact hV a x
  have hV_left : V.toContinuousLinearMap.adjoint.comp V.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ H₁ := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    change ⟪V.toContinuousLinearMap.adjoint (V x), y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]; exact V.inner_map_map x y
  rw [repDisjoint_iff_forall_intertwiner_eq_zero] at hdisj ⊢; intro T hT
  have hTV : T.comp V.toContinuousLinearMap.adjoint = 0 := hdisj _ (hT.comp hV_int.adjoint)
  calc T = T.comp (ContinuousLinearMap.id ℂ H₁) := (ContinuousLinearMap.comp_id T).symm
    _ = T.comp (V.toContinuousLinearMap.adjoint.comp V.toContinuousLinearMap) := by rw [hV_left]
    _ = (T.comp V.toContinuousLinearMap.adjoint).comp V.toContinuousLinearMap :=
        (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = 0 := by rw [hTV, ContinuousLinearMap.zero_comp]

/-- Disjointness passes to subrepresentations on the right. -/
theorem RepDisjoint.of_repContained_right {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} {π₃ : A →⋆ₐ[ℂ] (H₃ →L[ℂ] H₃)}
    (hcont : RepContained π₂ π₃) (hdisj : RepDisjoint π₁ π₃) : RepDisjoint π₁ π₂ :=
  (hdisj.symm.of_repContained_left hcont).symm

/-- Disjointness is preserved under $\ell^2$-inflation on the right. -/
theorem RepDisjoint.inflation_right (ι : Type*) {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)}
    {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} (h : RepDisjoint π₁ π₂) :
    RepDisjoint π₁ (π₂.inflation ι) := by
  rw [repDisjoint_iff_forall_intertwiner_eq_zero] at h ⊢; intro T hT; ext x i
  let E := lp.evalCLM ℂ (fun _ : ι ↦ H₂) 2 i
  have hET : IsRepIntertwiner π₁ π₂ (E.comp T) := by
    rw [isRepIntertwiner_iff]; intro a; ext y
    change (T (π₁ a y)) i = π₂ a ((T y) i); rw [hT.apply a y, inflation_apply]
  exact congrArg (fun S : H₁ →L[ℂ] H₂ ↦ S x) (h (E.comp T) hET)

/-- If $\pi_1$ is contained in an inflation of $\rho$ and $\pi_2$ is disjoint from $\rho$, then
$\pi_1$ and $\pi_2$ are disjoint. -/
theorem RepDisjoint.of_repContained_inflation {ι : Type*}
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} {ρ : A →⋆ₐ[ℂ] (H₃ →L[ℂ] H₃)}
    (hcont : RepContained π₁ (ρ.inflation ι)) (hdisj : RepDisjoint π₂ ρ) : RepDisjoint π₁ π₂ :=
  ((hdisj.inflation_right ι).of_repContained_right hcont).symm

end Disjointness

/-! ### 5. Mackey–Lebesgue Decomposition Theorem -/

section MackeyLebesgue

variable {A H₁ H₂ : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

omit [CompleteSpace H₁] in
private theorem countable_of_pairwise_orthogonal_ne_bot [TopologicalSpace.SeparableSpace H₁]
    {S : Set (Submodule ℂ H₁)} (hne : ∀ N ∈ S, N ≠ ⊥) (hortho : S.Pairwise (· ⟂ ·)) :
    S.Countable := by
  obtain ⟨D, hDc, hDdense⟩ := TopologicalSpace.exists_countable_dense H₁
  have hv_ex : ∀ N : S, ∃ v : H₁, v ∈ N.1 ∧ ‖v‖ = 1 := fun N ↦ by
    obtain ⟨w, hwN, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne N.1 N.2)
    refine ⟨((‖w‖ : ℂ)⁻¹) • w, Submodule.smul_mem _ _ hwN, ?_⟩
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  let v : S → H₁ := fun N ↦ (hv_ex N).choose
  have hv_mem : ∀ N : S, v N ∈ N.1 := fun N ↦ (hv_ex N).choose_spec.1
  have hv_norm : ∀ N : S, ‖v N‖ = 1 := fun N ↦ (hv_ex N).choose_spec.2
  have hball : ∀ N : S, (Metric.ball (v N) (1 / 2) ∩ D).Nonempty := fun N ↦
    hDdense.inter_open_nonempty (Metric.ball (v N) (1 / 2)) Metric.isOpen_ball
      (Metric.nonempty_ball.mpr (by norm_num))
  let f : S → D := fun N ↦ ⟨(hball N).choose, (hball N).choose_spec.2⟩
  have hf_inj : Function.Injective f := by
    intro N₁ N₂ h; by_contra hne'
    have hval : (f N₁ : H₁) = (f N₂ : H₁) := congrArg Subtype.val h
    have hd1 : dist (f N₁ : H₁) (v N₁) < 1 / 2 := (hball N₁).choose_spec.1
    have hd2 : dist (f N₂ : H₁) (v N₂) < 1 / 2 := (hball N₂).choose_spec.1
    rw [← hval] at hd2
    have hdist : ‖v N₁ - v N₂‖ < 1 := by
      rw [← dist_eq_norm]
      calc dist (v N₁) (v N₂)
          ≤ dist (v N₁) (f N₁ : H₁) + dist (f N₁ : H₁) (v N₂) := dist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := by rw [dist_comm (v N₁)]; linarith
        _ = 1 := by norm_num
    have hsub_orth : ⟪v N₁, v N₂⟫_ℂ = 0 := by
      have h1 : v N₂ ∈ N₁.1ᗮ :=
        (hortho N₂.2 N₁.2 (fun heq ↦ hne' (Subtype.ext heq).symm)) (hv_mem N₂)
      exact (Submodule.mem_orthogonal N₁.1 (v N₂)).mp h1 (v N₁) (hv_mem N₁)
    have hsq : ‖v N₁ - v N₂‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hv_norm N₁, hv_norm N₂, hsub_orth]; norm_num
    nlinarith [norm_nonneg (v N₁ - v N₂)]
  have : Countable D := hDc.to_subtype
  exact Set.countable_coe_iff.mp (Function.Injective.countable hf_inj)

private theorem lebesgue_starProjection_mem_center
    (π : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (ρ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂))
    {M : Submodule ℂ H₁} (hMc : IsClosed (M : Set H₁)) (hM : π.IsInvariant M)
    (hcont : have := hMc.completeSpace_coe; RepContained (π.subrep M hM) (ρ.inflation ℕ))
    (hdisj : have := M.isClosed_orthogonal.completeSpace_coe;
      RepDisjoint (π.subrep Mᗮ hM.orthogonal) ρ) :
    have := hMc.completeSpace_coe
    M.starProjection ∈ π.toNonUnitalStarAlgHom.vonNeumannAlgebra ∧
      M.starProjection ∈ π.toNonUnitalStarAlgHom.commutant := by
  have := hMc.completeSpace_coe
  have := M.isClosed_orthogonal.completeSpace_coe
  refine ⟨?_, hM.starProjection_mem_commutant⟩
  rw [← NonUnitalStarAlgHom.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro T hT
  have hT_int : IsRepIntertwiner π π T := isRepIntertwiner_self_iff_mem_commutant.mpr hT
  have hM_disj : RepDisjoint (π.subrep M hM) (π.subrep Mᗮ hM.orthogonal) :=
    RepDisjoint.of_repContained_inflation hcont hdisj
  have hinv_of_int : ∀ S : H₁ →L[ℂ] H₁, IsRepIntertwiner π π S → ∀ x ∈ M, S x ∈ M := by
    intro S hS x hx
    let Q : M →L[ℂ] Mᗮ := Mᗮ.orthogonalProjectionOnto.comp (S.comp M.subtypeL)
    have hQ : IsRepIntertwiner (π.subrep M hM) (π.subrep Mᗮ hM.orthogonal) Q := by
      rw [isRepIntertwiner_iff]; intro a; ext y
      change (Mᗮ.orthogonalProjectionOnto (S (π a y)) : H₁) =
        (π.subrep Mᗮ hM.orthogonal a (Mᗮ.orthogonalProjectionOnto (S y)) : H₁)
      rw [hS.apply a y]
      exact congrArg Subtype.val (congrArg (fun R : H₁ →L[ℂ] Mᗮ ↦ R (S y))
        (orthogonalProjectionOnto_comp_eq_subrep π Mᗮ hM.orthogonal a))
    have h0 : Mᗮ.orthogonalProjectionOnto (S x) = 0 :=
      congrArg (fun R : M →L[ℂ] Mᗮ ↦ R ⟨x, hx⟩)
        ((repDisjoint_iff_forall_intertwiner_eq_zero.mp hM_disj) Q hQ)
    have hmem : S x ∈ Mᗮᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp h0
    rwa [Submodule.orthogonal_orthogonal] at hmem
  have hred : M.IsReducing T := by
    rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
    exact ⟨hinv_of_int T hT_int, hinv_of_int T.adjoint hT_int.adjoint⟩
  exact ((Submodule.isReducing_coe_iff_commute_starProjection (U := M) (A := T)).mp hred).symm.eq

private theorem lebesgue_unique_aux
    (π : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (ρ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂))
    {M₁ M₂ : Submodule ℂ H₁}
    (hM₁c : IsClosed (M₁ : Set H₁)) (hM₁ : π.IsInvariant M₁)
    (hM₂c : IsClosed (M₂ : Set H₁)) (hM₂ : π.IsInvariant M₂)
    (hcont₁ : have := hM₁c.completeSpace_coe; RepContained (π.subrep M₁ hM₁) (ρ.inflation ℕ))
    (hdisj₁ : have := M₁.isClosed_orthogonal.completeSpace_coe;
      RepDisjoint (π.subrep M₁ᗮ hM₁.orthogonal) ρ)
    (hcont₂ : have := hM₂c.completeSpace_coe; RepContained (π.subrep M₂ hM₂) (ρ.inflation ℕ))
    (hdisj₂ : have := M₂.isClosed_orthogonal.completeSpace_coe;
      RepDisjoint (π.subrep M₂ᗮ hM₂.orthogonal) ρ) : M₁ = M₂ := by
  have hle : ∀ (K L : Submodule ℂ H₁) (hKc : IsClosed (K : Set H₁)) (hK : π.IsInvariant K)
      (hLc : IsClosed (L : Set H₁)) (hL : π.IsInvariant L),
      (have := hKc.completeSpace_coe; RepContained (π.subrep K hK) (ρ.inflation ℕ)) →
      (have := L.isClosed_orthogonal.completeSpace_coe;
        RepDisjoint (π.subrep Lᗮ hL.orthogonal) ρ) → K ≤ L := by
    intro K L hKc hK hLc hL hcK hdL
    have := hKc.completeSpace_coe; have := hLc.completeSpace_coe
    have := L.isClosed_orthogonal.completeSpace_coe
    have hdisjKL := RepDisjoint.of_repContained_inflation hcK hdL
    let Q : K →L[ℂ] Lᗮ := Lᗮ.orthogonalProjectionOnto.comp K.subtypeL
    have hQ : IsRepIntertwiner (π.subrep K hK) (π.subrep Lᗮ hL.orthogonal) Q := by
      rw [isRepIntertwiner_iff]; intro a; ext y
      exact congrArg Subtype.val (congrArg (fun R : H₁ →L[ℂ] Lᗮ ↦ R y)
        (orthogonalProjectionOnto_comp_eq_subrep π Lᗮ hL.orthogonal a))
    intro x hx
    have h0 : Lᗮ.orthogonalProjectionOnto x = 0 :=
      congrArg (fun R : K →L[ℂ] Lᗮ ↦ R ⟨x, hx⟩)
        ((repDisjoint_iff_forall_intertwiner_eq_zero.mp hdisjKL) Q hQ)
    have hmem : x ∈ Lᗮᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp h0
    rwa [Submodule.orthogonal_orthogonal] at hmem
  exact le_antisymm (hle M₁ M₂ hM₁c hM₁ hM₂c hM₂ hcont₁ hdisj₂)
    (hle M₂ M₁ hM₂c hM₂ hM₁c hM₁ hcont₂ hdisj₁)

/-- **Mackey–Lebesgue Decomposition Theorem**: For any $\ast$-representation
$\pi : A \to \mathcal{B}(H_1)$ on a separable complex Hilbert space $H_1$ and any
$\ast$-representation $\rho : A \to \mathcal{B}(H_2)$, there exists a unique closed
$\pi$-invariant subspace $M \subseteq H_1$ such that $\pi|_M$ is contained in
$\rho^{(\mathbb{N})}$ and $\pi|_{M^\perp}$ is disjoint from $\rho$. Moreover, the orthogonal
projection $P_M$ lies in the center $\pi(A)'' \cap \pi(A)'$ of $\pi(A)''$. -/
theorem existsUnique_lebesgue_decomp [TopologicalSpace.SeparableSpace H₁]
    (π : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (ρ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    ∃! M : Submodule ℂ H₁,
      ∃ (hMc : IsClosed (M : Set H₁)) (hM : π.IsInvariant M),
        have := hMc.completeSpace_coe
        have := M.isClosed_orthogonal.completeSpace_coe
        RepContained (π.subrep M hM) (ρ.inflation ℕ) ∧
        RepDisjoint (π.subrep Mᗮ hM.orthogonal) ρ ∧
        M.starProjection ∈ π.toNonUnitalStarAlgHom.vonNeumannAlgebra ∧
        M.starProjection ∈ π.toNonUnitalStarAlgHom.commutant := by
  classical
  let Good : Submodule ℂ H₁ → Prop := fun N ↦
    N ≠ ⊥ ∧ ∃ (hNc : IsClosed (N : Set H₁)) (hN : π.IsInvariant N),
      have := hNc.completeSpace_coe; RepContained (π.subrep N hN) ρ
  let ℱ : Set (Set (Submodule ℂ H₁)) := {S | (∀ N ∈ S, Good N) ∧ S.Pairwise (· ⟂ ·)}
  obtain ⟨S, hSmax⟩ := zorn_subset ℱ fun C hC hchain ↦ by
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun S hS ↦ Set.subset_sUnion_of_mem hS⟩
    · rintro N ⟨S, hSC, hNS⟩; exact (hC hSC).1 N hNS
    · rintro N₁ ⟨S₁, hS₁C, hN₁⟩ N₂ ⟨S₂, hS₂C, hN₂⟩ hne
      rcases hchain.total hS₁C hS₂C with h12 | h21
      · exact (hC hS₂C).2 (h12 hN₁) hN₂ hne
      · exact (hC hS₁C).2 hN₁ (h21 hN₂) hne
  have hSgood : ∀ N ∈ S, Good N := hSmax.prop.1
  have hSortho : S.Pairwise (· ⟂ ·) := hSmax.prop.2
  have hScount : S.Countable :=
    countable_of_pairwise_orthogonal_ne_bot (fun N hN ↦ (hSgood N hN).1) hSortho
  have : Countable S := hScount.to_subtype
  have hNcl : ∀ N : S, IsClosed (N.1 : Set H₁) := fun N ↦ (hSgood N.1 N.2).2.choose
  have : ∀ N : S, CompleteSpace N.1 := fun N ↦ (hNcl N).completeSpace_coe
  have hNinv : ∀ N : S, π.IsInvariant N.1 := fun N ↦ (hSgood N.1 N.2).2.choose_spec.choose
  have hNcont : ∀ N : S, RepContained (π.subrep N.1 (hNinv N)) ρ := fun N ↦
    (hSgood N.1 N.2).2.choose_spec.choose_spec
  let M : Submodule ℂ H₁ := (⨆ N : S, N.1).topologicalClosure
  have hMc : IsClosed (M : Set H₁) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hMc.completeSpace_coe
  have : CompleteSpace Mᗮ := M.isClosed_orthogonal.completeSpace_coe
  have hMinv : π.IsInvariant M := (IsInvariant.iSup hNinv).topologicalClosure
  have hO_sub : OrthogonalFamily ℂ (fun N : S ↦ N.1) (fun N : S ↦ N.1.subtypeₗᵢ) :=
    orthogonalFamily_iff_pairwise.mpr fun N₁ N₂ hne ↦
      hSortho N₁.2 N₂.2 (fun h ↦ hne (Subtype.ext h))
  have hrange : LinearMap.range hO_sub.linearIsometry.toLinearMap = M := by
    rw [OrthogonalFamily.range_linearIsometry]
    congr 1; exact iSup_congr fun N ↦ Submodule.range_subtype N.1
  let Φ₀ : lp (fun N : S ↦ N.1) 2 ≃ₗᵢ[ℂ] LinearMap.range hO_sub.linearIsometry.toLinearMap :=
    { LinearEquiv.ofInjective hO_sub.linearIsometry.toLinearMap
        hO_sub.linearIsometry.injective with
      norm_map' := hO_sub.linearIsometry.norm_map }
  let Φ : lp (fun N : S ↦ N.1) 2 ≃ₗᵢ[ℂ] M := Φ₀.trans (LinearIsometryEquiv.ofEq _ _ hrange)
  have hΦ_coe : ∀ w : lp (fun N : S ↦ N.1) 2, (Φ w : H₁) = hO_sub.linearIsometry w :=
    fun _ ↦ rfl
  obtain ⟨eFun, heInj⟩ := Countable.exists_injective_nat S
  let V_fam : ∀ N : S, N.1 →ₗᵢ[ℂ] H₂ := fun N ↦
    (repContained_iff_exists_linearIsometry.mp (hNcont N)).choose
  have hV_fam : ∀ (N : S) (a : A) (x : N.1),
      V_fam N (π.subrep N.1 (hNinv N) a x) = ρ a (V_fam N x) := fun N ↦
    (repContained_iff_exists_linearIsometry.mp (hNcont N)).choose_spec
  let W_fam : ∀ N : S, N.1 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ H₂) 2 := fun N ↦
    (lpSingleLI H₂ (eFun N)).comp (V_fam N)
  have hO_W : OrthogonalFamily ℂ (fun N : S ↦ N.1) W_fam := by
    intro N₁ N₂ hne x y
    change ⟪lp.single (E := fun _ : ℕ ↦ H₂) 2 (eFun N₁) (V_fam N₁ x),
      lp.single (E := fun _ : ℕ ↦ H₂) 2 (eFun N₂) (V_fam N₂ y)⟫_ℂ = 0
    rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
    have hne' : eFun N₁ ≠ eFun N₂ := fun h ↦ hne (heInj h)
    simp [hne']
  have hMcont : RepContained (π.subrep M hMinv) (ρ.inflation ℕ) := by
    refine repContained_iff_exists_linearIsometry.mpr
      ⟨hO_W.linearIsometry.comp Φ.symm.toLinearIsometry, fun a x ↦ ?_⟩
    let w : lp (fun N : S ↦ N.1) 2 := Φ.symm x
    have hbd : ∀ N : S, ‖π.subrep N.1 (hNinv N) a‖ ≤ ‖π a‖ := fun N ↦
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (π a)) fun y ↦ (π a).le_opNorm y
    let w' : lp (fun N : S ↦ N.1) 2 :=
      lp.mapCLM 2 (fun N : S ↦ π.subrep N.1 (hNinv N) a) (norm_nonneg (π a)) hbd w
    have hw'_apply : ∀ N : S, w' N = π.subrep N.1 (hNinv N) a (w N) := fun N ↦ by
      have h := congrArg (fun R : lp (fun N : S ↦ N.1) 2 →L[ℂ] N.1 ↦ R w)
        (lp.evalCLM_comp_mapCLM (p := 2) (fun N : S ↦ π.subrep N.1 (hNinv N) a)
          (norm_nonneg (π a)) hbd N)
      simp only [ContinuousLinearMap.comp_apply, lp.evalCLM_apply] at h
      exact h
    have hΦw' : Φ w' = π.subrep M hMinv a x := by
      apply Subtype.ext
      rw [hΦ_coe, subrep_apply_coe, show x = Φ w from (Φ.apply_symm_apply x).symm, hΦ_coe]
      have hs1 := hO_sub.hasSum_linearIsometry w'
      have hs2 := (hO_sub.hasSum_linearIsometry w).map (π a).toLinearMap (π a).continuous
      have heq : (fun N : S ↦ N.1.subtypeₗᵢ (w' N)) = (fun N : S ↦ π a (N.1.subtypeₗᵢ (w N))) := by
        funext N; exact congrArg Subtype.val (hw'_apply N)
      rw [heq] at hs1; exact hs1.unique hs2
    have hsymm_arg : Φ.symm (π.subrep M hMinv a x) = w' := by rw [← hΦw', Φ.symm_apply_apply]
    change hO_W.linearIsometry (Φ.symm (π.subrep M hMinv a x)) =
      ρ.inflation ℕ a (hO_W.linearIsometry (Φ.symm x))
    rw [hsymm_arg]
    have hs1 := hO_W.hasSum_linearIsometry w'
    have hs2 := (hO_W.hasSum_linearIsometry w).map (ρ.inflation ℕ a).toLinearMap
      (ρ.inflation ℕ a).continuous
    have heq : (fun N : S ↦ W_fam N (w' N)) =
        (fun N : S ↦ ρ.inflation ℕ a (W_fam N (w N))) := by
      funext N; rw [hw'_apply]
      change lp.single (E := fun _ : ℕ ↦ H₂) 2 (eFun N) (V_fam N (π.subrep N.1 (hNinv N) a (w N))) =
        ρ.inflation ℕ a (lp.single (E := fun _ : ℕ ↦ H₂) 2 (eFun N) (V_fam N (w N)))
      rw [hV_fam]
      ext k; rw [inflation_apply, lp.single_apply, lp.single_apply,
        Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [heq] at hs1; exact hs1.unique hs2
  have hMdisj : RepDisjoint (π.subrep Mᗮ hMinv.orthogonal) ρ := by
    rw [repDisjoint_iff]; intro K₁ _ hK₁ K₂ _ hK₂ hEq; by_contra hK₁ne
    let N : Submodule ℂ H₁ := K₁.map Mᗮ.subtype
    have hNne : N ≠ ⊥ := fun hbot ↦ hK₁ne (eq_bot_iff.mpr fun x hx ↦ by
      have hxN : (x : H₁) ∈ N := ⟨x, hx, rfl⟩
      rw [hbot, Submodule.mem_bot] at hxN; exact Subtype.ext hxN)
    have hNcl : IsClosed (N : Set H₁) := isClosed_map_subtype K₁
    have : CompleteSpace N := hNcl.completeSpace_coe
    have hNinv' : π.IsInvariant N := by
      rw [isInvariant_iff]; rintro a _ ⟨x, hx, rfl⟩
      exact ⟨π.subrep Mᗮ hMinv.orthogonal a x, hK₁.apply a hx, rfl⟩
    have hNcont' : RepContained (π.subrep N hNinv') ρ := by
      have hNK₁ : RepEquiv (π.subrep N hNinv') ((π.subrep Mᗮ hMinv.orthogonal).subrep K₁ hK₁) := by
        let Ψ₀ : K₁ ≃ₗᵢ[ℂ] LinearMap.range (Mᗮ.subtype.comp K₁.subtype) :=
          { LinearEquiv.ofInjective (Mᗮ.subtype.comp K₁.subtype)
              (Subtype.val_injective.comp Subtype.val_injective) with
            norm_map' := fun _ ↦ rfl }
        let Ψ : K₁ ≃ₗᵢ[ℂ] N := Ψ₀.trans (LinearIsometryEquiv.ofEq _ _ (by
          ext y; simp [N, LinearMap.mem_range]))
        exact RepEquiv.symm ⟨Ψ, fun _ _ ↦ Subtype.ext rfl⟩
      exact (RepContained.of_repEquiv (hNK₁.trans hEq)).trans (subrep_repContained ρ K₂ hK₂)
    have hN_ortho_S : ∀ L ∈ S, N ⟂ L := fun L hL ↦ by
      have hLM : L ≤ M := le_trans (le_iSup (fun P : S ↦ P.1) ⟨L, hL⟩)
        (Submodule.le_topologicalClosure _)
      rintro _ ⟨x, _, rfl⟩ y hy; exact x.2 y (hLM hy)
    have hN_not_mem : N ∉ S := fun hNS ↦ by
      obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNne
      exact hv0 (inner_self_eq_zero.mp
        ((Submodule.mem_orthogonal N v).mp ((hN_ortho_S N hNS) hvN) v hvN))
    have hins : insert N S ∈ ℱ := by
      refine ⟨?_, ?_⟩
      · rintro L (rfl | hLS)
        · exact ⟨hNne, hNcl, hNinv', hNcont'⟩
        · exact hSgood L hLS
      · rw [Set.pairwise_insert_of_symm]
        exact ⟨hSortho, fun L hLS _ ↦ hN_ortho_S L hLS⟩
    have heqS : insert N S = S := (hSmax.le_of_ge hins (Set.subset_insert N S)).antisymm
      (Set.subset_insert N S)
    exact hN_not_mem (heqS ▸ Set.mem_insert N S)
  have hcenter := lebesgue_starProjection_mem_center π ρ hMc hMinv hMcont hMdisj
  refine ⟨M, ⟨hMc, hMinv, hMcont, hMdisj, hcenter.1, hcenter.2⟩, ?_⟩
  rintro M' ⟨hM'c, hM'inv, hM'cont, hM'disj, _, _⟩
  exact lebesgue_unique_aux π ρ hM'c hM'inv hMc hMinv hM'cont hM'disj hMcont hMdisj

/-- The unique Mackey–Lebesgue subspace `M ≤ H₁` associated to a separable representation $\pi$
relative to $\rho$. -/
noncomputable def lebesgueSubspace [TopologicalSpace.SeparableSpace H₁]
    (π : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (ρ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) : Submodule ℂ H₁ :=
  (existsUnique_lebesgue_decomp π ρ).choose

/-- Definitional unfolding of `StarAlgHom.lebesgueSubspace`. -/
theorem lebesgueSubspace_def [TopologicalSpace.SeparableSpace H₁]
    (π : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (ρ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    π.lebesgueSubspace ρ = (existsUnique_lebesgue_decomp π ρ).choose := by rfl

/-- `π.lebesgueSubspace ρ` is closed in $H_1$. -/
theorem lebesgueSubspace_isClosed [TopologicalSpace.SeparableSpace H₁]
    (π : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (ρ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsClosed (π.lebesgueSubspace ρ : Set H₁) := by
  rw [lebesgueSubspace_def]; exact (existsUnique_lebesgue_decomp π ρ).choose_spec.1.choose

/-- `π.lebesgueSubspace ρ` is $\pi$-invariant. -/
theorem lebesgueSubspace_isInvariant [TopologicalSpace.SeparableSpace H₁]
    (π : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (ρ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    π.IsInvariant (π.lebesgueSubspace ρ) := by
  rw [lebesgueSubspace_def]
  exact (existsUnique_lebesgue_decomp π ρ).choose_spec.1.choose_spec.choose

/-- The subrepresentation of $\pi$ on `π.lebesgueSubspace ρ` is contained in
$\rho^{(\mathbb{N})}$. -/
theorem lebesgueSubspace_repContained [TopologicalSpace.SeparableSpace H₁]
    (π : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (ρ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    have := (π.lebesgueSubspace_isClosed ρ).completeSpace_coe
    RepContained (π.subrep (π.lebesgueSubspace ρ) (π.lebesgueSubspace_isInvariant ρ))
      (ρ.inflation ℕ) := by
  have := (π.lebesgueSubspace_isClosed ρ).completeSpace_coe
  exact (existsUnique_lebesgue_decomp π ρ).choose_spec.1.choose_spec.choose_spec.1

/-- The subrepresentation of $\pi$ on `(π.lebesgueSubspace ρ)ᗮ` is disjoint from $\rho$. -/
theorem lebesgueSubspace_orthogonal_repDisjoint [TopologicalSpace.SeparableSpace H₁]
    (π : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (ρ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    have := (π.lebesgueSubspace ρ).isClosed_orthogonal.completeSpace_coe
    RepDisjoint (π.subrep (π.lebesgueSubspace ρ)ᗮ (π.lebesgueSubspace_isInvariant ρ).orthogonal)
      ρ := by
  have := (π.lebesgueSubspace ρ).isClosed_orthogonal.completeSpace_coe
  exact (existsUnique_lebesgue_decomp π ρ).choose_spec.1.choose_spec.choose_spec.2.1

/-- The orthogonal projection onto `π.lebesgueSubspace ρ` lies in the center
$\pi(A)'' \cap \pi(A)'$. -/
theorem lebesgueSubspace_starProjection_mem_center [TopologicalSpace.SeparableSpace H₁]
    (π : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (ρ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    have := (π.lebesgueSubspace_isClosed ρ).completeSpace_coe
    (π.lebesgueSubspace ρ).starProjection ∈ π.toNonUnitalStarAlgHom.vonNeumannAlgebra ∧
      (π.lebesgueSubspace ρ).starProjection ∈ π.toNonUnitalStarAlgHom.commutant := by
  have := (π.lebesgueSubspace_isClosed ρ).completeSpace_coe
  exact ⟨(existsUnique_lebesgue_decomp π ρ).choose_spec.1.choose_spec.choose_spec.2.2.1,
    (existsUnique_lebesgue_decomp π ρ).choose_spec.1.choose_spec.choose_spec.2.2.2⟩

/-- Any closed $\pi$-invariant subspace $M \subseteq H_1$ whose subrepresentation is contained in
$\rho^{(\mathbb{N})}$ and whose orthogonal complement subrepresentation is disjoint from $\rho$
equals `π.lebesgueSubspace ρ`. -/
theorem lebesgueSubspace_eq_of_decomp [TopologicalSpace.SeparableSpace H₁]
    (π : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (ρ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂))
    {M : Submodule ℂ H₁} (hMc : IsClosed (M : Set H₁)) (hM : π.IsInvariant M)
    (hcont : have := hMc.completeSpace_coe; RepContained (π.subrep M hM) (ρ.inflation ℕ))
    (hdisj : have := M.isClosed_orthogonal.completeSpace_coe;
      RepDisjoint (π.subrep Mᗮ hM.orthogonal) ρ) :
    π.lebesgueSubspace ρ = M :=
  lebesgue_unique_aux π ρ (π.lebesgueSubspace_isClosed ρ) (π.lebesgueSubspace_isInvariant ρ)
    hMc hM (π.lebesgueSubspace_repContained ρ) (π.lebesgueSubspace_orthogonal_repDisjoint ρ)
    hcont hdisj

end MackeyLebesgue

/-! ### 6. Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness for the Mackey–Lebesgue decomposition: on $A = \mathbb{C} \times
\mathbb{C}$ with the diagonal representation $\pi(z, w) = \mathrm{diag}(z, w)$ on
$\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`) and the first-coordinate representation
$\rho(z, w) = z$ on $\mathbb{C}$, the Mackey–Lebesgue subspace equals the nontrivial proper
subspace $\mathbb{C} \cdot e_0$. -/
theorem exists_nontrivial_lebesgueSubspace :
    ∃ (π : (ℂ × ℂ) →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (ρ : (ℂ × ℂ) →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ)),
      π.lebesgueSubspace ρ = Submodule.span ℂ {PiLp.single 2 (0 : Fin 2) (1 : ℂ)} ∧
      π.lebesgueSubspace ρ ≠ ⊥ ∧ π.lebesgueSubspace ρ ≠ ⊤ := by
  let diagOp : ℂ × ℂ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fun p ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 ![p.1 * v 0, p.2 * v 1]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  let π : (ℂ × ℂ) →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun := diagOp
      map_one' := by ext v i; fin_cases i <;> simp [diagOp]
      map_mul' := fun _ _ ↦ by ext v i; fin_cases i <;> simp [diagOp, mul_assoc]
      map_zero' := by ext v i; fin_cases i <;> simp [diagOp]
      map_add' := fun _ _ ↦ by ext v i; fin_cases i <;> simp [diagOp, add_mul]
      commutes' := fun _ ↦ by ext v i; fin_cases i <;> simp [diagOp]
      map_star' := fun p ↦ by
        change diagOp (star p) = (diagOp p).adjoint
        refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℂ fun u ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp [diagOp, PiLp.inner_apply, Fin.sum_univ_two, mul_assoc, mul_left_comm, mul_comm] }
  let ρ : (ℂ × ℂ) →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) :=
    { toFun := fun p ↦ p.1 • ContinuousLinearMap.id ℂ ℂ
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp [mul_comm]
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp
      commutes' := fun _ ↦ by ext; simp
      map_star' := fun p ↦ by
        change (star p.1) • ContinuousLinearMap.id ℂ ℂ =
          (p.1 • ContinuousLinearMap.id ℂ ℂ).adjoint
        refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          RCLike.inner_apply, map_mul, starRingEnd_apply, star_star]
        ring }
  let e₀ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 (1 : Fin 2) (1 : ℂ)
  let M : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e₀}
  have hMc : IsClosed (M : Set (EuclideanSpace ℂ (Fin 2))) := M.isClosed_of_finiteDimensional
  have : CompleteSpace M := hMc.completeSpace_coe
  have : CompleteSpace Mᗮ := M.isClosed_orthogonal.completeSpace_coe
  have hMinv : π.IsInvariant M := by
    rw [isInvariant_iff]; intro p v hv
    rw [Submodule.mem_span_singleton] at hv ⊢; obtain ⟨c, rfl⟩ := hv
    refine ⟨p.1 * c, ?_⟩; ext i; fin_cases i <;> simp [π, diagOp, e₀, mul_comm]
  have hMcont : RepContained (π.subrep M hMinv) (ρ.inflation ℕ) := by
    have hM_to_rho : RepContained (π.subrep M hMinv) ρ := by
      let V : M →ₗᵢ[ℂ] ℂ :=
        { toLinearMap :=
            { toFun := fun v ↦ (v : EuclideanSpace ℂ (Fin 2)) 0
              map_add' := fun _ _ ↦ by simp
              map_smul' := fun _ _ ↦ by simp }
          norm_map' := fun v ↦ by
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.2
            have hv0 : (v : EuclideanSpace ℂ (Fin 2)) 0 = c := by
              have h := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hc.symm
              simpa [e₀] using h
            have hnorm_e0 : ‖e₀‖ = 1 := by simp [e₀]
            change ‖(v : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(v : EuclideanSpace ℂ (Fin 2))‖
            rw [hv0, ← hc, norm_smul, hnorm_e0, mul_one] }
      refine repContained_iff_exists_linearIsometry.mpr ⟨V, fun p v ↦ ?_⟩
      change (π p (v : EuclideanSpace ℂ (Fin 2))) 0 = p.1 * ((v : EuclideanSpace ℂ (Fin 2)) 0)
      simp [π, diagOp]
    exact hM_to_rho.trans (repContained_inflation_of_nonempty ℕ ρ)
  have hMdisj : RepDisjoint (π.subrep Mᗮ hMinv.orthogonal) ρ := by
    rw [repDisjoint_iff_forall_intertwiner_eq_zero]; intro T hT; ext v
    have hv0 : (v : EuclideanSpace ℂ (Fin 2)) 0 = 0 := by
      have horth := (Submodule.mem_orthogonal M (v : EuclideanSpace ℂ (Fin 2))).mp v.2 e₀
        (Submodule.subset_span (Set.mem_singleton e₀))
      simpa [e₀, PiLp.inner_apply, Fin.sum_univ_two] using horth
    have hact : π.subrep Mᗮ hMinv.orthogonal (0, 1) v = v := by
      apply Subtype.ext; ext i; fin_cases i <;> simp [π, diagOp, hv0]
    have h1 := hT.apply (0, 1) v; rw [hact] at h1; simpa [ρ] using h1
  have heq : π.lebesgueSubspace ρ = M :=
    π.lebesgueSubspace_eq_of_decomp ρ hMc hMinv hMcont hMdisj
  refine ⟨π, ρ, heq, ?_, ?_⟩
  · rw [heq]; intro hbot
    have he0 : e₀ = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton e₀))
    have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) he0
    simp [e₀] at h0
  · rw [heq]; intro htop
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : e₁ ∈ M)
    have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hc
    simp [e₀, e₁] at h1

end Witness

end StarAlgHom
