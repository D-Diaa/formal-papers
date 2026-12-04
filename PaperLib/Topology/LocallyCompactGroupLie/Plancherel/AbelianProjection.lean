module

public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import PaperLib.Topology.LocallyCompactGroupLie.MeasurableBundle

import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Projection Lattice, Central Covers, and Abelian Projections

This module develops the projection supremum lattice, orthogonal strong sums, partial-isometry
sums, central covers, polar partial isometries, and abelian projection comparison theory for
concrete von Neumann algebras `M : VonNeumannAlgebra H` on a complex Hilbert space `H`.

## Main declarations

- `TopologicalGroup.Plancherel.DimIdx`, `TopologicalGroup.Plancherel.dimIdxZero`: fiber dimension
  index types (`Fin (n + 1)` for `some n`, `ℕ` for `none`).
- `TopologicalGroup.Plancherel.projSup`, `TopologicalGroup.Plancherel.hasSum_projSup_of_orth`,
  `TopologicalGroup.Plancherel.countable_of_orth_nonzero_proj`,
  `TopologicalGroup.Plancherel.exists_partialIsometry_sum`: projection suprema and strong sums.
- `TopologicalGroup.Plancherel.centralCover`,
  `TopologicalGroup.Plancherel.exists_nonzero_partialIsometry_of_centralCover_mul_ne_zero`:
  central covers and polar partial isometries.
- `TopologicalGroup.Plancherel.IsAbelianProj`,
  `TopologicalGroup.Plancherel.eq_centralCover_mul_of_le_abelian`,
  `TopologicalGroup.Plancherel.abelian_equiv_of_centralCover_eq`,
  `TopologicalGroup.Plancherel.exists_abelian_of_isTypeI`: abelian projection comparison theory.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace TopologicalGroup

namespace Plancherel

/-! ### Dimension Index Types -/

/-- Fiber dimension index type: `Fin (n + 1)` for Type $\mathrm{I}_{n+1}$ (`some n`) and `ℕ` for
Type $\mathrm{I}_\infty$ (`none`). -/
def DimIdx : Option ℕ → Type
  | some n => Fin (n + 1)
  | none => ℕ

instance instCountableDimIdx (d : Option ℕ) : Countable (DimIdx d) := by
  cases d <;> dsimp [DimIdx] <;> infer_instance

instance instDecidableEqDimIdx (d : Option ℕ) : DecidableEq (DimIdx d) := by
  cases d <;> dsimp [DimIdx] <;> infer_instance

/-- Distinguished base index `0` in `DimIdx d`. -/
def dimIdxZero : (d : Option ℕ) → DimIdx d
  | some _ => (0 : Fin _)
  | none => (0 : ℕ)

@[simp]
lemma dimIdxZero_some (n : ℕ) : dimIdxZero (some n) = (0 : Fin (n + 1)) := rfl

@[simp]
lemma dimIdxZero_none : dimIdxZero none = (0 : ℕ) := rfl

section HilbertOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Basic Projection and Partial-Isometry Calculus -/

omit [CompleteSpace H] in
private lemma mul_apply_eq_comp' (A B : H →L[ℂ] H) (x : H) : (A * B) x = A (B x) := rfl

private lemma star_apply_inner (A : H →L[ℂ] H) (x y : H) :
    ⟪(star A) x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

private lemma inner_star_apply (A : H →L[ℂ] H) (x y : H) :
    ⟪x, (star A) y⟫_ℂ = ⟪A x, y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

lemma isStarProjection_iff_clm {p : H →L[ℂ] H} :
    IsStarProjection p ↔ p * p = p ∧ star p = p :=
  ⟨fun h ↦ ⟨h.isIdempotentElem.eq, h.isSelfAdjoint.star_eq⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

lemma isStarProjection_zero_clm : IsStarProjection (0 : H →L[ℂ] H) :=
  isStarProjection_iff_clm.mpr ⟨zero_mul 0, star_zero _⟩

lemma isStarProjection_one_clm : IsStarProjection (1 : H →L[ℂ] H) :=
  isStarProjection_iff_clm.mpr ⟨one_mul 1, star_one _⟩

lemma isStarProjection_sub_of_le {p q : H →L[ℂ] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hpq : p * q = p) : IsStarProjection (q - p) :=
  hp.sub_of_mul_eq_left hq hpq

lemma isStarProjection_one_sub {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    IsStarProjection (1 - p) :=
  isStarProjection_sub_of_le hp isStarProjection_one_clm (mul_one p)

lemma isStarProjection_mul_comm {p q : H →L[ℂ] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hcomm : p * q = q * p) : IsStarProjection (p * q) := by
  rw [isStarProjection_iff_clm] at hp hq ⊢
  refine ⟨?_, ?_⟩
  · calc (p * q) * (p * q) = p * (q * p) * q := by simp only [mul_assoc]
      _ = (p * p) * (q * q) := by rw [← hcomm]; simp only [mul_assoc]
      _ = p * q := by rw [hp.1, hq.1]
  · rw [star_mul, hq.2, hp.2, ← hcomm]

lemma proj_mul_eq_right {p q : H →L[ℂ] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hpq : p * q = p) : q * p = p := by
  have h := congrArg star hpq
  rwa [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] at h

lemma proj_mul_iff_right {p q : H →L[ℂ] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) : p * q = p ↔ q * p = p :=
  ⟨proj_mul_eq_right hp hq, fun h ↦ by
    have h' := congrArg star h
    rwa [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] at h'⟩

lemma proj_orth_symm {p q : H →L[ℂ] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : p * q = 0) : q * p = 0 := by
  have h' := congrArg star h
  rwa [star_mul, star_zero, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] at h'

lemma proj_apply_self {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) :
    p (p x) = p x :=
  congrArg (fun T : H →L[ℂ] H ↦ T x) hp.isIdempotentElem.eq

lemma norm_proj_apply_le {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) :
    ‖p x‖ ≤ ‖x‖ := by
  have hsq : ‖p x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have horth : ⟪p x, x - p x⟫_ℂ = 0 := by
      rw [← inner_star_apply, hp.isSelfAdjoint.star_eq, map_sub, proj_apply_self hp, sub_self,
        inner_zero_right]
    have hsplit : x = p x + (x - p x) := (add_sub_cancel _ _).symm
    have hpyth : ‖x‖ ^ 2 = ‖p x‖ ^ 2 + ‖x - p x‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
    linarith [sq_nonneg ‖x - p x‖]
  nlinarith [norm_nonneg (p x), norm_nonneg x]

private lemma opNorm_proj_le_one {p : H →L[ℂ] H} (hp : IsStarProjection p) : ‖p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound p zero_le_one fun x ↦ by
    rw [one_mul]; exact norm_proj_apply_le hp x

lemma partialIsometry_mul_init {v p : H →L[ℂ] H} (hp : IsStarProjection p)
    (hinit : star v * v = p) : v * p = v := by
  have h0 : star (v * (1 - p)) * (v * (1 - p)) = 0 := by
    calc star (v * (1 - p)) * (v * (1 - p))
        = (1 - p) * ((star v * v) * (1 - p)) := by
          rw [star_mul, (isStarProjection_one_sub hp).isSelfAdjoint.star_eq]; simp only [mul_assoc]
      _ = (1 - p) * (p - p * p) := by rw [hinit, mul_sub, mul_one]
      _ = 0 := by rw [hp.isIdempotentElem.eq, sub_self, mul_zero]
  have hvp : v * (1 - p) = 0 := star_mul_self_eq_zero.mp h0
  rw [mul_sub, mul_one, sub_eq_zero] at hvp
  exact hvp.symm

lemma final_mul_partialIsometry {v q : H →L[ℂ] H} (hq : IsStarProjection q)
    (hfin : v * star v = q) : q * v = v := by
  have h := partialIsometry_mul_init (v := star v) (p := q) hq (by rwa [star_star])
  simpa [star_mul, hq.isSelfAdjoint.star_eq] using congrArg star h

lemma norm_partialIsometry_apply {v p : H →L[ℂ] H} (hinit : star v * v = p)
    (hp : IsStarProjection p) (x : H) : ‖v x‖ = ‖p x‖ := by
  have hsq : ‖v x‖ ^ 2 = ‖p x‖ ^ 2 := by
    have h1 : (‖v x‖ ^ 2 : ℂ) = ⟪v x, v x⟫_ℂ := (inner_self_eq_norm_sq_to_K (v x)).symm
    have h2 : (‖p x‖ ^ 2 : ℂ) = ⟪p x, p x⟫_ℂ := (inner_self_eq_norm_sq_to_K (p x)).symm
    have heq : ⟪v x, v x⟫_ℂ = ⟪p x, p x⟫_ℂ := by
      rw [← inner_star_apply, ← mul_apply_eq_comp', hinit, ← inner_star_apply,
        hp.isSelfAdjoint.star_eq, proj_apply_self hp]
    exact_mod_cast h1.trans (heq.trans h2.symm)
  nlinarith [norm_nonneg (v x), norm_nonneg (p x)]

lemma isStarProjection_starProjection (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    IsStarProjection K.starProjection := by
  rw [isStarProjection_iff_clm]
  refine ⟨?_, ?_⟩
  · ext x
    change K.starProjection (K.starProjection x) = K.starProjection x
    exact K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x)
  · rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    exact K.inner_starProjection_left_eq_right x y

lemma isClosed_range_of_isStarProjection {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    IsClosed (p.range : Set H) := by
  have heq : (p.range : Set H) = ((1 - p).ker : Set H) := by
    ext x
    simp only [SetLike.mem_coe, LinearMap.mem_range, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, sub_eq_zero]
    exact ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, proj_apply_self hp], fun h ↦ ⟨x, h.symm⟩⟩
  rw [heq]
  exact (1 - p).isClosed_ker

/-! ### Invariant Subspaces, Projection Suprema, and Orthogonal Strong Sums -/

lemma starProjection_mem_of_invariant {M : VonNeumannAlgebra H} {K : Submodule ℂ H}
    [K.HasOrthogonalProjection] (hK : ∀ T ∈ M.commutant, ∀ x ∈ K, T x ∈ K) :
    K.starProjection ∈ M := by
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro T hT
  have hinv : K ∈ Module.End.invtSubmodule (T : Module.End ℂ H) := by
    rw [Module.End.mem_invtSubmodule]
    intro x hx
    exact hK T hT x hx
  have hadj : K ∈ Module.End.invtSubmodule (T.adjoint : Module.End ℂ H) := by
    rw [Module.End.mem_invtSubmodule]
    intro x hx
    change T.adjoint x ∈ K
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hK (star T) (star_mem hT) x hx
  exact (Submodule.isReducing_coe_iff_commute_starProjection.mp
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hinv, hadj⟩)).eq.symm

lemma starProjection_mem_center_of_invariant {M : VonNeumannAlgebra H} {K : Submodule ℂ H}
    [K.HasOrthogonalProjection] (hM : ∀ T ∈ M, ∀ x ∈ K, T x ∈ K)
    (hM' : ∀ T ∈ M.commutant, ∀ x ∈ K, T x ∈ K) :
    K.starProjection ∈ M.center := by
  rw [VonNeumannAlgebra.mem_center_iff]
  refine ⟨starProjection_mem_of_invariant hM', ?_⟩
  have hM'' : ∀ T ∈ M.commutant.commutant, ∀ x ∈ K, T x ∈ K := by
    rwa [M.commutant_commutant]
  exact starProjection_mem_of_invariant (M := M.commutant) hM''

/-- The orthogonal projection onto the closed linear span of the ranges of a family of operators.
When the `p i` are $*$-projections in `M`, this is their lattice supremum in `M`. -/
noncomputable def projSup {ι : Type*} (p : ι → (H →L[ℂ] H)) : H →L[ℂ] H :=
  (⨆ i, (p i).range).topologicalClosure.starProjection

lemma isStarProjection_projSup {ι : Type*} (p : ι → (H →L[ℂ] H)) :
    IsStarProjection (projSup p) :=
  isStarProjection_starProjection _

lemma projSup_mem {M : VonNeumannAlgebra H} {ι : Type*} {p : ι → (H →L[ℂ] H)}
    (hp : ∀ i, p i ∈ M) : projSup p ∈ M := by
  refine starProjection_mem_of_invariant fun T hT ↦ ?_
  have hmap_le : (⨆ i, (p i).range).map T.toLinearMap ≤ ⨆ i, (p i).range := by
    rw [Submodule.map_iSup]
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    have hcomm : p i * T = T * p i := VonNeumannAlgebra.mem_commutant_iff.mp hT (p i) (hp i)
    have hTw : T (p i w) = p i (T w) := by
      rw [← mul_apply_eq_comp', ← hcomm, mul_apply_eq_comp']
    change T (p i w) ∈ ⨆ j, (p j).range
    rw [hTw]
    exact Submodule.mem_iSup_of_mem i ⟨T w, rfl⟩
  have hmaps : Set.MapsTo T ((⨆ i, (p i).range : Submodule ℂ H) : Set H)
      ((⨆ i, (p i).range : Submodule ℂ H) : Set H) := fun x hx ↦
    hmap_le ⟨x, hx, rfl⟩
  intro x hx
  exact hmaps.closure T.continuous hx

lemma projSup_mem_center {M : VonNeumannAlgebra H} {ι : Type*} {p : ι → (H →L[ℂ] H)}
    (hp : ∀ i, p i ∈ M.center) : projSup p ∈ M.center := by
  rw [VonNeumannAlgebra.mem_center_iff]
  exact ⟨projSup_mem (fun i ↦ (VonNeumannAlgebra.mem_center_iff.mp (hp i)).1),
    projSup_mem (M := M.commutant) (fun i ↦ (VonNeumannAlgebra.mem_center_iff.mp (hp i)).2)⟩

lemma projLe_projSup {ι : Type*} {p : ι → (H →L[ℂ] H)} (hp : ∀ i, IsStarProjection (p i))
    (i : ι) : p i * projSup p = p i := by
  rw [proj_mul_iff_right (hp i) (isStarProjection_projSup p)]
  ext x
  change projSup p (p i x) = p i x
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem i ⟨x, rfl⟩))

lemma projSup_le {ι : Type*} {p : ι → (H →L[ℂ] H)} {q : H →L[ℂ] H}
    (hp : ∀ i, IsStarProjection (p i)) (hq : IsStarProjection q) (h : ∀ i, p i * q = p i) :
    projSup p * q = projSup p := by
  rw [proj_mul_iff_right (isStarProjection_projSup p) hq]
  ext x
  have hsub : (⨆ i, (p i).range).topologicalClosure ≤ q.range := by
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_range_of_isStarProjection hq)
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨y, rfl⟩
    have h' : q * p i = p i := proj_mul_eq_right (hp i) hq (h i)
    exact ⟨p i y, congrArg (fun T : H →L[ℂ] H ↦ T y) h'⟩
  have hmem : projSup p x ∈ q.range := hsub (Submodule.starProjection_apply_mem _ x)
  rcases hmem with ⟨y, hy⟩
  change q (projSup p x) = projSup p x
  rw [← hy]
  exact proj_apply_self hq y

omit [CompleteSpace H] in
/-- Pythagorean identity for a finite sum of pairwise orthogonal vectors in a complex Hilbert
space. -/
lemma norm_sum_sq_of_orth {ι : Type*} (f : ι → H)
    (horth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℂ = 0) (s : Finset ι) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have hinner : ⟪f a, ∑ i ∈ t, f i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦ horth a i (fun h ↦ hat (h ▸ hi))
    rw [norm_add_sq (𝕜 := ℂ), hinner, map_zero, mul_zero, add_zero, ih]

/-- Any pairwise orthogonal family in a complex Hilbert space with uniformly bounded finite sums
of squared norms is summable, and its sum satisfies the Pythagorean identity. -/
lemma summable_of_orth_of_sum_norm_sq_le {ι : Type*} (f : ι → H)
    (horth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℂ = 0) {C : ℝ}
    (hbound : ∀ s : Finset ι, ∑ i ∈ s, ‖f i‖ ^ 2 ≤ C) :
    Summable f ∧ HasSum (fun i ↦ ‖f i‖ ^ 2) (‖∑' i, f i‖ ^ 2) := by
  classical
  have hsum_sq : Summable (fun i ↦ ‖f i‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hbound
  have hcauchy : CauchySeq (fun s : Finset ι ↦ ∑ i ∈ s, f i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hvan := (summable_iff_vanishing_norm.mp hsum_sq) (ε ^ 2 / 4) (by positivity)
    rcases hvan with ⟨s₀, hs₀⟩
    refine ⟨s₀, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    have hdiff : ∑ i ∈ s₁, f i - ∑ i ∈ s₂, f i =
        (∑ i ∈ s₁ \ s₀, f i) - (∑ i ∈ s₂ \ s₀, f i) := by
      have h1 : ∑ i ∈ s₁, f i = (∑ i ∈ s₀, f i) + ∑ i ∈ s₁ \ s₀, f i :=
        (Finset.sum_sdiff hs₁).symm.trans (add_comm _ _)
      have h2 : ∑ i ∈ s₂, f i = (∑ i ∈ s₀, f i) + ∑ i ∈ s₂ \ s₀, f i :=
        (Finset.sum_sdiff hs₂).symm.trans (add_comm _ _)
      rw [h1, h2]; abel
    have hnorm_lt (t : Finset ι) (ht : Disjoint t s₀) : ‖∑ i ∈ t, f i‖ < ε / 2 := by
      have h1 := hs₀ t ht
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        ← norm_sum_sq_of_orth f horth t] at h1
      nlinarith [norm_nonneg (∑ i ∈ t, f i)]
    rw [dist_eq_norm, hdiff]
    calc ‖(∑ i ∈ s₁ \ s₀, f i) - (∑ i ∈ s₂ \ s₀, f i)‖
        ≤ ‖∑ i ∈ s₁ \ s₀, f i‖ + ‖∑ i ∈ s₂ \ s₀, f i‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hnorm_lt _ Finset.sdiff_disjoint)
          (hnorm_lt _ Finset.sdiff_disjoint)
      _ = ε := add_halves ε
  have hsum : Summable f := summable_iff_cauchySeq_finset.mpr hcauchy
  refine ⟨hsum, ?_⟩
  have htend : Tendsto (fun s : Finset ι ↦ ‖∑ i ∈ s, f i‖ ^ 2) atTop (𝓝 (‖∑' i, f i‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp hsum.hasSum
  simp only [norm_sum_sq_of_orth f horth] at htend
  exact htend

/-- Strong-operator sum identity for a family of pairwise orthogonal $*$-projections. -/
lemma hasSum_projSup_of_orth {ι : Type*} {p : ι → (H →L[ℂ] H)}
    (hp : ∀ i, IsStarProjection (p i)) (horth : Pairwise fun i j ↦ p i * p j = 0) (x : H) :
    HasSum (fun i ↦ p i x) (projSup p x) ∧ HasSum (fun i ↦ ‖p i x‖ ^ 2) (‖projSup p x‖ ^ 2) := by
  classical
  have hvec_orth : ∀ i j, i ≠ j → ⟪p i x, p j x⟫_ℂ = 0 := fun i j hij ↦ by
    rw [← inner_star_apply, (hp i).isSelfAdjoint.star_eq, ← mul_apply_eq_comp', horth hij,
      zero_apply, inner_zero_right]
  have hbound : ∀ s : Finset ι, ∑ i ∈ s, ‖p i x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun s ↦ by
    let Ps : H →L[ℂ] H := ∑ i ∈ s, p i
    have hPs_proj : IsStarProjection Ps := by
      rw [isStarProjection_iff_clm]
      refine ⟨?_, ?_⟩
      · simp only [Ps, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.sum_eq_single i]
        · exact (hp i).isIdempotentElem.eq
        · intro j _ hji; exact horth hji
        · intro hi'; exact absurd hi hi'
      · simp only [Ps, star_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (hp i).isSelfAdjoint.star_eq
    have hPs_apply : Ps x = ∑ i ∈ s, p i x := by
      simp only [Ps, FunLike.coe_sum, Finset.sum_apply]
    rw [← norm_sum_sq_of_orth (fun i ↦ p i x) hvec_orth s, ← hPs_apply]
    have hle := norm_proj_apply_le hPs_proj x
    nlinarith [norm_nonneg (Ps x), norm_nonneg x]
  obtain ⟨hsum, hpyth⟩ := summable_of_orth_of_sum_norm_sq_le (fun i ↦ p i x) hvec_orth hbound
  set w : H := ∑' i, p i x
  have hw_mem : w ∈ (⨆ i, (p i).range).topologicalClosure := by
    have hclosed : IsClosed ((⨆ i, (p i).range).topologicalClosure : Set H) :=
      Submodule.isClosed_topologicalClosure _
    refine hclosed.mem_of_tendsto hsum.hasSum (Eventually.of_forall fun s ↦ ?_)
    exact Submodule.le_topologicalClosure _ (sum_mem fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨x, rfl⟩)
  have horth_sub : ∀ y ∈ (⨆ i, (p i).range).topologicalClosure, ⟪x - w, y⟫_ℂ = 0 := by
    have hker_le : (⨆ i, (p i).range).topologicalClosure ≤
        (innerSL ℂ (x - w)).ker := by
      refine Submodule.topologicalClosure_minimal _ ?_ (innerSL ℂ (x - w)).isClosed_ker
      refine iSup_le fun i ↦ ?_
      rintro _ ⟨v, rfl⟩
      change ⟪x - w, p i v⟫_ℂ = 0
      have hw_inner : HasSum (fun j ↦ ⟪p i v, p j x⟫_ℂ) ⟪p i v, w⟫_ℂ :=
        hsum.hasSum.map (innerSL ℂ (p i v)) (innerSL ℂ (p i v)).continuous
      have hsingle : HasSum (fun j ↦ ⟪p i v, p j x⟫_ℂ) ⟪p i v, p i x⟫_ℂ := by
        refine hasSum_single i fun j hji ↦ ?_
        rw [← inner_star_apply, (hp i).isSelfAdjoint.star_eq, ← mul_apply_eq_comp',
          horth hji.symm, zero_apply, inner_zero_right]
      have heq : ⟪p i v, w⟫_ℂ = ⟪p i v, p i x⟫_ℂ := hw_inner.unique hsingle
      have h0 : ⟪p i v, x - w⟫_ℂ = 0 := by
        rw [inner_sub_right, heq]
        have h1 : ⟪p i v, x⟫_ℂ = ⟪v, p i x⟫_ℂ := by
          rw [← inner_star_apply, (hp i).isSelfAdjoint.star_eq]
        have h2 : ⟪p i v, p i x⟫_ℂ = ⟪v, p i x⟫_ℂ := by
          rw [← inner_star_apply, (hp i).isSelfAdjoint.star_eq, proj_apply_self (hp i)]
        rw [h1, h2, sub_self]
      simpa [inner_conj_symm] using congrArg conj h0
    intro y hy
    exact hker_le hy
  have hw_eq : projSup p x = w :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw_mem horth_sub
  rw [hw_eq]
  exact ⟨hsum.hasSum, hpyth⟩

/-- Any family of pairwise orthogonal nonzero $*$-projections on a separable complex Hilbert space
is countable. -/
lemma countable_of_orth_nonzero_proj [TopologicalSpace.SeparableSpace H] {ι : Type*}
    {p : ι → (H →L[ℂ] H)} (hp : ∀ i, IsStarProjection (p i)) (hne : ∀ i, p i ≠ 0)
    (horth : Pairwise fun i j ↦ p i * p j = 0) : Countable ι := by
  have hex : ∀ i : ι, ∃ v : H, ‖v‖ = 1 ∧ p i v = v := fun i ↦ by
    obtain ⟨w, hw⟩ : ∃ w : H, p i w ≠ 0 := by
      by_contra! hall; exact hne i (ContinuousLinearMap.ext hall)
    refine ⟨((‖p i w‖⁻¹ : ℝ) : ℂ) • p i w, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    · rw [map_smul, proj_apply_self (hp i)]
  choose v hv_norm hv_fix using hex
  have hdist : ∀ i j, i ≠ j → 1 ≤ dist (v i) (v j) := fun i j hij ↦ by
    have hinner : ⟪v i, v j⟫_ℂ = 0 := by
      rw [← hv_fix i, ← hv_fix j, ← inner_star_apply, (hp i).isSelfAdjoint.star_eq,
        ← mul_apply_eq_comp', horth hij, zero_apply, inner_zero_right]
    have hsq : ‖v i - v j‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hinner, map_zero, mul_zero, sub_zero, hv_norm i, hv_norm j]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (v i - v j)]
  let B : ι → Set H := fun i ↦ Metric.ball (v i) (1 / 2)
  have hopen : ∀ i, IsOpen (B i) := fun i ↦ Metric.isOpen_ball
  have hnonempty : ∀ i, (B i).Nonempty := fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  have hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j) := fun i j hij ↦ by
    dsimp only
    rw [Set.disjoint_left]
    intro x hxi hxj
    have h1 : dist (v i) (v j) < 1 := by
      calc dist (v i) (v j) ≤ dist (v i) x + dist x (v j) := dist_triangle _ _ _
        _ = dist x (v i) + dist x (v j) := by rw [dist_comm (v i) x]
        _ < 1 / 2 + 1 / 2 := add_lt_add hxi hxj
        _ = 1 := by norm_num
    linarith [hdist i j hij]
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hpick : ∀ i : ι, ∃ d : D, (d : H) ∈ B i := fun i ↦ by
    obtain ⟨d, hdB, hdD⟩ := hD_dense.inter_open_nonempty (B i) (hopen i) (hnonempty i)
    exact ⟨⟨d, hdD⟩, hdB⟩
  choose f hf using hpick
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne_ij
    exact Set.disjoint_left.mp (hdisj hne_ij) (hf i) (hij ▸ hf j)
  have _ : Countable D := hD_count.to_subtype
  exact hf_inj.countable

/-- Strong-operator sum of a family of partial isometries with pairwise orthogonal initial and
final projections. -/
lemma exists_partialIsometry_sum {M : VonNeumannAlgebra H} {ι : Type*}
    (v e f : ι → (H →L[ℂ] H)) (hv : ∀ i, v i ∈ M)
    (he : ∀ i, IsStarProjection (e i)) (hf : ∀ i, IsStarProjection (f i))
    (hinit : ∀ i, star (v i) * v i = e i) (hfin : ∀ i, v i * star (v i) = f i)
    (he_orth : Pairwise fun i j ↦ e i * e j = 0)
    (hf_orth : Pairwise fun i j ↦ f i * f j = 0) :
    ∃ V : H →L[ℂ] H, V ∈ M ∧ star V * V = projSup e ∧ V * star V = projSup f ∧
      ∀ x : H, HasSum (fun i ↦ v i x) (V x) := by
  have hsum_v : ∀ x : H, Summable (fun i ↦ v i x) ∧
      HasSum (fun i ↦ ‖v i x‖ ^ 2) (‖∑' i, v i x‖ ^ 2) := fun x ↦ by
    refine summable_of_orth_of_sum_norm_sq_le (fun i ↦ v i x) ?_ (C := ‖x‖ ^ 2) ?_
    · intro i j hij
      have hfi : f i * v i = v i := final_mul_partialIsometry (hf i) (hfin i)
      have hfj : f j * v j = v j := final_mul_partialIsometry (hf j) (hfin j)
      rw [← hfi, ← hfj, mul_apply_eq_comp', mul_apply_eq_comp', ← inner_star_apply,
        (hf i).isSelfAdjoint.star_eq, ← mul_apply_eq_comp', hf_orth hij, zero_apply,
        inner_zero_right]
    · intro s
      have hnorm : ∀ i, ‖v i x‖ ^ 2 = ‖e i x‖ ^ 2 := fun i ↦ by
        rw [norm_partialIsometry_apply (hinit i) (he i) x]
      simp_rw [hnorm]
      have hhas := (hasSum_projSup_of_orth he he_orth x).2
      calc ∑ i ∈ s, ‖e i x‖ ^ 2 ≤ ‖projSup e x‖ ^ 2 :=
            sum_le_hasSum s (fun _ _ ↦ sq_nonneg _) hhas
        _ ≤ ‖x‖ ^ 2 := by
            have hle := norm_proj_apply_le (isStarProjection_projSup e) x
            nlinarith [norm_nonneg (projSup e x), norm_nonneg x]
  have hnorm_eq : ∀ x : H, ‖∑' i, v i x‖ = ‖projSup e x‖ := fun x ↦ by
    have h1 := (hsum_v x).2
    have h2 : HasSum (fun i ↦ ‖v i x‖ ^ 2) (‖projSup e x‖ ^ 2) := by
      simpa only [norm_partialIsometry_apply (hinit _) (he _) x] using
        (hasSum_projSup_of_orth he he_orth x).2
    have hsq := h1.unique h2
    nlinarith [norm_nonneg (∑' i, v i x), norm_nonneg (projSup e x)]
  let Vlin : H →ₗ[ℂ] H :=
    { toFun := fun x ↦ ∑' i, v i x
      map_add' := fun x y ↦ by
        simp_rw [map_add]
        exact ((hsum_v x).1.hasSum.add (hsum_v y).1.hasSum).tsum_eq
      map_smul' := fun c x ↦ by
        simp_rw [map_smul, RingHom.id_apply]
        exact ((hsum_v x).1.hasSum.const_smul c).tsum_eq }
  let V : H →L[ℂ] H := Vlin.mkContinuous 1 fun x ↦ by
    rw [one_mul]; change ‖∑' i, v i x‖ ≤ ‖x‖
    rw [hnorm_eq x]; exact norm_proj_apply_le (isStarProjection_projSup e) x
  have hV_hasSum : ∀ x : H, HasSum (fun i ↦ v i x) (V x) := fun x ↦ (hsum_v x).1.hasSum
  have hV_mem : V ∈ M := by
    rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro T hT
    ext x
    have h1 : HasSum (fun i ↦ T (v i x)) (T (V x)) := (hV_hasSum x).map T T.continuous
    have h2 : HasSum (fun i ↦ v i (T x)) (V (T x)) := hV_hasSum (T x)
    have hcomm : ∀ i, T (v i x) = v i (T x) := fun i ↦ by
      have h := VonNeumannAlgebra.mem_commutant_iff.mp hT (v i) (hv i)
      exact congrArg (fun S : H →L[ℂ] H ↦ S x) h.symm
    simp_rw [hcomm] at h1
    exact h1.unique h2
  have hV_star_hasSum : ∀ y : H, HasSum (fun i ↦ star (v i) y) (star V y) := fun y ↦ by
    have hsum_st : Summable (fun i ↦ star (v i) y) := by
      refine (summable_of_orth_of_sum_norm_sq_le (fun i ↦ star (v i) y) ?_ (C := ‖y‖ ^ 2) ?_).1
      · intro i j hij
        have hei : e i * star (v i) = star (v i) := by
          simpa [star_mul, (he i).isSelfAdjoint.star_eq] using
            congrArg star (partialIsometry_mul_init (he i) (hinit i))
        have hej : e j * star (v j) = star (v j) := by
          simpa [star_mul, (he j).isSelfAdjoint.star_eq] using
            congrArg star (partialIsometry_mul_init (he j) (hinit j))
        rw [← hei, ← hej, mul_apply_eq_comp', mul_apply_eq_comp', ← inner_star_apply,
          (he i).isSelfAdjoint.star_eq, ← mul_apply_eq_comp', he_orth hij, zero_apply,
          inner_zero_right]
      · intro s
        have hnorm : ∀ i, ‖star (v i) y‖ ^ 2 = ‖f i y‖ ^ 2 := fun i ↦ by
          rw [norm_partialIsometry_apply (v := star (v i)) (by rw [star_star, hfin i]) (hf i) y]
        simp_rw [hnorm]
        have hhas := (hasSum_projSup_of_orth hf hf_orth y).2
        calc ∑ i ∈ s, ‖f i y‖ ^ 2 ≤ ‖projSup f y‖ ^ 2 :=
              sum_le_hasSum s (fun _ _ ↦ sq_nonneg _) hhas
          _ ≤ ‖y‖ ^ 2 := by
              have hle := norm_proj_apply_le (isStarProjection_projSup f) y
              nlinarith [norm_nonneg (projSup f y), norm_nonneg y]
    suffices h : star V y = ∑' i, star (v i) y by rw [h]; exact hsum_st.hasSum
    refine ext_inner_left ℂ fun x ↦ ?_
    rw [inner_star_apply]
    have h1 : HasSum (fun i ↦ ⟪v i x, y⟫_ℂ) ⟪V x, y⟫_ℂ :=
      (hV_hasSum x).map ((innerSL ℂ).flip y) ((innerSL ℂ).flip y).continuous
    have h2 : HasSum (fun i ↦ ⟪x, star (v i) y⟫_ℂ) ⟪x, ∑' i, star (v i) y⟫_ℂ :=
      hsum_st.hasSum.map (innerSL ℂ x) (innerSL ℂ x).continuous
    simp_rw [inner_star_apply] at h2
    exact h1.unique h2
  have hV_init : star V * V = projSup e := by
    ext x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [mul_apply_eq_comp', inner_star_apply]
    have h1 : HasSum (fun i ↦ ⟪V y, v i x⟫_ℂ) ⟪V y, V x⟫_ℂ :=
      (hV_hasSum x).map (innerSL ℂ (V y)) (innerSL ℂ (V y)).continuous
    have hterm : ∀ i, ⟪V y, v i x⟫_ℂ = ⟪y, e i x⟫_ℂ := fun i ↦ by
      have h2 : HasSum (fun j ↦ ⟪v j y, v i x⟫_ℂ) ⟪V y, v i x⟫_ℂ :=
        (hV_hasSum y).map ((innerSL ℂ).flip (v i x)) ((innerSL ℂ).flip (v i x)).continuous
      have hsingle : HasSum (fun j ↦ ⟪v j y, v i x⟫_ℂ) ⟪v i y, v i x⟫_ℂ := by
        refine hasSum_single i fun j hji ↦ ?_
        have hfj : f j * v j = v j := final_mul_partialIsometry (hf j) (hfin j)
        have hfi : f i * v i = v i := final_mul_partialIsometry (hf i) (hfin i)
        rw [← hfj, ← hfi, mul_apply_eq_comp', mul_apply_eq_comp', ← inner_star_apply,
          (hf j).isSelfAdjoint.star_eq, ← mul_apply_eq_comp', hf_orth hji, zero_apply,
          inner_zero_right]
      rw [h2.unique hsingle, ← inner_star_apply, ← mul_apply_eq_comp', hinit i]
    simp_rw [hterm] at h1
    have h3 : HasSum (fun i ↦ ⟪y, e i x⟫_ℂ) ⟪y, projSup e x⟫_ℂ :=
      (hasSum_projSup_of_orth he he_orth x).1.map (innerSL ℂ y) (innerSL ℂ y).continuous
    exact h1.unique h3
  have hV_fin : V * star V = projSup f := by
    ext x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [mul_apply_eq_comp', ← star_apply_inner]
    have h1 : HasSum (fun i ↦ ⟪star V y, star (v i) x⟫_ℂ) ⟪star V y, star V x⟫_ℂ :=
      (hV_star_hasSum x).map (innerSL ℂ (star V y)) (innerSL ℂ (star V y)).continuous
    have hterm : ∀ i, ⟪star V y, star (v i) x⟫_ℂ = ⟪y, f i x⟫_ℂ := fun i ↦ by
      have h2 : HasSum (fun j ↦ ⟪star (v j) y, star (v i) x⟫_ℂ) ⟪star V y, star (v i) x⟫_ℂ :=
        (hV_star_hasSum y).map ((innerSL ℂ).flip (star (v i) x))
          ((innerSL ℂ).flip (star (v i) x)).continuous
      have hsingle : HasSum (fun j ↦ ⟪star (v j) y, star (v i) x⟫_ℂ)
          ⟪star (v i) y, star (v i) x⟫_ℂ := by
        refine hasSum_single i fun j hji ↦ ?_
        have hej : e j * star (v j) = star (v j) := by
          simpa [star_mul, (he j).isSelfAdjoint.star_eq] using
            congrArg star (partialIsometry_mul_init (he j) (hinit j))
        have hei : e i * star (v i) = star (v i) := by
          simpa [star_mul, (he i).isSelfAdjoint.star_eq] using
            congrArg star (partialIsometry_mul_init (he i) (hinit i))
        rw [← hej, ← hei, mul_apply_eq_comp', mul_apply_eq_comp', ← inner_star_apply,
          (he j).isSelfAdjoint.star_eq, ← mul_apply_eq_comp', he_orth hji, zero_apply,
          inner_zero_right]
      rw [h2.unique hsingle, star_apply_inner, ← mul_apply_eq_comp', hfin i]
    simp_rw [hterm] at h1
    have h3 : HasSum (fun i ↦ ⟪y, f i x⟫_ℂ) ⟪y, projSup f x⟫_ℂ :=
      (hasSum_projSup_of_orth hf hf_orth x).1.map (innerSL ℂ y) (innerSL ℂ y).continuous
    exact h1.unique h3
  exact ⟨V, hV_mem, hV_init, hV_fin, hV_hasSum⟩

/-! ### Central Cover and Polar Partial Isometries -/

/-- The central cover $c_M(p)$ of a projection $p \in M$: the orthogonal projection onto the
closed span $\overline{\bigvee_{x \in M} \mathrm{ran}(x p)}$. -/
noncomputable def centralCover (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) : H →L[ℂ] H :=
  (⨆ x : M, (x.1 * p).range).topologicalClosure.starProjection

lemma isStarProjection_centralCover (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) :
    IsStarProjection (centralCover M p) :=
  isStarProjection_starProjection _

lemma centralCover_mem_center {M : VonNeumannAlgebra H} {p : H →L[ℂ] H} (hp : p ∈ M) :
    centralCover M p ∈ M.center := by
  refine starProjection_mem_center_of_invariant (fun y hy ↦ ?_) (fun T hT ↦ ?_)
  · have hmap_le : (⨆ x : M, (x.1 * p).range).map y.toLinearMap ≤ ⨆ x : M, (x.1 * p).range := by
      rw [Submodule.map_iSup]
      refine iSup_le fun x ↦ ?_
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact Submodule.mem_iSup_of_mem ⟨y * x.1, mul_mem hy x.2⟩ ⟨u, by simp [mul_assoc]⟩
    have hmaps : Set.MapsTo y ((⨆ x : M, (x.1 * p).range : Submodule ℂ H) : Set H)
        ((⨆ x : M, (x.1 * p).range : Submodule ℂ H) : Set H) := fun v hv ↦
      hmap_le ⟨v, hv, rfl⟩
    intro v hv
    exact hmaps.closure y.continuous hv
  · have hmap_le : (⨆ x : M, (x.1 * p).range).map T.toLinearMap ≤ ⨆ x : M, (x.1 * p).range := by
      rw [Submodule.map_iSup]
      refine iSup_le fun x ↦ ?_
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      have hcomm : (x.1 * p) * T = T * (x.1 * p) :=
        VonNeumannAlgebra.mem_commutant_iff.mp hT (x.1 * p) (mul_mem x.2 hp)
      exact Submodule.mem_iSup_of_mem x ⟨T u, by
        change (x.1 * p) (T u) = T ((x.1 * p) u)
        rw [← mul_apply_eq_comp', hcomm, mul_apply_eq_comp']⟩
    have hmaps : Set.MapsTo T ((⨆ x : M, (x.1 * p).range : Submodule ℂ H) : Set H)
        ((⨆ x : M, (x.1 * p).range : Submodule ℂ H) : Set H) := fun v hv ↦
      hmap_le ⟨v, hv, rfl⟩
    intro v hv
    exact hmaps.closure T.continuous hv

lemma projLe_centralCover {M : VonNeumannAlgebra H} {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    p * centralCover M p = p := by
  rw [proj_mul_iff_right hp (isStarProjection_centralCover M p)]
  ext x
  change centralCover M p (p x) = p x
  refine Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ ?_)
  exact Submodule.mem_iSup_of_mem (1 : M) ⟨x, by simp⟩

lemma centralCover_le {M : VonNeumannAlgebra H} {p z : H →L[ℂ] H}
    (hp : p ∈ M) (hz : z ∈ M.center) (hzp : IsStarProjection z) (hpz : p * z = p) :
    centralCover M p * z = centralCover M p := by
  rw [proj_mul_iff_right (isStarProjection_centralCover M p) hzp]
  ext v
  have hsub : (⨆ x : M, (x.1 * p).range).topologicalClosure ≤ z.range := by
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_range_of_isStarProjection hzp)
    refine iSup_le fun x ↦ ?_
    rintro _ ⟨u, rfl⟩
    have hcomm : z * x.1 = x.1 * z := M.mul_comm_of_mem_center hz x.2
    have hcomm_p : z * p = p * z := M.mul_comm_of_mem_center hz hp
    have hzp_eq : z * (x.1 * p) = x.1 * p := by
      calc z * (x.1 * p) = x.1 * (z * p) := by rw [← mul_assoc, hcomm, mul_assoc]
        _ = x.1 * p := by rw [hcomm_p, hpz]
    exact ⟨(x.1 * p) u, congrArg (fun T : H →L[ℂ] H ↦ T u) hzp_eq⟩
  rcases hsub (Submodule.starProjection_apply_mem _ v) with ⟨w, hw⟩
  change z ((⨆ x : M, (x.1 * p).range).topologicalClosure.starProjection v) =
    (⨆ x : M, (x.1 * p).range).topologicalClosure.starProjection v
  rw [← hw]
  exact proj_apply_self hzp w

lemma centralCover_zero (M : VonNeumannAlgebra H) : centralCover M 0 = 0 := by
  have h := centralCover_le (M := M) (p := 0) (z := 0) (zero_mem M) (zero_mem M.center)
    isStarProjection_zero_clm (mul_zero 0)
  simpa using h.symm

lemma centralCover_eq_zero_iff {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    (_hp : p ∈ M) (hp_proj : IsStarProjection p) : centralCover M p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ centralCover_zero M⟩
  have h1 := projLe_centralCover (M := M) hp_proj
  rw [h, mul_zero] at h1
  exact h1.symm

lemma centralCover_mono {M : VonNeumannAlgebra H} {p q : H →L[ℂ] H}
    (hp : p ∈ M) (hq : q ∈ M) (hq_proj : IsStarProjection q) (hpq : p * q = p) :
    centralCover M p * centralCover M q = centralCover M p := by
  refine centralCover_le hp (centralCover_mem_center hq) (isStarProjection_centralCover M q) ?_
  calc p * centralCover M q = (p * q) * centralCover M q := by rw [hpq]
    _ = p * (q * centralCover M q) := by rw [mul_assoc]
    _ = p := by rw [projLe_centralCover hq_proj, hpq]

lemma centralCover_of_central {M : VonNeumannAlgebra H} {z : H →L[ℂ] H}
    (hz : z ∈ M.center) (hzp : IsStarProjection z) : centralCover M z = z := by
  have h1 : z * centralCover M z = z := projLe_centralCover hzp
  have h2 : centralCover M z * z = centralCover M z :=
    centralCover_le (M.center_le hz) hz hzp hzp.isIdempotentElem.eq
  exact h2.symm.trans (proj_mul_eq_right hzp (isStarProjection_centralCover M z) h1)

lemma centralCover_mul_central {M : VonNeumannAlgebra H} {p z : H →L[ℂ] H}
    (hp : p ∈ M) (hp_proj : IsStarProjection p)
    (hz : z ∈ M.center) (hz_proj : IsStarProjection z) :
    centralCover M (z * p) = z * centralCover M p := by
  have hzp_mem : z * p ∈ M := mul_mem (M.center_le hz) hp
  have hzp_proj : IsStarProjection (z * p) :=
    isStarProjection_mul_comm hz_proj hp_proj (M.mul_comm_of_mem_center hz hp)
  have hcz_mem : z * centralCover M p ∈ M.center := mul_mem hz (centralCover_mem_center hp)
  have hcz_proj : IsStarProjection (z * centralCover M p) :=
    isStarProjection_mul_comm hz_proj (isStarProjection_centralCover M p)
      (M.mul_comm_of_mem_center hz (M.center_le (centralCover_mem_center hp)))
  have hle1 : centralCover M (z * p) * (z * centralCover M p) = centralCover M (z * p) := by
    refine centralCover_le hzp_mem hcz_mem hcz_proj ?_
    calc (z * p) * (z * centralCover M p)
        = (z * z) * (p * centralCover M p) := by
          rw [mul_assoc z p (z * centralCover M p), ← mul_assoc p z (centralCover M p),
            ← M.mul_comm_of_mem_center hz hp, mul_assoc, mul_assoc]
      _ = z * p := by rw [hz_proj.isIdempotentElem.eq, projLe_centralCover hp_proj]
  have hle_z : centralCover M (z * p) * z = centralCover M (z * p) := by
    refine centralCover_le hzp_mem hz hz_proj ?_
    rw [mul_assoc, ← M.mul_comm_of_mem_center hz hp, ← mul_assoc, hz_proj.isIdempotentElem.eq]
  have hle_z' : z * centralCover M (z * p) = centralCover M (z * p) :=
    proj_mul_eq_right (isStarProjection_centralCover M (z * p)) hz_proj hle_z
  let c : H →L[ℂ] H := centralCover M (z * p) + (1 - z)
  have hc_mem : c ∈ M.center := add_mem (centralCover_mem_center hzp_mem) (sub_mem (one_mem _) hz)
  have horth_c : centralCover M (z * p) * (1 - z) = 0 := by
    rw [mul_sub, mul_one, hle_z, sub_self]
  have hc_proj : IsStarProjection c :=
    (isStarProjection_centralCover M (z * p)).add (isStarProjection_one_sub hz_proj) horth_c
  have hpc : p * c = p := by
    have h1 : p * centralCover M (z * p) = z * p := by
      calc p * centralCover M (z * p)
          = p * (z * centralCover M (z * p)) := by rw [hle_z']
        _ = (z * p) * centralCover M (z * p) := by
          rw [← mul_assoc, ← M.mul_comm_of_mem_center hz hp]
        _ = z * p := projLe_centralCover hzp_proj
    have h2 : p * (1 - z) = p - z * p := by
      rw [mul_sub, mul_one, ← M.mul_comm_of_mem_center hz hp]
    rw [mul_add, h1, h2, add_sub_cancel]
  have hle2 : centralCover M p * c = centralCover M p :=
    centralCover_le hp hc_mem hc_proj hpc
  have hmul : z * centralCover M p = centralCover M (z * p) := by
    have hcomm_cz : centralCover M (z * p) * (z * centralCover M p) =
        (z * centralCover M p) * centralCover M (z * p) :=
      M.mul_comm_of_mem_center (centralCover_mem_center hzp_mem) (M.center_le hcz_mem)
    have hz_comm_cp : z * centralCover M p = centralCover M p * z :=
      M.mul_comm_of_mem_center hz (M.center_le (centralCover_mem_center hp))
    have hzero : z * (centralCover M p * (1 - z)) = 0 := by
      rw [← mul_assoc, hz_comm_cp, mul_assoc, mul_sub, mul_one, hz_proj.isIdempotentElem.eq,
        sub_self, mul_zero]
    calc z * centralCover M p
        = z * (centralCover M p * c) := by rw [hle2]
      _ = z * (centralCover M p * centralCover M (z * p)) +
            z * (centralCover M p * (1 - z)) := by simp only [c, mul_add]
      _ = centralCover M (z * p) := by
          rw [hzero, add_zero, ← mul_assoc, ← hcomm_cz, hle1]
  exact hmul.symm

lemma centralCover_eq_of_murrayVonNeumannEquiv {M : VonNeumannAlgebra H} {v p q : H →L[ℂ] H}
    (hv : v ∈ M) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hinit : star v * v = p) (hfin : v * star v = q) :
    centralCover M p = centralCover M q := by
  have hp_mem : p ∈ M := hinit ▸ mul_mem (star_mem hv) hv
  have hq_mem : q ∈ M := hfin ▸ mul_mem hv (star_mem hv)
  have hle : ∀ (w a b : H →L[ℂ] H), w ∈ M → a ∈ M → b ∈ M → IsStarProjection a →
      IsStarProjection b → star w * w = a → w * star w = b →
      centralCover M b * centralCover M a = centralCover M b := by
    intro w a b hw ha hb ha_p hb_p hwi hwf
    refine centralCover_le hb (centralCover_mem_center ha) (isStarProjection_centralCover M a) ?_
    have hwa : w * a = w := partialIsometry_mul_init ha_p hwi
    calc b * centralCover M a = (w * a) * star w * centralCover M a := by rw [hwa, hwf]
      _ = w * (a * centralCover M a) * star w := by
        rw [mul_assoc (w * a),
          ← M.mul_comm_of_mem_center (centralCover_mem_center ha) (star_mem hw),
          ← mul_assoc (w * a), mul_assoc w a (centralCover M a)]
      _ = b := by rw [projLe_centralCover ha_p, hwa, hwf]
  have h1 := hle v p q hv hp_mem hq_mem hp hq hinit hfin
  have h2 := hle (star v) q p (star_mem hv) hq_mem hp_mem hq hp
    (by rw [star_star, hfin]) (by rw [star_star, hinit])
  exact h2.symm.trans (proj_mul_eq_right (isStarProjection_centralCover M q)
    (isStarProjection_centralCover M p) h1)

/-- If two projections in $M$ have non-orthogonal central covers, there is a nonzero partial
isometry in $M$ with initial projection $\le q$ and final projection $\le p$. -/
lemma exists_nonzero_partialIsometry_of_centralCover_mul_ne_zero {M : VonNeumannAlgebra H}
    {p q : H →L[ℂ] H} (hp : p ∈ M) (hq : q ∈ M)
    (hp_proj : IsStarProjection p) (hq_proj : IsStarProjection q)
    (hcov : centralCover M p * centralCover M q ≠ 0) :
    ∃ v : H →L[ℂ] H, v ∈ M ∧ v ≠ 0 ∧
      IsStarProjection (star v * v) ∧ (star v * v) * q = star v * v ∧
      IsStarProjection (v * star v) ∧ (v * star v) * p = v * star v := by
  have hex : ∃ x ∈ M, p * x * q ≠ 0 := by
    by_contra! hall
    have hq_vanish : q * centralCover M p = 0 := by
      ext u
      have horth : ∀ y : M, ∀ w : H, q ((y.1 * p) w) = 0 := fun y w ↦ by
        have h1 : p * (star y.1) * q = 0 := hall (star y.1) (star_mem y.2)
        have h2 := congrArg star h1
        simp only [star_mul, star_star, star_zero, hp_proj.isSelfAdjoint.star_eq,
          hq_proj.isSelfAdjoint.star_eq, mul_assoc] at h2
        exact congrArg (fun T : H →L[ℂ] H ↦ T w) h2
      have hmem : centralCover M p u ∈ (⨆ y : M, (y.1 * p).range).topologicalClosure :=
        Submodule.starProjection_apply_mem _ u
      have hker : (⨆ y : M, (y.1 * p).range).topologicalClosure ≤ q.ker := by
        refine Submodule.topologicalClosure_minimal _ ?_ q.isClosed_ker
        refine iSup_le fun y ↦ ?_
        rintro _ ⟨w, rfl⟩
        exact horth y w
      exact hker hmem
    have hq_le : q * (1 - centralCover M p) = q := by
      rw [mul_sub, mul_one, hq_vanish, sub_zero]
    have hcov_le : centralCover M q * (1 - centralCover M p) = centralCover M q :=
      centralCover_le hq (sub_mem (one_mem _) (centralCover_mem_center hp))
        (isStarProjection_one_sub (isStarProjection_centralCover M p)) hq_le
    rw [mul_sub, mul_one, sub_eq_self] at hcov_le
    exact hcov (proj_orth_symm (isStarProjection_centralCover M q)
      (isStarProjection_centralCover M p) hcov_le)
  rcases hex with ⟨x, hxM, hT_ne⟩
  set T : H →L[ℂ] H := p * x * q
  have hT_mem : T ∈ M := mul_mem (mul_mem hp hxM) hq
  set v : H →L[ℂ] H := T.polarFactor
  have hv_mem : v ∈ M := M.polarFactor_mem hT_mem
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : v * T.modulus = T := T.polarFactor_comp_modulus
    rw [hv0, zero_mul] at h1
    exact hT_ne h1.symm
  have hinit_eq : star v * v = T.kerᗮ.starProjection := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
    exact T.adjoint_polarFactor_comp_polarFactor
  have hfin_eq : v * star v = T.range.topologicalClosure.starProjection := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
    exact T.polarFactor_comp_adjoint_polarFactor
  have hinit_proj : IsStarProjection (star v * v) := hinit_eq ▸ isStarProjection_starProjection _
  have hfin_proj : IsStarProjection (v * star v) := hfin_eq ▸ isStarProjection_starProjection _
  have hinit_le : (star v * v) * q = star v * v := by
    rw [proj_mul_iff_right hinit_proj hq_proj, hinit_eq]
    ext u
    have hsub : T.kerᗮ ≤ q.range := by
      intro w hw
      have hrem_ker : w - q w ∈ T.ker := by
        change (p * x * q) (w - q w) = 0
        simp only [mul_apply_eq_comp', map_sub, proj_apply_self hq_proj, sub_self]
      have h1 : ⟪w, w - q w⟫_ℂ = 0 := by
        have h := hw (w - q w) hrem_ker
        simpa [inner_conj_symm] using congrArg conj h
      have h2 : ⟪q w, w - q w⟫_ℂ = 0 := by
        rw [← inner_star_apply, hq_proj.isSelfAdjoint.star_eq, map_sub, proj_apply_self hq_proj,
          sub_self, inner_zero_right]
      have h3 : ⟪w - q w, w - q w⟫_ℂ = 0 := by
        rw [inner_sub_left, h1, h2, sub_self]
      have h4 : w - q w = 0 := inner_self_eq_zero.mp h3
      exact ⟨w, (sub_eq_zero.mp h4).symm⟩
    rcases hsub (Submodule.starProjection_apply_mem _ u) with ⟨w, hw⟩
    change q (T.kerᗮ.starProjection u) = T.kerᗮ.starProjection u
    rw [← hw]
    exact proj_apply_self hq_proj w
  have hfin_le : (v * star v) * p = v * star v := by
    rw [proj_mul_iff_right hfin_proj hp_proj, hfin_eq]
    ext u
    have hsub : T.range.topologicalClosure ≤ p.range := by
      refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_range_of_isStarProjection hp_proj)
      rintro _ ⟨w, rfl⟩
      exact ⟨(x * q) w, by simp [T, mul_assoc]⟩
    rcases hsub (Submodule.starProjection_apply_mem _ u) with ⟨w, hw⟩
    change p (T.range.topologicalClosure.starProjection u) =
      T.range.topologicalClosure.starProjection u
    rw [← hw]
    exact proj_apply_self hp_proj w
  exact ⟨v, hv_mem, hv_ne, hinit_proj, hinit_le, hfin_proj, hfin_le⟩

/-! ### Abelian Projections and Murray–von Neumann Comparison -/

/-- A projection $p \in M$ is abelian if $p M p$ is commutative. -/
def IsAbelianProj (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop :=
  p ∈ M ∧ IsStarProjection p ∧
    ∀ x ∈ M, ∀ y ∈ M, (p * x * p) * (p * y * p) = (p * y * p) * (p * x * p)

lemma isAbelianProj_zero (M : VonNeumannAlgebra H) : IsAbelianProj M 0 :=
  ⟨zero_mem M, isStarProjection_zero_clm, fun _ _ _ _ ↦ by simp⟩

lemma isAbelianProj_of_le {M : VonNeumannAlgebra H} {e p : H →L[ℂ] H}
    (hp : IsAbelianProj M p) (he : e ∈ M) (he_proj : IsStarProjection e) (hep : e * p = e) :
    IsAbelianProj M e := by
  have hpe : p * e = e := proj_mul_eq_right he_proj hp.2.1 hep
  refine ⟨he, he_proj, fun x hx y hy ↦ ?_⟩
  have hcut : ∀ a : H →L[ℂ] H, e * a * e = p * (e * a * e) * p := fun a ↦ by
    calc e * a * e = (p * e) * a * (e * p) := by rw [hpe, hep]
      _ = p * (e * a * e) * p := by simp only [mul_assoc]
  rw [hcut x, hcut y]
  exact hp.2.2 (e * x * e) (mul_mem (mul_mem he hx) he) (e * y * e) (mul_mem (mul_mem he hy) he)

lemma isAbelianProj_mul_central {M : VonNeumannAlgebra H} {p z : H →L[ℂ] H}
    (hp : IsAbelianProj M p) (hz : z ∈ M.center) (hz_proj : IsStarProjection z) :
    IsAbelianProj M (z * p) := by
  refine isAbelianProj_of_le hp (mul_mem (M.center_le hz) hp.1)
    (isStarProjection_mul_comm hz_proj hp.2.1 (M.mul_comm_of_mem_center hz hp.1)) ?_
  rw [mul_assoc, hp.2.1.isIdempotentElem.eq]

lemma isAbelianProj_of_murrayVonNeumannEquiv {M : VonNeumannAlgebra H} {v p q : H →L[ℂ] H}
    (hv : v ∈ M) (hp : IsAbelianProj M p) (hq : IsStarProjection q)
    (hinit : star v * v = p) (hfin : v * star v = q) :
    IsAbelianProj M q := by
  have hq_mem : q ∈ M := hfin ▸ mul_mem hv (star_mem hv)
  have hvp : v * p = v := partialIsometry_mul_init hp.2.1 hinit
  have hpv : p * star v = star v := by
    simpa [star_mul, hp.2.1.isSelfAdjoint.star_eq] using congrArg star hvp
  refine ⟨hq_mem, hq, fun x hx y hy ↦ ?_⟩
  have hrew : ∀ a : H →L[ℂ] H, q * a * q = v * (p * (star v * a * v) * p) * star v := fun a ↦ by
    rw [← hfin]
    calc (v * star v) * a * (v * star v)
        = (v * p) * (star v * a * v) * (p * star v) := by
          rw [hvp, hpv]; simp only [mul_assoc]
      _ = v * (p * (star v * a * v) * p) * star v := by simp only [mul_assoc]
  rw [hrew x, hrew y]
  have hcomm := hp.2.2 (star v * x * v) (mul_mem (mul_mem (star_mem hv) hx) hv)
    (star v * y * v) (mul_mem (mul_mem (star_mem hv) hy) hv)
  calc (v * (p * (star v * x * v) * p) * star v) * (v * (p * (star v * y * v) * p) * star v)
      = v * ((p * (star v * x * v) * p) * (star v * v) * (p * (star v * y * v) * p)) * star v := by
        simp only [mul_assoc]
    _ = v * ((p * (star v * x * v) * p) * (p * (star v * y * v) * p)) * star v := by
        rw [hinit]; simp only [mul_assoc, hp.2.1.isIdempotentElem.eq]
    _ = v * ((p * (star v * y * v) * p) * (p * (star v * x * v) * p)) * star v := by rw [hcomm]
    _ = v * ((p * (star v * y * v) * p) * (star v * v) * (p * (star v * x * v) * p)) * star v := by
        rw [hinit]; simp only [mul_assoc, hp.2.1.isIdempotentElem.eq]
    _ = (v * (p * (star v * y * v) * p) * star v) * (v * (p * (star v * x * v) * p) * star v) := by
        simp only [mul_assoc]

/-- Every subprojection $e \le p$ of an abelian projection $p \in M$ is a central cut
$e = c_M(e) p$. -/
lemma eq_centralCover_mul_of_le_abelian {M : VonNeumannAlgebra H} {e p : H →L[ℂ] H}
    (hp : IsAbelianProj M p) (he : e ∈ M) (he_proj : IsStarProjection e) (hep : e * p = e) :
    e = centralCover M e * p := by
  have hcp_mem : centralCover M e * p ∈ M :=
    mul_mem (M.center_le (centralCover_mem_center he)) hp.1
  have hcp_proj : IsStarProjection (centralCover M e * p) :=
    isStarProjection_mul_comm (isStarProjection_centralCover M e) hp.2.1
      (M.mul_comm_of_mem_center (centralCover_mem_center he) hp.1)
  have he_le_cp : e * (centralCover M e * p) = e := by
    rw [← mul_assoc, projLe_centralCover he_proj, hep]
  let r : H →L[ℂ] H := centralCover M e * p - e
  have hr_mem : r ∈ M := sub_mem hcp_mem he
  have hr_proj : IsStarProjection r := isStarProjection_sub_of_le he_proj hcp_proj he_le_cp
  have hr_le_p : r * p = r := by
    rw [sub_mul, mul_assoc, hp.2.1.isIdempotentElem.eq, hep]
  have hr_le_ce : r * centralCover M e = r := by
    rw [sub_mul, mul_assoc,
      ← M.mul_comm_of_mem_center (centralCover_mem_center he) hp.1, ← mul_assoc,
      (isStarProjection_centralCover M e).isIdempotentElem.eq, projLe_centralCover he_proj]
  have hre : r * e = 0 := by
    have hcp_e : (centralCover M e * p) * e = e := proj_mul_eq_right he_proj hcp_proj he_le_cp
    rw [sub_mul, hcp_e, he_proj.isIdempotentElem.eq, sub_self]
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hcr_le : centralCover M r * centralCover M e = centralCover M r :=
      centralCover_le hr_mem (centralCover_mem_center he) (isStarProjection_centralCover M e)
        hr_le_ce
    have hcr_ne : centralCover M r ≠ 0 := by
      rwa [ne_eq, centralCover_eq_zero_iff hr_mem hr_proj]
    have hcov_ne : centralCover M e * centralCover M r ≠ 0 := by
      rw [proj_mul_eq_right (isStarProjection_centralCover M r)
        (isStarProjection_centralCover M e) hcr_le]
      exact hcr_ne
    obtain ⟨v, hv_mem, hv_ne, hv_init_p, hv_init_le, hv_fin_p, hv_fin_le⟩ :=
      exists_nonzero_partialIsometry_of_centralCover_mul_ne_zero he hr_mem he_proj hr_proj hcov_ne
    have hve : e * v = v := by
      have h1 : (v * star v) * v = v := final_mul_partialIsometry hv_fin_p rfl
      have h2 : e * (v * star v) = v * star v := proj_mul_eq_right hv_fin_p he_proj hv_fin_le
      calc e * v = e * ((v * star v) * v) := by rw [h1]
        _ = (e * (v * star v)) * v := by rw [← mul_assoc]
        _ = v := by rw [h2, h1]
    have hvr : v * r = v := by
      have h1 : v * (star v * v) = v := partialIsometry_mul_init hv_init_p rfl
      calc v * r = (v * (star v * v)) * r := by rw [h1]
        _ = v * ((star v * v) * r) := by rw [mul_assoc]
        _ = v := by rw [hv_init_le, h1]
    have hpe : p * e = e := proj_mul_eq_right he_proj hp.2.1 hep
    have hv_corner : p * v * p = v := by
      calc p * v * p = p * ((e * v) * r) * p := by rw [hve, hvr]
        _ = ((p * e) * v) * (r * p) := by simp only [mul_assoc]
        _ = v := by rw [hpe, hve, hr_le_p, hvr]
    have he_corner : p * e * p = e := by rw [hpe, hep]
    have hcomm := hp.2.2 e he v hv_mem
    rw [he_corner, hv_corner, hve] at hcomm
    have hve0 : v * e = 0 := by
      rw [← hvr, mul_assoc, hre, mul_zero]
    rw [hve0] at hcomm
    exact hv_ne hcomm
  exact (sub_eq_zero.mp hr_zero).symm

/-- Two abelian projections in $M$ with the same central cover are Murray–von Neumann equivalent
in $M$. -/
theorem abelian_equiv_of_centralCover_eq {M : VonNeumannAlgebra H} {p q : H →L[ℂ] H}
    (hp : IsAbelianProj M p) (hq : IsAbelianProj M q)
    (hcov : centralCover M p = centralCover M q) :
    ∃ u : H →L[ℂ] H, u ∈ M ∧ star u * u = p ∧ u * star u = q := by
  let P : Set (Set (H →L[ℂ] H)) :=
    {S | (∀ v ∈ S, v ∈ M ∧ v ≠ 0 ∧ IsStarProjection (star v * v) ∧ (star v * v) * p = star v * v ∧
          IsStarProjection (v * star v) ∧ (v * star v) * q = v * star v) ∧
        (∀ v₁ ∈ S, ∀ v₂ ∈ S, v₁ ≠ v₂ →
          (star v₁ * v₁) * (star v₂ * v₂) = 0 ∧ (v₁ * star v₁) * (v₂ * star v₂) = 0)}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro v ⟨s, hsc, hvs⟩; exact (hc hsc).1 v hvs
    · rintro v₁ ⟨s₁, hs₁, hv₁⟩ v₂ ⟨s₂, hs₂, hv₂⟩ hne
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hc hs₂).2 v₁ (h12 hv₁) v₂ hv₂ hne
      · exact (hc hs₁).2 v₁ hv₁ v₂ (h21 hv₂) hne
  obtain ⟨S, hSP, hSmax⟩ := zorn_subset P hchain
  obtain ⟨u, hu_mem, hu_init, hu_fin, _⟩ := exists_partialIsometry_sum
    (M := M) (fun v : S ↦ v.1) (fun v : S ↦ star v.1 * v.1) (fun v : S ↦ v.1 * star v.1)
    (fun v ↦ (hSP.1 v.1 v.2).1)
    (fun v ↦ (hSP.1 v.1 v.2).2.2.1)
    (fun v ↦ (hSP.1 v.1 v.2).2.2.2.2.1)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun v₁ v₂ hne ↦ (hSP.2 v₁.1 v₁.2 v₂.1 v₂.2 (fun h ↦ hne (Subtype.ext h))).1)
    (fun v₁ v₂ hne ↦ (hSP.2 v₁.1 v₁.2 v₂.1 v₂.2 (fun h ↦ hne (Subtype.ext h))).2)
  set e : H →L[ℂ] H := projSup (fun v : S ↦ star v.1 * v.1)
  set f : H →L[ℂ] H := projSup (fun v : S ↦ v.1 * star v.1)
  have he_proj : IsStarProjection e := isStarProjection_projSup _
  have hf_proj : IsStarProjection f := isStarProjection_projSup _
  have he_mem : e ∈ M := hu_init ▸ mul_mem (star_mem hu_mem) hu_mem
  have hf_mem : f ∈ M := hu_fin ▸ mul_mem hu_mem (star_mem hu_mem)
  have he_le_p : e * p = e :=
    projSup_le (fun v ↦ (hSP.1 v.1 v.2).2.2.1) hp.2.1 (fun v ↦ (hSP.1 v.1 v.2).2.2.2.1)
  have hf_le_q : f * q = f :=
    projSup_le (fun v ↦ (hSP.1 v.1 v.2).2.2.2.2.1) hq.2.1 (fun v ↦ (hSP.1 v.1 v.2).2.2.2.2.2)
  have hcov_ef : centralCover M e = centralCover M f :=
    centralCover_eq_of_murrayVonNeumannEquiv hu_mem he_proj hf_proj hu_init hu_fin
  have he_eq : e = centralCover M e * p :=
    eq_centralCover_mul_of_le_abelian hp he_mem he_proj he_le_p
  have hf_eq : f = centralCover M e * q := by
    rw [hcov_ef]; exact eq_centralCover_mul_of_le_abelian hq hf_mem hf_proj hf_le_q
  let p' : H →L[ℂ] H := p - e
  let q' : H →L[ℂ] H := q - f
  have hp'_eq : p' = (1 - centralCover M e) * p := by
    change p - e = (1 - centralCover M e) * p
    rw [sub_mul, one_mul, ← he_eq]
  have hq'_eq : q' = (1 - centralCover M e) * q := by
    change q - f = (1 - centralCover M e) * q
    rw [sub_mul, one_mul, ← hf_eq]
  have hp'_mem : p' ∈ M := sub_mem hp.1 he_mem
  have hq'_mem : q' ∈ M := sub_mem hq.1 hf_mem
  have hp'_proj : IsStarProjection p' := isStarProjection_sub_of_le he_proj hp.2.1 he_le_p
  have hq'_proj : IsStarProjection q' := isStarProjection_sub_of_le hf_proj hq.2.1 hf_le_q
  have hcov_p'q' : centralCover M p' = centralCover M q' := by
    rw [hp'_eq, hq'_eq,
      centralCover_mul_central hp.1 hp.2.1 (sub_mem (one_mem _) (centralCover_mem_center he_mem))
        (isStarProjection_one_sub (isStarProjection_centralCover M e)),
      centralCover_mul_central hq.1 hq.2.1 (sub_mem (one_mem _) (centralCover_mem_center he_mem))
        (isStarProjection_one_sub (isStarProjection_centralCover M e)), hcov]
  have hp'_zero : p' = 0 := by
    by_contra hp'_ne
    have hcov_ne : centralCover M q' * centralCover M p' ≠ 0 := by
      rw [hcov_p'q', (isStarProjection_centralCover M q').isIdempotentElem.eq,
        ne_eq, centralCover_eq_zero_iff hq'_mem hq'_proj]
      intro hq0
      have hcp0 : centralCover M p' = 0 := by rw [hcov_p'q', hq0, centralCover_zero]
      exact hp'_ne ((centralCover_eq_zero_iff hp'_mem hp'_proj).mp hcp0)
    obtain ⟨w, hw_mem, hw_ne, hw_init_p, hw_init_le, hw_fin_p, hw_fin_le⟩ :=
      exists_nonzero_partialIsometry_of_centralCover_mul_ne_zero hq'_mem hp'_mem hq'_proj hp'_proj
        hcov_ne
    have hp'_le_p : p' * p = p' := by rw [sub_mul, hp.2.1.isIdempotentElem.eq, he_le_p]
    have hq'_le_q : q' * q = q' := by rw [sub_mul, hq.2.1.isIdempotentElem.eq, hf_le_q]
    have hw_init_p' : (star w * w) * p = star w * w := by
      rw [← hw_init_le, mul_assoc, hp'_le_p]
    have hw_fin_q' : (w * star w) * q = w * star w := by
      rw [← hw_fin_le, mul_assoc, hq'_le_q]
    have horth_e : ∀ v ∈ S, (star w * w) * (star v * v) = 0 := fun v hv ↦ by
      have hv_le_e : (star v * v) * e = star v * v :=
        projLe_projSup (p := fun x : S ↦ star x.1 * x.1)
          (fun x ↦ (hSP.1 x.1 x.2).2.2.1) ⟨v, hv⟩
      have hp'e : p' * e = 0 := by
        rw [sub_mul, proj_mul_eq_right he_proj hp.2.1 he_le_p, he_proj.isIdempotentElem.eq,
          sub_self]
      calc (star w * w) * (star v * v)
          = (star w * w) * p' * (e * (star v * v)) := by
            rw [hw_init_le, proj_mul_eq_right (hSP.1 v hv).2.2.1 he_proj hv_le_e]
        _ = (star w * w) * (p' * e) * (star v * v) := by simp only [mul_assoc]
        _ = 0 := by rw [hp'e, mul_zero, zero_mul]
    have horth_f : ∀ v ∈ S, (w * star w) * (v * star v) = 0 := fun v hv ↦ by
      have hv_le_f : (v * star v) * f = v * star v :=
        projLe_projSup (p := fun x : S ↦ x.1 * star x.1)
          (fun x ↦ (hSP.1 x.1 x.2).2.2.2.2.1) ⟨v, hv⟩
      have hq'f : q' * f = 0 := by
        rw [sub_mul, proj_mul_eq_right hf_proj hq.2.1 hf_le_q, hf_proj.isIdempotentElem.eq,
          sub_self]
      calc (w * star w) * (v * star v)
          = (w * star w) * q' * (f * (v * star v)) := by
            rw [hw_fin_le, proj_mul_eq_right (hSP.1 v hv).2.2.2.2.1 hf_proj hv_le_f]
        _ = (w * star w) * (q' * f) * (v * star v) := by simp only [mul_assoc]
        _ = 0 := by rw [hq'f, mul_zero, zero_mul]
    have hw_not_mem : w ∉ S := fun hwS ↦ by
      have h0 := horth_e w hwS
      rw [hw_init_p.isIdempotentElem.eq] at h0
      exact hw_ne (star_mul_self_eq_zero.mp h0)
    have hSw_in_P : insert w S ∈ P := by
      refine ⟨?_, ?_⟩
      · rintro v (rfl | hv)
        · exact ⟨hw_mem, hw_ne, hw_init_p, hw_init_p', hw_fin_p, hw_fin_q'⟩
        · exact hSP.1 v hv
      · rintro v₁ (rfl | hv₁) v₂ (rfl | hv₂) hne
        · exact absurd rfl hne
        · exact ⟨horth_e v₂ hv₂, horth_f v₂ hv₂⟩
        · exact ⟨proj_orth_symm hw_init_p (hSP.1 v₁ hv₁).2.2.1 (horth_e v₁ hv₁),
            proj_orth_symm hw_fin_p (hSP.1 v₁ hv₁).2.2.2.2.1 (horth_f v₁ hv₁)⟩
        · exact hSP.2 v₁ hv₁ v₂ hv₂ hne
    have hsub : insert w S ⊆ S := hSmax hSw_in_P (Set.subset_insert w S)
    exact hw_not_mem (hsub (Set.mem_insert w S))
  have hq'_zero : q' = 0 := by
    have h1 : centralCover M q' = 0 := by rw [← hcov_p'q', hp'_zero, centralCover_zero]
    exact (centralCover_eq_zero_iff hq'_mem hq'_proj).mp h1
  have he_eq_p : e = p := (sub_eq_zero.mp hp'_zero).symm
  have hf_eq_q : f = q := (sub_eq_zero.mp hq'_zero).symm
  exact ⟨u, hu_mem, hu_init.trans he_eq_p, hu_fin.trans hf_eq_q⟩

/-- Every projection $q \in M$ in a Type I von Neumann algebra dominates an abelian projection
$p \le q$ with the same central cover. -/
theorem exists_abelian_of_isTypeI {M : VonNeumannAlgebra H} (hI : M.IsTypeI)
    {q : H →L[ℂ] H} (hq : q ∈ M) (hq_proj : IsStarProjection q) :
    ∃ p : H →L[ℂ] H, IsAbelianProj M p ∧ p * q = p ∧ centralCover M p = centralCover M q := by
  let P : Set (Set (H →L[ℂ] H)) :=
    {S | (∀ a ∈ S, IsAbelianProj M a ∧ a ≠ 0 ∧ a * q = a) ∧
        (∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ ≠ a₂ → centralCover M a₁ * centralCover M a₂ = 0)}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro a ⟨s, hsc, has⟩; exact (hc hsc).1 a has
    · rintro a₁ ⟨s₁, hs₁, ha₁⟩ a₂ ⟨s₂, hs₂, ha₂⟩ hne
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hc hs₂).2 a₁ (h12 ha₁) a₂ ha₂ hne
      · exact (hc hs₁).2 a₁ ha₁ a₂ (h21 ha₂) hne
  obtain ⟨S, hSP, hSmax⟩ := zorn_subset P hchain
  set p : H →L[ℂ] H := projSup (fun a : S ↦ a.1)
  have hp_mem : p ∈ M := projSup_mem (fun a ↦ (hSP.1 a.1 a.2).1.1)
  have hp_proj : IsStarProjection p := isStarProjection_projSup _
  have hp_le_q : p * q = p :=
    projSup_le (fun a ↦ (hSP.1 a.1 a.2).1.2.1) hq_proj (fun a ↦ (hSP.1 a.1 a.2).2.2)
  have horth_S : Pairwise fun a₁ a₂ : S ↦ a₁.1 * a₂.1 = 0 := fun a₁ a₂ hne ↦ by
    have hcov0 := hSP.2 a₁.1 a₁.2 a₂.1 a₂.2 (fun h ↦ hne (Subtype.ext h))
    have h1 := projLe_centralCover (M := M) (hSP.1 a₁.1 a₁.2).1.2.1
    have h2 := proj_mul_eq_right (hSP.1 a₂.1 a₂.2).1.2.1 (isStarProjection_centralCover M a₂.1)
      (projLe_centralCover (M := M) (hSP.1 a₂.1 a₂.2).1.2.1)
    calc a₁.1 * a₂.1 = (a₁.1 * centralCover M a₁.1) * (centralCover M a₂.1 * a₂.1) := by
          rw [h1, h2]
      _ = a₁.1 * (centralCover M a₁.1 * centralCover M a₂.1) * a₂.1 := by simp only [mul_assoc]
      _ = 0 := by rw [hcov0, mul_zero, zero_mul]
  have hcross : ∀ a₁ a₂ : S, a₁ ≠ a₂ → ∀ x ∈ M, a₁.1 * x * a₂.1 = 0 := fun a₁ a₂ hne x hx ↦ by
    have hcov0 := hSP.2 a₁.1 a₁.2 a₂.1 a₂.2 (fun h ↦ hne (Subtype.ext h))
    have h1 := projLe_centralCover (M := M) (hSP.1 a₁.1 a₁.2).1.2.1
    have h2 := proj_mul_eq_right (hSP.1 a₂.1 a₂.2).1.2.1 (isStarProjection_centralCover M a₂.1)
      (projLe_centralCover (M := M) (hSP.1 a₂.1 a₂.2).1.2.1)
    have hcomm_x : centralCover M a₂.1 * x = x * centralCover M a₂.1 :=
      M.mul_comm_of_mem_center (centralCover_mem_center (hSP.1 a₂.1 a₂.2).1.1) hx
    calc a₁.1 * x * a₂.1
        = (a₁.1 * centralCover M a₁.1) * x * (centralCover M a₂.1 * a₂.1) := by rw [h1, h2]
      _ = (a₁.1 * centralCover M a₁.1) * (x * centralCover M a₂.1) * a₂.1 := by
          simp only [mul_assoc]
      _ = (a₁.1 * centralCover M a₁.1) * (centralCover M a₂.1 * x) * a₂.1 := by rw [← hcomm_x]
      _ = a₁.1 * (centralCover M a₁.1 * centralCover M a₂.1) * x * a₂.1 := by simp only [mul_assoc]
      _ = 0 := by rw [hcov0, mul_zero, zero_mul, zero_mul]
  have hp_ab : IsAbelianProj M p := by
    refine ⟨hp_mem, hp_proj, fun x hx y hy ↦ ?_⟩
    have ha_cut : ∀ a : S, ∀ z ∈ M, a.1 * z * p = a.1 * z * a.1 := fun a z hz ↦ by
      ext v
      have h1 : HasSum (fun b : S ↦ (a.1 * z) (b.1 v)) ((a.1 * z) (p v)) :=
        (hasSum_projSup_of_orth (fun b : S ↦ (hSP.1 b.1 b.2).1.2.1) horth_S v).1.map
          (a.1 * z) (a.1 * z).continuous
      have h2 : HasSum (fun b : S ↦ (a.1 * z) (b.1 v)) ((a.1 * z) (a.1 v)) := by
        refine hasSum_single a fun b hba ↦ ?_
        have h0 := hcross a b hba.symm z hz
        exact congrArg (fun T : H →L[ℂ] H ↦ T v) h0
      exact h1.unique h2
    have ha_comm : ∀ a : S, a.1 * ((p * x * p) * (p * y * p)) =
        a.1 * ((p * y * p) * (p * x * p)) := fun a ↦ by
      have hap : a.1 * p = a.1 := projLe_projSup (fun b : S ↦ (hSP.1 b.1 b.2).1.2.1) a
      have ha_idem : a.1 * a.1 = a.1 := (hSP.1 a.1 a.2).1.2.1.isIdempotentElem.eq
      have hstep : ∀ z w : H →L[ℂ] H, z ∈ M → w ∈ M →
          a.1 * ((p * z * p) * (p * w * p)) = (a.1 * z * a.1) * (a.1 * w * a.1) := by
        intro z w hz hw
        calc a.1 * ((p * z * p) * (p * w * p))
            = (a.1 * p) * z * p * (p * w * p) := by simp only [mul_assoc]
          _ = (a.1 * z * p) * (p * w * p) := by rw [hap]
          _ = (a.1 * z * a.1) * (p * w * p) := by rw [ha_cut a z hz]
          _ = (a.1 * z) * ((a.1 * p) * w * p) := by simp only [mul_assoc]
          _ = (a.1 * z) * (a.1 * w * a.1) := by rw [hap, ha_cut a w hw]
          _ = (a.1 * z * (a.1 * a.1)) * (w * a.1) := by rw [ha_idem]; simp only [mul_assoc]
          _ = (a.1 * z * a.1) * (a.1 * w * a.1) := by simp only [mul_assoc]
      rw [hstep x y hx hy, hstep y x hy hx]
      exact (hSP.1 a.1 a.2).1.2.2 x hx y hy
    ext v
    have hL : HasSum (fun a : S ↦ a.1 (((p * x * p) * (p * y * p)) v))
        (p (((p * x * p) * (p * y * p)) v)) :=
      (hasSum_projSup_of_orth (fun b : S ↦ (hSP.1 b.1 b.2).1.2.1) horth_S _).1
    have hR : HasSum (fun a : S ↦ a.1 (((p * y * p) * (p * x * p)) v))
        (p (((p * y * p) * (p * x * p)) v)) :=
      (hasSum_projSup_of_orth (fun b : S ↦ (hSP.1 b.1 b.2).1.2.1) horth_S _).1
    have hterm : ∀ a : S, a.1 (((p * x * p) * (p * y * p)) v) =
        a.1 (((p * y * p) * (p * x * p)) v) := fun a ↦
      congrArg (fun T : H →L[ℂ] H ↦ T v) (ha_comm a)
    simp_rw [hterm] at hL
    have heq := hL.unique hR
    have hfix : ∀ z w : H →L[ℂ] H, p (((p * z * p) * (p * w * p)) v) =
        ((p * z * p) * (p * w * p)) v := fun z w ↦ by
      have : p * ((p * z * p) * (p * w * p)) = (p * z * p) * (p * w * p) := by
        simp only [← mul_assoc, hp_proj.isIdempotentElem.eq]
      exact congrArg (fun T : H →L[ℂ] H ↦ T v) this
    rwa [hfix x y, hfix y x] at heq
  have hcov_le : centralCover M p * centralCover M q = centralCover M p :=
    centralCover_mono hp_mem hq hq_proj hp_le_q
  let zrem : H →L[ℂ] H := centralCover M q - centralCover M p
  have hzrem_mem : zrem ∈ M.center :=
    sub_mem (centralCover_mem_center hq) (centralCover_mem_center hp_mem)
  have hzrem_proj : IsStarProjection zrem :=
    isStarProjection_sub_of_le (isStarProjection_centralCover M p)
      (isStarProjection_centralCover M q) hcov_le
  have hzrem_zero : zrem = 0 := by
    by_contra hzrem_ne
    have hzrem_sub : (⟨zrem, M.center_le hzrem_mem⟩ : M) ≠ 0 :=
      fun h ↦ hzrem_ne (congrArg Subtype.val h)
    have hzrem_cent : VonNeumannAlgebra.IsCentralProjection (⟨zrem, M.center_le hzrem_mem⟩ : M) :=
      ⟨isStarProjection_iff'.mpr ⟨Subtype.ext hzrem_proj.isIdempotentElem.eq,
          Subtype.ext hzrem_proj.isSelfAdjoint.star_eq⟩,
        fun x ↦ Subtype.ext (M.mul_comm_of_mem_center hzrem_mem x.2)⟩
    obtain ⟨a₀, ha₀_ne, ha₀_le, ha₀_ab⟩ := hI ⟨zrem, M.center_le hzrem_mem⟩ hzrem_sub hzrem_cent
    have ha₀_proj : IsStarProjection (a₀ : H →L[ℂ] H) :=
      isStarProjection_iff_clm.mpr ⟨congrArg Subtype.val ha₀_ab.1.isIdempotentElem.eq,
        congrArg Subtype.val ha₀_ab.1.isSelfAdjoint.star_eq⟩
    have ha₀_ab' : IsAbelianProj M (a₀ : H →L[ℂ] H) :=
      ⟨a₀.2, ha₀_proj, fun x hx y hy ↦
        congrArg Subtype.val (ha₀_ab.2 ⟨x, hx⟩ ⟨y, hy⟩)⟩
    have ha₀_le_zrem : (a₀ : H →L[ℂ] H) * zrem = a₀ := congrArg Subtype.val ha₀_le
    have ha₀_ne' : (a₀ : H →L[ℂ] H) ≠ 0 := fun h ↦ ha₀_ne (Subtype.ext h)
    have hcov_a₀_le : centralCover M (a₀ : H →L[ℂ] H) * zrem = centralCover M (a₀ : H →L[ℂ] H) :=
      centralCover_le a₀.2 hzrem_mem hzrem_proj ha₀_le_zrem
    have hq'_mem : zrem * q ∈ M := mul_mem (M.center_le hzrem_mem) hq
    have hq'_proj : IsStarProjection (zrem * q) :=
      isStarProjection_mul_comm hzrem_proj hq_proj (M.mul_comm_of_mem_center hzrem_mem hq)
    have hcov_q' : centralCover M (zrem * q) = zrem := by
      rw [centralCover_mul_central hq hq_proj hzrem_mem hzrem_proj, sub_mul,
        (isStarProjection_centralCover M q).isIdempotentElem.eq, hcov_le]
    have hcov_mul_ne : centralCover M (zrem * q) * centralCover M (a₀ : H →L[ℂ] H) ≠ 0 := by
      rw [hcov_q', proj_mul_eq_right (isStarProjection_centralCover M (a₀ : H →L[ℂ] H))
        hzrem_proj hcov_a₀_le, ne_eq, centralCover_eq_zero_iff a₀.2 ha₀_proj]
      exact ha₀_ne'
    obtain ⟨v, hv_mem, hv_ne, hv_init_p, hv_init_le, hv_fin_p, hv_fin_le⟩ :=
      exists_nonzero_partialIsometry_of_centralCover_mul_ne_zero hq'_mem a₀.2 hq'_proj ha₀_proj
        hcov_mul_ne
    set f : H →L[ℂ] H := v * star v
    have he_ab : IsAbelianProj M (star v * v) :=
      isAbelianProj_of_le ha₀_ab' (mul_mem (star_mem hv_mem) hv_mem) hv_init_p hv_init_le
    have hf_ab : IsAbelianProj M f :=
      isAbelianProj_of_murrayVonNeumannEquiv hv_mem he_ab hv_fin_p rfl rfl
    have hf_ne : f ≠ 0 := fun h0 ↦ hv_ne (by
      have h1 : star (star v) * star v = 0 := by rwa [star_star]
      exact star_eq_zero.mp (star_mul_self_eq_zero.mp h1))
    have hf_le_q : f * q = f := by
      calc f * q = (f * (zrem * q)) * q := by rw [hv_fin_le]
        _ = f * (zrem * (q * q)) := by simp only [mul_assoc]
        _ = f := by rw [hq_proj.isIdempotentElem.eq, hv_fin_le]
    have hf_le_zrem : f * zrem = f := by
      calc f * zrem = (f * (zrem * q)) * zrem := by rw [hv_fin_le]
        _ = f * (zrem * (q * zrem)) := by simp only [mul_assoc]
        _ = f * ((zrem * zrem) * q) := by
          rw [← M.mul_comm_of_mem_center hzrem_mem hq, ← mul_assoc zrem zrem q]
        _ = f := by rw [hzrem_proj.isIdempotentElem.eq, hv_fin_le]
    have hcov_f_le_zrem : centralCover M f * zrem = centralCover M f :=
      centralCover_le hf_ab.1 hzrem_mem hzrem_proj hf_le_zrem
    have hcov_f_orth : ∀ a ∈ S, centralCover M f * centralCover M a = 0 := fun a ha ↦ by
      have ha_le_p : a * p = a := projLe_projSup (fun b : S ↦ (hSP.1 b.1 b.2).1.2.1) ⟨a, ha⟩
      have hca_le : centralCover M a * centralCover M p = centralCover M a :=
        centralCover_mono (hSP.1 a ha).1.1 hp_mem hp_proj ha_le_p
      have hzrem_cp : zrem * centralCover M p = 0 := by
        rw [sub_mul, proj_mul_eq_right (isStarProjection_centralCover M p)
          (isStarProjection_centralCover M q) hcov_le,
          (isStarProjection_centralCover M p).isIdempotentElem.eq, sub_self]
      calc centralCover M f * centralCover M a
          = (centralCover M f * zrem) * (centralCover M p * centralCover M a) := by
            rw [hcov_f_le_zrem, proj_mul_eq_right (isStarProjection_centralCover M a)
              (isStarProjection_centralCover M p) hca_le]
        _ = centralCover M f * (zrem * centralCover M p) * centralCover M a := by
            simp only [mul_assoc]
        _ = 0 := by rw [hzrem_cp, mul_zero, zero_mul]
    have hf_not_mem : f ∉ S := fun hfS ↦ by
      have h0 := hcov_f_orth f hfS
      rw [(isStarProjection_centralCover M f).isIdempotentElem.eq] at h0
      exact hf_ne ((centralCover_eq_zero_iff hf_ab.1 hf_ab.2.1).mp h0)
    have hSf_in_P : insert f S ∈ P := by
      refine ⟨?_, ?_⟩
      · rintro a (rfl | ha)
        · exact ⟨hf_ab, hf_ne, hf_le_q⟩
        · exact hSP.1 a ha
      · rintro a₁ (rfl | ha₁) a₂ (rfl | ha₂) hne
        · exact absurd rfl hne
        · exact hcov_f_orth a₂ ha₂
        · exact proj_orth_symm (isStarProjection_centralCover M f)
            (isStarProjection_centralCover M a₁) (hcov_f_orth a₁ ha₁)
        · exact hSP.2 a₁ ha₁ a₂ ha₂ hne
    have hsub : insert f S ⊆ S := hSmax hSf_in_P (Set.subset_insert f S)
    exact hf_not_mem (hsub (Set.mem_insert f S))
  exact ⟨p, hp_ab, hp_le_q, (sub_eq_zero.mp hzrem_zero).symm⟩

end HilbertOperators

end Plancherel

end TopologicalGroup

