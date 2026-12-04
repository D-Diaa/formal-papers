module

public import PaperLib.Dynamics.Hyperbolic.Splitting
public import PaperLib.Dynamics.Hyperbolic.HartmanGrobman
public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Hyperbolic Linear Automorphisms, Mather Norms, Conjugacy, and Shadowing

This module develops a unified Banach-space framework for discrete hyperbolic linear automorphisms
(`HyperbolicLinearAutomorphism`), combining:

1. Stable/unstable invariant splitting, bounded-orbit characterizations, and uniqueness of the
   dichotomy projection;
2. Mather's adapted norm and strict one-step contraction along the splitting;
3. Invertibility of the bounded-sequence shift-difference operator `I - 𝒜` on `ℤ →ᵇ E` with
   the sharp Mather-norm inverse bound `(1 - μ)⁻¹`;
4. Global Hartman-Grobman linearization and Moser's `C^0` structural stability for small
   Lipschitz bounded perturbations;
5. Bowen-Anosov shadowing for pseudo-orbits and preservation of periodicity;
6. Uniform two-sided expansiveness and Anosov's Periodic Closing Lemma;
7. An explicit golden-ratio eigensplitting for Arnold's cat map and a non-hyperbolic witness for
   the identity map.

All results are proved under standard Lean axioms.

## References

* Anatole Katok and Boris Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, DOI `10.1017/cbo9780511809187`.
* John N. Mather, *Characterization of Anosov diffeomorphisms*, Indagationes Mathematicae, 1968,
  DOI `10.1016/s1385-7258(68)50059-3`.
-/

public section

namespace PaperLib.Dynamics.Anosov.HyperbolicSplittingShadowing

open scoped Topology Uniformity BoundedContinuousFunction NNReal Matrix
open Filter

section Automorphism

/-- A discrete hyperbolic linear automorphism on a real normed space `E`, bundling an invertible
continuous linear automorphism `toEquiv`, its stable projection `stableProj`, dichotomy constant
`const ≥ 1`, contraction rate `rate ∈ (0, 1)`, and the discrete dichotomy witness. -/
@[ext]
structure HyperbolicLinearAutomorphism (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying continuous linear automorphism of `E`. -/
  toEquiv : E ≃L[ℝ] E
  /-- The bounded projection onto the stable subspace along the unstable subspace. -/
  stableProj : E →L[ℝ] E
  /-- The multiplicative dichotomy constant (`≥ 1`). -/
  const : ℝ
  /-- The exponential contraction/expansion rate in `(0, 1)`. -/
  rate : ℝ
  /-- Proof that `(toEquiv, stableProj, const, rate)` satisfies a discrete dichotomy. -/
  isDichotomy : Dynamics.HasDiscreteDichotomyWith toEquiv stableProj const rate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace HyperbolicLinearAutomorphism

/-- Construct a `HyperbolicLinearAutomorphism` from a `HasDiscreteDichotomyWith` witness. -/
@[expose]
def ofDichotomy {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : Dynamics.HasDiscreteDichotomyWith T P C lam) : HyperbolicLinearAutomorphism E where
  toEquiv := T
  stableProj := P
  const := C
  rate := lam
  isDichotomy := h

@[simp]
lemma ofDichotomy_toEquiv {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : Dynamics.HasDiscreteDichotomyWith T P C lam) :
    (ofDichotomy h).toEquiv = T := rfl

@[simp]
lemma ofDichotomy_stableProj {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : Dynamics.HasDiscreteDichotomyWith T P C lam) :
    (ofDichotomy h).stableProj = P := rfl

@[simp]
lemma ofDichotomy_const {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : Dynamics.HasDiscreteDichotomyWith T P C lam) :
    (ofDichotomy h).const = C := rfl

@[simp]
lemma ofDichotomy_rate {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : Dynamics.HasDiscreteDichotomyWith T P C lam) :
    (ofDichotomy h).rate = lam := rfl

lemma one_le_const (A : HyperbolicLinearAutomorphism E) : 1 ≤ A.const :=
  A.isDichotomy.one_le_const

lemma const_pos (A : HyperbolicLinearAutomorphism E) : 0 < A.const :=
  lt_of_lt_of_le zero_lt_one A.one_le_const

lemma rate_pos (A : HyperbolicLinearAutomorphism E) : 0 < A.rate :=
  A.isDichotomy.rate_pos

lemma rate_lt_one (A : HyperbolicLinearAutomorphism E) : A.rate < 1 :=
  A.isDichotomy.rate_lt_one

lemma isIdempotentElem_stableProj (A : HyperbolicLinearAutomorphism E) :
    IsIdempotentElem A.stableProj :=
  A.isDichotomy.isIdempotentElem

lemma stableProj_comp_stableProj (A : HyperbolicLinearAutomorphism E) (v : E) :
    A.stableProj (A.stableProj v) = A.stableProj v :=
  congrArg (fun f : E →L[ℝ] E ↦ f v) A.isIdempotentElem_stableProj.eq

lemma commute_stableProj (A : HyperbolicLinearAutomorphism E) :
    Commute (A.toEquiv : E →L[ℝ] E) A.stableProj :=
  A.isDichotomy.commute

lemma commute_symm_stableProj (A : HyperbolicLinearAutomorphism E) :
    Commute (A.toEquiv.symm : E →L[ℝ] E) A.stableProj :=
  A.isDichotomy.commute_symm

lemma toEquiv_stableProj (A : HyperbolicLinearAutomorphism E) (v : E) :
    A.toEquiv (A.stableProj v) = A.stableProj (A.toEquiv v) :=
  congrArg (fun f : E →L[ℝ] E ↦ f v) A.commute_stableProj.eq

lemma symm_stableProj_apply (A : HyperbolicLinearAutomorphism E) (v : E) :
    A.toEquiv.symm (A.stableProj v) = A.stableProj (A.toEquiv.symm v) :=
  congrArg (fun f : E →L[ℝ] E ↦ f v) A.commute_symm_stableProj.eq

lemma norm_pow_stableProj_le (A : HyperbolicLinearAutomorphism E) (n : ℕ) (v : E) :
    ‖(A.toEquiv ^ n) (A.stableProj v)‖ ≤ A.const * A.rate ^ n * ‖v‖ :=
  A.isDichotomy.norm_pow_proj_le n v

lemma norm_symm_pow_sub_stableProj_le (A : HyperbolicLinearAutomorphism E) (n : ℕ) (v : E) :
    ‖(A.toEquiv.symm ^ n) (v - A.stableProj v)‖ ≤ A.const * A.rate ^ n * ‖v‖ :=
  A.isDichotomy.norm_symm_pow_sub_proj_le n v

/-- The stable subspace `E^s = im(stableProj)` of `A`. -/
@[expose]
def stableSubspace (A : HyperbolicLinearAutomorphism E) : Submodule ℝ E :=
  LinearMap.range (A.stableProj : E →ₗ[ℝ] E)

lemma stableSubspace_def (A : HyperbolicLinearAutomorphism E) :
    A.stableSubspace = LinearMap.range (A.stableProj : E →ₗ[ℝ] E) := rfl

@[simp]
lemma mem_stableSubspace_iff (A : HyperbolicLinearAutomorphism E) {v : E} :
    v ∈ A.stableSubspace ↔ A.stableProj v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    exact A.stableProj_comp_stableProj w
  · intro hv
    exact ⟨v, hv⟩

/-- The unstable subspace `E^u = ker(stableProj)` of `A`. -/
@[expose]
def unstableSubspace (A : HyperbolicLinearAutomorphism E) : Submodule ℝ E :=
  LinearMap.ker (A.stableProj : E →ₗ[ℝ] E)

lemma unstableSubspace_def (A : HyperbolicLinearAutomorphism E) :
    A.unstableSubspace = LinearMap.ker (A.stableProj : E →ₗ[ℝ] E) := rfl

@[simp]
lemma mem_unstableSubspace_iff (A : HyperbolicLinearAutomorphism E) {v : E} :
    v ∈ A.unstableSubspace ↔ A.stableProj v = 0 :=
  Iff.rfl

/-- The stable and unstable subspaces form a complementary splitting `E = E^s ⊕ E^u`. -/
theorem isCompl_stable_unstable (A : HyperbolicLinearAutomorphism E) :
    IsCompl A.stableSubspace A.unstableSubspace := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, mem_stableSubspace_iff, mem_unstableSubspace_iff,
      Submodule.mem_bot]
    constructor
    · rintro ⟨hs, hu⟩
      rw [← hs, hu]
    · rintro rfl
      simp
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hsplit : A.stableProj v + (v - A.stableProj v) = v := add_sub_cancel _ _
    rw [← hsplit]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [mem_stableSubspace_iff]
      exact A.stableProj_comp_stableProj v
    · rw [mem_unstableSubspace_iff, map_sub, A.stableProj_comp_stableProj v, sub_self]

/-- `A.toEquiv` maps `A.stableSubspace` into itself. -/
theorem mapsTo_stable (A : HyperbolicLinearAutomorphism E) :
    Set.MapsTo A.toEquiv A.stableSubspace A.stableSubspace := by
  intro v hv
  rw [SetLike.mem_coe, mem_stableSubspace_iff] at hv ⊢
  rw [← A.toEquiv_stableProj, hv]

/-- `A.toEquiv.symm` maps `A.stableSubspace` into itself. -/
theorem mapsTo_symm_stable (A : HyperbolicLinearAutomorphism E) :
    Set.MapsTo A.toEquiv.symm A.stableSubspace A.stableSubspace := by
  intro v hv
  rw [SetLike.mem_coe, mem_stableSubspace_iff] at hv ⊢
  rw [← A.symm_stableProj_apply, hv]

/-- `A.toEquiv` maps `A.unstableSubspace` into itself. -/
theorem mapsTo_unstable (A : HyperbolicLinearAutomorphism E) :
    Set.MapsTo A.toEquiv A.unstableSubspace A.unstableSubspace := by
  intro v hv
  rw [SetLike.mem_coe, mem_unstableSubspace_iff] at hv ⊢
  rw [← A.toEquiv_stableProj, hv, map_zero]

/-- `A.toEquiv.symm` maps `A.unstableSubspace` into itself. -/
theorem mapsTo_symm_unstable (A : HyperbolicLinearAutomorphism E) :
    Set.MapsTo A.toEquiv.symm A.unstableSubspace A.unstableSubspace := by
  intro v hv
  rw [SetLike.mem_coe, mem_unstableSubspace_iff] at hv ⊢
  rw [← A.symm_stableProj_apply, hv, map_zero]

/-- A vector belongs to `A.stableSubspace` iff its forward orbit under `A` is bounded. -/
theorem mem_stableSubspace_iff_isBounded_forwardOrbit (A : HyperbolicLinearAutomorphism E)
    (v : E) :
    v ∈ A.stableSubspace ↔ Bornology.IsBounded (Set.range fun n : ℕ ↦ (A.toEquiv ^ n) v) :=
  A.isDichotomy.mem_range_proj_iff_isBounded_forwardOrbit v

/-- A vector belongs to `A.unstableSubspace` iff its backward orbit under `A` is bounded. -/
theorem mem_unstableSubspace_iff_isBounded_backwardOrbit (A : HyperbolicLinearAutomorphism E)
    (v : E) :
    v ∈ A.unstableSubspace ↔
      Bornology.IsBounded (Set.range fun n : ℕ ↦ (A.toEquiv.symm ^ n) v) :=
  A.isDichotomy.mem_ker_proj_iff_isBounded_backwardOrbit v

/-- Uniqueness of the hyperbolic splitting projection: any projection `Q` witnessing a discrete
dichotomy for `A.toEquiv` coincides with `A.stableProj`. -/
theorem stableProj_unique (A : HyperbolicLinearAutomorphism E) {Q : E →L[ℝ] E} {C' lam' : ℝ}
    (hQ : Dynamics.HasDiscreteDichotomyWith A.toEquiv Q C' lam') :
    Q = A.stableProj := by
  ext v
  have hQ_stable : Q v ∈ A.stableSubspace := by
    rw [A.mem_stableSubspace_iff_isBounded_forwardOrbit,
      ← hQ.mem_range_proj_iff_isBounded_forwardOrbit]
    exact ⟨v, rfl⟩
  have hQ_unstable : v - Q v ∈ A.unstableSubspace := by
    rw [A.mem_unstableSubspace_iff_isBounded_backwardOrbit,
      ← hQ.mem_ker_proj_iff_isBounded_backwardOrbit]
    change (Q : E →ₗ[ℝ] E) (v - Q v) = 0
    have hIdem := congrArg (fun f : E →L[ℝ] E ↦ f v) hQ.isIdempotentElem.eq
    simp only [mul_apply_eq_comp] at hIdem
    change Q (v - Q v) = 0
    rw [map_sub, hIdem, sub_self]
  rw [mem_stableSubspace_iff] at hQ_stable
  rw [mem_unstableSubspace_iff, map_sub, sub_eq_zero] at hQ_unstable
  exact hQ_stable.symm.trans hQ_unstable.symm

/-- The Green-kernel operator bound `C * (1 + lam) / (1 - lam)` of `A`. -/
@[expose]
noncomputable def greenBound (A : HyperbolicLinearAutomorphism E) : ℝ :=
  A.const * (1 + A.rate) / (1 - A.rate)

lemma greenBound_def (A : HyperbolicLinearAutomorphism E) :
    A.greenBound = A.const * (1 + A.rate) / (1 - A.rate) := rfl

lemma greenBound_pos (A : HyperbolicLinearAutomorphism E) : 0 < A.greenBound := by
  rw [greenBound_def]
  have h1 : 0 < 1 + A.rate := by linarith [A.rate_pos]
  have h2 : 0 < 1 - A.rate := sub_pos.mpr A.rate_lt_one
  exact div_pos (mul_pos A.const_pos h1) h2

lemma one_le_greenBound (A : HyperbolicLinearAutomorphism E) : 1 ≤ A.greenBound := by
  rw [greenBound_def]
  have h2 : 0 < 1 - A.rate := sub_pos.mpr A.rate_lt_one
  rw [le_div_iff₀ h2, one_mul]
  nlinarith [A.one_le_const, A.rate_pos]

/-- Reversing time swaps the stable and unstable subspaces and yields a hyperbolic automorphism
for `A.toEquiv.symm`. -/
@[expose]
def symm (A : HyperbolicLinearAutomorphism E) : HyperbolicLinearAutomorphism E where
  toEquiv := A.toEquiv.symm
  stableProj := 1 - A.stableProj
  const := A.const
  rate := A.rate
  isDichotomy := A.isDichotomy.symm

@[simp]
lemma symm_toEquiv (A : HyperbolicLinearAutomorphism E) :
    A.symm.toEquiv = A.toEquiv.symm := rfl

@[simp]
lemma symm_stableProj (A : HyperbolicLinearAutomorphism E) :
    A.symm.stableProj = 1 - A.stableProj := rfl

@[simp]
lemma symm_const (A : HyperbolicLinearAutomorphism E) : A.symm.const = A.const := rfl

@[simp]
lemma symm_rate (A : HyperbolicLinearAutomorphism E) : A.symm.rate = A.rate := rfl

@[simp]
lemma symm_symm (A : HyperbolicLinearAutomorphism E) : A.symm.symm = A := by
  ext <;> simp [symm]

@[simp]
lemma symm_stableSubspace (A : HyperbolicLinearAutomorphism E) :
    A.symm.stableSubspace = A.unstableSubspace := by
  ext v
  simp only [mem_stableSubspace_iff, symm_stableProj, FunLike.coe_sub, Pi.sub_apply,
    one_apply_eq_self, sub_eq_self, mem_unstableSubspace_iff]

@[simp]
lemma symm_unstableSubspace (A : HyperbolicLinearAutomorphism E) :
    A.symm.unstableSubspace = A.stableSubspace := by
  ext v
  simp only [mem_unstableSubspace_iff, symm_stableProj, FunLike.coe_sub, Pi.sub_apply,
    one_apply_eq_self, sub_eq_zero, mem_stableSubspace_iff]
  exact eq_comm

/-- Direct product of two hyperbolic linear automorphisms. -/
@[expose]
def prod (A : HyperbolicLinearAutomorphism E) (B : HyperbolicLinearAutomorphism F) :
    HyperbolicLinearAutomorphism (E × F) where
  toEquiv := A.toEquiv.prodCongr B.toEquiv
  stableProj := A.stableProj.prodMap B.stableProj
  const := max A.const B.const
  rate := max A.rate B.rate
  isDichotomy := A.isDichotomy.prodCongr B.isDichotomy

@[simp]
lemma prod_toEquiv (A : HyperbolicLinearAutomorphism E) (B : HyperbolicLinearAutomorphism F) :
    (A.prod B).toEquiv = A.toEquiv.prodCongr B.toEquiv := rfl

@[simp]
lemma prod_stableProj (A : HyperbolicLinearAutomorphism E) (B : HyperbolicLinearAutomorphism F) :
    (A.prod B).stableProj = A.stableProj.prodMap B.stableProj := rfl

@[simp]
lemma prod_const (A : HyperbolicLinearAutomorphism E) (B : HyperbolicLinearAutomorphism F) :
    (A.prod B).const = max A.const B.const := rfl

@[simp]
lemma prod_rate (A : HyperbolicLinearAutomorphism E) (B : HyperbolicLinearAutomorphism F) :
    (A.prod B).rate = max A.rate B.rate := rfl

end HyperbolicLinearAutomorphism

end Automorphism

section MatherNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mather's adapted norm associated with `A : HyperbolicLinearAutomorphism E` and rate `μ`. -/
@[expose]
noncomputable def adaptedMatherNorm (A : HyperbolicLinearAutomorphism E) (μ : ℝ) (v : E) : ℝ :=
  Dynamics.matherAdaptedNorm A.toEquiv A.stableProj μ v

lemma adaptedMatherNorm_def (A : HyperbolicLinearAutomorphism E) (μ : ℝ) (v : E) :
    adaptedMatherNorm A μ v = Dynamics.matherAdaptedNorm A.toEquiv A.stableProj μ v := rfl

@[simp]
lemma adaptedMatherNorm_zero (A : HyperbolicLinearAutomorphism E) (μ : ℝ) :
    adaptedMatherNorm A μ 0 = 0 :=
  Dynamics.matherAdaptedNorm_zero A.toEquiv A.stableProj μ

@[simp]
lemma adaptedMatherNorm_neg (A : HyperbolicLinearAutomorphism E) (μ : ℝ) (v : E) :
    adaptedMatherNorm A μ (-v) = adaptedMatherNorm A μ v :=
  Dynamics.matherAdaptedNorm_neg A.toEquiv A.stableProj μ v

theorem adaptedMatherNorm_smul (A : HyperbolicLinearAutomorphism E) (μ c : ℝ) (v : E) :
    adaptedMatherNorm A μ (c • v) = |c| * adaptedMatherNorm A μ v :=
  Dynamics.matherAdaptedNorm_smul A.toEquiv A.stableProj μ c v

theorem adaptedMatherNorm_add_le (A : HyperbolicLinearAutomorphism E) {μ : ℝ}
    (hμ : A.rate ≤ μ) (u v : E) :
    adaptedMatherNorm A μ (u + v) ≤ adaptedMatherNorm A μ u + adaptedMatherNorm A μ v :=
  Dynamics.matherAdaptedNorm_add_le A.isDichotomy hμ u v

theorem adaptedMatherNorm_nonneg (A : HyperbolicLinearAutomorphism E) {μ : ℝ}
    (hμ : A.rate ≤ μ) (v : E) :
    0 ≤ adaptedMatherNorm A μ v := by
  have hle := Dynamics.half_norm_le_matherAdaptedNorm A.isDichotomy hμ v
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖v‖ := by positivity
  exact h0.trans hle

private lemma sSup_range_nonneg_of_zero (f : ℕ → ℝ) (h0 : 0 ≤ f 0) :
    0 ≤ sSup (Set.range f) := by
  by_cases hbd : BddAbove (Set.range f)
  · exact h0.trans (le_csSup hbd ⟨0, rfl⟩)
  · simp [Real.sSup_of_not_bddAbove hbd]

/-- Mather's adapted norm decomposes as the maximum of its stable and unstable components. -/
theorem adaptedMatherNorm_eq_max_proj (A : HyperbolicLinearAutomorphism E) (μ : ℝ) (v : E) :
    adaptedMatherNorm A μ v =
      max (adaptedMatherNorm A μ (A.stableProj v))
        (adaptedMatherNorm A μ (v - A.stableProj v)) := by
  have hP : A.stableProj (A.stableProj v) = A.stableProj v := A.stableProj_comp_stableProj v
  have hQ : A.stableProj (v - A.stableProj v) = 0 := by rw [map_sub, hP, sub_self]
  have hzero : sSup (Set.range fun n : ℕ ↦ μ⁻¹ ^ n * (0 : ℝ)) = 0 := by
    have hrange : (Set.range fun n : ℕ ↦ μ⁻¹ ^ n * (0 : ℝ)) = {0} := by
      ext x
      simp only [mul_zero, Set.mem_range, exists_const, Set.mem_singleton_iff]
      exact eq_comm
    rw [hrange, csSup_singleton]
  have hS1_nonneg :
      0 ≤ sSup (Set.range fun n : ℕ ↦ μ⁻¹ ^ n * ‖(A.toEquiv ^ n) (A.stableProj v)‖) := by
    refine sSup_range_nonneg_of_zero _ ?_
    simp
  have hS2_nonneg :
      0 ≤ sSup (Set.range fun n : ℕ ↦ μ⁻¹ ^ n * ‖(A.toEquiv.symm ^ n) (v - A.stableProj v)‖) := by
    refine sSup_range_nonneg_of_zero _ ?_
    simp
  have h1 : adaptedMatherNorm A μ (A.stableProj v) =
      sSup (Set.range fun n : ℕ ↦ μ⁻¹ ^ n * ‖(A.toEquiv ^ n) (A.stableProj v)‖) := by
    rw [adaptedMatherNorm_def, Dynamics.matherAdaptedNorm_def, hP, sub_self]
    simp only [map_zero, norm_zero, hzero, max_eq_left hS1_nonneg]
  have h2 : adaptedMatherNorm A μ (v - A.stableProj v) =
      sSup (Set.range fun n : ℕ ↦ μ⁻¹ ^ n * ‖(A.toEquiv.symm ^ n) (v - A.stableProj v)‖) := by
    rw [adaptedMatherNorm_def, Dynamics.matherAdaptedNorm_def, hQ, sub_zero]
    simp only [map_zero, norm_zero, hzero, max_eq_right hS2_nonneg]
  rw [h1, h2, adaptedMatherNorm_def, Dynamics.matherAdaptedNorm_def]

/-- The uniformity induced by Mather's adapted norm coincides with the background uniformity. -/
theorem adaptedMatherNorm_uniformity_eq (A : HyperbolicLinearAutomorphism E) {μ : ℝ}
    (hμ : A.rate ≤ μ) :
    𝓤 E =
      @uniformity E
        (Dynamics.matherAddGroupNorm A.isDichotomy hμ).toNormedAddCommGroup.toUniformSpace :=
  Dynamics.uniformity_eq_matherAddGroupNorm A.isDichotomy hμ

/-- Norm equivalence and strict one-step contraction of Mather's adapted norm on the stable and
unstable subspaces. -/
theorem adaptedMatherNorm_strictContraction (A : HyperbolicLinearAutomorphism E) {μ : ℝ}
    (hμ_ge : A.rate ≤ μ) (hμ_lt : μ < 1) :
    (∀ v : E, (1 / 2 : ℝ) * ‖v‖ ≤ adaptedMatherNorm A μ v ∧
        adaptedMatherNorm A μ v ≤ A.const * ‖v‖) ∧
      (∀ v ∈ A.stableSubspace, adaptedMatherNorm A μ (A.toEquiv v) ≤ μ * adaptedMatherNorm A μ v) ∧
      (∀ v ∈ A.unstableSubspace,
        adaptedMatherNorm A μ (A.toEquiv.symm v) ≤ μ * adaptedMatherNorm A μ v) ∧
      (∀ v ∈ A.stableSubspace, v ≠ 0 →
        adaptedMatherNorm A μ (A.toEquiv v) < adaptedMatherNorm A μ v) ∧
      (∀ v ∈ A.unstableSubspace, v ≠ 0 →
        adaptedMatherNorm A μ (A.toEquiv.symm v) < adaptedMatherNorm A μ v) := by
  have hhalf : ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ≤ adaptedMatherNorm A μ v := fun v ↦
    Dynamics.half_norm_le_matherAdaptedNorm A.isDichotomy hμ_ge v
  have hstable : ∀ v ∈ A.stableSubspace,
      adaptedMatherNorm A μ (A.toEquiv v) ≤ μ * adaptedMatherNorm A μ v := fun v hv ↦ by
    rw [HyperbolicLinearAutomorphism.mem_stableSubspace_iff] at hv
    have h := Dynamics.matherAdaptedNorm_apply_proj_le A.isDichotomy hμ_ge v
    simpa only [adaptedMatherNorm_def, hv] using h
  have hunstable : ∀ v ∈ A.unstableSubspace,
      adaptedMatherNorm A μ (A.toEquiv.symm v) ≤ μ * adaptedMatherNorm A μ v := fun v hv ↦ by
    rw [HyperbolicLinearAutomorphism.mem_unstableSubspace_iff] at hv
    have h := Dynamics.matherAdaptedNorm_symm_apply_sub_proj_le A.isDichotomy hμ_ge v
    simpa only [adaptedMatherNorm_def, hv, sub_zero] using h
  have hpos : ∀ {v : E}, v ≠ 0 → 0 < adaptedMatherNorm A μ v := fun hv ↦
    lt_of_lt_of_le (mul_pos (by norm_num) (norm_pos_iff.mpr hv)) (hhalf _)
  refine ⟨fun v ↦ ⟨hhalf v, Dynamics.matherAdaptedNorm_le_mul_norm A.isDichotomy hμ_ge v⟩,
    hstable, hunstable,
    fun v hv hne ↦ (hstable v hv).trans_lt (mul_lt_of_lt_one_left (hpos hne) hμ_lt),
    fun v hv hne ↦ (hunstable v hv).trans_lt (mul_lt_of_lt_one_left (hpos hne) hμ_lt)⟩

private lemma adaptedMatherNorm_continuous (A : HyperbolicLinearAutomorphism E) {μ : ℝ}
    (hμ : A.rate ≤ μ) : Continuous (adaptedMatherNorm A μ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / A.const, div_pos hε A.const_pos, fun y hy ↦ ?_⟩
  have hsub1 : adaptedMatherNorm A μ y - adaptedMatherNorm A μ x ≤
      adaptedMatherNorm A μ (y - x) := by
    have h := adaptedMatherNorm_add_le A hμ x (y - x)
    rw [add_sub_cancel] at h
    linarith
  have hsub2 : adaptedMatherNorm A μ x - adaptedMatherNorm A μ y ≤
      adaptedMatherNorm A μ (y - x) := by
    have h := adaptedMatherNorm_add_le A hμ y (x - y)
    rw [add_sub_cancel, ← neg_sub y x, adaptedMatherNorm_neg] at h
    linarith
  have hdist : |adaptedMatherNorm A μ y - adaptedMatherNorm A μ x| ≤
      adaptedMatherNorm A μ (y - x) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hnorm : adaptedMatherNorm A μ (y - x) ≤ A.const * ‖y - x‖ :=
    Dynamics.matherAdaptedNorm_le_mul_norm A.isDichotomy hμ (y - x)
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  calc
    |adaptedMatherNorm A μ y - adaptedMatherNorm A μ x|
      ≤ adaptedMatherNorm A μ (y - x) := hdist
    _ ≤ A.const * ‖y - x‖ := hnorm
    _ < A.const * (ε / A.const) := mul_lt_mul_of_pos_left hy A.const_pos
    _ = ε := mul_div_cancel₀ ε A.const_pos.ne'

private lemma adaptedMatherNorm_proj_le (A : HyperbolicLinearAutomorphism E) (μ : ℝ) (v : E) :
    adaptedMatherNorm A μ (A.stableProj v) ≤ adaptedMatherNorm A μ v := by
  rw [adaptedMatherNorm_eq_max_proj A μ v]
  exact le_max_left _ _

private lemma adaptedMatherNorm_sub_proj_le (A : HyperbolicLinearAutomorphism E) (μ : ℝ) (v : E) :
    adaptedMatherNorm A μ (v - A.stableProj v) ≤ adaptedMatherNorm A μ v := by
  rw [adaptedMatherNorm_eq_max_proj A μ v]
  exact le_max_right _ _

private lemma adaptedMatherNorm_pow_stable_le (A : HyperbolicLinearAutomorphism E) {μ : ℝ}
    (hμ_ge : A.rate ≤ μ) (hμ_lt : μ < 1) {v : E} (hv : v ∈ A.stableSubspace) (k : ℕ) :
    adaptedMatherNorm A μ ((A.toEquiv ^ k) v) ≤ μ ^ k * adaptedMatherNorm A μ v := by
  have hμ0 : 0 ≤ μ := (A.rate_pos.trans_le hμ_ge).le
  have hstep := (adaptedMatherNorm_strictContraction A hμ_ge hμ_lt).2.1
  induction k with
  | zero =>
    rw [pow_zero]
    change adaptedMatherNorm A μ v ≤ 1 * adaptedMatherNorm A μ v
    rw [one_mul]
  | succ k ih =>
    have hk_mem : (A.toEquiv ^ k) v ∈ A.stableSubspace := by
      clear ih
      induction k with
      | zero =>
        rw [pow_zero]
        exact hv
      | succ k ihk =>
        rw [pow_succ']
        exact A.mapsTo_stable ihk
    calc
      adaptedMatherNorm A μ ((A.toEquiv ^ (k + 1)) v)
        = adaptedMatherNorm A μ (A.toEquiv ((A.toEquiv ^ k) v)) := by
          rw [pow_succ']
          rfl
      _ ≤ μ * adaptedMatherNorm A μ ((A.toEquiv ^ k) v) := hstep _ hk_mem
      _ ≤ μ * (μ ^ k * adaptedMatherNorm A μ v) := mul_le_mul_of_nonneg_left ih hμ0
      _ = μ ^ (k + 1) * adaptedMatherNorm A μ v := by ring

private lemma adaptedMatherNorm_symm_pow_unstable_le (A : HyperbolicLinearAutomorphism E) {μ : ℝ}
    (hμ_ge : A.rate ≤ μ) (hμ_lt : μ < 1) {v : E} (hv : v ∈ A.unstableSubspace) (k : ℕ) :
    adaptedMatherNorm A μ ((A.toEquiv.symm ^ k) v) ≤ μ ^ k * adaptedMatherNorm A μ v := by
  have hμ0 : 0 ≤ μ := (A.rate_pos.trans_le hμ_ge).le
  have hstep := (adaptedMatherNorm_strictContraction A hμ_ge hμ_lt).2.2.1
  induction k with
  | zero =>
    rw [pow_zero]
    change adaptedMatherNorm A μ v ≤ 1 * adaptedMatherNorm A μ v
    rw [one_mul]
  | succ k ih =>
    have hk_mem : (A.toEquiv.symm ^ k) v ∈ A.unstableSubspace := by
      clear ih
      induction k with
      | zero =>
        rw [pow_zero]
        exact hv
      | succ k ihk =>
        rw [pow_succ']
        exact A.mapsTo_symm_unstable ihk
    calc
      adaptedMatherNorm A μ ((A.toEquiv.symm ^ (k + 1)) v)
        = adaptedMatherNorm A μ (A.toEquiv.symm ((A.toEquiv.symm ^ k) v)) := by
          rw [pow_succ']
          rfl
      _ ≤ μ * adaptedMatherNorm A μ ((A.toEquiv.symm ^ k) v) := hstep _ hk_mem
      _ ≤ μ * (μ ^ k * adaptedMatherNorm A μ v) := mul_le_mul_of_nonneg_left ih hμ0
      _ = μ ^ (k + 1) * adaptedMatherNorm A μ v := by ring

end MatherNorm

section GreenOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bounded-sequence shift-difference linear equivalence `(I - 𝒜) : (ℤ →ᵇ E) ≃L[ℝ] (ℤ →ᵇ E)`
acting by `(shiftDiffCLE A η) n = η n - A.toEquiv (η (n - 1))`. -/
@[expose]
noncomputable def shiftDiffCLE [CompleteSpace E] (A : HyperbolicLinearAutomorphism E) :
    (ℤ →ᵇ E) ≃L[ℝ] (ℤ →ᵇ E) :=
  Dynamics.discreteGreenCLE A.isDichotomy

@[simp]
lemma shiftDiffCLE_apply [CompleteSpace E] (A : HyperbolicLinearAutomorphism E)
    (η : ℤ →ᵇ E) (n : ℤ) :
    (shiftDiffCLE A η) n = η n - A.toEquiv (η (n - 1)) := by
  rw [shiftDiffCLE, Dynamics.discreteGreenCLE_apply, Dynamics.discreteDiffCLM_apply]

lemma shiftDiffCLE_symm_apply [CompleteSpace E] (A : HyperbolicLinearAutomorphism E)
    (ξ : ℤ →ᵇ E) (n : ℤ) :
    (shiftDiffCLE A).symm ξ n =
      (∑' k : ℕ, (A.toEquiv ^ k) (A.stableProj (ξ (n - k)))) -
        ∑' k : ℕ,
          (A.toEquiv.symm ^ (k + 1))
            (ξ (n + (k + 1 : ℕ)) - A.stableProj (ξ (n + (k + 1 : ℕ)))) := by
  rw [shiftDiffCLE, Dynamics.discreteGreenCLE_symm_apply, Dynamics.discreteGreenCLM_apply,
    Dynamics.discreteGreenSeq_def]

theorem norm_shiftDiffCLE_symm_apply_le [CompleteSpace E] (A : HyperbolicLinearAutomorphism E)
    (ξ : ℤ →ᵇ E) :
    ‖(shiftDiffCLE A).symm ξ‖ ≤ A.greenBound * ‖ξ‖ := by
  rw [shiftDiffCLE, Dynamics.discreteGreenCLE_symm_apply,
    HyperbolicLinearAutomorphism.greenBound_def]
  exact Dynamics.norm_discreteGreenCLM_apply_le A.isDichotomy ξ

theorem norm_shiftDiffCLE_symm_le [CompleteSpace E] (A : HyperbolicLinearAutomorphism E) :
    ‖((shiftDiffCLE A).symm : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E))‖ ≤ A.greenBound := by
  refine ContinuousLinearMap.opNorm_le_bound _ A.greenBound_pos.le fun ξ ↦ ?_
  exact norm_shiftDiffCLE_symm_apply_le A ξ

private lemma adaptedMatherNorm_sum_le (A : HyperbolicLinearAutomorphism E) {μ : ℝ}
    (hμ : A.rate ≤ μ) (s : Finset ℕ) (g : ℕ → E) :
    adaptedMatherNorm A μ (∑ k ∈ s, g k) ≤ ∑ k ∈ s, adaptedMatherNorm A μ (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (adaptedMatherNorm_add_le A hμ _ _).trans (add_le_add_right ih _)

private lemma adaptedMatherNorm_tsum_le_geometric (A : HyperbolicLinearAutomorphism E) {μ : ℝ}
    (hμ_ge : A.rate ≤ μ) (hμ_lt : μ < 1) {M : ℝ} (hM : 0 ≤ M) {g : ℕ → E}
    (hg_sum : Summable g) (hg_le : ∀ k : ℕ, adaptedMatherNorm A μ (g k) ≤ μ ^ k * M) :
    adaptedMatherNorm A μ (∑' k : ℕ, g k) ≤ (1 - μ)⁻¹ * M := by
  have hμ0 : 0 ≤ μ := (A.rate_pos.trans_le hμ_ge).le
  have hgeom : Summable fun k : ℕ ↦ μ ^ k * M :=
    (summable_geometric_of_lt_one hμ0 hμ_lt).mul_right M
  have htsum_eq : ∑' k : ℕ, μ ^ k * M = (1 - μ)⁻¹ * M := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hμ0 hμ_lt]
  have htend : Filter.Tendsto (fun s : Finset ℕ ↦ adaptedMatherNorm A μ (∑ k ∈ s, g k))
      Filter.atTop (𝓝 (adaptedMatherNorm A μ (∑' k : ℕ, g k))) :=
    ((adaptedMatherNorm_continuous A hμ_ge).tendsto _).comp hg_sum.hasSum
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun s ↦ ?_)
  calc
    adaptedMatherNorm A μ (∑ k ∈ s, g k)
      ≤ ∑ k ∈ s, adaptedMatherNorm A μ (g k) := adaptedMatherNorm_sum_le A hμ_ge s g
    _ ≤ ∑ k ∈ s, μ ^ k * M := Finset.sum_le_sum fun k _ ↦ hg_le k
    _ ≤ ∑' k : ℕ, μ ^ k * M :=
      hgeom.sum_le_tsum s (fun k _ ↦ mul_nonneg (pow_nonneg hμ0 k) hM)
    _ = (1 - μ)⁻¹ * M := htsum_eq

private lemma stableProj_pow_commute (A : HyperbolicLinearAutomorphism E) (k : ℕ) (v : E) :
    A.stableProj ((A.toEquiv ^ k) v) = (A.toEquiv ^ k) (A.stableProj v) := by
  induction k with
  | zero =>
    rw [pow_zero]
    rfl
  | succ k ih =>
    rw [pow_succ']
    change A.stableProj (A.toEquiv ((A.toEquiv ^ k) v)) =
      A.toEquiv ((A.toEquiv ^ k) (A.stableProj v))
    rw [← A.toEquiv_stableProj, ih]

private lemma stableProj_symm_pow_commute (A : HyperbolicLinearAutomorphism E) (k : ℕ) (v : E) :
    A.stableProj ((A.toEquiv.symm ^ k) v) = (A.toEquiv.symm ^ k) (A.stableProj v) := by
  induction k with
  | zero =>
    rw [pow_zero]
    rfl
  | succ k ih =>
    rw [pow_succ']
    change A.stableProj (A.toEquiv.symm ((A.toEquiv.symm ^ k) v)) =
      A.toEquiv.symm ((A.toEquiv.symm ^ k) (A.stableProj v))
    rw [← A.symm_stableProj_apply, ih]

/-- Explicit Green-kernel inverse bound in Mather's adapted norm: if `‖ξ m‖_μ ≤ M` for all `m`,
then `‖((I - 𝒜)⁻¹ ξ) n‖_μ ≤ (1 - μ)⁻¹ * M` for all `n`. -/
theorem adaptedMatherNorm_greenInv_le [CompleteSpace E] (A : HyperbolicLinearAutomorphism E)
    {μ : ℝ} (hμ_ge : A.rate ≤ μ) (hμ_lt : μ < 1) (ξ : ℤ →ᵇ E) {M : ℝ} (hM : 0 ≤ M)
    (hξ : ∀ m : ℤ, adaptedMatherNorm A μ (ξ m) ≤ M) :
    ∀ n : ℤ, adaptedMatherNorm A μ ((shiftDiffCLE A).symm ξ n) ≤ (1 - μ)⁻¹ * M := by
  intro n
  let fwd : ℕ → E := fun k ↦ (A.toEquiv ^ k) (A.stableProj (ξ (n - k)))
  let bwd : ℕ → E := fun k ↦
    (A.toEquiv.symm ^ (k + 1)) (ξ (n + (k + 1 : ℕ)) - A.stableProj (ξ (n + (k + 1 : ℕ))))
  have hfwd_sum : Summable fwd := Dynamics.summable_discreteGreenFwd A.isDichotomy ξ n
  have hbwd_sum : Summable bwd := Dynamics.summable_discreteGreenBwd A.isDichotomy ξ n
  have hη_eq : (shiftDiffCLE A).symm ξ n = (∑' k : ℕ, fwd k) - ∑' k : ℕ, bwd k :=
    shiftDiffCLE_symm_apply A ξ n
  have hP_fwd : A.stableProj (∑' k : ℕ, fwd k) = ∑' k : ℕ, fwd k := by
    rw [← (hfwd_sum.hasSum.map A.stableProj A.stableProj.continuous).tsum_eq]
    refine congrArg tsum (funext fun k ↦ ?_)
    dsimp [fwd]
    rw [stableProj_pow_commute, A.stableProj_comp_stableProj]
  have hP_bwd : A.stableProj (∑' k : ℕ, bwd k) = 0 := by
    rw [← (hbwd_sum.hasSum.map A.stableProj A.stableProj.continuous).tsum_eq]
    have hzero : (fun k : ℕ ↦ A.stableProj (bwd k)) = fun _ ↦ (0 : E) := by
      ext k
      dsimp [bwd]
      rw [stableProj_symm_pow_commute, map_sub, A.stableProj_comp_stableProj, sub_self, map_zero]
    change ∑' k : ℕ, A.stableProj (bwd k) = 0
    rw [hzero, tsum_zero]
  have hP_η : A.stableProj ((shiftDiffCLE A).symm ξ n) = ∑' k : ℕ, fwd k := by
    rw [hη_eq, map_sub, hP_fwd, hP_bwd, sub_zero]
  have hQ_η : (shiftDiffCLE A).symm ξ n - A.stableProj ((shiftDiffCLE A).symm ξ n) =
      -∑' k : ℕ, bwd k := by
    rw [hP_η, hη_eq]
    abel
  have hfwd_bound : adaptedMatherNorm A μ (∑' k : ℕ, fwd k) ≤ (1 - μ)⁻¹ * M := by
    refine adaptedMatherNorm_tsum_le_geometric A hμ_ge hμ_lt hM hfwd_sum fun k ↦ ?_
    dsimp [fwd]
    have hmem : A.stableProj (ξ (n - k)) ∈ A.stableSubspace :=
      (A.mem_stableSubspace_iff).mpr (A.stableProj_comp_stableProj _)
    calc
      adaptedMatherNorm A μ ((A.toEquiv ^ k) (A.stableProj (ξ (n - k))))
        ≤ μ ^ k * adaptedMatherNorm A μ (A.stableProj (ξ (n - k))) :=
          adaptedMatherNorm_pow_stable_le A hμ_ge hμ_lt hmem k
      _ ≤ μ ^ k * adaptedMatherNorm A μ (ξ (n - k)) :=
          mul_le_mul_of_nonneg_left (adaptedMatherNorm_proj_le A μ _)
            (pow_nonneg (A.rate_pos.trans_le hμ_ge).le k)
      _ ≤ μ ^ k * M :=
          mul_le_mul_of_nonneg_left (hξ (n - k))
            (pow_nonneg (A.rate_pos.trans_le hμ_ge).le k)
  have hbwd_bound : adaptedMatherNorm A μ (∑' k : ℕ, bwd k) ≤ (1 - μ)⁻¹ * M := by
    refine adaptedMatherNorm_tsum_le_geometric A hμ_ge hμ_lt hM hbwd_sum fun k ↦ ?_
    dsimp [bwd]
    have hμ0 : 0 ≤ μ := (A.rate_pos.trans_le hμ_ge).le
    set w : E := ξ (n + (k + 1 : ℕ)) - A.stableProj (ξ (n + (k + 1 : ℕ)))
    have hmem : w ∈ A.unstableSubspace := by
      rw [HyperbolicLinearAutomorphism.mem_unstableSubspace_iff, map_sub,
        A.stableProj_comp_stableProj, sub_self]
    have hpow : μ ^ (k + 1) ≤ μ ^ k := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hμ0 k) hμ_lt.le
    calc
      adaptedMatherNorm A μ ((A.toEquiv.symm ^ (k + 1)) w)
        ≤ μ ^ (k + 1) * adaptedMatherNorm A μ w :=
          adaptedMatherNorm_symm_pow_unstable_le A hμ_ge hμ_lt hmem (k + 1)
      _ ≤ μ ^ (k + 1) * adaptedMatherNorm A μ (ξ (n + (k + 1 : ℕ))) :=
          mul_le_mul_of_nonneg_left (adaptedMatherNorm_sub_proj_le A μ _)
            (pow_nonneg hμ0 (k + 1))
      _ ≤ μ ^ (k + 1) * M :=
          mul_le_mul_of_nonneg_left (hξ _) (pow_nonneg hμ0 (k + 1))
      _ ≤ μ ^ k * M := mul_le_mul_of_nonneg_right hpow hM
  rw [adaptedMatherNorm_eq_max_proj, hQ_η, hP_η, adaptedMatherNorm_neg]
  exact max_le hfwd_bound hbwd_bound

end GreenOperator

section Conjugacy

private lemma lipschitzWith_zero_bcf (E : Type*) [NormedAddCommGroup E] (L : ℝ≥0) :
    LipschitzWith L ⇑(0 : E →ᵇ E) := by
  have h0 : LipschitzWith (0 : ℝ≥0) ⇑(0 : E →ᵇ E) := by
    intro x y
    simp
  exact h0.weaken (bot_le : (0 : ℝ≥0) ≤ L)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma greenFactor_eq_div (A : HyperbolicLinearAutomorphism E) (L : ℝ≥0) :
    A.const * (1 + A.rate) / ((1 - A.rate) * (1 - A.const * (1 + A.rate) / (1 - A.rate) * L)) =
      A.greenBound / (1 - A.greenBound * L) := by
  rw [HyperbolicLinearAutomorphism.greenBound_def, div_div]

/-- Global Hartman-Grobman theorem for a small Lipschitz bounded perturbation `A.toEquiv + g`:
there exists a unique homeomorphism `H : E ≃ₜ E` at bounded distance from `id` conjugating
`A.toEquiv + g` to `A.toEquiv`, with explicit `C^0` displacement bound. -/
theorem globalHartmanGrobman_lipschitzPerturbation [CompleteSpace E]
    (A : HyperbolicLinearAutomorphism E) {g : E →ᵇ E} {L : ℝ≥0}
    (hg : LipschitzWith L ⇑g)
    (hLT : (L : ℝ) * ‖(A.toEquiv.symm : E →L[ℝ] E)‖ < 1)
    (hκ : A.greenBound * (L : ℝ) < 1) :
    ∃ H : E ≃ₜ E,
      (∀ x : E, H (A.toEquiv x + g x) = A.toEquiv (H x)) ∧
      (∀ y : E, H.symm (A.toEquiv y) = A.toEquiv (H.symm y) + g (H.symm y)) ∧
      (∀ x : E, ‖H x - x‖ ≤ A.greenBound / (1 - A.greenBound * (L : ℝ)) * ‖g‖) ∧
      (∀ y : E, ‖H.symm y - y‖ ≤ A.greenBound / (1 - A.greenBound * (L : ℝ)) * ‖g‖) ∧
      (∀ w : E →ᵇ E,
        (∀ x : E, (A.toEquiv x + g x) + w (A.toEquiv x + g x) = A.toEquiv (x + w x)) →
        ∀ x : E, x + w x = H x) := by
  have hκ' : A.const * (1 + A.rate) / (1 - A.rate) * (L : ℝ) < 1 := by
    simpa [HyperbolicLinearAutomorphism.greenBound_def] using hκ
  have h0 : LipschitzWith L ⇑(0 : E →ᵇ E) := lipschitzWith_zero_bcf E L
  let H := Dynamics.moserConjHomeomorph A.isDichotomy h0 hg hLT hκ'
  have hsem := Dynamics.semiconj_moserConjHomeomorph A.isDichotomy h0 hg hLT hκ'
  have huniq :=
    Dynamics.existsUnique_semiconj_perturbedHyperbolicHomeomorph A.isDichotomy h0 hg hLT hκ'
  have hbd_fwd := Dynamics.norm_moserConjDisp_le A.isDichotomy h0 hg hLT hκ'
  have hbd_bwd := Dynamics.norm_moserConjDisp_le A.isDichotomy hg h0 hLT hκ'
  rw [greenFactor_eq_div A L, zero_sub, norm_neg] at hbd_fwd
  rw [greenFactor_eq_div A L, sub_zero] at hbd_bwd
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hx := hsem.eq x
    simp only [Dynamics.perturbedHyperbolicHomeomorph_apply, FunLike.coe_zero, Pi.zero_apply,
      add_zero] at hx
    exact hx
  · intro y
    have hy := congrArg H.symm (hsem.eq (H.symm y))
    simp only [Dynamics.perturbedHyperbolicHomeomorph_apply, FunLike.coe_zero, Pi.zero_apply,
      add_zero] at hy
    change H.symm (H (A.toEquiv (H.symm y) + g (H.symm y))) =
      H.symm (A.toEquiv (H (H.symm y))) at hy
    rw [H.symm_apply_apply, H.apply_symm_apply] at hy
    exact hy.symm
  · intro x
    have hx : H x - x = Dynamics.moserConjDisp A.isDichotomy h0 hg hLT hκ' x := by
      rw [Dynamics.moserConjHomeomorph_apply]
      abel
    rw [hx]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ x).trans hbd_fwd
  · intro y
    have hy : H.symm y - y = Dynamics.moserConjDisp A.isDichotomy hg h0 hLT hκ' y := by
      rw [Dynamics.moserConjHomeomorph_symm_apply]
      abel
    rw [hy]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ y).trans hbd_bwd
  · intro w hw x
    have hsem_w : Function.Semiconj (fun z ↦ z + w z)
        ⇑(Dynamics.perturbedHyperbolicHomeomorph A.toEquiv hg hLT)
        ⇑(Dynamics.perturbedHyperbolicHomeomorph A.toEquiv h0 hLT) := by
      intro z
      simpa only [Dynamics.perturbedHyperbolicHomeomorph_apply, FunLike.coe_zero, Pi.zero_apply,
        add_zero] using hw z
    have hH_eq :
        (fun z ↦ z + Dynamics.moserConjDisp A.isDichotomy h0 hg hLT hκ' z) = ⇑H :=
      funext fun z ↦ (Dynamics.moserConjHomeomorph_apply A.isDichotomy h0 hg hLT hκ' z).symm
    have hsem_H : Function.Semiconj
        (fun z ↦ z + Dynamics.moserConjDisp A.isDichotomy h0 hg hLT hκ' z)
        ⇑(Dynamics.perturbedHyperbolicHomeomorph A.toEquiv hg hLT)
        ⇑(Dynamics.perturbedHyperbolicHomeomorph A.toEquiv h0 hLT) := by
      rw [hH_eq]
      exact hsem
    have hw_eq : w = Dynamics.moserConjDisp A.isDichotomy h0 hg hLT hκ' :=
      huniq.unique hsem_w hsem_H
    rw [hw_eq, ← Dynamics.moserConjHomeomorph_apply A.isDichotomy h0 hg hLT hκ']

/-- Moser's `C^0` structural stability between two small-Lipschitz bounded perturbations
`A.toEquiv + g₁` and `A.toEquiv + g₂`. -/
theorem structuralStability_moser_conjugacy [CompleteSpace E]
    (A : HyperbolicLinearAutomorphism E) {g₁ g₂ : E →ᵇ E} {L : ℝ≥0}
    (hg₁ : LipschitzWith L ⇑g₁) (hg₂ : LipschitzWith L ⇑g₂)
    (hLT : (L : ℝ) * ‖(A.toEquiv.symm : E →L[ℝ] E)‖ < 1)
    (hκ : A.greenBound * (L : ℝ) < 1) :
    ∃ H : E ≃ₜ E,
      (∀ x : E, H (A.toEquiv x + g₁ x) = A.toEquiv (H x) + g₂ (H x)) ∧
      (∀ y : E, H.symm (A.toEquiv y + g₂ y) = A.toEquiv (H.symm y) + g₁ (H.symm y)) ∧
      (∀ x : E, ‖H x - x‖ ≤ A.greenBound / (1 - A.greenBound * (L : ℝ)) * ‖g₁ - g₂‖) ∧
      (∀ y : E, ‖H.symm y - y‖ ≤ A.greenBound / (1 - A.greenBound * (L : ℝ)) * ‖g₁ - g₂‖) ∧
      (∀ w : E →ᵇ E,
        Function.Semiconj (fun x ↦ x + w x)
          (fun x ↦ A.toEquiv x + g₁ x) (fun x ↦ A.toEquiv x + g₂ x) →
        ∀ x : E, x + w x = H x) := by
  have hκ' : A.const * (1 + A.rate) / (1 - A.rate) * (L : ℝ) < 1 := by
    simpa [HyperbolicLinearAutomorphism.greenBound_def] using hκ
  let H := Dynamics.moserConjHomeomorph A.isDichotomy hg₂ hg₁ hLT hκ'
  have hsem := Dynamics.semiconj_moserConjHomeomorph A.isDichotomy hg₂ hg₁ hLT hκ'
  have huniq :=
    Dynamics.existsUnique_semiconj_perturbedHyperbolicHomeomorph A.isDichotomy hg₂ hg₁ hLT hκ'
  have hbd_fwd := Dynamics.norm_moserConjDisp_le A.isDichotomy hg₂ hg₁ hLT hκ'
  have hbd_bwd := Dynamics.norm_moserConjDisp_le A.isDichotomy hg₁ hg₂ hLT hκ'
  rw [greenFactor_eq_div A L, norm_sub_rev] at hbd_fwd
  rw [greenFactor_eq_div A L] at hbd_bwd
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hx := hsem.eq x
    simp only [Dynamics.perturbedHyperbolicHomeomorph_apply] at hx
    exact hx
  · intro y
    have hy := congrArg H.symm (hsem.eq (H.symm y))
    simp only [Dynamics.perturbedHyperbolicHomeomorph_apply] at hy
    change H.symm (H (A.toEquiv (H.symm y) + g₁ (H.symm y))) =
      H.symm (A.toEquiv (H (H.symm y)) + g₂ (H (H.symm y))) at hy
    rw [H.symm_apply_apply, H.apply_symm_apply] at hy
    exact hy.symm
  · intro x
    have hx : H x - x = Dynamics.moserConjDisp A.isDichotomy hg₂ hg₁ hLT hκ' x := by
      rw [Dynamics.moserConjHomeomorph_apply]
      abel
    rw [hx]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ x).trans hbd_fwd
  · intro y
    have hy : H.symm y - y = Dynamics.moserConjDisp A.isDichotomy hg₁ hg₂ hLT hκ' y := by
      rw [Dynamics.moserConjHomeomorph_symm_apply]
      abel
    rw [hy]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ y).trans hbd_bwd
  · intro w hw x
    have hsem_w : Function.Semiconj (fun z ↦ z + w z)
        ⇑(Dynamics.perturbedHyperbolicHomeomorph A.toEquiv hg₁ hLT)
        ⇑(Dynamics.perturbedHyperbolicHomeomorph A.toEquiv hg₂ hLT) := by
      intro z
      simpa only [Dynamics.perturbedHyperbolicHomeomorph_apply] using hw z
    have hH_eq :
        (fun z ↦ z + Dynamics.moserConjDisp A.isDichotomy hg₂ hg₁ hLT hκ' z) = ⇑H :=
      funext fun z ↦ (Dynamics.moserConjHomeomorph_apply A.isDichotomy hg₂ hg₁ hLT hκ' z).symm
    have hsem_H : Function.Semiconj
        (fun z ↦ z + Dynamics.moserConjDisp A.isDichotomy hg₂ hg₁ hLT hκ' z)
        ⇑(Dynamics.perturbedHyperbolicHomeomorph A.toEquiv hg₁ hLT)
        ⇑(Dynamics.perturbedHyperbolicHomeomorph A.toEquiv hg₂ hLT) := by
      rw [hH_eq]
      exact hsem
    have hw_eq : w = Dynamics.moserConjDisp A.isDichotomy hg₂ hg₁ hLT hκ' :=
      huniq.unique hsem_w hsem_H
    rw [hw_eq, ← Dynamics.moserConjHomeomorph_apply A.isDichotomy hg₂ hg₁ hLT hκ']

end Conjugacy

section Shadowing

/-- A two-sided sequence `ξ : ℤ → X` is a `δ`-pseudo-orbit for `f : X → X` if every step
`f (ξ n)` lies within distance `δ` of `ξ (n + 1)`. -/
@[expose]
def IsPseudoOrbit {X : Type*} [PseudoMetricSpace X] (f : X → X) (δ : ℝ) (ξ : ℤ → X) : Prop :=
  ∀ n : ℤ, dist (f (ξ n)) (ξ (n + 1)) ≤ δ

lemma isPseudoOrbit_def {X : Type*} [PseudoMetricSpace X] (f : X → X) (δ : ℝ) (ξ : ℤ → X) :
    IsPseudoOrbit f δ ξ = (∀ n : ℤ, dist (f (ξ n)) (ξ (n + 1)) ≤ δ) := rfl

@[grind =]
lemma isPseudoOrbit_iff {X : Type*} [PseudoMetricSpace X] {f : X → X} {δ : ℝ} {ξ : ℤ → X} :
    IsPseudoOrbit f δ ξ ↔ ∀ n : ℤ, dist (f (ξ n)) (ξ (n + 1)) ≤ δ := Iff.rfl

lemma IsPseudoOrbit.mono {X : Type*} [PseudoMetricSpace X] {f : X → X} {δ₁ δ₂ : ℝ} {ξ : ℤ → X}
    (h : IsPseudoOrbit f δ₁ ξ) (hle : δ₁ ≤ δ₂) : IsPseudoOrbit f δ₂ ξ :=
  fun n ↦ (h n).trans hle

lemma isPseudoOrbit_zero_iff {X : Type*} [MetricSpace X] {f : X → X} {ξ : ℤ → X} :
    IsPseudoOrbit f 0 ξ ↔ ∀ n : ℤ, f (ξ n) = ξ (n + 1) := by
  simp [isPseudoOrbit_iff, dist_le_zero]

/-- A two-sided sequence `ξ : ℤ → X` is `p`-periodic if `ξ (n + p) = ξ n` for all `n : ℤ`. -/
@[expose]
def IsPeriodicSeq {X : Type*} (p : ℕ) (ξ : ℤ → X) : Prop :=
  ∀ n : ℤ, ξ (n + p) = ξ n

lemma isPeriodicSeq_def {X : Type*} (p : ℕ) (ξ : ℤ → X) :
    IsPeriodicSeq p ξ = (∀ n : ℤ, ξ (n + p) = ξ n) := rfl

@[grind =]
lemma isPeriodicSeq_iff {X : Type*} {p : ℕ} {ξ : ℤ → X} :
    IsPeriodicSeq p ξ ↔ ∀ n : ℤ, ξ (n + p) = ξ n := Iff.rfl

/-- Anosov-Bowen shadowing and periodic closing for Lipschitz perturbations of a hyperbolic
linear automorphism: every `δ`-pseudo-orbit is uniquely shadowed by a true orbit within
`A.greenBound / (1 - A.greenBound * L) * δ`, and periodic pseudo-orbits yield periodic true
orbits of the same period. -/
theorem anosovBowen_shadowing_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : HyperbolicLinearAutomorphism E) {g : E → E} {L : ℝ≥0}
    (hg : LipschitzWith L g) (hκ : A.greenBound * (L : ℝ) < 1)
    {δ : ℝ} (hδ : 0 ≤ δ) {ξ : ℤ → E}
    (hξ : IsPseudoOrbit (fun x ↦ A.toEquiv x + g x) δ ξ) :
    ∃ x : ℤ → E,
      Bornology.IsBounded (Set.range fun n : ℤ ↦ x n - ξ n) ∧
      (∀ n : ℤ, x (n + 1) = A.toEquiv (x n) + g (x n)) ∧
      (∀ n : ℤ, dist (x n) (ξ n) ≤ A.greenBound / (1 - A.greenBound * (L : ℝ)) * δ) ∧
      (∀ p : ℕ, IsPeriodicSeq p ξ → IsPeriodicSeq p x) ∧
      (∀ y : ℤ → E,
        Bornology.IsBounded (Set.range fun n : ℤ ↦ y n - ξ n) →
        (∀ n : ℤ, y (n + 1) = A.toEquiv (y n) + g (y n)) → y = x) := by
  have hκ' : A.const * (1 + A.rate) / (1 - A.rate) * (L : ℝ) < 1 := by
    simpa [HyperbolicLinearAutomorphism.greenBound_def] using hκ
  have hξ' : ∀ n : ℤ, ‖Dynamics.perturbedHyperbolicMap A.toEquiv g (ξ (n - 1)) - ξ n‖ ≤ δ := by
    intro n
    have hn := hξ (n - 1)
    rw [sub_add_cancel, dist_eq_norm] at hn
    exact hn
  have huniq := Dynamics.existsUnique_lipschitzShadowingOrbit A.isDichotomy hg hκ' hξ'
  have hbd := Dynamics.norm_lipschitzShadowingOrbit_sub_le A.isDichotomy hg hκ' hδ hξ'
  let x := Dynamics.lipschitzShadowingOrbit A.isDichotomy hg hκ' hξ'
  have hx_bd : Bornology.IsBounded (Set.range fun n : ℤ ↦ x n - ξ n) :=
    Dynamics.isBounded_lipschitzShadowingOrbit_sub A.isDichotomy hg hκ' hξ'
  have hx_step : ∀ n : ℤ, x n = Dynamics.perturbedHyperbolicMap A.toEquiv g (x (n - 1)) :=
    Dynamics.lipschitzShadowingOrbit_step A.isDichotomy hg hκ' hξ'
  have hx_add : ∀ n : ℤ, x (n + 1) = A.toEquiv (x n) + g (x n) := by
    intro n
    simpa [Dynamics.perturbedHyperbolicMap_apply] using
      Dynamics.lipschitzShadowingOrbit_add_one A.isDichotomy hg hκ' hξ' n
  have hx_dist : ∀ n : ℤ, dist (x n) (ξ n) ≤ A.greenBound / (1 - A.greenBound * (L : ℝ)) * δ := by
    intro n
    rw [dist_eq_norm, ← greenFactor_eq_div A L]
    exact hbd n
  have hx_per : ∀ p : ℕ, IsPeriodicSeq p ξ → IsPeriodicSeq p x := by
    intro p hp
    let x' : ℤ → E := fun n ↦ x (n + p)
    have hx'_step : ∀ n : ℤ, x' n = Dynamics.perturbedHyperbolicMap A.toEquiv g (x' (n - 1)) := by
      intro n
      dsimp [x']
      have h := hx_step (n + p)
      rwa [sub_add_eq_add_sub]
    have hx'_bd : Bornology.IsBounded (Set.range fun n : ℤ ↦ x' n - ξ n) := by
      refine hx_bd.subset ?_
      rintro _ ⟨n, rfl⟩
      refine ⟨n + p, ?_⟩
      dsimp [x']
      rw [hp n]
    have hx'_eq : x' = x := huniq.unique ⟨hx'_bd, hx'_step⟩ ⟨hx_bd, hx_step⟩
    intro n
    exact congrFun hx'_eq n
  refine ⟨x, hx_bd, hx_add, hx_dist, hx_per, fun y hy_bd hy_add ↦ ?_⟩
  have hy_step : ∀ n : ℤ, y n = Dynamics.perturbedHyperbolicMap A.toEquiv g (y (n - 1)) := by
    intro n
    have h := hy_add (n - 1)
    rwa [sub_add_cancel] at h
  exact huniq.unique ⟨hy_bd, hy_step⟩ ⟨hx_bd, hx_step⟩

/-- Epsilon-delta Bowen shadowing theorem: for every `ε > 0`, there exists `δ > 0` such that
every `δ`-pseudo-orbit is uniquely `ε`-shadowed by a true orbit, preserving periodicity. -/
theorem anosovBowen_shadowing_eps_delta
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : HyperbolicLinearAutomorphism E) {g : E → E} {L : ℝ≥0}
    (hg : LipschitzWith L g) (hκ : A.greenBound * (L : ℝ) < 1) :
    ∀ ε > 0, ∃ δ > 0, ∀ ξ : ℤ → E,
      IsPseudoOrbit (fun x ↦ A.toEquiv x + g x) δ ξ →
      ∃ x : ℤ → E,
        Bornology.IsBounded (Set.range fun n : ℤ ↦ x n - ξ n) ∧
        (∀ n : ℤ, x (n + 1) = A.toEquiv (x n) + g (x n)) ∧
        (∀ n : ℤ, dist (x n) (ξ n) ≤ ε) ∧
        (∀ p : ℕ, IsPeriodicSeq p ξ → IsPeriodicSeq p x) ∧
        (∀ y : ℤ → E,
          Bornology.IsBounded (Set.range fun n : ℤ ↦ y n - ξ n) →
          (∀ n : ℤ, y (n + 1) = A.toEquiv (y n) + g (y n)) → y = x) := by
  intro ε hε
  have hgb_pos : 0 < A.greenBound := A.greenBound_pos
  have hden_pos : 0 < 1 - A.greenBound * (L : ℝ) := sub_pos.mpr hκ
  let δ : ℝ := ε * (1 - A.greenBound * (L : ℝ)) / A.greenBound
  have hδ_pos : 0 < δ := div_pos (mul_pos hε hden_pos) hgb_pos
  refine ⟨δ, hδ_pos, fun ξ hξ ↦ ?_⟩
  obtain ⟨x, hx_bd, hx_add, hx_dist, hx_per, hx_uniq⟩ :=
    anosovBowen_shadowing_unique A hg hκ hδ_pos.le hξ
  have hbound_eq : A.greenBound / (1 - A.greenBound * (L : ℝ)) * δ = ε := by
    dsimp [δ]
    field_simp [hgb_pos.ne', hden_pos.ne']
  exact ⟨x, hx_bd, hx_add, fun n ↦ (hx_dist n).trans_eq hbound_eq, hx_per, hx_uniq⟩

end Shadowing

section ExpansivenessClosing

private lemma homeomorph_zpow_add_one {E : Type*} [TopologicalSpace E] (f : E ≃ₜ E)
    (n : ℤ) (x : E) :
    (f ^ (n + 1)) x = f ((f ^ n) x) := by
  rw [add_comm, Dynamics.homeomorph_zpow_add_apply, zpow_one]

/-- Uniform two-sided expansiveness (with arbitrary positive constant `c`) and Anosov's Periodic
Closing Lemma for small Lipschitz bounded perturbations of a hyperbolic linear automorphism. -/
theorem hyperbolic_expansiveness_periodicClosing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : HyperbolicLinearAutomorphism E) {g : E →ᵇ E} {L : ℝ≥0}
    (hg : LipschitzWith L ⇑g)
    (hLT : (L : ℝ) * ‖(A.toEquiv.symm : E →L[ℝ] E)‖ < 1)
    (hκ : A.greenBound * (L : ℝ) < 1) :
    let f := Dynamics.perturbedHyperbolicHomeomorph A.toEquiv hg hLT
    (∀ c > 0, Dynamics.IsTwoSidedExpansiveWith c f) ∧
      Dynamics.IsTwoSidedExpansive f ∧
      (∀ p : ℕ, 0 < p → ∀ δ ≥ 0, ∀ x₀ : E,
        dist ((f ^ (p : ℤ)) x₀) x₀ ≤ δ →
          ∃ z : E, (f ^ (p : ℤ)) z = z ∧
            ∀ k : ℕ, k < p →
              dist ((f ^ (k : ℤ)) z) ((f ^ (k : ℤ)) x₀) ≤
                A.greenBound / (1 - A.greenBound * (L : ℝ)) * δ) := by
  intro f
  have hExpWith : ∀ c > 0, Dynamics.IsTwoSidedExpansiveWith c f := by
    intro c hc
    rw [Dynamics.isTwoSidedExpansiveWith_iff]
    refine ⟨hc, fun x y hxy ↦ ?_⟩
    let ξ : ℤ → E := fun n ↦ (f ^ n) x
    let z : ℤ → E := fun n ↦ (f ^ n) y
    have hξ_orbit : IsPseudoOrbit (fun u ↦ A.toEquiv u + g u) 0 ξ := by
      rw [isPseudoOrbit_zero_iff]
      intro n
      dsimp [ξ]
      rw [← Dynamics.perturbedHyperbolicHomeomorph_apply A.toEquiv hg hLT,
        ← homeomorph_zpow_add_one]
    have hξ_bd : Bornology.IsBounded (Set.range fun n : ℤ ↦ ξ n - ξ n) := by
      refine (Bornology.isBounded_singleton (x := (0 : E))).subset ?_
      rintro _ ⟨n, rfl⟩
      simp
    have hξ_add : ∀ n : ℤ, ξ (n + 1) = A.toEquiv (ξ n) + g (ξ n) := by
      intro n
      dsimp [ξ]
      rw [homeomorph_zpow_add_one, Dynamics.perturbedHyperbolicHomeomorph_apply]
    have hz_bd : Bornology.IsBounded (Set.range fun n : ℤ ↦ z n - ξ n) := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
      refine ⟨c, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact (dist_comm _ _).trans_le (hxy n)
    have hz_add : ∀ n : ℤ, z (n + 1) = A.toEquiv (z n) + g (z n) := by
      intro n
      dsimp [z]
      rw [homeomorph_zpow_add_one, Dynamics.perturbedHyperbolicHomeomorph_apply]
    obtain ⟨w, _, _, _, _, hw_uniq⟩ :=
      anosovBowen_shadowing_unique A hg hκ le_rfl hξ_orbit
    have heq : z = ξ := (hw_uniq z hz_bd hz_add).trans (hw_uniq ξ hξ_bd hξ_add).symm
    have h0 := congrFun heq 0
    simpa [z, ξ] using h0.symm
  refine ⟨hExpWith, ⟨1, hExpWith 1 zero_lt_one⟩, ?_⟩
  intro p hp δ hδ x₀ hx₀
  have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp
  let ξ : ℤ → E := fun n ↦ (f ^ (n % (p : ℤ))) x₀
  have hξ_per : IsPeriodicSeq p ξ := by
    intro n
    dsimp [ξ]
    rw [Int.add_emod_right]
  have hξ_pseudo : IsPseudoOrbit (fun u ↦ A.toEquiv u + g u) δ ξ := by
    intro n
    dsimp [ξ]
    rw [← Dynamics.perturbedHyperbolicHomeomorph_apply A.toEquiv hg hLT]
    have hlt : n % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos n hp_pos
    have hge : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n hp_pos.ne'
    by_cases hp1 : p = 1
    · subst hp1
      simp only [Nat.cast_one, Int.emod_one, zpow_zero]
      change dist (f x₀) x₀ ≤ δ
      simpa using hx₀
    · have hp_gt : (1 : ℤ) < p := by omega
      have h1mod : (1 : ℤ) % (p : ℤ) = 1 := Int.emod_eq_of_lt zero_le_one hp_gt
      by_cases hwrap : n % (p : ℤ) + 1 = p
      · have hmod : (n + 1) % (p : ℤ) = 0 := by
          rw [Int.add_emod, h1mod, hwrap, Int.emod_self]
        have hstep : f ((f ^ (n % (p : ℤ))) x₀) = (f ^ (p : ℤ)) x₀ := by
          rw [← homeomorph_zpow_add_one, hwrap]
        rw [hmod, zpow_zero, hstep]
        exact hx₀
      · have hlt1 : n % (p : ℤ) + 1 < (p : ℤ) := lt_of_le_of_ne (by omega) hwrap
        have hmod : (n + 1) % (p : ℤ) = n % (p : ℤ) + 1 := by
          rw [Int.add_emod, h1mod, Int.emod_eq_of_lt (by omega) hlt1]
        rw [hmod, ← homeomorph_zpow_add_one, dist_self]
        exact hδ
  obtain ⟨zSeq, _, hz_add, hz_dist, hz_per, _⟩ :=
    anosovBowen_shadowing_unique A hg hκ hδ hξ_pseudo
  have hz_orbit : ∀ n : ℕ, zSeq (n : ℤ) = (f ^ (n : ℤ)) (zSeq 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, hz_add, ← Dynamics.perturbedHyperbolicHomeomorph_apply A.toEquiv hg hLT,
        ih, ← homeomorph_zpow_add_one]
  refine ⟨zSeq 0, ?_, ?_⟩
  · rw [← hz_orbit p]
    simpa using hz_per p hξ_per 0
  · intro k hk
    rw [← hz_orbit k]
    have hmod : (k : ℤ) % (p : ℤ) = k :=
      Int.emod_eq_of_lt (Int.natCast_nonneg k) (Int.ofNat_lt.mpr hk)
    have hdk := hz_dist (k : ℤ)
    dsimp [ξ] at hdk
    rwa [hmod] at hdk

end ExpansivenessClosing

section ArnoldCat

/-- The Arnold cat map matrix `[[2, 1], [1, 1]]` on `ℝ²`. -/
@[expose]
def arnoldCatMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]

/-- The Arnold cat map as a continuous linear automorphism of `Fin 2 → ℝ`. -/
@[expose]
noncomputable def arnoldCatCLE : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  { toLinearEquiv :=
      { toFun := Matrix.mulVecLin arnoldCatMatrix
        invFun := Matrix.mulVecLin !![(1 : ℝ), -1; -1, 2]
        map_add' := map_add (Matrix.mulVecLin arnoldCatMatrix)
        map_smul' := map_smul (Matrix.mulVecLin arnoldCatMatrix)
        left_inv := fun v ↦ by
          ext i
          fin_cases i <;>
            simp [arnoldCatMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
        right_inv := fun v ↦ by
          ext i
          fin_cases i <;>
            simp [arnoldCatMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring }
    continuous_toFun := (Matrix.mulVecLin arnoldCatMatrix).toContinuousLinearMap.continuous
    continuous_invFun :=
      (Matrix.mulVecLin !![(1 : ℝ), -1; -1, 2]).toContinuousLinearMap.continuous }

@[simp]
lemma arnoldCatCLE_apply (v : Fin 2 → ℝ) :
    arnoldCatCLE v = arnoldCatMatrix *ᵥ v := rfl

@[simp]
lemma arnoldCatCLE_symm_apply (v : Fin 2 → ℝ) :
    arnoldCatCLE.symm v = !![(1 : ℝ), -1; -1, 2] *ᵥ v := rfl

private noncomputable def arnoldCatStableCoeff (v : Fin 2 → ℝ) : ℝ :=
  ((5 - Real.sqrt 5) / 10) * v 0 - (Real.sqrt 5 / 5) * v 1

/-- The bounded projection onto the stable golden-ratio eigenline of Arnold's cat map. -/
noncomputable def arnoldCatStableProj : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![arnoldCatStableCoeff v, ((-1 - Real.sqrt 5) / 2) * arnoldCatStableCoeff v]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [arnoldCatStableCoeff] <;> ring
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp [arnoldCatStableCoeff] <;> ring }

private lemma arnoldCatStableProj_apply (v : Fin 2 → ℝ) :
    arnoldCatStableProj v =
      ![arnoldCatStableCoeff v, ((-1 - Real.sqrt 5) / 2) * arnoldCatStableCoeff v] := by
  simp [arnoldCatStableProj, LinearMap.coe_toContinuousLinearMap']

private lemma sqrt_five_sq : Real.sqrt 5 ^ 2 = 5 := by
  norm_num

private lemma sqrt_five_cube : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
  calc
    Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
    _ = 5 * Real.sqrt 5 := by rw [sqrt_five_sq]

private lemma sqrt_five_pow_four : Real.sqrt 5 ^ 4 = 25 := by
  calc
    Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 := by ring
    _ = 25 := by rw [sqrt_five_sq]; norm_num

private lemma two_lt_sqrt_five : 2 < Real.sqrt 5 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_five_lt_three : Real.sqrt 5 < 3 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma arnoldCatStableProj_idem : IsIdempotentElem arnoldCatStableProj := by
  rw [IsIdempotentElem]
  ext v i
  simp only [mul_apply_eq_comp, arnoldCatStableProj_apply]
  fin_cases i <;>
    simp only [arnoldCatStableCoeff, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    ring_nf <;>
    simp only [sqrt_five_sq, sqrt_five_cube, sqrt_five_pow_four] <;>
    ring

private lemma arnoldCatStableProj_apply_eq_smul (v : Fin 2 → ℝ) :
    arnoldCatCLE (arnoldCatStableProj v) =
      ((3 - Real.sqrt 5) / 2) • arnoldCatStableProj v := by
  ext i
  simp only [arnoldCatCLE_apply, arnoldCatMatrix, arnoldCatStableProj_apply, Pi.smul_apply,
    smul_eq_mul]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · ring
  · ring_nf
    simp only [sqrt_five_sq]
    ring

private lemma arnoldCatStableProj_commute :
    Commute (arnoldCatCLE : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) arnoldCatStableProj := by
  rw [Commute, SemiconjBy]
  ext v i
  simp only [mul_apply_eq_comp]
  change arnoldCatCLE (arnoldCatStableProj v) i = arnoldCatStableProj (arnoldCatCLE v) i
  simp only [arnoldCatCLE_apply, arnoldCatMatrix, arnoldCatStableProj_apply]
  fin_cases i <;>
    simp only [arnoldCatStableCoeff, Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    ring_nf <;>
    simp only [sqrt_five_sq] <;>
    ring

private lemma arnoldCatCLE_symm_sub_proj (v : Fin 2 → ℝ) :
    arnoldCatCLE.symm (v - arnoldCatStableProj v) =
      ((3 - Real.sqrt 5) / 2) • (v - arnoldCatStableProj v) := by
  ext i
  simp only [arnoldCatCLE_symm_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    arnoldCatStableProj_apply]
  fin_cases i <;>
    simp only [arnoldCatStableCoeff, Pi.sub_apply, Fin.zero_eta, Fin.mk_one, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  · ring_nf
    simp only [sqrt_five_sq]
    ring
  · ring_nf
    simp only [sqrt_five_sq, sqrt_five_cube]
    ring

/-- Arnold's cat map satisfies a discrete hyperbolic dichotomy with golden-ratio stable projection
and contraction rate `(3 - √5) / 2`. -/
theorem arnoldCat_hasDiscreteDichotomy :
    Dynamics.HasDiscreteDichotomyWith arnoldCatCLE arnoldCatStableProj
      (1 + ‖arnoldCatStableProj‖) ((3 - Real.sqrt 5) / 2) := by
  rw [Dynamics.hasDiscreteDichotomyWith_iff]
  have hrate_pos : 0 < (3 - Real.sqrt 5) / 2 := by linarith [sqrt_five_lt_three]
  have hrate_lt : (3 - Real.sqrt 5) / 2 < 1 := by linarith [two_lt_sqrt_five]
  refine ⟨arnoldCatStableProj_idem, arnoldCatStableProj_commute,
    le_add_of_nonneg_right (norm_nonneg _), hrate_pos, hrate_lt, ?_, ?_⟩
  · intro n v
    have hpow : (arnoldCatCLE ^ n) (arnoldCatStableProj v) =
        ((3 - Real.sqrt 5) / 2) ^ n • arnoldCatStableProj v := by
      induction n with
      | zero =>
        rw [pow_zero, pow_zero, one_smul]
        rfl
      | succ n ih =>
        rw [pow_succ']
        change arnoldCatCLE ((arnoldCatCLE ^ n) (arnoldCatStableProj v)) = _
        rw [ih, map_smul, arnoldCatStableProj_apply_eq_smul, smul_smul, pow_succ]
    rw [hpow, norm_smul, Real.norm_of_nonneg (pow_nonneg hrate_pos.le n)]
    have hP : ‖arnoldCatStableProj v‖ ≤ (1 + ‖arnoldCatStableProj‖) * ‖v‖ := by
      calc
        ‖arnoldCatStableProj v‖ ≤ ‖arnoldCatStableProj‖ * ‖v‖ :=
          arnoldCatStableProj.le_opNorm v
        _ ≤ (1 + ‖arnoldCatStableProj‖) * ‖v‖ := by
          gcongr
          linarith
    calc
      ((3 - Real.sqrt 5) / 2) ^ n * ‖arnoldCatStableProj v‖
        ≤ ((3 - Real.sqrt 5) / 2) ^ n * ((1 + ‖arnoldCatStableProj‖) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hP (pow_nonneg hrate_pos.le n)
      _ = (1 + ‖arnoldCatStableProj‖) * ((3 - Real.sqrt 5) / 2) ^ n * ‖v‖ := by ring
  · intro n v
    have hpow : (arnoldCatCLE.symm ^ n) (v - arnoldCatStableProj v) =
        ((3 - Real.sqrt 5) / 2) ^ n • (v - arnoldCatStableProj v) := by
      induction n with
      | zero =>
        rw [pow_zero, pow_zero, one_smul]
        rfl
      | succ n ih =>
        rw [pow_succ']
        change arnoldCatCLE.symm ((arnoldCatCLE.symm ^ n) (v - arnoldCatStableProj v)) = _
        rw [ih, map_smul, arnoldCatCLE_symm_sub_proj, smul_smul, pow_succ]
    rw [hpow, norm_smul, Real.norm_of_nonneg (pow_nonneg hrate_pos.le n)]
    have hQ : ‖v - arnoldCatStableProj v‖ ≤ (1 + ‖arnoldCatStableProj‖) * ‖v‖ := by
      calc
        ‖v - arnoldCatStableProj v‖ ≤ ‖v‖ + ‖arnoldCatStableProj v‖ := norm_sub_le _ _
        _ ≤ 1 * ‖v‖ + ‖arnoldCatStableProj‖ * ‖v‖ := by
          gcongr
          · simp
          · exact arnoldCatStableProj.le_opNorm v
        _ = (1 + ‖arnoldCatStableProj‖) * ‖v‖ := by ring
    calc
      ((3 - Real.sqrt 5) / 2) ^ n * ‖v - arnoldCatStableProj v‖
        ≤ ((3 - Real.sqrt 5) / 2) ^ n * ((1 + ‖arnoldCatStableProj‖) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hQ (pow_nonneg hrate_pos.le n)
      _ = (1 + ‖arnoldCatStableProj‖) * ((3 - Real.sqrt 5) / 2) ^ n * ‖v‖ := by ring

/-- Arnold's cat map as a `HyperbolicLinearAutomorphism` with contraction rate `(3 - √5) / 2`. -/
@[expose]
noncomputable def arnoldCatHyperbolic : HyperbolicLinearAutomorphism (Fin 2 → ℝ) :=
  HyperbolicLinearAutomorphism.ofDichotomy arnoldCat_hasDiscreteDichotomy

@[simp]
lemma arnoldCatHyperbolic_toEquiv : arnoldCatHyperbolic.toEquiv = arnoldCatCLE := rfl

@[simp]
lemma arnoldCatHyperbolic_rate : arnoldCatHyperbolic.rate = (3 - Real.sqrt 5) / 2 := rfl

/-- Arnold's cat map is uniformly two-sided expansive, and any small-Lipschitz perturbation enjoys
unique shadowing and periodic closing. -/
theorem arnoldCat_expansive_and_shadowing :
    (∀ c > 0, Dynamics.IsTwoSidedExpansiveWith c arnoldCatCLE.toHomeomorph) ∧
      Dynamics.IsTwoSidedExpansive arnoldCatCLE.toHomeomorph ∧
      (∀ {g : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {L : ℝ≥0},
        LipschitzWith L g → arnoldCatHyperbolic.greenBound * (L : ℝ) < 1 →
        ∀ {δ : ℝ}, 0 ≤ δ → ∀ {ξ : ℤ → Fin 2 → ℝ},
          IsPseudoOrbit (fun x ↦ arnoldCatCLE x + g x) δ ξ →
          ∃ x : ℤ → Fin 2 → ℝ,
            Bornology.IsBounded (Set.range fun n : ℤ ↦ x n - ξ n) ∧
            (∀ n : ℤ, x (n + 1) = arnoldCatCLE (x n) + g (x n)) ∧
            (∀ n : ℤ, dist (x n) (ξ n) ≤
              arnoldCatHyperbolic.greenBound /
                (1 - arnoldCatHyperbolic.greenBound * (L : ℝ)) * δ) ∧
            (∀ p : ℕ, IsPeriodicSeq p ξ → IsPeriodicSeq p x) ∧
            (∀ y : ℤ → Fin 2 → ℝ,
              Bornology.IsBounded (Set.range fun n : ℤ ↦ y n - ξ n) →
              (∀ n : ℤ, y (n + 1) = arnoldCatCLE (y n) + g (y n)) → y = x)) := by
  refine ⟨fun c hc ↦ ?_, ?_, ?_⟩
  · simpa only [arnoldCatHyperbolic_toEquiv] using
      arnoldCatHyperbolic.isDichotomy.isTwoSidedExpansiveWith hc
  · simpa only [arnoldCatHyperbolic_toEquiv] using
      arnoldCatHyperbolic.isDichotomy.isTwoSidedExpansive
  · intro g L hg hκ δ hδ ξ hξ
    simpa only [arnoldCatHyperbolic_toEquiv] using
      anosovBowen_shadowing_unique arnoldCatHyperbolic hg hκ hδ hξ

/-- Negative witness: on any nontrivial real normed space `F`, the identity automorphism
`ContinuousLinearEquiv.refl ℝ F` admits no hyperbolic linear automorphism structure. -/
theorem not_exists_hyperbolicLinearAutomorphism_refl (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] :
    ¬ ∃ A : HyperbolicLinearAutomorphism F, A.toEquiv = ContinuousLinearEquiv.refl ℝ F := by
  rintro ⟨A, hA⟩
  have h := A.isDichotomy
  rw [hA] at h
  exact Dynamics.not_hasDiscreteDichotomyWith_refl F A.stableProj A.const A.rate h

end ArnoldCat

end PaperLib.Dynamics.Anosov.HyperbolicSplittingShadowing
