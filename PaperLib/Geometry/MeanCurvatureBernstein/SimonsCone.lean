module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface

/-!
# The Simons Minimal Cone, Graphical Parametrization, and Hardy Stability Threshold

Construction (under standard Lean axioms) and extrinsic differential geometry of the symmetric
Simons
minimal cones
`C_{m, m} = {z ∈ ℝ^{2m} | ∑_{i < m} z_i² = ∑_{j < m} z_{m + j}²}` in `ℝ^{2m}` (`namespace TauCeti`),
their open conical graphical parametrizations `u_k(z) = √(∑_{i < k+1} z_i² - ∑_{j < k} z_{k+1+j}²)`
over `U_k ⊂ ℝ^{2k+1}` (`m = k + 1`), exact flux-cancellation minimality `H_{u_k} ≡ 0`,
non-affineness for all `k ≥ 1` (including the 8-dimensional witness `C_{4, 4} ⊂ ℝ⁸` at `k = 3`),
exact shape operator and squared second fundamental form norm at `e₀ = (1, 0, …, 0)`, and the
Simons–Hardy stability threshold `2 k ≤ ((2 k - 1) / 2)² ↔ k ≥ 3 ↔ 2 (k + 1) ≥ 8`.

## Main declarations
- `TauCeti.simonsCone`, `TauCeti.zero_mem_simonsCone`, `TauCeti.smul_mem_simonsCone`,
  `TauCeti.exists_ne_zero_mem_simonsCone`, `TauCeti.exists_not_mem_simonsCone`.
- `TauCeti.simonsConePosSq`, `TauCeti.simonsConeNegSq`, `TauCeti.simonsConeGraphDomain`,
  `TauCeti.isOpen_simonsConeGraphDomain`, `TauCeti.single_zero_mem_simonsConeGraphDomain`,
  `TauCeti.nonempty_simonsConeGraphDomain`, `TauCeti.smul_mem_simonsConeGraphDomain`,
  `TauCeti.simonsConePosSq_pos_of_mem`, `TauCeti.simonsConeGraphFun`,
  `TauCeti.simonsConeGraphFun_pos`, `TauCeti.sq_simonsConeGraphFun`,
  `TauCeti.simonsConeGraphFun_smul`, `TauCeti.graphImmersion_simonsConeGraphFun_mem_simonsCone`.
- `TauCeti.contDiffAt_simonsConeGraphFun`, `TauCeti.contDiffOn_simonsConeGraphFun`,
  `TauCeti.gradient_simonsConeGraphFun`, `TauCeti.graphAreaElement_simonsConeGraphFun`,
  `TauCeti.graphFlux_simonsConeGraphFun`, `TauCeti.graphMeanCurvature_simonsConeGraphFun_eq_zero`,
  `TauCeti.isMinimalAt_simonsConeGraphFun`.
- `TauCeti.not_isAffineGraphFunOn_simonsConeGraphDomain`,
  `TauCeti.exists_open_nonempty_minimal_conical_not_isAffineGraphFunOn_fin_seven`,
  `TauCeti.shapeOperator_simonsConeGraphFun_single_zero`,
  `TauCeti.trace_sq_shapeOperator_simonsConeGraphFun_single_zero`,
  `TauCeti.norm_sq_mul_trace_sq_shapeOperator_simonsConeGraphFun_single_zero`,
  `TauCeti.simonsCone_hardyStabilityThreshold_iff`,
  `TauCeti.simonsCone_hardyStabilityThreshold_ambient_iff`.

## Source correspondence

- J. Simons, *Minimal varieties in riemannian manifolds*, Ann. of Math. (2) 88 (1968), 62–105.
-/

public section

open InnerProductSpace
open scoped ContDiff Gradient RealInnerProductSpace

namespace TauCeti
/-! ### Part 1: The Simons Cone `C_{m, m} ⊂ ℝ^{2m}` -/

section SimonsConeSet

/-- The symmetric Simons cone `C_{m, m} = {z ∈ ℝ^{2m} | ∑_{i < m} z_i² = ∑_{j < m} z_{m + j}²}`
in `EuclideanSpace ℝ (Fin (2 * m))`. -/
def simonsCone (m : ℕ) : Set (EuclideanSpace ℝ (Fin (2 * m))) :=
  {z | (∑ i : Fin m, z ⟨i.val, by omega⟩ ^ 2) = ∑ j : Fin m, z ⟨m + j.val, by omega⟩ ^ 2}

/-- Unfolding identity for `TauCeti.simonsCone`. -/
theorem simonsCone_def (m : ℕ) :
    simonsCone m =
      {z | (∑ i : Fin m, z ⟨i.val, by omega⟩ ^ 2) = ∑ j : Fin m, z ⟨m + j.val, by omega⟩ ^ 2} :=
  by rfl

/-- Membership characterization for `TauCeti.simonsCone m`. -/
@[simp, grind =] theorem mem_simonsCone_iff {m : ℕ} {z : EuclideanSpace ℝ (Fin (2 * m))} :
    z ∈ simonsCone m ↔
      (∑ i : Fin m, z ⟨i.val, by omega⟩ ^ 2) = ∑ j : Fin m, z ⟨m + j.val, by omega⟩ ^ 2 := by
  rfl

/-- The origin belongs to `TauCeti.simonsCone m` for every `m : ℕ`. -/
theorem zero_mem_simonsCone (m : ℕ) : (0 : EuclideanSpace ℝ (Fin (2 * m))) ∈ simonsCone m := by simp

/-- `TauCeti.simonsCone m` is invariant under arbitrary real scalar multiplication. -/
theorem smul_mem_simonsCone {m : ℕ} {t : ℝ} {z : EuclideanSpace ℝ (Fin (2 * m))}
    (hz : z ∈ simonsCone m) : t • z ∈ simonsCone m := by
  rw [mem_simonsCone_iff] at hz ⊢
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hz]

/-- For every `m > 0`, `TauCeti.simonsCone m` contains a nonzero point in `ℝ^{2m}`. -/
theorem exists_ne_zero_mem_simonsCone {m : ℕ} (hm : 0 < m) :
    ∃ z : EuclideanSpace ℝ (Fin (2 * m)), z ≠ 0 ∧ z ∈ simonsCone m := by
  let z : EuclideanSpace ℝ (Fin (2 * m)) :=
    EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) + EuclideanSpace.single ⟨m, by omega⟩ (1 : ℝ)
  refine ⟨z, fun h0 ↦ ?_, ?_⟩
  · have hc := congrArg (fun w : EuclideanSpace ℝ (Fin (2 * m)) ↦ w ⟨0, by omega⟩) h0
    simp [z, Fin.ext_iff, hm.ne'] at hc
  · rw [mem_simonsCone_iff]
    have hsum (off : ℕ) (hoff : off = 0 ∨ off = m) :
        (∑ i : Fin m, z ⟨off + i.val, by omega⟩ ^ 2) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · rcases hoff with rfl | rfl <;> simp [z, Fin.ext_iff, hm.ne']
      · intro i _ hi; have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp only [z, PiLp.add_apply, PiLp.ofLp_single, Pi.single_apply, Fin.ext_iff]
        rcases hoff with rfl | rfl <;> (split_ifs <;> first | omega | norm_num)
      · simp
    have hL := hsum 0 (Or.inl rfl); simp only [zero_add] at hL; rw [hL, hsum m (Or.inr rfl)]

/-- For every `m > 0`, there exists a vector in `ℝ^{2m}` outside `TauCeti.simonsCone m`. -/
theorem exists_not_mem_simonsCone {m : ℕ} (hm : 0 < m) :
    ∃ z : EuclideanSpace ℝ (Fin (2 * m)), z ∉ simonsCone m := by
  let z : EuclideanSpace ℝ (Fin (2 * m)) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  refine ⟨z, fun hz ↦ ?_⟩; rw [mem_simonsCone_iff] at hz
  have hL : (∑ i : Fin m, z ⟨i.val, by omega⟩ ^ 2) = 1 := by
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp [z]
    · intro i _ hi
      simp [z, show (⟨i.val, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ from
        fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h))]
    · simp
  have hR : (∑ j : Fin m, z ⟨m + j.val, by omega⟩ ^ 2) = 0 := Finset.sum_eq_zero fun j _ ↦ by
    simp [z, show (⟨m + j.val, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ by
      simp only [ne_eq, Fin.mk.injEq]; omega]
  linarith
end SimonsConeSet
/-! ### Part 2: Open Graphical Domain `U_k ⊂ ℝ^{2k+1}` and Height Function `u_k` -/

section SimonsConeGraph

private noncomputable def simonsCoordProj {k : ℕ} (i : Fin (2 * k + 1)) :
    EuclideanSpace ℝ (Fin (2 * k + 1)) →L[ℝ] ℝ := EuclideanSpace.proj i

private theorem simonsCoordProj_apply {k : ℕ} (i : Fin (2 * k + 1))
    (z : EuclideanSpace ℝ (Fin (2 * k + 1))) : simonsCoordProj i z = z i := rfl

private theorem sum_fin_two_mul_add_one {k : ℕ} (f : Fin (2 * k + 1) → ℝ) :
    (∑ i : Fin (2 * k + 1), f i) =
      (∑ i : Fin (k + 1), f ⟨i.val, by omega⟩) + ∑ j : Fin k, f ⟨k + 1 + j.val, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * k + 1)))
    (fun i ↦ i.val < k + 1) f]
  congr 1
  · symm; refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun i _ ↦ by simp; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using h))
      (fun i hi ↦ ⟨⟨i.val, by simpa using hi⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  · symm; refine Finset.sum_bij (fun j _ ↦ ⟨k + 1 + j.val, by omega⟩) (fun j _ ↦ by simp; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by simp only [Fin.mk.injEq] at h; omega))
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact ⟨⟨i.val - (k + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ ↦ rfl)

/-- The positive quadratic form `P_k(z) = ∑_{i < k+1} z_i²` on `ℝ^{2k+1}`. -/
def simonsConePosSq (k : ℕ) (z : EuclideanSpace ℝ (Fin (2 * k + 1))) : ℝ :=
  ∑ i : Fin (k + 1), z ⟨i.val, by omega⟩ ^ 2

/-- Unfolding identity for `TauCeti.simonsConePosSq` as a function on `ℝ^{2k+1}`. -/
theorem simonsConePosSq_def (k : ℕ) :
    simonsConePosSq k = fun z ↦ ∑ i : Fin (k + 1), z ⟨i.val, by omega⟩ ^ 2 := by rfl

/-- Pointwise evaluation formula for `TauCeti.simonsConePosSq`. -/
@[simp, grind =] theorem simonsConePosSq_apply (k : ℕ) (z : EuclideanSpace ℝ (Fin (2 * k + 1))) :
    simonsConePosSq k z = ∑ i : Fin (k + 1), z ⟨i.val, by omega⟩ ^ 2 := by rfl

/-- The negative quadratic form `Q_k(z) = ∑_{j < k} z_{k+1+j}²` on `ℝ^{2k+1}`. -/
def simonsConeNegSq (k : ℕ) (z : EuclideanSpace ℝ (Fin (2 * k + 1))) : ℝ :=
  ∑ j : Fin k, z ⟨k + 1 + j.val, by omega⟩ ^ 2

/-- Unfolding identity for `TauCeti.simonsConeNegSq` as a function on `ℝ^{2k+1}`. -/
theorem simonsConeNegSq_def (k : ℕ) :
    simonsConeNegSq k = fun z ↦ ∑ j : Fin k, z ⟨k + 1 + j.val, by omega⟩ ^ 2 := by rfl

/-- Pointwise evaluation formula for `TauCeti.simonsConeNegSq`. -/
@[simp, grind =] theorem simonsConeNegSq_apply (k : ℕ) (z : EuclideanSpace ℝ (Fin (2 * k + 1))) :
    simonsConeNegSq k z = ∑ j : Fin k, z ⟨k + 1 + j.val, by omega⟩ ^ 2 := by rfl

private theorem sum_ite_lt_succ {k : ℕ} (f g : Fin (2 * k + 1) → ℝ) :
    (∑ i : Fin (2 * k + 1), if i.val < k + 1 then f i else g i) =
      (∑ i : Fin (k + 1), f ⟨i.val, by omega⟩) + ∑ j : Fin k, g ⟨k + 1 + j.val, by omega⟩ := by
  rw [sum_fin_two_mul_add_one]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> first | rfl | exact absurd i.isLt ‹_›
  · exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> first | rfl | (dsimp at *; omega)

private theorem simonsConePosSq_eq_sum_ite {k : ℕ} (z : EuclideanSpace ℝ (Fin (2 * k + 1))) :
    simonsConePosSq k z = ∑ i : Fin (2 * k + 1), if i.val < k + 1 then z i ^ 2 else 0 := by
  rw [sum_ite_lt_succ]; simp

private theorem simonsConeNegSq_eq_sum_ite {k : ℕ} (z : EuclideanSpace ℝ (Fin (2 * k + 1))) :
    simonsConeNegSq k z = ∑ i : Fin (2 * k + 1), if i.val < k + 1 then 0 else z i ^ 2 := by
  rw [sum_ite_lt_succ]; simp

private theorem contDiff_simonsConePosSq {k : ℕ} {r : WithTop ℕ∞} :
    ContDiff ℝ r (simonsConePosSq k) :=
  ContDiff.sum fun i _ ↦ (simonsCoordProj (k := k) ⟨i.val, by omega⟩).contDiff.pow 2

private theorem contDiff_simonsConeNegSq {k : ℕ} {r : WithTop ℕ∞} :
    ContDiff ℝ r (simonsConeNegSq k) :=
  ContDiff.sum fun j _ ↦ (simonsCoordProj (k := k) ⟨k + 1 + j.val, by omega⟩).contDiff.pow 2

private theorem simonsConePosSq_smul {k : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin (2 * k + 1))) :
    simonsConePosSq k (t • z) = t ^ 2 * simonsConePosSq k z := by
  simp only [simonsConePosSq_apply, PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

private theorem simonsConeNegSq_smul {k : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin (2 * k + 1))) :
    simonsConeNegSq k (t • z) = t ^ 2 * simonsConeNegSq k z := by
  simp only [simonsConeNegSq_apply, PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

private theorem simonsConePosSq_add_negSq {k : ℕ} (z : EuclideanSpace ℝ (Fin (2 * k + 1))) :
    simonsConePosSq k z + simonsConeNegSq k z = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_fin_two_mul_add_one (fun i ↦ z i ^ 2),
    simonsConePosSq_apply, simonsConeNegSq_apply]

private theorem simonsConePosSq_single_zero (k : ℕ) :
    simonsConePosSq k (EuclideanSpace.single (0 : Fin (2 * k + 1)) (1 : ℝ)) = 1 := by
  rw [simonsConePosSq_eq_sum_ite, Finset.sum_eq_single (0 : Fin (2 * k + 1))]
    <;> simp +contextual

private theorem simonsConeNegSq_single_zero (k : ℕ) :
    simonsConeNegSq k (EuclideanSpace.single (0 : Fin (2 * k + 1)) (1 : ℝ)) = 0 := by
  rw [simonsConeNegSq_eq_sum_ite]
  exact Finset.sum_eq_zero fun i _ ↦ by by_cases hi : i = 0 <;> simp [hi]

/-- The open conical graphical domain `U_k = {z ∈ ℝ^{2k+1} | Q_k(z) < P_k(z)}` on which the
Simons cone `C_{k+1, k+1} ⊂ ℝ^{2(k+1)}` is represented as a positive smooth graph. -/
def simonsConeGraphDomain (k : ℕ) : Set (EuclideanSpace ℝ (Fin (2 * k + 1))) :=
  {z | simonsConeNegSq k z < simonsConePosSq k z}

/-- Unfolding identity for `TauCeti.simonsConeGraphDomain`. -/
theorem simonsConeGraphDomain_def (k : ℕ) :
    simonsConeGraphDomain k = {z | simonsConeNegSq k z < simonsConePosSq k z} := by rfl

/-- Membership characterization for `TauCeti.simonsConeGraphDomain k`. -/
@[simp, grind =] theorem mem_simonsConeGraphDomain_iff {k : ℕ}
    {z : EuclideanSpace ℝ (Fin (2 * k + 1))} :
    z ∈ simonsConeGraphDomain k ↔ simonsConeNegSq k z < simonsConePosSq k z := by rfl

/-- The graphical domain `TauCeti.simonsConeGraphDomain k` is open in `ℝ^{2k+1}`. -/
theorem isOpen_simonsConeGraphDomain (k : ℕ) : IsOpen (simonsConeGraphDomain k) :=
  isOpen_lt (contDiff_simonsConeNegSq (r := 0)).continuous
    (contDiff_simonsConePosSq (r := 0)).continuous

/-- The first standard basis vector `e₀ = (1, 0, …, 0)` belongs to
`TauCeti.simonsConeGraphDomain k`. -/
theorem single_zero_mem_simonsConeGraphDomain (k : ℕ) :
    EuclideanSpace.single (0 : Fin (2 * k + 1)) (1 : ℝ) ∈ simonsConeGraphDomain k := by
  rw [mem_simonsConeGraphDomain_iff, simonsConeNegSq_single_zero, simonsConePosSq_single_zero]
  norm_num

/-- `TauCeti.simonsConeGraphDomain k` is nonempty for every `k : ℕ`. -/
theorem nonempty_simonsConeGraphDomain (k : ℕ) : (simonsConeGraphDomain k).Nonempty :=
  ⟨_, single_zero_mem_simonsConeGraphDomain k⟩

/-- `TauCeti.simonsConeGraphDomain k` is positively conical: closed under scaling by `t > 0`. -/
theorem smul_mem_simonsConeGraphDomain {k : ℕ} {t : ℝ} (ht : 0 < t)
    {z : EuclideanSpace ℝ (Fin (2 * k + 1))} (hz : z ∈ simonsConeGraphDomain k) :
    t • z ∈ simonsConeGraphDomain k := by
  rw [mem_simonsConeGraphDomain_iff] at hz ⊢
  rw [simonsConePosSq_smul, simonsConeNegSq_smul]
  exact mul_lt_mul_of_pos_left hz (sq_pos_of_pos ht)

/-- On `TauCeti.simonsConeGraphDomain k`, the positive quadratic form `simonsConePosSq k z` is
strictly positive. -/
theorem simonsConePosSq_pos_of_mem {k : ℕ} {z : EuclideanSpace ℝ (Fin (2 * k + 1))}
    (hz : z ∈ simonsConeGraphDomain k) : 0 < simonsConePosSq k z :=
  lt_of_le_of_lt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_simonsConeGraphDomain_iff.mp hz)

/-- The graphical height function `u_k(z) = √(P_k(z) - Q_k(z))` parametrizing the upper graphical
sheet of the Simons cone `C_{k+1, k+1} ⊂ ℝ^{2(k+1)}` over `U_k ⊂ ℝ^{2k+1}`. -/
noncomputable def simonsConeGraphFun (k : ℕ) (z : EuclideanSpace ℝ (Fin (2 * k + 1))) : ℝ :=
  √(simonsConePosSq k z - simonsConeNegSq k z)

/-- Unfolding identity for `TauCeti.simonsConeGraphFun` as a function on `ℝ^{2k+1}`. -/
theorem simonsConeGraphFun_def (k : ℕ) :
    simonsConeGraphFun k = fun z ↦ √(simonsConePosSq k z - simonsConeNegSq k z) := by rfl

/-- Pointwise evaluation formula for `TauCeti.simonsConeGraphFun`. -/
@[simp, grind =] theorem simonsConeGraphFun_apply (k : ℕ)
    (z : EuclideanSpace ℝ (Fin (2 * k + 1))) :
    simonsConeGraphFun k z = √(simonsConePosSq k z - simonsConeNegSq k z) := by rfl

private theorem simonsConeGraphFun_single_zero (k : ℕ) :
    simonsConeGraphFun k (EuclideanSpace.single (0 : Fin (2 * k + 1)) (1 : ℝ)) = 1 := by
  rw [simonsConeGraphFun_apply, simonsConePosSq_single_zero, simonsConeNegSq_single_zero]; norm_num

/-- Strict positivity of `TauCeti.simonsConeGraphFun k` on `TauCeti.simonsConeGraphDomain k`. -/
theorem simonsConeGraphFun_pos {k : ℕ} {z : EuclideanSpace ℝ (Fin (2 * k + 1))}
    (hz : z ∈ simonsConeGraphDomain k) : 0 < simonsConeGraphFun k z :=
  Real.sqrt_pos.mpr (sub_pos.mpr (mem_simonsConeGraphDomain_iff.mp hz))

/-- On `TauCeti.simonsConeGraphDomain k`, squaring `simonsConeGraphFun k z` recovers
`simonsConePosSq k z - simonsConeNegSq k z`. -/
theorem sq_simonsConeGraphFun {k : ℕ} {z : EuclideanSpace ℝ (Fin (2 * k + 1))}
    (hz : z ∈ simonsConeGraphDomain k) :
    simonsConeGraphFun k z ^ 2 = simonsConePosSq k z - simonsConeNegSq k z :=
  Real.sq_sqrt (sub_pos.mpr (mem_simonsConeGraphDomain_iff.mp hz)).le

/-- Positive 1-homogeneity of `TauCeti.simonsConeGraphFun k`: `u_k(t • z) = t * u_k(z)` for all
`t ≥ 0` and `z ∈ ℝ^{2k+1}`. -/
theorem simonsConeGraphFun_smul {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin (2 * k + 1))) :
    simonsConeGraphFun k (t • z) = t * simonsConeGraphFun k z := by
  rw [simonsConeGraphFun_apply, simonsConeGraphFun_apply, simonsConePosSq_smul,
    simonsConeNegSq_smul, ← mul_sub, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

/-- For every `z ∈ simonsConeGraphDomain k`, the graphical immersion `X_{u_k}(z) = (z, u_k(z))`
lies in the Simons cone `TauCeti.simonsCone (k + 1)`. -/
theorem graphImmersion_simonsConeGraphFun_mem_simonsCone {k : ℕ}
    {z : EuclideanSpace ℝ (Fin (2 * k + 1))} (hz : z ∈ simonsConeGraphDomain k) :
    graphImmersion (simonsConeGraphFun k) z ∈ simonsCone (k + 1) := by
  rw [mem_simonsCone_iff]
  have hL : (∑ i : Fin (k + 1),
      (graphImmersion (simonsConeGraphFun k) z) ⟨i.val, by omega⟩ ^ 2) = simonsConePosSq k z := by
    rw [simonsConePosSq_apply]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (· ^ 2) (graphImmersion_castSucc (simonsConeGraphFun k) z ⟨i.val, by omega⟩)
  have hR : (∑ j : Fin (k + 1),
      (graphImmersion (simonsConeGraphFun k) z) ⟨k + 1 + j.val, by omega⟩ ^ 2) =
      simonsConeNegSq k z + simonsConeGraphFun k z ^ 2 := by
    rw [Fin.sum_univ_castSucc, simonsConeNegSq_apply]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2)
        (graphImmersion_castSucc (simonsConeGraphFun k) z ⟨k + 1 + j.val, by omega⟩)
    · have hlast : (⟨k + 1 + (Fin.last k).val, by omega⟩ : Fin (2 * (k + 1))) =
          Fin.last (2 * k + 1) := by ext; simp; omega
      rw [hlast, graphImmersion_last]
  rw [hL, hR, sq_simonsConeGraphFun hz]; ring
end SimonsConeGraph
/-! ### Part 3: Smoothness, Flux Cancellation, and Exact Minimality (`H_{u_k} ≡ 0`) -/

section SimonsConeMinimality

/-- For every smoothness order `r`, `TauCeti.simonsConeGraphFun k` is `C^r` at every point of
`TauCeti.simonsConeGraphDomain k`. -/
theorem contDiffAt_simonsConeGraphFun {k : ℕ} {r : WithTop ℕ∞}
    {z : EuclideanSpace ℝ (Fin (2 * k + 1))} (hz : z ∈ simonsConeGraphDomain k) :
    ContDiffAt ℝ r (simonsConeGraphFun k) z := by
  rw [simonsConeGraphFun_def]
  exact (contDiff_simonsConePosSq.sub contDiff_simonsConeNegSq).contDiffAt.sqrt
    (sub_pos.mpr (mem_simonsConeGraphDomain_iff.mp hz)).ne'

/-- For every smoothness order `r`, `TauCeti.simonsConeGraphFun k` is `C^r` on
`TauCeti.simonsConeGraphDomain k`. -/
theorem contDiffOn_simonsConeGraphFun {k : ℕ} {r : WithTop ℕ∞} :
    ContDiffOn ℝ r (simonsConeGraphFun k) (simonsConeGraphDomain k) :=
  fun _ hz ↦ (contDiffAt_simonsConeGraphFun hz).contDiffWithinAt

private theorem hasFDerivAt_simonsSignedCoord {k : ℕ} (z : EuclideanSpace ℝ (Fin (2 * k + 1)))
    (i : Fin (2 * k + 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (2 * k + 1)) ↦
      if i.val < k + 1 then y i else -y i)
      (if i.val < k + 1 then simonsCoordProj i else -(simonsCoordProj i)) z := by
  split_ifs
  · exact (simonsCoordProj i).hasFDerivAt
  · exact (simonsCoordProj i).hasFDerivAt.neg

private theorem hasFDerivAt_sum_ite_sq {k : ℕ} (p : Fin (2 * k + 1) → Prop) [DecidablePred p]
    (z : EuclideanSpace ℝ (Fin (2 * k + 1))) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (2 * k + 1)) ↦
      ∑ i : Fin (2 * k + 1), if p i then y i ^ 2 else 0)
      (∑ i : Fin (2 * k + 1), (if p i then 2 * z i else 0) • simonsCoordProj i) z := by
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  split_ifs
  · have hp := (simonsCoordProj (k := k) i).hasFDerivAt (x := z)
    simpa [sq, two_mul, add_smul, simonsCoordProj_apply] using hp.fun_mul hp
  · simpa using hasFDerivAt_const (0 : ℝ) z

private theorem hasFDerivAt_simonsConePosSq {k : ℕ} (z : EuclideanSpace ℝ (Fin (2 * k + 1))) :
    HasFDerivAt (simonsConePosSq k)
      (∑ i : Fin (2 * k + 1), (if i.val < k + 1 then 2 * z i else 0) • simonsCoordProj i) z := by
  rw [funext simonsConePosSq_eq_sum_ite]; exact hasFDerivAt_sum_ite_sq (fun i ↦ i.val < k + 1) z

private theorem hasFDerivAt_simonsConeNegSq {k : ℕ} (z : EuclideanSpace ℝ (Fin (2 * k + 1))) :
    HasFDerivAt (simonsConeNegSq k)
      (∑ i : Fin (2 * k + 1), (if ¬ i.val < k + 1 then 2 * z i else 0) • simonsCoordProj i) z := by
  have hneg : simonsConeNegSq k = fun y ↦
      ∑ i : Fin (2 * k + 1), if ¬ i.val < k + 1 then y i ^ 2 else 0 := by
    ext y; rw [simonsConeNegSq_eq_sum_ite]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
  rw [hneg]; exact hasFDerivAt_sum_ite_sq (fun i ↦ ¬ i.val < k + 1) z

/-- Coordinate formula for the Euclidean gradient of `TauCeti.simonsConeGraphFun k` on
`TauCeti.simonsConeGraphDomain k`:
`(∇ u_k(z))_i = (if i < k + 1 then z_i else -z_i) / u_k(z)`. -/
theorem gradient_simonsConeGraphFun {k : ℕ} {z : EuclideanSpace ℝ (Fin (2 * k + 1))}
    (hz : z ∈ simonsConeGraphDomain k) (i : Fin (2 * k + 1)) :
    (∇ (simonsConeGraphFun k) z) i =
      (if i.val < k + 1 then z i else -z i) / simonsConeGraphFun k z := by
  have hDpos : 0 < simonsConePosSq k z - simonsConeNegSq k z :=
    sub_pos.mpr (mem_simonsConeGraphDomain_iff.mp hz)
  have hu_ne : simonsConeGraphFun k z ≠ 0 := (simonsConeGraphFun_pos hz).ne'
  have hfd : HasFDerivAt (simonsConeGraphFun k)
      ((1 / (2 * √(simonsConePosSq k z - simonsConeNegSq k z))) •
        ((∑ j : Fin (2 * k + 1), (if j.val < k + 1 then 2 * z j else 0) • simonsCoordProj j) -
          ∑ j : Fin (2 * k + 1), (if ¬ j.val < k + 1 then 2 * z j else 0) • simonsCoordProj j))
      z := by
    rw [simonsConeGraphFun_def]
    exact (Real.hasDerivAt_sqrt hDpos.ne').comp_hasFDerivAt z
      ((hasFDerivAt_simonsConePosSq z).sub (hasFDerivAt_simonsConeNegSq z))
  rw [gradient_euclidean_apply, hfd.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_sum, Pi.smul_apply, Pi.sub_apply,
    Finset.sum_apply, simonsCoordProj_apply, PiLp.ofLp_single, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← simonsConeGraphFun_apply]
  split_ifs <;> (field_simp [hu_ne]; ring)

/-- Exact graphical area element of `TauCeti.simonsConeGraphFun k` on
`TauCeti.simonsConeGraphDomain k`: `v_{u_k}(z) = √(2 P_k(z)) / u_k(z)`. -/
theorem graphAreaElement_simonsConeGraphFun {k : ℕ} {z : EuclideanSpace ℝ (Fin (2 * k + 1))}
    (hz : z ∈ simonsConeGraphDomain k) :
    graphAreaElement (simonsConeGraphFun k) z =
      √(2 * simonsConePosSq k z) / simonsConeGraphFun k z := by
  have hDpos : 0 < simonsConePosSq k z - simonsConeNegSq k z :=
    sub_pos.mpr (mem_simonsConeGraphDomain_iff.mp hz)
  have hnorm : ‖∇ (simonsConeGraphFun k) z‖ ^ 2 =
      (simonsConePosSq k z + simonsConeNegSq k z) / simonsConeGraphFun k z ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, simonsConePosSq_add_negSq, EuclideanSpace.real_norm_sq_eq,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gradient_simonsConeGraphFun hz i, div_pow]; split_ifs <;> ring
  have hcalc : 1 + ‖∇ (simonsConeGraphFun k) z‖ ^ 2 =
      (2 * simonsConePosSq k z) / simonsConeGraphFun k z ^ 2 := by
    rw [hnorm, sq_simonsConeGraphFun hz]; field_simp [hDpos.ne']; ring
  rw [graphAreaElement_apply, hcalc, Real.sqrt_div (by linarith [simonsConePosSq_pos_of_mem hz]),
    Real.sqrt_sq (simonsConeGraphFun_pos hz).le]

/-- **Flux cancellation on the Simons cone**: on `TauCeti.simonsConeGraphDomain k`, the `u_k(z)`
factors cancel completely in the normalized graphical flux, leaving
`(∇ u_k(z))_i / v_{u_k}(z) = (if i < k + 1 then z_i else -z_i) / √(2 P_k(z))`. -/
theorem graphFlux_simonsConeGraphFun {k : ℕ} {z : EuclideanSpace ℝ (Fin (2 * k + 1))}
    (hz : z ∈ simonsConeGraphDomain k) (i : Fin (2 * k + 1)) :
    (∇ (simonsConeGraphFun k) z) i / graphAreaElement (simonsConeGraphFun k) z =
      (if i.val < k + 1 then z i else -z i) / √(2 * simonsConePosSq k z) := by
  have hu_ne : simonsConeGraphFun k z ≠ 0 := (simonsConeGraphFun_pos hz).ne'
  have hsqrt_ne : √(2 * simonsConePosSq k z) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith [simonsConePosSq_pos_of_mem hz])).ne'
  rw [gradient_simonsConeGraphFun hz i, graphAreaElement_simonsConeGraphFun hz]
  field_simp [hu_ne, hsqrt_ne]

/-- **Vanishing graphical mean curvature of the Simons cone**: `H_{u_k}(z) = 0` at every point
`z ∈ simonsConeGraphDomain k`. -/
theorem graphMeanCurvature_simonsConeGraphFun_eq_zero {k : ℕ}
    {z : EuclideanSpace ℝ (Fin (2 * k + 1))} (hz : z ∈ simonsConeGraphDomain k) :
    graphMeanCurvature (simonsConeGraphFun k) z = 0 := by
  set P := simonsConePosSq k z
  set S := √(2 * P)
  have hPpos : 0 < P := simonsConePosSq_pos_of_mem hz
  have hSpos : 0 < S := Real.sqrt_pos.mpr (by linarith)
  have hSsq : S ^ 2 = 2 * P := Real.sq_sqrt (by linarith)
  rw [graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement (contDiffAt_simonsConeGraphFun hz)]
  have hfd_den := (Real.hasDerivAt_sqrt (by linarith : 2 * P ≠ 0)).comp_hasFDerivAt z
    ((hasFDerivAt_simonsConePosSq z).const_mul 2)
  have hterm (i : Fin (2 * k + 1)) :
      fderiv ℝ (fun y ↦ (∇ (simonsConeGraphFun k) y) i /
          graphAreaElement (simonsConeGraphFun k) y) z (EuclideanSpace.single i 1) =
        if i.val < k + 1 then 1 / S - z i ^ 2 / (P * S) else -(1 / S) := by
    have hev : (fun y ↦ (∇ (simonsConeGraphFun k) y) i /
          graphAreaElement (simonsConeGraphFun k) y) =ᶠ[nhds z]
        fun y ↦ (if i.val < k + 1 then y i else -y i) * (√(2 * simonsConePosSq k y))⁻¹ := by
      filter_upwards [(isOpen_simonsConeGraphDomain k).mem_nhds hz] with y hy
      rw [graphFlux_simonsConeGraphFun hy i, div_eq_mul_inv]
    have hq := (hasFDerivAt_simonsSignedCoord z i).fun_mul
      ((hasDerivAt_inv hSpos.ne').comp_hasFDerivAt z hfd_den)
    rw [(hev.hasFDerivAt_iff.mpr hq).fderiv]
    simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Function.comp_apply, simonsCoordProj_apply, PiLp.ofLp_single,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    change (if i.val < k + 1 then (if i.val < k + 1 then z i else -z i) *
        (-(S ^ 2)⁻¹ * (1 / (2 * S) * (2 * (2 * z i)))) else 0) +
        S⁻¹ * (if i.val < k + 1 then simonsCoordProj i else -simonsCoordProj i)
          (EuclideanSpace.single i 1) = _
    split_ifs with hi
    · simp only [simonsCoordProj_apply, PiLp.ofLp_single, Pi.single_apply, ↓reduceIte, hSsq]
      field_simp [hPpos.ne', hSpos.ne']; ring
    · simp only [neg_apply, simonsCoordProj_apply, PiLp.ofLp_single, Pi.single_apply, ↓reduceIte]
      field_simp [hPpos.ne', hSpos.ne']; ring
  simp_rw [hterm]
  rw [sum_ite_lt_succ, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
  rw [← Finset.sum_div, ← simonsConePosSq_apply]
  field_simp [hPpos.ne', hSpos.ne']; ring

/-- The graphical immersion `X_{u_k}` of `TauCeti.simonsConeGraphFun k` is extrinsically minimal
at every point `z ∈ simonsConeGraphDomain k`. -/
theorem isMinimalAt_simonsConeGraphFun {k : ℕ} {z : EuclideanSpace ℝ (Fin (2 * k + 1))}
    (hz : z ∈ simonsConeGraphDomain k) :
    IsMinimalAt (graphImmersion (simonsConeGraphFun k)) z :=
  (isMinimalAt_graphImmersion_iff
    ((contDiffAt_simonsConeGraphFun (r := 2) hz).differentiableAt (by norm_num))).mpr
    (graphMeanCurvature_simonsConeGraphFun_eq_zero hz)
end SimonsConeMinimality
/-! ### Part 4: Non-Affineness, Dimension-8 Witness, Shape Operator, and Stability Threshold -/

section SimonsConeRigidityAndStability

/-- For every `k ≥ 1` (ambient dimension `2 (k + 1) ≥ 4`), `TauCeti.simonsConeGraphFun k` is not
affine on `TauCeti.simonsConeGraphDomain k`. -/
theorem not_isAffineGraphFunOn_simonsConeGraphDomain {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsAffineGraphFunOn (simonsConeGraphDomain k) (simonsConeGraphFun k) := by
  rw [isAffineGraphFunOn_iff]; rintro ⟨a, c, haff⟩
  let e₀ : EuclideanSpace ℝ (Fin (2 * k + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin (2 * k + 1)) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have hne01 : (0 : Fin (2 * k + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hpos_pm (s : ℝ) (hs : s ^ 2 = 1) : simonsConePosSq k (e₀ + s • e₁) = 2 := by
    rw [simonsConePosSq_eq_sum_ite]
    have hterm (i : Fin (2 * k + 1)) :
        (if i.val < k + 1 then (e₀ + s • e₁) i ^ 2 else 0) =
          (if i = 0 then (1 : ℝ) else 0) + if i = ⟨1, by omega⟩ then 1 else 0 := by
      by_cases h0 : i = 0
      · subst h0; simp [e₀, e₁, hne01]
      · by_cases h1 : i = ⟨1, by omega⟩
        · subst h1; simp [e₀, e₁, hne01.symm, hs, show 1 < k + 1 by omega]
        · simp [e₀, e₁, h0, h1]
    simp_rw [hterm]; rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
  have hneg_pm (s : ℝ) : simonsConeNegSq k (e₀ + s • e₁) = 0 := by
    rw [simonsConeNegSq_eq_sum_ite]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : i.val < k + 1
      · simp [hi]
      · have h0 : i ≠ 0 := fun h ↦ hi (by rw [h]; exact Nat.zero_lt_succ k)
        have h1 : i ≠ ⟨1, by omega⟩ := fun h ↦ hi (by rw [h]; dsimp; omega)
        simp [e₀, e₁, h0, h1]
  have hmem_pm (s : ℝ) (hs : s ^ 2 = 1) : e₀ + s • e₁ ∈ simonsConeGraphDomain k := by
    rw [mem_simonsConeGraphDomain_iff, hneg_pm s, hpos_pm s hs]; norm_num
  have hu_pm (s : ℝ) (hs : s ^ 2 = 1) : simonsConeGraphFun k (e₀ + s • e₁) = √2 := by
    rw [simonsConeGraphFun_apply, hpos_pm s hs, hneg_pm s, sub_zero]
  have h0 := haff e₀ (single_zero_mem_simonsConeGraphDomain k)
  have h1 := haff (e₀ + (1 : ℝ) • e₁) (hmem_pm 1 (by norm_num))
  have h2 := haff (e₀ + (-1 : ℝ) • e₁) (hmem_pm (-1) (by norm_num))
  rw [simonsConeGraphFun_single_zero] at h0
  rw [hu_pm 1 (by norm_num), inner_add_right, real_inner_smul_right, one_mul] at h1
  rw [hu_pm (-1) (by norm_num), inner_add_right, real_inner_smul_right] at h2
  have hsq : (√2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) (show √2 = 1 by linarith)
  norm_num at hsq

private theorem exists_open_nonempty_minimal_conical_not_isAffineGraphFunOn (k : ℕ) (hk : 1 ≤ k) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin (2 * k + 1))))
      (u : EuclideanSpace ℝ (Fin (2 * k + 1)) → ℝ),
      IsOpen Ω ∧ Ω.Nonempty ∧ (∀ t > (0 : ℝ), ∀ z ∈ Ω, t • z ∈ Ω) ∧ ContDiffOn ℝ ∞ u Ω ∧
        (∀ t ≥ (0 : ℝ), ∀ z, u (t • z) = t * u z) ∧
        (∀ z ∈ Ω, graphImmersion u z ∈ simonsCone (k + 1)) ∧
        (∀ z ∈ Ω, IsMinimalAt (graphImmersion u) z) ∧ ¬ IsAffineGraphFunOn Ω u :=
  ⟨simonsConeGraphDomain k, simonsConeGraphFun k, isOpen_simonsConeGraphDomain k,
    nonempty_simonsConeGraphDomain k, fun _ ht _ hz ↦ smul_mem_simonsConeGraphDomain ht hz,
    contDiffOn_simonsConeGraphFun, fun _ ht z ↦ simonsConeGraphFun_smul ht z,
    fun _ hz ↦ graphImmersion_simonsConeGraphFun_mem_simonsCone hz,
    fun _ hz ↦ isMinimalAt_simonsConeGraphFun hz,
    not_isAffineGraphFunOn_simonsConeGraphDomain hk⟩

/-- Explicit `C_{4, 4} ⊂ ℝ⁸` conical graphical minimal hypersurface witness at `k = 3`: there exist
an open nonempty positively conical domain `Ω ⊂ ℝ⁷` and a positively 1-homogeneous `C^∞` height
function `u : ℝ⁷ → ℝ` whose graph lies in `simonsCone 4`, is minimal everywhere on `Ω`, and is
not affine on `Ω`. -/
theorem exists_open_nonempty_minimal_conical_not_isAffineGraphFunOn_fin_seven :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 7))) (u : EuclideanSpace ℝ (Fin 7) → ℝ),
      IsOpen Ω ∧ Ω.Nonempty ∧ (∀ t > (0 : ℝ), ∀ z ∈ Ω, t • z ∈ Ω) ∧ ContDiffOn ℝ ∞ u Ω ∧
        (∀ t ≥ (0 : ℝ), ∀ z, u (t • z) = t * u z) ∧
        (∀ z ∈ Ω, graphImmersion u z ∈ simonsCone 4) ∧
        (∀ z ∈ Ω, IsMinimalAt (graphImmersion u) z) ∧ ¬ IsAffineGraphFunOn Ω u :=
  exists_open_nonempty_minimal_conical_not_isAffineGraphFunOn 3 (by omega)

private theorem gradient_simonsConeGraphFun_single_zero (k : ℕ) :
    ∇ (simonsConeGraphFun k) (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  ext i
  rw [gradient_simonsConeGraphFun (single_zero_mem_simonsConeGraphDomain k) i,
    simonsConeGraphFun_single_zero, div_one]
  simp only [PiLp.ofLp_single, Pi.single_apply]
  split_ifs with h1 h2 h2 <;> first | rfl | simp | (subst h2; exact absurd (Nat.zero_lt_succ k) h1)

private theorem graphAreaElement_simonsConeGraphFun_single_zero (k : ℕ) :
    graphAreaElement (simonsConeGraphFun k) (EuclideanSpace.single 0 1) = √2 := by
  rw [graphAreaElement_simonsConeGraphFun (single_zero_mem_simonsConeGraphDomain k),
    simonsConePosSq_single_zero, simonsConeGraphFun_single_zero, mul_one, div_one]

/-- Exact shape operator of the Simons cone graph `X_{u_k}` at `e₀ = (1, 0, …, 0)` in the upward
unit normal direction: `0` along `e₀`, `+(√2)⁻¹` on the remaining `k` positive directions
`0 < i < k + 1`, and `-(√2)⁻¹` on the `k` negative directions `k + 1 ≤ i < 2k + 1`. -/
theorem shapeOperator_simonsConeGraphFun_single_zero (k : ℕ)
    (v : EuclideanSpace ℝ (Fin (2 * k + 1))) (i : Fin (2 * k + 1)) :
    (shapeOperator (graphImmersion (simonsConeGraphFun k)) (EuclideanSpace.single 0 1)
        (graphUpwardNormal (simonsConeGraphFun k) (EuclideanSpace.single 0 1)) v) i =
      if i.val = 0 then 0 else if i.val < k + 1 then (√2)⁻¹ * v i else -(√2)⁻¹ * v i := by
  set e₀ : EuclideanSpace ℝ (Fin (2 * k + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : e₀ ∈ simonsConeGraphDomain k := single_zero_mem_simonsConeGraphDomain k
  have hcd : ContDiffAt ℝ 2 (simonsConeGraphFun k) e₀ := contDiffAt_simonsConeGraphFun he₀
  have hu₀ : simonsConeGraphFun k e₀ = 1 := simonsConeGraphFun_single_zero k
  have hgrad₀ : ∇ (simonsConeGraphFun k) e₀ = e₀ := gradient_simonsConeGraphFun_single_zero k
  have hfdu₀ : fderiv ℝ (simonsConeGraphFun k) e₀ v = v 0 := by
    rw [← inner_gradient_left, hgrad₀, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  have hhess (j : Fin (2 * k + 1)) :
      fderiv ℝ (fderiv ℝ (simonsConeGraphFun k)) e₀ v (EuclideanSpace.single j 1) =
        if j.val = 0 then 0 else if j.val < k + 1 then v j else -v j := by
    have hgrad_fd : HasFDerivAt (fun y ↦ (∇ (simonsConeGraphFun k) y) j)
        ((fderiv ℝ (fderiv ℝ (simonsConeGraphFun k)) e₀).flip (EuclideanSpace.single j 1)) e₀ := by
      rw [funext fun y ↦ gradient_euclidean_apply (simonsConeGraphFun k) y j]
      exact hcd.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
    have hev : (fun y ↦ (∇ (simonsConeGraphFun k) y) j) =ᶠ[nhds e₀]
        fun y ↦ (if j.val < k + 1 then y j else -y j) * (simonsConeGraphFun k y)⁻¹ := by
      filter_upwards [(isOpen_simonsConeGraphDomain k).mem_nhds he₀] with y hy
      rw [gradient_simonsConeGraphFun hy j, div_eq_mul_inv]
    have hq := (hasFDerivAt_simonsSignedCoord e₀ j).fun_mul
      ((hasDerivAt_inv (by rw [hu₀]; norm_num)).comp_hasFDerivAt e₀
        (hcd.differentiableAt (by norm_num)).hasFDerivAt)
    have happ := congrArg (fun L : EuclideanSpace ℝ (Fin (2 * k + 1)) →L[ℝ] ℝ ↦ L v)
      (hgrad_fd.unique (hev.hasFDerivAt_iff.mpr hq))
    simp only [ContinuousLinearMap.flip_apply, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Function.comp_apply, smul_eq_mul, hu₀, hfdu₀, one_pow, inv_one] at happ
    rw [happ]
    by_cases hj0 : j.val = 0
    · obtain rfl : j = 0 := Fin.ext hj0; simp [e₀, simonsCoordProj_apply]
    · have hej : e₀ j = 0 := by simp [e₀, show j ≠ 0 from fun h ↦ hj0 (by rw [h]; rfl)]
      split_ifs <;> simp [hej, simonsCoordProj_apply]
  rw [shapeOperator_graphImmersion_graphUpwardNormal hcd v, WithLp.ofLp_toLp,
    graphAreaElement_simonsConeGraphFun_single_zero, hgrad₀]
  have hsum : (∑ j : Fin (2 * k + 1), invGraphMetricMatrix e₀ i j *
      fderiv ℝ (fderiv ℝ (simonsConeGraphFun k)) e₀ v (EuclideanSpace.single j 1)) =
      if i.val = 0 then 0 else if i.val < k + 1 then v i else -v i := by
    have hterm (j : Fin (2 * k + 1)) : invGraphMetricMatrix e₀ i j *
        fderiv ℝ (fderiv ℝ (simonsConeGraphFun k)) e₀ v (EuclideanSpace.single j 1) =
        if i = j then (if j.val = 0 then 0 else if j.val < k + 1 then v j else -v j) else 0 := by
      rw [hhess j, invGraphMetricMatrix_apply]
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · have hej : e₀ j = 0 := by simp [e₀, show j ≠ 0 from fun h ↦ hj0 (by rw [h]; rfl)]
        simp only [hj0, ↓reduceIte, hej, mul_zero, zero_div, sub_zero, ite_mul, one_mul, zero_mul]
    simp_rw [hterm]; simp
  rw [hsum]; split_ifs <;> ring

/-- Exact squared norm of the second fundamental form at `e₀ = (1, 0, …, 0)`:
`tr(S_{ν_{u_k}(e₀)}²) = |A(e₀)|² = k`. -/
theorem trace_sq_shapeOperator_simonsConeGraphFun_single_zero (k : ℕ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (2 * k + 1)))
      (shapeOperator (graphImmersion (simonsConeGraphFun k)) (EuclideanSpace.single 0 1)
        (graphUpwardNormal (simonsConeGraphFun k) (EuclideanSpace.single 0 1)) ^ 2) = k := by
  set S := shapeOperator (graphImmersion (simonsConeGraphFun k)) (EuclideanSpace.single 0 1)
    (graphUpwardNormal (simonsConeGraphFun k) (EuclideanSpace.single 0 1))
  rw [LinearMap.trace_eq_sum_inner (S ^ 2) (EuclideanSpace.basisFun (Fin (2 * k + 1)) ℝ)]
  have hterm (i : Fin (2 * k + 1)) :
      ⟪EuclideanSpace.basisFun (Fin (2 * k + 1)) ℝ i,
        (S ^ 2) (EuclideanSpace.basisFun (Fin (2 * k + 1)) ℝ i)⟫_ℝ =
        if i.val = 0 then (0 : ℝ) else (2 : ℝ)⁻¹ := by
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    change (S (S (EuclideanSpace.single i 1))) i = _
    rw [shapeOperator_simonsConeGraphFun_single_zero k _ i,
      shapeOperator_simonsConeGraphFun_single_zero k _ i]
    have h2 : (√(2 : ℝ))⁻¹ * (√(2 : ℝ))⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    simp only [PiLp.ofLp_single, Pi.single_apply, ↓reduceIte]
    split_ifs <;> first | rfl | (ring_nf; linarith [h2])
  simp_rw [hterm]; rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- Scale-invariant Simons curvature quantity `‖X_{u_k}(e₀)‖² |A(e₀)|² = 2 k` on `C_{k+1, k+1}`
(matching `|A_{Σ}|² = 2 k` on the link `Σ = C_{k+1, k+1} ∩ S^{2k+1}`). -/
theorem norm_sq_mul_trace_sq_shapeOperator_simonsConeGraphFun_single_zero (k : ℕ) :
    ‖graphImmersion (simonsConeGraphFun k) (EuclideanSpace.single 0 1)‖ ^ 2 *
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (2 * k + 1)))
        (shapeOperator (graphImmersion (simonsConeGraphFun k)) (EuclideanSpace.single 0 1)
          (graphUpwardNormal (simonsConeGraphFun k) (EuclideanSpace.single 0 1)) ^ 2) = 2 * k := by
  have hnorm : ‖graphImmersion (simonsConeGraphFun k) (EuclideanSpace.single 0 1)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [graphImmersion_castSucc, graphImmersion_last, simonsConeGraphFun_single_zero,
      ← EuclideanSpace.real_norm_sq_eq, ← simonsConePosSq_add_negSq,
      simonsConePosSq_single_zero, simonsConeNegSq_single_zero]; norm_num
  rw [hnorm, trace_sq_shapeOperator_simonsConeGraphFun_single_zero]

/-- **Simons–Hardy stability threshold (index form)**: for `k ≥ 1`, the curvature quantity `2 k`
on the link of `C_{k+1, k+1}` lies below the Hardy constant `((n - 2) / 2)²` in cone dimension
`n = 2 k + 1` if and only if `k ≥ 3`. -/
theorem simonsCone_hardyStabilityThreshold_iff {k : ℕ} (hk : 1 ≤ k) :
    (2 * k : ℝ) ≤ (((2 * k + 1 : ℝ) - 2) / 2) ^ 2 ↔ 3 ≤ k := by
  constructor
  · intro h; by_contra hlt
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl <;> norm_num at h
  · intro h3; have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast h3
    nlinarith

/-- **Simons–Hardy stability threshold (ambient dimension form)**: for `k ≥ 1`, the Hardy
stability inequality `2 k ≤ ((2 k - 1) / 2)²` for `C_{k+1, k+1} ⊂ ℝ^{2(k+1)}` holds if and only
if the ambient dimension satisfies `2 (k + 1) ≥ 8`. -/
theorem simonsCone_hardyStabilityThreshold_ambient_iff {k : ℕ} (hk : 1 ≤ k) :
    (2 * k : ℝ) ≤ (((2 * k + 1 : ℝ) - 2) / 2) ^ 2 ↔ 8 ≤ 2 * (k + 1) :=
  (simonsCone_hardyStabilityThreshold_iff hk).trans (by omega)
end SimonsConeRigidityAndStability

end TauCeti
