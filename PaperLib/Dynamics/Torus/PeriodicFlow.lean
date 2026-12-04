module

public import PaperLib.Dynamics.Flow.MinimalSet
public import PaperLib.Dynamics.Torus.HausdorffDimension
public import TauCeti.Dynamics.Flow.OfLipschitz
public import TauCeti.Dynamics.Flow.TimeDependent

/-!
# Periodic Lattice Flows on the Phase Torus

This module develops the period-$p$ lattice torus $\mathbb{T}_p^n = \mathbb{R}^n / (p\mathbb{Z})^n$
(`Dynamics.PhaseTorus`), its quotient metric and local isometry theory, its topological additive
group equivalences with $( \mathbb{R} / p\mathbb{Z} )^n$ and the flat unit torus
`Dynamics.FlatTorus`, and the descent of globally Lipschitz autonomous and nonautonomous
$(p\mathbb{Z})^n$-periodic vector fields on $\mathbb{R}^n$ to continuous flows and evolution
families on $\mathbb{T}_p^n$.

## Main declarations

- `Dynamics.periodLatticeVec`, `Dynamics.periodLatticeSubgroup`,
  `Dynamics.norm_periodLatticeVec_ge_abs_of_ne_zero`,
  `Dynamics.norm_ge_abs_of_mem_periodLatticeSubgroup`,
  `Dynamics.instIsClosedPeriodLatticeSubgroup`: the period-$p$ lattice $(p\mathbb{Z})^n \le
  \mathbb{R}^n$, minimum nonzero Euclidean norm $|p|$, and closedness in $\mathbb{R}^n$.
- `Dynamics.PhaseTorus`, `Dynamics.instNormedAddCommGroupPhaseTorus`,
  `Dynamics.phaseTorusQuotient`, `Dynamics.toProductAddCircleHom`,
  `Dynamics.phaseTorusAddEquivProduct`, `Dynamics.phaseTorusContinuousAddEquivProduct`,
  `Dynamics.instCompactSpacePhaseTorus`, `Dynamics.phaseTorusContinuousAddEquivFlatTorus`,
  `Dynamics.nontrivial_phaseTorus_of_pos`: the normed additive group quotient $\mathbb{T}_p^n$,
  canonical open $1$-Lipschitz projection, topological additive group equivalences with
  $(\mathrm{Fin}\,n \to \mathrm{AddCircle}\,p)$ and `Dynamics.FlatTorus n`, compactness for $p > 0$,
  and nontriviality for $p \ne 0$ and $n > 0$.
- `Dynamics.dist_phaseTorusQuotient_eq_iInf`, `Dynamics.exists_dist_phaseTorusQuotient_eq`,
  `Dynamics.dist_phaseTorusQuotient_eq_of_dist_le_half`: exact lattice-minimization distance
  formula on $\mathbb{T}_p^n$, attainment for $p \ne 0$, and local isometry on balls of diameter
  at most $|p|/2$.
- `Dynamics.IsLatticePeriodic`, `Dynamics.isLatticePeriodic_iff_add_single`,
  `Dynamics.flowOfLipschitz_add_periodLatticeVec`, `Dynamics.phaseTorusFlow`,
  `Dynamics.phaseTorusFlow_congr`, `Dynamics.phaseTorusFlow_isStationaryPt_iff`,
  `Dynamics.phaseTorusFlow_stationarySet_eq`, `Dynamics.phaseTorusFlow_stationarySet_eq_empty_iff`:
  lattice-periodic maps, coordinate-generator periodicity criterion, equivariance of autonomous
  Lipschitz flows, descended continuous `Flow ℝ (PhaseTorus p n)`, and stationary-set
  characterizations.
- `Dynamics.timeDependentFlow_add_periodLatticeVec`, `Dynamics.phaseTorusTimeDependentFlow`,
  `Dynamics.phaseTorusTimeDependentFlow_self`, `Dynamics.phaseTorusTimeDependentFlow_trans`,
  `Dynamics.continuous_phaseTorusTimeDependentFlow`, `Dynamics.phaseTorusTimeDependentFlow_const`:
  lattice equivariance and quotient descent of globally Lipschitz time-dependent evolution
  families, joint continuity, and specialization to autonomous fields.
- `Dynamics.constDrift2`, `Dynamics.stationarySet_phaseTorusFlow_constDrift2_eq_empty`,
  `Dynamics.stationarySet_phaseTorusFlow_zero_eq_univ`: `[Nontrivial]` witnesses on
  `Dynamics.PhaseTorus (2 * Real.pi) 2`.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped NNReal

namespace Dynamics

section PhaseTorus

/-- The canonical additive group homomorphism $\iota_{p,n} : \mathbb{Z}^n \to \mathbb{R}^n$
embedding integer tuples as the period-$p$ lattice $(p\mathbb{Z})^n$ in $n$-dimensional Euclidean
space. -/
noncomputable def periodLatticeVec (p : ℝ) (n : ℕ) :
    (Fin n → ℤ) →+ EuclideanSpace ℝ (Fin n) where
  toFun m := WithLp.toLp 2 fun i ↦ p * (m i : ℝ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [mul_add]

/-- Definitional formula for `Dynamics.periodLatticeVec`. -/
theorem periodLatticeVec_def (p : ℝ) (n : ℕ) :
    periodLatticeVec p n =
      { toFun := fun m ↦ WithLp.toLp 2 fun i ↦ p * (m i : ℝ)
        map_zero' := by ext i; simp
        map_add' := fun x y ↦ by ext i; simp [mul_add] } := rfl

/-- Coordinate evaluation of `Dynamics.periodLatticeVec` at $i \in \mathrm{Fin}\,n$. -/
@[simp, grind =] theorem periodLatticeVec_ofLp_apply (p : ℝ) (n : ℕ) (m : Fin n → ℤ)
    (i : Fin n) : (periodLatticeVec p n m).ofLp i = p * (m i : ℝ) := rfl

/-- The period-$p$ lattice $(p\mathbb{Z})^n$ as an additive subgroup of $\mathbb{R}^n$. -/
noncomputable def periodLatticeSubgroup (p : ℝ) (n : ℕ) :
    AddSubgroup (EuclideanSpace ℝ (Fin n)) :=
  (periodLatticeVec p n).range

/-- Definitional characterization of `Dynamics.periodLatticeSubgroup` as the range of
`Dynamics.periodLatticeVec`. -/
theorem periodLatticeSubgroup_def (p : ℝ) (n : ℕ) :
    periodLatticeSubgroup p n = (periodLatticeVec p n).range := rfl

/-- Membership characterization for `Dynamics.periodLatticeSubgroup`. -/
@[simp, grind =] theorem mem_periodLatticeSubgroup_iff {p : ℝ} {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ periodLatticeSubgroup p n ↔ ∃ m : Fin n → ℤ, periodLatticeVec p n m = x := Iff.rfl

/-- Every nonzero integer tuple $m \in \mathbb{Z}^n$ embeds into $(p\mathbb{Z})^n \le \mathbb{R}^n$
with Euclidean norm at least $|p|$. -/
theorem norm_periodLatticeVec_ge_abs_of_ne_zero {p : ℝ} {n : ℕ} {m : Fin n → ℤ} (hm : m ≠ 0) :
    |p| ≤ ‖periodLatticeVec p n m‖ := by
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := Function.ne_iff.mp hm
  have h1 : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hmul : |p| ≤ |p * (m i : ℝ)| := by
    rw [abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg p) h1
  exact hmul.trans <| by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (periodLatticeVec p n m) i

/-- Every nonzero element of the period-$p$ lattice subgroup $(p\mathbb{Z})^n \le \mathbb{R}^n$
has Euclidean norm at least $|p|$. -/
theorem norm_ge_abs_of_mem_periodLatticeSubgroup {p : ℝ} {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ periodLatticeSubgroup p n) (hv0 : v ≠ 0) :
    |p| ≤ ‖v‖ := by
  rcases mem_periodLatticeSubgroup_iff.mp hv with ⟨m, rfl⟩
  exact norm_periodLatticeVec_ge_abs_of_ne_zero fun h ↦ hv0 (h ▸ map_zero _)

/-- The period-$p$ lattice subgroup $(p\mathbb{Z})^n \le \mathbb{R}^n$ is topologically closed in
Euclidean space for every period $p \in \mathbb{R}$. -/
instance instIsClosedPeriodLatticeSubgroup (p : ℝ) (n : ℕ) :
    IsClosed (periodLatticeSubgroup p n : Set (EuclideanSpace ℝ (Fin n))) := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hbot : (periodLatticeSubgroup 0 n : Set (EuclideanSpace ℝ (Fin n))) = {0} := by
      ext x
      simp only [SetLike.mem_coe, mem_periodLatticeSubgroup_iff, mem_singleton_iff]
      refine ⟨?_, fun h ↦ ⟨0, by simp [h]⟩⟩
      rintro ⟨m, rfl⟩
      ext i
      simp
    rw [hbot]
    exact isClosed_singleton
  · have hp_pos : 0 < |p| := abs_pos.mpr hp
    rw [← closure_subset_iff_isClosed]
    intro x hx
    rcases Metric.mem_closure_iff.mp hx (|p| / 2) (half_pos hp_pos) with ⟨y, hy, hxy⟩
    by_cases h_eq : x = y
    · exact h_eq ▸ hy
    · have hpos : 0 < min (dist x y) (|p| / 2) := lt_min (dist_pos.mpr h_eq) (half_pos hp_pos)
      rcases Metric.mem_closure_iff.mp hx _ hpos with ⟨z, hz, hxz⟩
      have hzy_ne : z - y ≠ 0 := fun hsub ↦
        (lt_self_iff_false (dist x z)).mp (by
          have hzy := sub_eq_zero.mp hsub
          subst hzy
          exact hxz.trans_le (min_le_left _ _))
      have hge : |p| ≤ dist z y := by
        simpa [dist_eq_norm] using norm_ge_abs_of_mem_periodLatticeSubgroup
          ((periodLatticeSubgroup p n).sub_mem hz hy) hzy_ne
      have hlt : dist z y < |p| := calc
        dist z y ≤ dist z x + dist x y := dist_triangle z x y
        _ = dist x z + dist x y := by rw [dist_comm z x]
        _ < |p| / 2 + |p| / 2 := add_lt_add (hxz.trans_le (min_le_right _ _)) hxy
        _ = |p| := add_halves |p|
      exact False.elim (not_lt_of_ge hge hlt)

/-- The $n$-dimensional period-$p$ phase torus $\mathbb{T}_p^n = \mathbb{R}^n / (p\mathbb{Z})^n$,
realized as the quotient of $n$-dimensional Euclidean space by `Dynamics.periodLatticeSubgroup`. -/
def PhaseTorus (p : ℝ) (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) ⧸ periodLatticeSubgroup p n

/-- The quotient Euclidean normed additive commutative group structure on
`Dynamics.PhaseTorus`. -/
noncomputable instance instNormedAddCommGroupPhaseTorus (p : ℝ) (n : ℕ) :
    NormedAddCommGroup (PhaseTorus p n) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin n) ⧸ periodLatticeSubgroup p n))

/-- The canonical quotient additive group homomorphism $\pi_{p,n} : \mathbb{R}^n \to
\mathbb{T}_p^n$. -/
noncomputable def phaseTorusQuotient (p : ℝ) (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →+ PhaseTorus p n :=
  QuotientAddGroup.mk' (periodLatticeSubgroup p n)

/-- Definitional equality for `Dynamics.phaseTorusQuotient`. -/
theorem phaseTorusQuotient_def (p : ℝ) (n : ℕ) :
    phaseTorusQuotient p n = QuotientAddGroup.mk' (periodLatticeSubgroup p n) := rfl

/-- The canonical quotient projection $\pi_{p,n} : \mathbb{R}^n \to \mathbb{T}_p^n$ vanishes on
every period-$p$ lattice vector. -/
@[simp, grind =] theorem phaseTorusQuotient_periodLatticeVec (p : ℝ) (n : ℕ) (k : Fin n → ℤ) :
    phaseTorusQuotient p n (periodLatticeVec p n k) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨k, rfl⟩

/-- The canonical quotient projection $\pi_{p,n} : \mathbb{R}^n \to \mathbb{T}_p^n$ is
surjective. -/
theorem phaseTorusQuotient_surjective (p : ℝ) (n : ℕ) :
    Function.Surjective (phaseTorusQuotient p n) :=
  QuotientAddGroup.mk'_surjective (periodLatticeSubgroup p n)

/-- The canonical quotient projection $\pi_{p,n} : \mathbb{R}^n \to \mathbb{T}_p^n$ is an open
quotient map. -/
theorem isOpenQuotientMap_phaseTorusQuotient (p : ℝ) (n : ℕ) :
    IsOpenQuotientMap (phaseTorusQuotient p n) :=
  QuotientAddGroup.isOpenQuotientMap_mk

/-- The canonical quotient projection $\pi_{p,n} : \mathbb{R}^n \to \mathbb{T}_p^n$ is
$1$-Lipschitz. -/
theorem lipschitzWith_one_phaseTorusQuotient (p : ℝ) (n : ℕ) :
    LipschitzWith 1 (phaseTorusQuotient p n) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  exact QuotientAddGroup.norm_mk_le_norm

/-- For all $x, y \in \mathbb{R}^n$, the quotient distance on $\mathbb{T}_p^n$ between
$\pi_{p,n}(x)$ and $\pi_{p,n}(y)$ is at most the Euclidean distance $\mathrm{dist}(x, y)$. -/
theorem dist_phaseTorusQuotient_le (p : ℝ) (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    dist (phaseTorusQuotient p n x) (phaseTorusQuotient p n y) ≤ dist x y := by
  simpa using (lipschitzWith_one_phaseTorusQuotient p n).dist_le_mul x y

/-- Coordinatewise modulo-$p$ additive homomorphism from $\mathbb{R}^n$ to the product circle
group $\mathrm{Fin}\,n \to \mathrm{AddCircle}\,p$. -/
noncomputable def toProductAddCircleHom (p : ℝ) (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →+ (Fin n → AddCircle p) where
  toFun x i := (x.ofLp i : AddCircle p)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- Definitional formula for `Dynamics.toProductAddCircleHom`. -/
theorem toProductAddCircleHom_def (p : ℝ) (n : ℕ) :
    toProductAddCircleHom p n =
      { toFun := fun x i ↦ (x.ofLp i : AddCircle p)
        map_zero' := by ext i; simp
        map_add' := fun x y ↦ by ext i; simp } := rfl

/-- Coordinate evaluation of `Dynamics.toProductAddCircleHom` at $i \in \mathrm{Fin}\,n$. -/
@[simp, grind =] theorem toProductAddCircleHom_apply (p : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    toProductAddCircleHom p n x i = (x.ofLp i : AddCircle p) := rfl

/-- The kernel of `Dynamics.toProductAddCircleHom` coincides with the period-$p$ lattice subgroup
$(p\mathbb{Z})^n \le \mathbb{R}^n$. -/
theorem ker_toProductAddCircleHom (p : ℝ) (n : ℕ) :
    (toProductAddCircleHom p n).ker = periodLatticeSubgroup p n := by
  classical
  ext x
  simp only [AddMonoidHom.mem_ker, mem_periodLatticeSubgroup_iff, funext_iff,
    toProductAddCircleHom_apply, Pi.zero_apply, AddCircle.coe_eq_zero_iff, zsmul_eq_mul]
  refine ⟨fun h ↦ ⟨fun i ↦ Classical.choose (h i), ?_⟩,
    fun ⟨m, hm⟩ i ↦ ⟨m i, ?_⟩⟩
  · ext i
    simpa [mul_comm] using Classical.choose_spec (h i)
  · rw [← hm, periodLatticeVec_ofLp_apply, mul_comm]

/-- The coordinatewise modulo-$p$ homomorphism `Dynamics.toProductAddCircleHom` is surjective. -/
theorem surjective_toProductAddCircleHom (p : ℝ) (n : ℕ) :
    Function.Surjective (toProductAddCircleHom p n) := fun y ↦ by
  classical
  choose x hx using fun i ↦ QuotientAddGroup.mk_surjective (y i)
  refine ⟨WithLp.toLp 2 x, funext fun i ↦ ?_⟩
  simpa using hx i

/-- The canonical additive group isomorphism between `Dynamics.PhaseTorus p n` and the product
group `Fin n → AddCircle p`. -/
noncomputable def phaseTorusAddEquivProduct (p : ℝ) (n : ℕ) :
    PhaseTorus p n ≃+ (Fin n → AddCircle p) :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_toProductAddCircleHom p n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (toProductAddCircleHom p n)
      (surjective_toProductAddCircleHom p n))

/-- Definitional formula for `Dynamics.phaseTorusAddEquivProduct`. -/
theorem phaseTorusAddEquivProduct_def (p : ℝ) (n : ℕ) :
    phaseTorusAddEquivProduct p n =
      (QuotientAddGroup.quotientAddEquivOfEq (ker_toProductAddCircleHom p n).symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective (toProductAddCircleHom p n)
          (surjective_toProductAddCircleHom p n)) := rfl

/-- Evaluation of `Dynamics.phaseTorusAddEquivProduct` on a quotient class $\pi_{p,n}(x)$. -/
@[simp, grind =] theorem phaseTorusAddEquivProduct_phaseTorusQuotient (p : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    phaseTorusAddEquivProduct p n (phaseTorusQuotient p n x) =
      toProductAddCircleHom p n x := rfl

/-- Evaluation of the inverse of `Dynamics.phaseTorusAddEquivProduct` on
`Dynamics.toProductAddCircleHom p n x`. -/
@[simp, grind =] theorem phaseTorusAddEquivProduct_symm_toProductAddCircleHom (p : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (phaseTorusAddEquivProduct p n).symm (toProductAddCircleHom p n x) =
      phaseTorusQuotient p n x := by
  apply (phaseTorusAddEquivProduct p n).injective
  simp

/-- The canonical topological additive group isomorphism between `Dynamics.PhaseTorus p n` and
`Fin n → AddCircle p`. -/
noncomputable def phaseTorusContinuousAddEquivProduct (p : ℝ) (n : ℕ) :
    PhaseTorus p n ≃ₜ+ (Fin n → AddCircle p) :=
  { phaseTorusAddEquivProduct p n with
    continuous_toFun := by
      rw [(isOpenQuotientMap_phaseTorusQuotient p n).isQuotientMap.continuous_iff]
      exact continuous_pi fun i ↦
        continuous_quotient_mk'.comp (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
    continuous_invFun := by
      have hoq : IsOpenQuotientMap (fun (x : Fin n → ℝ) (i : Fin n) ↦ (x i : AddCircle p)) :=
        IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
      rw [hoq.isQuotientMap.continuous_iff]
      have heq : (phaseTorusAddEquivProduct p n).invFun ∘
          (fun (x : Fin n → ℝ) (i : Fin n) ↦ (x i : AddCircle p)) =
          phaseTorusQuotient p n ∘
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm :=
        funext fun x ↦ phaseTorusAddEquivProduct_symm_toProductAddCircleHom p n
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm x)
      rw [heq]
      exact (isOpenQuotientMap_phaseTorusQuotient p n).continuous.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous }

/-- Underlying additive equivalence of `Dynamics.phaseTorusContinuousAddEquivProduct`. -/
theorem phaseTorusContinuousAddEquivProduct_def (p : ℝ) (n : ℕ) :
    (phaseTorusContinuousAddEquivProduct p n).toAddEquiv =
      phaseTorusAddEquivProduct p n := rfl

/-- Evaluation of `Dynamics.phaseTorusContinuousAddEquivProduct` on $\pi_{p,n}(x)$. -/
@[simp, grind =] theorem phaseTorusContinuousAddEquivProduct_apply (p : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    phaseTorusContinuousAddEquivProduct p n (phaseTorusQuotient p n x) =
      toProductAddCircleHom p n x := rfl

/-- Evaluation of the inverse of `Dynamics.phaseTorusContinuousAddEquivProduct` on
`Dynamics.toProductAddCircleHom p n x`. -/
@[simp, grind =] theorem phaseTorusContinuousAddEquivProduct_symm_apply (p : ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (phaseTorusContinuousAddEquivProduct p n).symm (toProductAddCircleHom p n x) =
      phaseTorusQuotient p n x :=
  phaseTorusAddEquivProduct_symm_toProductAddCircleHom p n x

/-- For $p > 0$, the $n$-dimensional period-$p$ phase torus $\mathbb{T}_p^n$ is a compact
topological space. -/
instance instCompactSpacePhaseTorus (p : ℝ) [Fact (0 < p)] (n : ℕ) :
    CompactSpace (PhaseTorus p n) :=
  (phaseTorusContinuousAddEquivProduct p n).toHomeomorph.symm.compactSpace

/-- Rescaling topological additive group isomorphism $\mathbb{T}_p^n \simeq_{\mathrm{t}+}
\mathbb{T}^n$ with `Dynamics.FlatTorus n` for every nonzero period $p \ne 0$, induced by $x \mapsto
p^{-1} x$. -/
noncomputable def phaseTorusContinuousAddEquivFlatTorus (p : ℝ) (hp : p ≠ 0) (n : ℕ) :
    PhaseTorus p n ≃ₜ+ FlatTorus n :=
  let e : EuclideanSpace ℝ (Fin n) ≃+ EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ p⁻¹ • x
      invFun := fun x ↦ p • x
      left_inv := fun x ↦ by simp [smul_smul, hp]
      right_inv := fun x ↦ by simp [smul_smul, hp]
      map_add' := fun x y ↦ smul_add p⁻¹ x y }
  have he : AddSubgroup.map (e : _ →+ _) (periodLatticeSubgroup p n) =
      intLatticeSubgroup n := by
    ext y
    simp only [AddSubgroup.mem_map, AddMonoidHom.coe_ofClass, mem_periodLatticeSubgroup_iff,
      mem_intLatticeSubgroup_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨m, rfl⟩, rfl⟩
      refine ⟨m, ?_⟩
      ext i
      simp [e, hp]
    · rintro ⟨m, rfl⟩
      refine ⟨periodLatticeVec p n m, ⟨m, rfl⟩, ?_⟩
      ext i
      simp [e, hp]
  let g : PhaseTorus p n ≃+ FlatTorus n :=
    QuotientAddGroup.congr (periodLatticeSubgroup p n) (intLatticeSubgroup n) e he
  { g with
    continuous_toFun := by
      change Continuous ⇑g
      rw [(isOpenQuotientMap_phaseTorusQuotient p n).isQuotientMap.continuous_iff]
      have hcomp : ⇑g ∘ phaseTorusQuotient p n = fun x ↦ flatTorusQuotient n (p⁻¹ • x) := rfl
      rw [hcomp]
      exact (isOpenQuotientMap_flatTorusQuotient n).continuous.comp
        (continuous_const_smul p⁻¹)
    continuous_invFun := by
      change Continuous ⇑g.symm
      rw [(isOpenQuotientMap_flatTorusQuotient n).isQuotientMap.continuous_iff]
      have hcomp : ⇑g.symm ∘ flatTorusQuotient n = fun x ↦ phaseTorusQuotient p n (p • x) := rfl
      rw [hcomp]
      exact (isOpenQuotientMap_phaseTorusQuotient p n).continuous.comp
        (continuous_const_smul p) }

/-- Definitional formula for `Dynamics.phaseTorusContinuousAddEquivFlatTorus` via
`QuotientAddGroup.congr`. -/
theorem phaseTorusContinuousAddEquivFlatTorus_def (p : ℝ) (hp : p ≠ 0) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    phaseTorusContinuousAddEquivFlatTorus p hp n (phaseTorusQuotient p n x) =
      flatTorusQuotient n (p⁻¹ • x) := rfl

/-- Evaluation of `Dynamics.phaseTorusContinuousAddEquivFlatTorus` on $\pi_{p,n}(x)$. -/
@[simp, grind =] theorem phaseTorusContinuousAddEquivFlatTorus_apply (p : ℝ) (hp : p ≠ 0) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    phaseTorusContinuousAddEquivFlatTorus p hp n (phaseTorusQuotient p n x) =
      flatTorusQuotient n (p⁻¹ • x) := rfl

/-- Evaluation of the inverse of `Dynamics.phaseTorusContinuousAddEquivFlatTorus` on
$\pi_n(x)$. -/
@[simp, grind =] theorem phaseTorusContinuousAddEquivFlatTorus_symm_apply (p : ℝ) (hp : p ≠ 0)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (phaseTorusContinuousAddEquivFlatTorus p hp n).symm (flatTorusQuotient n x) =
      phaseTorusQuotient p n (p • x) := rfl

/-- For $p \ne 0$ and $n > 0$, the $n$-dimensional period-$p$ phase torus $\mathbb{T}_p^n$ is
nontrivial. -/
theorem nontrivial_phaseTorus_of_pos {p : ℝ} (hp : p ≠ 0) {n : ℕ} (hn : 0 < n) :
    Nontrivial (PhaseTorus p n) :=
  have := nontrivial_flatTorus_of_pos hn
  (phaseTorusContinuousAddEquivFlatTorus p hp n).symm.injective.nontrivial

/-- Exact lattice-minimization formula for the quotient Euclidean distance on
`Dynamics.PhaseTorus`:
$\mathrm{dist}(\pi_{p,n}(x), \pi_{p,n}(y)) = \inf_{k \in \mathbb{Z}^n} \|x - y +
\iota_{p,n}(k)\|$. -/
theorem dist_phaseTorusQuotient_eq_iInf (p : ℝ) (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    dist (phaseTorusQuotient p n x) (phaseTorusQuotient p n y) =
      ⨅ k : Fin n → ℤ, ‖x - y + periodLatticeVec p n k‖ := by
  have hbdd : BddBelow (Set.range fun k : Fin n → ℤ ↦ ‖x - y + periodLatticeVec p n k‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun k ↦ ?_
    rw [dist_eq_norm, ← map_sub]
    have hmk : phaseTorusQuotient p n (x - y) =
        phaseTorusQuotient p n (x - y + periodLatticeVec p n k) := by
      rw [map_add, phaseTorusQuotient_periodLatticeVec, add_zero]
    rw [hmk]
    exact QuotientAddGroup.norm_mk_le_norm
  · rw [dist_eq_norm, ← map_sub]
    refine QuotientAddGroup.le_norm_iff.mpr fun w hw ↦ ?_
    have hmem : -w + (x - y) ∈ periodLatticeSubgroup p n := QuotientAddGroup.eq.mp hw
    rcases mem_periodLatticeSubgroup_iff.mp hmem with ⟨k, hk⟩
    have hw_eq : w = x - y + periodLatticeVec p n (-k) := by
      rw [map_neg]
      calc
        w = (x - y) - (-w + (x - y)) := by abel
        _ = x - y + -periodLatticeVec p n k := by rw [hk]; abel
    rw [hw_eq]
    exact ciInf_le hbdd (-k)

/-- Whenever $p \ne 0$, the lattice infimum defining the quotient distance on `Dynamics.PhaseTorus`
is attained at some integer vector $k \in \mathbb{Z}^n$. -/
theorem exists_dist_phaseTorusQuotient_eq {p : ℝ} (hp : p ≠ 0) (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ∃ k : Fin n → ℤ,
      dist (phaseTorusQuotient p n x) (phaseTorusQuotient p n y) =
        ‖x - y + periodLatticeVec p n k‖ ∧
      ∀ k' : Fin n → ℤ,
        ‖x - y + periodLatticeVec p n k‖ ≤ ‖x - y + periodLatticeVec p n k'‖ := by
  let N : ℕ := Nat.ceil (2 * ‖x - y‖ / |p|)
  let F : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have h0F : (0 : Fin n → ℤ) ∈ F := by
    simp only [F, Fintype.mem_piFinset, Pi.zero_apply, Finset.mem_Icc, Left.neg_nonpos_iff,
      Nat.cast_nonneg, and_self, implies_true]
  obtain ⟨k, hkF, hkmin⟩ :=
    F.exists_min_image (fun m ↦ ‖x - y + periodLatticeVec p n m‖) ⟨0, h0F⟩
  have hmin : ∀ k' : Fin n → ℤ,
      ‖x - y + periodLatticeVec p n k‖ ≤ ‖x - y + periodLatticeVec p n k'‖ := by
    intro k'
    by_cases hk' : k' ∈ F
    · exact hkmin k' hk'
    · simp only [F, Fintype.mem_piFinset, Finset.mem_Icc, not_forall, not_and, not_le] at hk'
      obtain ⟨i, hi⟩ := hk'
      have hp_pos : 0 < |p| := abs_pos.mpr hp
      have hN : (N : ℝ) < |(k' i : ℝ)| := by
        by_cases hneg : -(N : ℤ) ≤ k' i
        · have hgt : (N : ℤ) < k' i := hi hneg
          have hgt' : (N : ℝ) < (k' i : ℝ) := by exact_mod_cast hgt
          exact hgt'.trans_le (le_abs_self _)
        · have hlt : k' i < -(N : ℤ) := lt_of_not_ge hneg
          have hlt' : (N : ℝ) < -(k' i : ℝ) := by exact_mod_cast (lt_neg.mp hlt)
          exact hlt'.trans_le (neg_le_abs _)
      have hceil : 2 * ‖x - y‖ / |p| ≤ (N : ℝ) := Nat.le_ceil _
      have hbound : 2 * ‖x - y‖ < |p| * |(k' i : ℝ)| := by
        calc
          2 * ‖x - y‖ = |p| * (2 * ‖x - y‖ / |p|) := by
            field_simp [hp_pos.ne']
          _ ≤ |p| * (N : ℝ) := mul_le_mul_of_nonneg_left hceil hp_pos.le
          _ < |p| * |(k' i : ℝ)| := mul_lt_mul_of_pos_left hN hp_pos
      have hcoord : |p| * |(k' i : ℝ)| ≤ ‖periodLatticeVec p n k'‖ := by
        rw [← abs_mul]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (periodLatticeVec p n k') i
      have htri : ‖periodLatticeVec p n k'‖ ≤ ‖x - y + periodLatticeVec p n k'‖ + ‖x - y‖ := by
        have heq : periodLatticeVec p n k' = (x - y + periodLatticeVec p n k') + (-(x - y)) := by
          abel
        calc
          ‖periodLatticeVec p n k'‖ =
              ‖(x - y + periodLatticeVec p n k') + (-(x - y))‖ := by
            conv_lhs => rw [heq]
          _ ≤ ‖x - y + periodLatticeVec p n k'‖ + ‖-(x - y)‖ := norm_add_le _ _
          _ = ‖x - y + periodLatticeVec p n k'‖ + ‖x - y‖ := by rw [norm_neg]
      have hk0 : ‖x - y + periodLatticeVec p n k‖ ≤ ‖x - y‖ := by
        simpa using hkmin 0 h0F
      linarith
  refine ⟨k, ?_, hmin⟩
  rw [dist_phaseTorusQuotient_eq_iInf]
  have hbdd : BddBelow (Set.range fun m : Fin n → ℤ ↦ ‖x - y + periodLatticeVec p n m‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  exact le_antisymm (ciInf_le hbdd k) (le_ciInf hmin)

/-- Local isometry: whenever $\mathrm{dist}(x, y) \le |p| / 2$ in $\mathbb{R}^n$, the quotient
projection $\pi_{p,n}$ preserves the exact distance between $x$ and $y$. -/
theorem dist_phaseTorusQuotient_eq_of_dist_le_half {p : ℝ} {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : dist x y ≤ |p| / 2) :
    dist (phaseTorusQuotient p n x) (phaseTorusQuotient p n y) = dist x y := by
  refine le_antisymm (dist_phaseTorusQuotient_le p n x y) ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  refine QuotientAddGroup.le_norm_iff.mpr fun w hw ↦ ?_
  have hmem : -w + (x - y) ∈ periodLatticeSubgroup p n := QuotientAddGroup.eq.mp hw
  by_cases h0 : -w + (x - y) = 0
  · have hxy_eq : x - y = w := calc
      x - y = w + (-w + (x - y)) := by abel
      _ = w := by rw [h0, add_zero]
    rw [hxy_eq]
  · have hm : |p| ≤ ‖-w + (x - y)‖ := norm_ge_abs_of_mem_periodLatticeSubgroup hmem h0
    have hxy' : ‖x - y‖ ≤ |p| / 2 := by simpa [dist_eq_norm] using hxy
    have htri : ‖-w + (x - y)‖ ≤ ‖w‖ + ‖x - y‖ := by
      simpa only [norm_neg] using norm_add_le (-w) (x - y)
    linarith

end PhaseTorus

section PeriodicFlow

/-- Predicate asserting that a map $f : \mathbb{R}^n \to Y$ is invariant under translations by the
period-$p$ lattice $(p\mathbb{Z})^n$. -/
def IsLatticePeriodic (p : ℝ) {n : ℕ} {Y : Type*} (f : EuclideanSpace ℝ (Fin n) → Y) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ), f (x + periodLatticeVec p n k) = f x

/-- Definitional equality for `Dynamics.IsLatticePeriodic`. -/
theorem isLatticePeriodic_def (p : ℝ) {n : ℕ} {Y : Type*}
    (f : EuclideanSpace ℝ (Fin n) → Y) :
    IsLatticePeriodic p f =
      (∀ (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ),
        f (x + periodLatticeVec p n k) = f x) := rfl

/-- Characterization of `Dynamics.IsLatticePeriodic`. -/
@[simp, grind =] theorem isLatticePeriodic_iff (p : ℝ) {n : ℕ} {Y : Type*}
    {f : EuclideanSpace ℝ (Fin n) → Y} :
    IsLatticePeriodic p f ↔
      ∀ (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ),
        f (x + periodLatticeVec p n k) = f x := Iff.rfl

/-- A map $f : \mathbb{R}^n \to Y$ is $(p\mathbb{Z})^n$-periodic if and only if it is invariant
under translation by each coordinate period vector $p e_i$ ($i \in \mathrm{Fin}\,n$). -/
theorem isLatticePeriodic_iff_add_single (p : ℝ) {n : ℕ} {Y : Type*}
    {f : EuclideanSpace ℝ (Fin n) → Y} :
    IsLatticePeriodic p f ↔
      ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n),
        f (x + WithLp.toLp 2 (Pi.single i p)) = f x := by
  refine ⟨fun h x i ↦ ?_, fun h x k ↦ ?_⟩
  · have hsingle : periodLatticeVec p n (Pi.single i (1 : ℤ)) =
        WithLp.toLp 2 (Pi.single i p) := by
      ext j
      by_cases hij : j = i <;> simp [hij]
    simpa only [hsingle] using h x (Pi.single i 1)
  · classical
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (Pi.single i p)
    have hstep : ∀ (i : Fin n) (m : ℤ) (y : EuclideanSpace ℝ (Fin n)),
        f (y + (m : ℝ) • e i) = f y := by
      intro i m y
      have hneg : ∀ y : EuclideanSpace ℝ (Fin n), f (y - e i) = f y := fun y ↦ by
        rw [← h (y - e i) i, sub_add_cancel]
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih =>
        have hadd : y + ((m + 1 : ℤ) : ℝ) • e i = (y + ((m : ℤ) : ℝ) • e i) + e i := by
          push_cast
          rw [add_smul, one_smul, add_assoc]
        rw [hadd, h (y + ((m : ℤ) : ℝ) • e i) i, ih]
      | pred m ih =>
        have hsub : y + ((-m - 1 : ℤ) : ℝ) • e i = (y + ((-m : ℤ) : ℝ) • e i) - e i := by
          push_cast
          rw [sub_smul, one_smul]
          abel
        rw [hsub, hneg (y + ((-m : ℤ) : ℝ) • e i), ih]
    have hsum : ∀ (s : Finset (Fin n)) (y : EuclideanSpace ℝ (Fin n)),
        f (y + ∑ i ∈ s, (k i : ℝ) • e i) = f y := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro y; simp
      | @insert i s hi ih =>
        intro y
        rw [Finset.sum_insert hi, ← add_assoc, ih (y + (k i : ℝ) • e i), hstep i (k i) y]
    have hlat : periodLatticeVec p n k = ∑ i : Fin n, (k i : ℝ) • e i := by
      ext j
      simp [e, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [hlat]
    exact hsum Finset.univ x

/-- Lattice-equivariance of autonomous flows: if $v : \mathbb{R}^n \to \mathbb{R}^n$ is globally
Lipschitz and $(p\mathbb{Z})^n$-periodic, then its flow commutes with every lattice translation
$x \mapsto x + \iota_{p,n}(k)$. -/
theorem flowOfLipschitz_add_periodLatticeVec (p : ℝ) {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hper : IsLatticePeriodic p v) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ) :
    TauCeti.flowOfLipschitz v hv t (x + periodLatticeVec p n k) =
      TauCeti.flowOfLipschitz v hv t x + periodLatticeVec p n k := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ TauCeti.flowOfLipschitz v hv s x + periodLatticeVec p n k
  have hγ : ∀ s : ℝ, HasDerivAt γ (v (γ s)) s := fun s ↦ by
    have hd := (TauCeti.hasDerivAt_flowOfLipschitz hv x s).add_const (periodLatticeVec p n k)
    simpa only [γ, hper (TauCeti.flowOfLipschitz v hv s x) k] using hd
  have huniq := TauCeti.eq_flowOfLipschitz hv hγ t
  have h0 : γ 0 = x + periodLatticeVec p n k := by simp [γ]
  rw [h0] at huniq
  exact huniq.symm

/-- Descended continuous flow on `Dynamics.PhaseTorus p n` generated by a globally Lipschitz,
$(p\mathbb{Z})^n$-periodic vector field $v : \mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def phaseTorusFlow (p : ℝ) {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0}
    (hv : LipschitzWith K v) (hper : IsLatticePeriodic p v) :
    Flow ℝ (PhaseTorus p n) where
  toFun t := (Quotient.lift
    (fun x ↦ phaseTorusQuotient p n (TauCeti.flowOfLipschitz v hv t x))
    fun x y hxy ↦ by
      have hmem : -x + y ∈ periodLatticeSubgroup p n := QuotientAddGroup.leftRel_apply.mp hxy
      rcases mem_periodLatticeSubgroup_iff.mp hmem with ⟨k, hk⟩
      have hy : y = x + periodLatticeVec p n k := by
        rw [hk]
        abel
      rw [hy, flowOfLipschitz_add_periodLatticeVec p hv hper t x k, map_add,
        phaseTorusQuotient_periodLatticeVec, add_zero] : PhaseTorus p n → PhaseTorus p n)
  cont' := by
    have hoq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (phaseTorusQuotient p n)) :=
      IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_phaseTorusQuotient p n)
    rw [hoq.isQuotientMap.continuous_iff]
    exact (isOpenQuotientMap_phaseTorusQuotient p n).continuous.comp
      (TauCeti.flowOfLipschitz v hv).cont'
  map_add' t₁ t₂ z := by
    induction z using QuotientAddGroup.induction_on with | H x =>
    change phaseTorusQuotient p n (TauCeti.flowOfLipschitz v hv (t₁ + t₂) x) =
      phaseTorusQuotient p n
        (TauCeti.flowOfLipschitz v hv t₁ (TauCeti.flowOfLipschitz v hv t₂ x))
    rw [Flow.map_add]
  map_zero' z := by
    induction z using QuotientAddGroup.induction_on with | H x =>
    change phaseTorusQuotient p n (TauCeti.flowOfLipschitz v hv 0 x) = phaseTorusQuotient p n x
    rw [Flow.map_zero_apply]

/-- Definitional formula for `Dynamics.phaseTorusFlow`. -/
theorem phaseTorusFlow_def (p : ℝ) {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0}
    (hv : LipschitzWith K v) (hper : IsLatticePeriodic p v) :
    ⇑(phaseTorusFlow p v hv hper) = fun t ↦ (Quotient.lift
      (fun x ↦ phaseTorusQuotient p n (TauCeti.flowOfLipschitz v hv t x))
      fun x y hxy ↦ by
        have hmem : -x + y ∈ periodLatticeSubgroup p n := QuotientAddGroup.leftRel_apply.mp hxy
        rcases mem_periodLatticeSubgroup_iff.mp hmem with ⟨k, hk⟩
        have hy : y = x + periodLatticeVec p n k := by
          rw [hk]
          abel
        rw [hy, flowOfLipschitz_add_periodLatticeVec p hv hper t x k, map_add,
          phaseTorusQuotient_periodLatticeVec, add_zero] : PhaseTorus p n → PhaseTorus p n) := rfl

/-- Evaluation of `Dynamics.phaseTorusFlow` on a projected point $\pi_{p,n}(x)$ recovers the
projection of the lifted Euclidean flow $\Phi_v(t, x)$. -/
@[simp, grind =] theorem phaseTorusFlow_quotient (p : ℝ) {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0}
    (hv : LipschitzWith K v) (hper : IsLatticePeriodic p v) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    phaseTorusFlow p v hv hper t (phaseTorusQuotient p n x) =
      phaseTorusQuotient p n (TauCeti.flowOfLipschitz v hv t x) := rfl

/-- Independence of the Lipschitz bound for `Dynamics.phaseTorusFlow`. -/
theorem phaseTorusFlow_congr (p : ℝ) {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K K' : ℝ≥0}
    (hv : LipschitzWith K v) (hv' : LipschitzWith K' v) (hper : IsLatticePeriodic p v) :
    phaseTorusFlow p v hv hper = phaseTorusFlow p v hv' hper := by
  refine Flow.ext fun t z ↦ ?_
  obtain ⟨x, rfl⟩ := phaseTorusQuotient_surjective p n z
  simp [TauCeti.flowOfLipschitz_congr hv hv']

/-- For $p \ne 0$, a projected point $\pi_{p,n}(x) \in \mathbb{T}_p^n$ is stationary for
`Dynamics.phaseTorusFlow` if and only if $v(x) = 0$. -/
theorem phaseTorusFlow_isStationaryPt_iff {p : ℝ} (hp : p ≠ 0) {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hper : IsLatticePeriodic p v)
    (x : EuclideanSpace ℝ (Fin n)) :
    (phaseTorusFlow p v hv hper).IsStationaryPt (phaseTorusQuotient p n x) ↔ v x = 0 := by
  rw [Flow.isStationaryPt_iff]
  refine ⟨fun h ↦ ?_, fun hx t ↦ ?_⟩
  · have hmem : ∀ t : ℝ,
        TauCeti.flowOfLipschitz v hv t x - x ∈ periodLatticeSubgroup p n := fun t ↦ by
      have ht : QuotientAddGroup.mk' (periodLatticeSubgroup p n)
          (TauCeti.flowOfLipschitz v hv t x) =
          QuotientAddGroup.mk' (periodLatticeSubgroup p n) x := h t
      have hmem0 : -TauCeti.flowOfLipschitz v hv t x + x ∈ periodLatticeSubgroup p n :=
        QuotientAddGroup.eq.mp ht
      have hmem1 : -(-TauCeti.flowOfLipschitz v hv t x + x) ∈ periodLatticeSubgroup p n :=
        (periodLatticeSubgroup p n).neg_mem hmem0
      rwa [neg_add, neg_neg, ← sub_eq_add_neg] at hmem1
    let δ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ TauCeti.flowOfLipschitz v hv t x - x
    have hδ_cont : Continuous δ :=
      ((TauCeti.flowOfLipschitz v hv).continuous continuous_id continuous_const).sub
        continuous_const
    let S : Set ℝ := {t : ℝ | δ t = 0}
    have hS_closed : IsClosed S := isClosed_singleton.preimage hδ_cont
    have hS_eq : S = δ ⁻¹' Metric.ball 0 |p| := by
      ext t
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
      refine ⟨fun ht ↦ by simp [ht, abs_pos.mpr hp], fun ht ↦ ?_⟩
      by_contra hne
      exact (not_le_of_gt ht) (norm_ge_abs_of_mem_periodLatticeSubgroup (hmem t) hne)
    have hS_open : IsOpen S := by
      rw [hS_eq]
      exact Metric.isOpen_ball.preimage hδ_cont
    have hS_univ : S = Set.univ :=
      (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left
        (Set.Nonempty.ne_empty ⟨0, by simp [S, δ]⟩)
    have hfix : ∀ t : ℝ, TauCeti.flowOfLipschitz v hv t x = x := fun t ↦ by
      have ht : t ∈ S := hS_univ ▸ Set.mem_univ t
      exact sub_eq_zero.mp ht
    exact (TauCeti.forall_flowOfLipschitz_eq_self_iff hv x).mp hfix
  · rw [phaseTorusFlow_quotient, (TauCeti.forall_flowOfLipschitz_eq_self_iff hv x).mpr hx t]

/-- For $p \ne 0$, the stationary set of `Dynamics.phaseTorusFlow` is the projected zero locus
$\pi_{p,n}(\{x \in \mathbb{R}^n \mid v(x) = 0\})$. -/
theorem phaseTorusFlow_stationarySet_eq {p : ℝ} (hp : p ≠ 0) {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0}
    (hv : LipschitzWith K v) (hper : IsLatticePeriodic p v) :
    (phaseTorusFlow p v hv hper).stationarySet =
      phaseTorusQuotient p n '' {x : EuclideanSpace ℝ (Fin n) | v x = 0} := by
  ext z
  obtain ⟨x, rfl⟩ := phaseTorusQuotient_surjective p n z
  rw [Flow.mem_stationarySet_iff, phaseTorusFlow_isStationaryPt_iff hp hv hper x]
  refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
  rintro ⟨y, hy, hyx⟩
  have hyx' : QuotientAddGroup.mk' (periodLatticeSubgroup p n) y =
      QuotientAddGroup.mk' (periodLatticeSubgroup p n) x := hyx
  have hmem : -y + x ∈ periodLatticeSubgroup p n := QuotientAddGroup.eq.mp hyx'
  rcases mem_periodLatticeSubgroup_iff.mp hmem with ⟨k, hk⟩
  have hx_eq : x = y + periodLatticeVec p n k := by
    rw [hk]
    abel
  rw [hx_eq, hper y k]
  exact hy

/-- For $p \ne 0$, `Dynamics.phaseTorusFlow` has empty stationary set if and only if $v$ vanishes
nowhere on $\mathbb{R}^n$. -/
theorem phaseTorusFlow_stationarySet_eq_empty_iff {p : ℝ} (hp : p ≠ 0) {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0}
    (hv : LipschitzWith K v) (hper : IsLatticePeriodic p v) :
    (phaseTorusFlow p v hv hper).stationarySet = ∅ ↔
      ∀ x : EuclideanSpace ℝ (Fin n), v x ≠ 0 := by
  rw [phaseTorusFlow_stationarySet_eq hp v hv hper, Set.image_eq_empty,
    Set.eq_empty_iff_forall_notMem]
  rfl

/-- Lattice-equivariance of nonautonomous evolution families: if the suspension of
$v : \mathbb{R} \to \mathbb{R}^n \to \mathbb{R}^n$ is globally Lipschitz and each $v(t)$ is
$(p\mathbb{Z})^n$-periodic, then `TauCeti.timeDependentFlow v hv s t` commutes with lattice shifts
$x \mapsto x + \iota_{p,n}(k)$. -/
theorem timeDependentFlow_add_periodLatticeVec (p : ℝ) {n : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hper : ∀ t : ℝ, IsLatticePeriodic p (v t)) (s t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ) :
    TauCeti.timeDependentFlow v hv s t (x + periodLatticeVec p n k) =
      TauCeti.timeDependentFlow v hv s t x + periodLatticeVec p n k := by
  let y : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ TauCeti.timeDependentFlow v hv s u x + periodLatticeVec p n k
  have hy : ∀ u : ℝ, HasDerivAt y (v u (y u)) u := fun u ↦ by
    have hd := (TauCeti.hasDerivAt_timeDependentFlow v hv s u x).add_const
      (periodLatticeVec p n k)
    simpa only [y, hper u (TauCeti.timeDependentFlow v hv s u x) k] using hd
  have huniq := TauCeti.eq_timeDependentFlow v hv hy s t
  have h0 : y s = x + periodLatticeVec p n k := by simp [y]
  rw [h0] at huniq
  exact huniq.symm

/-- Descended time-dependent evolution family on `Dynamics.PhaseTorus p n` generated by a
nonautonomous $(p\mathbb{Z})^n$-periodic vector field whose suspension is globally Lipschitz. -/
noncomputable def phaseTorusTimeDependentFlow (p : ℝ) {n : ℕ}
    (v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hper : ∀ t : ℝ, IsLatticePeriodic p (v t)) (s t : ℝ) :
    PhaseTorus p n → PhaseTorus p n :=
  Quotient.lift
    (fun x ↦ phaseTorusQuotient p n (TauCeti.timeDependentFlow v hv s t x))
    fun x y hxy ↦ by
      have hmem : -x + y ∈ periodLatticeSubgroup p n := QuotientAddGroup.leftRel_apply.mp hxy
      rcases mem_periodLatticeSubgroup_iff.mp hmem with ⟨k, hk⟩
      have hy : y = x + periodLatticeVec p n k := by
        rw [hk]
        abel
      rw [hy, timeDependentFlow_add_periodLatticeVec p hv hper s t x k, map_add,
        phaseTorusQuotient_periodLatticeVec, add_zero]

/-- Definitional formula for `Dynamics.phaseTorusTimeDependentFlow`. -/
theorem phaseTorusTimeDependentFlow_def (p : ℝ) {n : ℕ}
    (v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hper : ∀ t : ℝ, IsLatticePeriodic p (v t)) (s t : ℝ) :
    phaseTorusTimeDependentFlow p v hv hper s t =
      Quotient.lift
        (fun x ↦ phaseTorusQuotient p n (TauCeti.timeDependentFlow v hv s t x))
        fun x y hxy ↦ by
          have hmem : -x + y ∈ periodLatticeSubgroup p n := QuotientAddGroup.leftRel_apply.mp hxy
          rcases mem_periodLatticeSubgroup_iff.mp hmem with ⟨k, hk⟩
          have hy : y = x + periodLatticeVec p n k := by
            rw [hk]
            abel
          rw [hy, timeDependentFlow_add_periodLatticeVec p hv hper s t x k, map_add,
            phaseTorusQuotient_periodLatticeVec, add_zero] := rfl

/-- Evaluation of `Dynamics.phaseTorusTimeDependentFlow` on a projected point $\pi_{p,n}(x)$. -/
@[simp, grind =] theorem phaseTorusTimeDependentFlow_quotient (p : ℝ) {n : ℕ}
    (v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hper : ∀ t : ℝ, IsLatticePeriodic p (v t)) (s t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    phaseTorusTimeDependentFlow p v hv hper s t (phaseTorusQuotient p n x) =
      phaseTorusQuotient p n (TauCeti.timeDependentFlow v hv s t x) := rfl

/-- At equal initial and final times, `Dynamics.phaseTorusTimeDependentFlow` is the identity map on
`Dynamics.PhaseTorus p n`. -/
@[simp] theorem phaseTorusTimeDependentFlow_self (p : ℝ) {n : ℕ}
    (v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hper : ∀ t : ℝ, IsLatticePeriodic p (v t)) (s : ℝ) (z : PhaseTorus p n) :
    phaseTorusTimeDependentFlow p v hv hper s s z = z := by
  obtain ⟨x, rfl⟩ := phaseTorusQuotient_surjective p n z
  simp

/-- Two-time cocycle composition law for `Dynamics.phaseTorusTimeDependentFlow`. -/
@[simp] theorem phaseTorusTimeDependentFlow_trans (p : ℝ) {n : ℕ}
    (v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hper : ∀ t : ℝ, IsLatticePeriodic p (v t)) (r s t : ℝ) (z : PhaseTorus p n) :
    phaseTorusTimeDependentFlow p v hv hper s t
        (phaseTorusTimeDependentFlow p v hv hper r s z) =
      phaseTorusTimeDependentFlow p v hv hper r t z := by
  obtain ⟨x, rfl⟩ := phaseTorusQuotient_surjective p n z
  simp

/-- Joint continuity of `Dynamics.phaseTorusTimeDependentFlow` in the initial time, final time,
and phase point on `Dynamics.PhaseTorus p n`. -/
theorem continuous_phaseTorusTimeDependentFlow (p : ℝ) {n : ℕ}
    (v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hper : ∀ t : ℝ, IsLatticePeriodic p (v t)) :
    Continuous fun q : (ℝ × ℝ) × PhaseTorus p n ↦
      phaseTorusTimeDependentFlow p v hv hper q.1.1 q.1.2 q.2 := by
  have hoq : IsOpenQuotientMap (Prod.map (id : ℝ × ℝ → ℝ × ℝ) (phaseTorusQuotient p n)) :=
    IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_phaseTorusQuotient p n)
  rw [hoq.isQuotientMap.continuous_iff]
  have hcomp :
      (fun q : (ℝ × ℝ) × PhaseTorus p n ↦
          phaseTorusTimeDependentFlow p v hv hper q.1.1 q.1.2 q.2) ∘
        Prod.map id (phaseTorusQuotient p n) =
        fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin n) ↦
          phaseTorusQuotient p n (TauCeti.timeDependentFlow v hv q.1.1 q.1.2 q.2) := rfl
  rw [hcomp]
  exact (isOpenQuotientMap_phaseTorusQuotient p n).continuous.comp
    (TauCeti.continuous_timeDependentFlow v hv)

/-- For a time-independent globally Lipschitz $(p\mathbb{Z})^n$-periodic vector field $v$, the
descended time-dependent evolution `Dynamics.phaseTorusTimeDependentFlow` from $s$ to $t$ agrees
with the autonomous flow `Dynamics.phaseTorusFlow` at elapsed time $t - s$. -/
theorem phaseTorusTimeDependentFlow_const (p : ℝ) {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {K K' : ℝ≥0}
    (hv : LipschitzWith K v)
    (hv_susp : LipschitzWith K' (TauCeti.timeDependentSuspension fun _ ↦ v))
    (hper : IsLatticePeriodic p v) (s t : ℝ) (z : PhaseTorus p n) :
    phaseTorusTimeDependentFlow p (fun _ ↦ v) hv_susp (fun _ ↦ hper) s t z =
      phaseTorusFlow p v hv hper (t - s) z := by
  obtain ⟨x, rfl⟩ := phaseTorusQuotient_surjective p n z
  rw [phaseTorusTimeDependentFlow_quotient, phaseTorusFlow_quotient]
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦ TauCeti.flowOfLipschitz v hv (u - s) x
  have hy : ∀ u : ℝ, HasDerivAt y (v (y u)) u := fun u ↦ by
    have hcomp := (TauCeti.hasDerivAt_flowOfLipschitz hv x (u - s)).comp_sub_const u s
    simpa only [y] using hcomp
  have huniq := TauCeti.eq_timeDependentFlow (fun _ ↦ v) hv_susp hy s t
  have h0 : y s = x := by simp [y]
  rw [h0] at huniq
  exact congrArg (phaseTorusQuotient p n) huniq.symm

end PeriodicFlow

section Witnesses

/-- Constant nonzero drift vector field $(1, 1)$ on $\mathbb{R}^2$. -/
noncomputable def constDrift2 :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))

/-- Definitional formula for `Dynamics.constDrift2`. -/
theorem constDrift2_def :
    constDrift2 = fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) := rfl

/-- Evaluation of `Dynamics.constDrift2`. -/
@[simp, grind =] theorem constDrift2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    constDrift2 x = WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) := rfl

/-- `Dynamics.constDrift2` is $0$-Lipschitz on $\mathbb{R}^2$. -/
theorem lipschitzWith_constDrift2 : LipschitzWith 0 constDrift2 :=
  LipschitzWith.const _

/-- `Dynamics.constDrift2` is $(2\pi\mathbb{Z})^2$-periodic. -/
theorem isLatticePeriodic_constDrift2 : IsLatticePeriodic (2 * Real.pi) constDrift2 :=
  fun _ _ ↦ rfl

/-- Nontriviality of the two-dimensional $2\pi$-phase torus $\mathbb{T}_{2\pi}^2$. -/
theorem nontrivial_phaseTorus_twoPi_two : Nontrivial (PhaseTorus (2 * Real.pi) 2) :=
  nontrivial_phaseTorus_of_pos Real.two_pi_pos.ne' (by norm_num)

/-- The constant nonzero drift flow on the nontrivial $2\pi$-phase torus $\mathbb{T}_{2\pi}^2$
has empty stationary set. -/
theorem stationarySet_phaseTorusFlow_constDrift2_eq_empty :
    (phaseTorusFlow (2 * Real.pi) constDrift2 lipschitzWith_constDrift2
      isLatticePeriodic_constDrift2).stationarySet = ∅ := by
  rw [phaseTorusFlow_stationarySet_eq_empty_iff Real.two_pi_pos.ne']
  intro x hzero
  have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hzero
  simp at h0

/-- The zero vector field on the nontrivial $2\pi$-phase torus $\mathbb{T}_{2\pi}^2$ has
stationary set equal to the entire torus. -/
theorem stationarySet_phaseTorusFlow_zero_eq_univ :
    (phaseTorusFlow (2 * Real.pi) (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (LipschitzWith.const 0)
      (show IsLatticePeriodic (2 * Real.pi) 0 from fun _ _ ↦ rfl)).stationarySet = Set.univ := by
  rw [phaseTorusFlow_stationarySet_eq Real.two_pi_pos.ne']
  ext z
  obtain ⟨x, rfl⟩ := phaseTorusQuotient_surjective (2 * Real.pi) 2 z
  simp

end Witnesses

end Dynamics
