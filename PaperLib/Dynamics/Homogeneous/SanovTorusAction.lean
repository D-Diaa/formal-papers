module

public import PaperLib.Dynamics.Algebraic.HaarMixing
public import PaperLib.Dynamics.Homogeneous.SanovZariskiDensity
public import PaperLib.Dynamics.Homogeneous.StationaryRandomWalk
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus

/-!
# $\mathrm{SL}_n(\mathbb{Z})$ Torus Faithfulness and Sanov Torus Orbits

This module develops the torus action of $\mathrm{SL}_n(\mathbb{Z})$ together with the
rational-torsion characterization of finite Sanov orbits and the symmetric 4-step random walk
measure on $\mathrm{SL}_2(\mathbb{Z})$, strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Higher-rank $\mathrm{SL}_n(\mathbb{Z})$ torus faithfulness**:
   `slnTorus_smul_apply`, `slnTorusContinuousAddEquiv`, `slnTorusHom`,
   `map_slnTorusHom_addHaarProbMeasure`, `slnTorusHom_injective`, and `ker_slnTorusHom_eq_bot`.
2. **Sanov torus torsion dichotomy and symmetric walk measure**:
   `IsRationalTorusPoint`, `finite_orbit_thinSanovSubgroup_iff_isRationalTorusPoint`,
   `thinSanovStepMeasure`, `supportSubgroup_thinSanovStepMeasure`, and
   `isCompact_support_thinSanovStepMeasure`.

## Main definitions

- `PaperLib.Dynamics.BenoistQuint.slnTorusContinuousAddEquiv`
- `PaperLib.Dynamics.BenoistQuint.slnTorusHom`
- `PaperLib.Dynamics.BenoistQuint.IsRationalTorusPoint`
- `PaperLib.Dynamics.BenoistQuint.thinSanovStepMeasure`

## Main results

- `PaperLib.Dynamics.BenoistQuint.slnTorus_smul_apply`
- `PaperLib.Dynamics.BenoistQuint.map_slnTorusHom_addHaarProbMeasure`
- `PaperLib.Dynamics.BenoistQuint.slnTorusHom_injective`
- `PaperLib.Dynamics.BenoistQuint.finite_orbit_thinSanovSubgroup_iff_isRationalTorusPoint`
- `PaperLib.Dynamics.BenoistQuint.supportSubgroup_thinSanovStepMeasure`
- `PaperLib.Dynamics.BenoistQuint.isCompact_support_thinSanovStepMeasure`

## References

* Y. Benoist and J.-F. Quint, *Mesures stationnaires et fermés invariants des espaces homogènes*,
  Ann. of Math. (2) 174 (2011), no. 2, 1111–1162.
-/

public section

open Filter Function Matrix MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal Manifold NNReal Pointwise

namespace PaperLib.Dynamics.BenoistQuint

/-! ### 1. Higher-Rank $\mathrm{SL}_n(\mathbb{Z})$ Torus Faithfulness -/

section SlnTorus

/-- Scoped subspace measurable structure on $\mathrm{SL}_n(R)$ induced from $n \times n$ matrices
(definitionally equal to `Subtype.instMeasurableSpace`). -/
scoped instance instMeasurableSpaceSLn {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    [MeasurableSpace R] : MeasurableSpace (SpecialLinearGroup n R) :=
  Subtype.instMeasurableSpace

/-- Scoped Borel structure on $\mathrm{SL}_n(R)$ induced from $n \times n$ matrices. -/
scoped instance instBorelSpaceSLn {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    [TopologicalSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R] :
    BorelSpace (SpecialLinearGroup n R) := by
  let _ : MeasurableSpace (Matrix n n R) := inferInstanceAs (MeasurableSpace (n → n → R))
  have _ : BorelSpace (Matrix n n R) := inferInstanceAs (BorelSpace (n → n → R))
  exact @Subtype.borelSpace (Matrix n n R) _ _ _ (fun A ↦ A.det = 1)

/-- Induced left `DistribMulAction` of $\mathrm{SL}_n(\mathbb{Z})$ on $\mathbb{T}^n$, pulled back
from the canonical $\mathrm{GL}_n(\mathbb{Z})$ action via `Matrix.SpecialLinearGroup.toGL` so that
$(\gamma \cdot x)_i = \sum_j \gamma_{ij} \cdot x_j$. -/
scoped instance instDistribMulActionSLnZTorus (n : ℕ) :
    DistribMulAction (SpecialLinearGroup (Fin n) ℤ) (Fin n → AddCircle (1 : ℝ)) :=
  DistribMulAction.compHom (Fin n → AddCircle (1 : ℝ)) Matrix.SpecialLinearGroup.toGL

/-- Coordinatewise formula for the scoped $\mathrm{SL}_n(\mathbb{Z})$ action on $\mathbb{T}^n$. -/
theorem slnTorus_smul_apply (n : ℕ) (γ : SpecialLinearGroup (Fin n) ℤ)
    (x : Fin n → AddCircle (1 : ℝ)) (i : Fin n) :
    (γ • x) i = ∑ j : Fin n, (γ.1 i j) • x j :=
  AddCircle.generalLinearGroup_smul_apply (p := (1 : ℝ)) (Matrix.SpecialLinearGroup.toGL γ) x i

/-- Joint measurability of the discrete $\mathrm{SL}_n(\mathbb{Z})$ action on $\mathbb{T}^n$. -/
scoped instance instMeasurableSMul2SLnZTorus (n : ℕ)
    [MeasurableSpace (SpecialLinearGroup (Fin n) ℤ)]
    [BorelSpace (SpecialLinearGroup (Fin n) ℤ)] :
    MeasurableSMul₂ (SpecialLinearGroup (Fin n) ℤ) (Fin n → AddCircle (1 : ℝ)) := by
  have hcont : Continuous (fun p : SpecialLinearGroup (Fin n) ℤ × (Fin n → AddCircle (1 : ℝ)) ↦
      p.1 • p.2) := by
    rw [continuous_prod_of_discrete_left]
    intro γ
    exact (contMDiff_const_smul (I := (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)))
      (n := (2 : ℕ∞ω)) (Matrix.SpecialLinearGroup.toGL γ)).continuous
  exact ⟨hcont.measurable⟩

/-- Continuous additive automorphism of $\mathbb{T}^n = (\mathbb{R}/\mathbb{Z})^n$ induced by
$\gamma \in \mathrm{SL}_n(\mathbb{Z})$. -/
noncomputable def slnTorusContinuousAddEquiv (n : ℕ) (γ : SpecialLinearGroup (Fin n) ℤ) :
    (Fin n → AddCircle (1 : ℝ)) ≃ₜ+ (Fin n → AddCircle (1 : ℝ)) where
  toFun x := γ • x
  invFun x := γ⁻¹ • x
  left_inv x := by dsimp; rw [← mul_smul, inv_mul_cancel, one_smul]
  right_inv x := by dsimp; rw [← mul_smul, mul_inv_cancel, one_smul]
  map_add' x y := DistribMulAction.smul_add γ x y
  continuous_toFun :=
    (contMDiff_const_smul (I := (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)))
      (n := (2 : ℕ∞ω)) (Matrix.SpecialLinearGroup.toGL γ)).continuous
  continuous_invFun :=
    (contMDiff_const_smul (I := (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)))
      (n := (2 : ℕ∞ω)) (Matrix.SpecialLinearGroup.toGL (γ⁻¹))).continuous

/-- Evaluation of `slnTorusContinuousAddEquiv n γ` on a torus point. -/
@[simp] theorem slnTorusContinuousAddEquiv_apply (n : ℕ) (γ : SpecialLinearGroup (Fin n) ℤ)
    (x : Fin n → AddCircle (1 : ℝ)) :
    slnTorusContinuousAddEquiv n γ x = γ • x := by
  rfl

/-- Evaluation of `(slnTorusContinuousAddEquiv n γ).symm` on a torus point. -/
@[simp] theorem slnTorusContinuousAddEquiv_symm_apply (n : ℕ) (γ : SpecialLinearGroup (Fin n) ℤ)
    (x : Fin n → AddCircle (1 : ℝ)) :
    (slnTorusContinuousAddEquiv n γ).symm x = γ⁻¹ • x := by
  rfl

/-- Group homomorphism $\mathrm{SL}_n(\mathbb{Z}) \to \mathrm{Equiv.Perm}(\mathbb{T}^n)$. -/
noncomputable def slnTorusHom (n : ℕ) :
    SpecialLinearGroup (Fin n) ℤ →* Equiv.Perm (Fin n → AddCircle (1 : ℝ)) where
  toFun γ := (slnTorusContinuousAddEquiv n γ).toAddEquiv.toEquiv
  map_one' := by
    ext x i
    change ((1 : SpecialLinearGroup (Fin n) ℤ) • x) i = x i
    rw [one_smul]
  map_mul' γ₁ γ₂ := by
    ext x i
    change ((γ₁ * γ₂) • x) i = (γ₁ • (γ₂ • x)) i
    rw [mul_smul]

/-- Evaluation of `slnTorusHom n γ` on a torus point. -/
@[simp] theorem slnTorusHom_apply (n : ℕ) (γ : SpecialLinearGroup (Fin n) ℤ)
    (x : Fin n → AddCircle (1 : ℝ)) :
    slnTorusHom n γ x = γ • x := by
  rfl

/-- Every $\gamma \in \mathrm{SL}_n(\mathbb{Z})$ preserves `Dynamics.addHaarProbMeasure` on
$\mathbb{T}^n$. -/
theorem map_slnTorusHom_addHaarProbMeasure (n : ℕ) (γ : SpecialLinearGroup (Fin n) ℤ) :
    Measure.map (slnTorusHom n γ) (Dynamics.addHaarProbMeasure (Fin n → AddCircle (1 : ℝ))) =
      Dynamics.addHaarProbMeasure (Fin n → AddCircle (1 : ℝ)) :=
  Dynamics.addHaarProbMeasure_map_continuousAddEquiv (slnTorusContinuousAddEquiv n γ)

/-- Haar probability measure on $\mathbb{T}^n$ is $\mathrm{SL}_n(\mathbb{Z})$-invariant. -/
scoped instance instSMulInvariantMeasureSLnZAddHaar (n : ℕ) :
    SMulInvariantMeasure (SpecialLinearGroup (Fin n) ℤ) (Fin n → AddCircle (1 : ℝ))
      (Dynamics.addHaarProbMeasure (Fin n → AddCircle (1 : ℝ))) where
  measure_preimage_smul γ s _ :=
    Dynamics.addHaarProbMeasure_preimage_continuousAddEquiv (slnTorusContinuousAddEquiv n γ) s

private lemma zsmul_inv_nat_coe_eq_zero_imp_dvd {a : ℤ} {M : ℕ} (hM : 1 ≤ M)
    (h : a • (((1 / (M : ℝ) : ℝ) : AddCircle (1 : ℝ))) = 0) :
    (M : ℤ) ∣ a := by
  have hcoe : (((a : ℝ) * (1 / (M : ℝ)) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    simpa [zsmul_eq_mul] using h
  rw [AddCircle.coe_eq_zero_iff] at hcoe
  obtain ⟨k, hk⟩ := hcoe
  rw [zsmul_one] at hk
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (a : ℝ) = (k : ℝ) * (M : ℝ) := by
    calc (a : ℝ) = ((a : ℝ) * (1 / (M : ℝ))) * (M : ℝ) := by field_simp
      _ = (k : ℝ) * (M : ℝ) := by rw [hk]
  have hint : a = k * (M : ℤ) := by exact_mod_cast hmul
  exact ⟨k, by linarith⟩

/-- **Faithfulness of $\mathrm{SL}_n(\mathbb{Z})$ on $\mathbb{T}^n$**: `slnTorusHom n` is injective
for every $n \in \mathbb{N}$. -/
theorem slnTorusHom_injective (n : ℕ) : Function.Injective (slnTorusHom n) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro γ hγ
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  have hone : (1 : SpecialLinearGroup (Fin n) ℤ).1 = 1 := Matrix.SpecialLinearGroup.coe_one
  change γ.1 i j = (1 : SpecialLinearGroup (Fin n) ℤ).1 i j
  rw [hone]
  let M : ℕ := (γ.1 i j).natAbs + 3
  have hM1 : 1 ≤ M := by omega
  let x : Fin n → AddCircle (1 : ℝ) := Pi.single j (((1 / (M : ℝ) : ℝ) : AddCircle (1 : ℝ)))
  have hfix : (slnTorusHom n γ) x = x := by
    rw [MonoidHom.mem_ker] at hγ
    exact congrFun (congrArg DFunLike.coe hγ) x
  have hi : (γ • x) i = x i := congrFun hfix i
  rw [slnTorus_smul_apply] at hi
  have hsum : (∑ k : Fin n, (γ.1 i k) • x k) =
      (γ.1 i j) • (((1 / (M : ℝ) : ℝ) : AddCircle (1 : ℝ))) := by
    rw [Finset.sum_eq_single j]
    · simp [x]
    · intro k _ hkj; simp [x, Pi.single_eq_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsum] at hi
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq]
    have hi' : (γ.1 i i) • (((1 / (M : ℝ) : ℝ) : AddCircle (1 : ℝ))) =
        (((1 / (M : ℝ) : ℝ) : AddCircle (1 : ℝ))) := by
      simpa only [x, Pi.single_eq_same] using hi
    have hsub : (γ.1 i i - 1) • (((1 / (M : ℝ) : ℝ) : AddCircle (1 : ℝ))) = 0 := by
      rw [sub_zsmul, one_zsmul, hi']
      abel
    have hdvd := zsmul_inv_nat_coe_eq_zero_imp_dvd hM1 hsub
    have hzero : (γ.1 i i - 1).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt (Int.natAbs_dvd_natAbs.mpr hdvd) (by dsimp [M]; omega)
    omega
  · rw [Matrix.one_apply_ne hij]
    have hi' : (γ.1 i j) • (((1 / (M : ℝ) : ℝ) : AddCircle (1 : ℝ))) = 0 := by
      simpa only [x, Pi.single_eq_of_ne hij] using hi
    have hdvd := zsmul_inv_nat_coe_eq_zero_imp_dvd hM1 hi'
    have hzero : (γ.1 i j).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt (Int.natAbs_dvd_natAbs.mpr hdvd) (by dsimp [M]; omega)
    omega

/-- Triviality of the kernel $\ker(\mathrm{SL}_n(\mathbb{Z}) \to \mathrm{Aut}(\mathbb{T}^n)) =
\bot$. -/
theorem ker_slnTorusHom_eq_bot (n : ℕ) : (slnTorusHom n).ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff (slnTorusHom n)).mpr (slnTorusHom_injective n)

end SlnTorus

/-! ### 2. Rational Torus Torsion and Symmetric Sanov Walk Measure -/

section SanovTorusOrbits

/-- Rational torsion predicate on $\mathbb{T}^n = (\mathbb{R}/\mathbb{Z})^n$. -/
def IsRationalTorusPoint {n : ℕ} (x : Fin n → AddCircle (1 : ℝ)) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ q • x = 0

/-- Characterization of `IsRationalTorusPoint`. -/
theorem isRationalTorusPoint_iff {n : ℕ} {x : Fin n → AddCircle (1 : ℝ)} :
    IsRationalTorusPoint x ↔ ∃ q : ℕ, 1 ≤ q ∧ q • x = 0 :=
  Iff.rfl

/-- Introduction lemma for `IsRationalTorusPoint`: a point annihilated by a positive natural
multiple is rational torsion. -/
theorem IsRationalTorusPoint.of_nsmul_eq_zero {n : ℕ} {x : Fin n → AddCircle (1 : ℝ)}
    {q : ℕ} (hq : 1 ≤ q) (hx : q • x = 0) : IsRationalTorusPoint x :=
  ⟨q, hq, hx⟩

/-- Elimination lemma for `IsRationalTorusPoint`: any rational torsion point admits a positive
natural multiple annihilating it. -/
theorem IsRationalTorusPoint.exists_pos_nsmul_eq_zero {n : ℕ} {x : Fin n → AddCircle (1 : ℝ)}
    (hx : IsRationalTorusPoint x) : ∃ q : ℕ, 1 ≤ q ∧ q • x = 0 :=
  hx

/-- Multiplication of a real circle element by a natural number. -/
theorem nsmul_coe_addCircle (m : ℕ) (r : ℝ) :
    m • (r : AddCircle (1 : ℝ)) = (((m : ℝ) * r : ℝ) : AddCircle (1 : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [succ_nsmul, ihm, ← AddCircle.coe_add]
    congr 1; push_cast; ring

private lemma finite_torsion_addCircle {q : ℕ} (hq : 1 ≤ q) :
    {u : AddCircle (1 : ℝ) | q • u = 0}.Finite := by
  have hsub : {u : AddCircle (1 : ℝ) | q • u = 0} ⊆
      Set.range (fun r : Fin q ↦ (((r.1 : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))) := by
    intro u hu
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
    have hu' : q • (t : AddCircle (1 : ℝ)) = 0 := hu
    have hfract : (t : AddCircle (1 : ℝ)) = (((Int.fract t : ℝ)) : AddCircle (1 : ℝ)) := by
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨⌊t⌋, by rw [zsmul_one]; linarith [Int.fract_add_floor t]⟩
    rw [hfract] at hu' ⊢
    have hcoe : (((q : ℝ) * Int.fract t : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rwa [← nsmul_coe_addCircle]
    rw [AddCircle.coe_eq_zero_iff] at hcoe
    obtain ⟨k, hk⟩ := hcoe
    rw [zsmul_one] at hk
    have hf0 : 0 ≤ Int.fract t := Int.fract_nonneg t
    have hf1 : Int.fract t < 1 := Int.fract_lt_one t
    have hk0 : 0 ≤ k := by
      have : (0 : ℝ) ≤ (k : ℝ) := by linarith [mul_nonneg (Nat.cast_nonneg q) hf0]
      exact_mod_cast this
    have hkq : k < (q : ℤ) := by
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have : (k : ℝ) < (q : ℝ) := by nlinarith
      exact_mod_cast this
    refine ⟨⟨k.toNat, by omega⟩, ?_⟩
    have hkne : (k.toNat : ℝ) = (k : ℝ) := by
      have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
      exact_mod_cast this
    have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only
    rw [show (k.toNat : ℝ) / (q : ℝ) = (Int.fract t : ℝ) by rw [hkne, div_eq_iff hqne]; linarith]
  exact (Set.finite_range _).subset hsub

private lemma exists_pos_zpow_fix_of_finite_orbit {G X : Type*} [Group G] [MulAction G X]
    {Γ : Subgroup G} {g : G} (hg : g ∈ Γ) {x : X} (hfin : (MulAction.orbit Γ x).Finite) :
    ∃ d : ℕ, 1 ≤ d ∧ (g ^ (d : ℤ)) • x = x := by
  let seq : ℕ → X := fun n ↦ (g ^ (n : ℤ)) • x
  have hin : ∀ n : ℕ, seq n ∈ MulAction.orbit Γ x := fun n ↦
    ⟨⟨g ^ (n : ℤ), Subgroup.zpow_mem _ hg _⟩, rfl⟩
  have hrfin : (Set.range seq).Finite := hfin.subset (Set.range_subset_iff.mpr hin)
  let _ : Finite (Set.range seq) := hrfin.to_subtype
  obtain ⟨n₁, n₂, hne, heq_sub⟩ := Finite.exists_ne_map_eq_of_infinite (Set.rangeFactorization seq)
  have heq : seq n₁ = seq n₂ := congrArg Subtype.val heq_sub
  dsimp only [seq] at heq
  by_cases hlt : n₁ < n₂
  · refine ⟨n₂ - n₁, by omega, ?_⟩
    rw [Int.ofNat_sub hlt.le, sub_eq_neg_add, _root_.zpow_add, mul_smul, ← heq, ← mul_smul,
      ← _root_.zpow_add, neg_add_cancel, zpow_zero, one_smul]
  · have hlt' : n₂ < n₁ := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    refine ⟨n₁ - n₂, by omega, ?_⟩
    rw [Int.ofNat_sub hlt'.le, sub_eq_neg_add, _root_.zpow_add, mul_smul, heq, ← mul_smul,
      ← _root_.zpow_add, neg_add_cancel, zpow_zero, one_smul]

/-- **Exact Rational Torsion Characterization of Finite Thin Orbits on $\mathbb{T}^2$**:
$x \in \mathbb{T}^2$ has finite $\Gamma_{\mathrm{Sanov}}$-orbit iff
$x \in (\mathbb{Q}/\mathbb{Z})^2$. -/
theorem finite_orbit_thinSanovSubgroup_iff_isRationalTorusPoint
    (x : Fin 2 → AddCircle (1 : ℝ)) :
    (MulAction.orbit thinSanovSubgroup x).Finite ↔ IsRationalTorusPoint x := by
  constructor
  · intro hfin
    obtain ⟨dA, hdA, hA_fix⟩ := exists_pos_zpow_fix_of_finite_orbit
      thinGenA_mem_thinSanovSubgroup hfin
    obtain ⟨dB, hdB, hB_fix⟩ := exists_pos_zpow_fix_of_finite_orbit
      thinGenB_mem_thinSanovSubgroup hfin
    have hx1_tor : (2 * dA) • x 1 = 0 := by
      have h0 := congrFun hA_fix 0
      rw [slnTorus_smul_apply, coe_thinGenA_zpow, Fin.sum_univ_two] at h0
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_zsmul] at h0
      have hz : ((2 * (dA : ℤ)) : ℤ) • x 1 = 0 := add_left_cancel (h0.trans (add_zero (x 0)).symm)
      exact_mod_cast hz
    have hx0_tor : (2 * dB) • x 0 = 0 := by
      have h1 := congrFun hB_fix 1
      rw [slnTorus_smul_apply, coe_thinGenB_zpow, Fin.sum_univ_two] at h1
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_zsmul] at h1
      have hz : ((2 * (dB : ℤ)) : ℤ) • x 0 = 0 := add_right_cancel (h1.trans (zero_add (x 1)).symm)
      exact_mod_cast hz
    refine IsRationalTorusPoint.of_nsmul_eq_zero (q := (2 * dA) * (2 * dB)) (by nlinarith) ?_
    ext i; fin_cases i
    · change ((2 * dA) * (2 * dB)) • x 0 = 0
      rw [mul_smul, hx0_tor, smul_zero]
    · change ((2 * dA) * (2 * dB)) • x 1 = 0
      rw [mul_comm, mul_smul, hx1_tor, smul_zero]
  · intro hrat
    obtain ⟨q, hq, hqx⟩ := hrat.exists_pos_nsmul_eq_zero
    refine (Set.Finite.pi fun _ ↦ finite_torsion_addCircle hq).subset ?_
    rintro y ⟨γ, rfl⟩ i _
    change q • ((slnTorusContinuousAddEquiv 2 γ.1) x i) = 0
    have hi := congrFun ((map_nsmul (slnTorusContinuousAddEquiv 2 γ.1) q x).symm) i
    rwa [hqx, map_zero] at hi

/-- Uniform 4-step symmetric random walk measure on $\{A, A^{-1}, B, B^{-1}\} \subset
\mathrm{SL}_2(\mathbb{Z})$. -/
noncomputable def thinSanovStepMeasure : Measure (SpecialLinearGroup (Fin 2) ℤ) :=
  (4 : ℝ≥0∞)⁻¹ •
    (Measure.dirac thinGenA + Measure.dirac thinGenA⁻¹ +
      Measure.dirac thinGenB + Measure.dirac thinGenB⁻¹)

/-- Evaluation of `thinSanovStepMeasure` on a measurable subset of
$\mathrm{SL}_2(\mathbb{Z})$. -/
theorem thinSanovStepMeasure_apply {s : Set (SpecialLinearGroup (Fin 2) ℤ)}
    (hs : MeasurableSet s) :
    thinSanovStepMeasure s =
      (4 : ℝ≥0∞)⁻¹ *
        (s.indicator 1 thinGenA + s.indicator 1 thinGenA⁻¹ +
          s.indicator 1 thinGenB + s.indicator 1 thinGenB⁻¹) := by
  simp only [thinSanovStepMeasure, smul_apply, FunLike.coe_add, Pi.add_apply,
    Measure.dirac_apply' _ hs, smul_eq_mul]

/-- Evaluation of `thinSanovStepMeasure` on a singleton `{g}`. -/
theorem thinSanovStepMeasure_singleton (g : SpecialLinearGroup (Fin 2) ℤ) :
    thinSanovStepMeasure {g} =
      (4 : ℝ≥0∞)⁻¹ *
        ((if g = thinGenA then 1 else 0) + (if g = thinGenA⁻¹ then 1 else 0) +
          (if g = thinGenB then 1 else 0) + (if g = thinGenB⁻¹ then 1 else 0)) := by
  rw [thinSanovStepMeasure_apply (MeasurableSet.singleton g)]
  simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, eq_comm (a := g)]

/-- `thinSanovStepMeasure` is a probability measure. -/
instance isProbabilityMeasure_thinSanovStepMeasure :
    IsProbabilityMeasure thinSanovStepMeasure := by
  refine ⟨?_⟩
  rw [thinSanovStepMeasure_apply MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply]
  rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma mem_support_discrete_iff {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [MeasurableSpace α] (μ : Measure α) (x : α) :
    x ∈ Measure.support μ ↔ μ {x} ≠ 0 := by
  rw [Measure.support_eq_forall_isOpen]
  simp only [Set.mem_ofPred_eq, pos_iff_ne_zero]
  constructor
  · intro h
    exact h {x} (Set.mem_singleton x) (isOpen_discrete {x})
  · intro hx u hxu _ hμu
    exact hx (measure_mono_null (Set.singleton_subset_iff.mpr hxu) hμu)

/-- Topological support of `thinSanovStepMeasure`. -/
theorem support_thinSanovStepMeasure :
    Measure.support thinSanovStepMeasure =
      ({thinGenA, thinGenA⁻¹, thinGenB, thinGenB⁻¹} : Set (SpecialLinearGroup (Fin 2) ℤ)) := by
  ext g
  rw [mem_support_discrete_iff, thinSanovStepMeasure_singleton]
  have h4 : (4 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
  simp only [ne_eq, mul_eq_zero, h4, false_or, add_eq_zero, not_and_or,
    ite_eq_right_iff, one_ne_zero, imp_false, not_not, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- The topological support of `thinSanovStepMeasure` generates `thinSanovSubgroup`. -/
theorem supportSubgroup_thinSanovStepMeasure :
    supportSubgroup thinSanovStepMeasure = thinSanovSubgroup := by
  apply le_antisymm
  · rw [supportSubgroup_le, support_thinSanovStepMeasure]
    rintro g (rfl | rfl | rfl | rfl)
    · exact thinGenA_mem_thinSanovSubgroup
    · exact Subgroup.inv_mem _ thinGenA_mem_thinSanovSubgroup
    · exact thinGenB_mem_thinSanovSubgroup
    · exact Subgroup.inv_mem _ thinGenB_mem_thinSanovSubgroup
  · refine thinSanovSubgroup_le ?_ ?_
    · exact subset_supportSubgroup thinSanovStepMeasure
        (by rw [support_thinSanovStepMeasure]; simp)
    · exact subset_supportSubgroup thinSanovStepMeasure
        (by rw [support_thinSanovStepMeasure]; simp)

/-- The topological support of `thinSanovStepMeasure` is finite, hence compact. -/
theorem isCompact_support_thinSanovStepMeasure :
    IsCompact (Measure.support thinSanovStepMeasure) := by
  rw [support_thinSanovStepMeasure]
  exact (Set.toFinite _).isCompact

end SanovTorusOrbits

end PaperLib.Dynamics.BenoistQuint
